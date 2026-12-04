/-
  Annex D.12 (SvelteElements), area "r1920b": the axiom audit of the theorems of
  SvelteElements/R1920BTrace.lean and SvelteElements/R1920BRegs.lean
  (sec-annex-d-elements-r1920b). Each theorem depends only on the
  standard axioms (propext, Classical.choice, Quot.sound) or on none, and on no axiom of the
  project.
-/

import SvelteElements.R1920BRegs

/-- info: 'SvelteElements.CE.R1920B.xtrace_cons_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteElements.CE.R1920B.xtrace_cons_eq

/-- info: 'SvelteElements.CE.R1920B.otrace_xtrace' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteElements.CE.R1920B.otrace_xtrace

/-- info: 'SvelteElements.CE.R1920B.once_regs_recreate' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteElements.CE.R1920B.once_regs_recreate

/-- info: 'SvelteElements.CE.R1920B.pend_keep' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteElements.CE.R1920B.pend_keep

/-- info: 'SvelteElements.CE.R1920B.added_registered' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteElements.CE.R1920B.added_registered

/-- info: 'SvelteElements.CE.R1920B.otrace_orun' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteElements.CE.R1920B.otrace_orun

/-- info: 'SvelteElements.CE.R1920B.key_tstep' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteElements.CE.R1920B.key_tstep

/-- info: 'SvelteElements.CE.R1920B.key_fold' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteElements.CE.R1920B.key_fold

/-- info: 'SvelteElements.CE.R1920B.dispatchC_key' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteElements.CE.R1920B.dispatchC_key

/-- info: 'SvelteElements.CE.R1920B.xpost_key' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteElements.CE.R1920B.xpost_key

/-- info: 'SvelteElements.CE.R1920B.compOK_append' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteElements.CE.R1920B.compOK_append

/-- info: 'SvelteElements.CE.R1920B.oevs_length' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteElements.CE.R1920B.oevs_length

/-- info: 'SvelteElements.CE.R1920B.otrace_comp' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteElements.CE.R1920B.otrace_comp

/-- info: 'SvelteElements.CE.R1920B.comp_calls' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteElements.CE.R1920B.comp_calls

/-- info: 'SvelteElements.CE.R1920B.tstep_inst_true' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteElements.CE.R1920B.tstep_inst_true

/-- info: 'SvelteElements.CE.R1920B.fold_inst_true' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteElements.CE.R1920B.fold_inst_true

/-- info: 'SvelteElements.CE.R1920B.fold_reg_keep' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteElements.CE.R1920B.fold_reg_keep

/-- info: 'SvelteElements.CE.R1920B.fold_reg_absent' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteElements.CE.R1920B.fold_reg_absent

/-- info: 'SvelteElements.CE.R1920B.count_erase_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteElements.CE.R1920B.count_erase_le

/-- info: 'SvelteElements.CE.R1920B.countInv_step' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteElements.CE.R1920B.countInv_step

/-- info: 'SvelteElements.CE.R1920B.countInv_fold' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteElements.CE.R1920B.countInv_fold

/-- info: 'SvelteElements.CE.R1920B.tstate_countInv' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteElements.CE.R1920B.tstate_countInv

/-- info: 'SvelteElements.CE.R1920B.proj_add_mem' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteElements.CE.R1920B.proj_add_mem

/-- info: 'SvelteElements.CE.R1920B.proj_rem_mem' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteElements.CE.R1920B.proj_rem_mem

/-- info: 'SvelteElements.CE.R1920B.proj_des_mem' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteElements.CE.R1920B.proj_des_mem

/-- info: 'SvelteElements.CE.R1920B.inst_after_cre' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteElements.CE.R1920B.inst_after_cre

/-- info: 'SvelteElements.CE.R1920B.added_after_called' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteElements.CE.R1920B.added_after_called

/-- info: 'SvelteElements.CE.R1920B.removed_not_called' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteElements.CE.R1920B.removed_not_called
