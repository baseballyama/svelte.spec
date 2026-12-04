/-
  Annex D.10 (SvelteStdlib), area "r1920b-react": the axiom audit of the theorems of
  SvelteStdlib/R1920BReact.lean and R1920BReactMachine.lean (sec-annex-d-stdlib-r1920b-react). Each theorem depends only on the
  standard axioms (propext, Classical.choice, Quot.sound) or on none, and on no axiom of the
  project.
-/

import SvelteStdlib.R1920BReact
import SvelteStdlib.R1920BReactCommand

/-- info: 'SvelteStdlib.R1920BReact.rinv_empty' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStdlib.R1920BReact.rinv_empty

/-- info: 'SvelteStdlib.R1920BReact.runRx_rec' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteStdlib.R1920BReact.runRx_rec

/-- info: 'SvelteStdlib.R1920BReact.rstep_inv' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStdlib.R1920BReact.rstep_inv

/-- info: 'SvelteStdlib.R1920BReact.rrun_inv' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStdlib.R1920BReact.rrun_inv

/-- info: 'SvelteStdlib.R1920BReact.rrun_append' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStdlib.R1920BReact.rrun_append

/-- info: 'SvelteStdlib.R1920BReact.react_inv' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStdlib.R1920BReact.react_inv

/-- info: 'SvelteStdlib.R1920BReact.changed_notified' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStdlib.R1920BReact.changed_notified

/-- info: 'SvelteStdlib.R1920BReact.runRx_clean' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteStdlib.R1920BReact.runRx_clean

/-- info: 'SvelteStdlib.R1920BReact.flush_clean' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStdlib.R1920BReact.flush_clean

/-- info: 'SvelteStdlib.R1920BReact.flush_fresh' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStdlib.R1920BReact.flush_fresh

/-- info: 'SvelteStdlib.R1920BReactM.sidx_lt' does not depend on any axioms -/
#guard_msgs in #print axioms SvelteStdlib.R1920BReactM.sidx_lt

/-- info: 'SvelteStdlib.R1920BReactM.sidx_inj' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteStdlib.R1920BReactM.sidx_inj

/-- info: 'SvelteStdlib.R1920BReactM.enc_inj' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteStdlib.R1920BReactM.enc_inj

/-- info: 'SvelteStdlib.R1920BReactM.readsEff_pre' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteStdlib.R1920BReactM.readsEff_pre

/-- info: 'SvelteStdlib.R1920BReactM.readsEff_noset' does not depend on any axioms -/
#guard_msgs in #print axioms SvelteStdlib.R1920BReactM.readsEff_noset

/-- info: 'SvelteStdlib.R1920BReactM.graphOf_acyclic' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteStdlib.R1920BReactM.graphOf_acyclic

/-- info: 'SvelteStdlib.R1920BReactM.graphOf_std' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteStdlib.R1920BReactM.graphOf_std

/-- info: 'SvelteStdlib.R1920BReactM.graphOf_nosets' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteStdlib.R1920BReactM.graphOf_nosets

/-- info: 'SvelteStdlib.R1920BReactM.set_val' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteStdlib.R1920BReactM.set_val

/-- info: 'SvelteStdlib.R1920BReactM.setAll_other' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteStdlib.R1920BReactM.setAll_other

/-- info: 'SvelteStdlib.R1920BReactM.setAll_last' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteStdlib.R1920BReactM.setAll_last

/-- info: 'SvelteStdlib.R1920BReactM.setAll_reach' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteStdlib.R1920BReactM.setAll_reach

/-- info: 'SvelteStdlib.R1920BReactM.mem_allSrcs' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteStdlib.R1920BReactM.mem_allSrcs

/-- info: 'SvelteStdlib.R1920BReactM.holder_lt' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStdlib.R1920BReactM.holder_lt

/-- info: 'SvelteStdlib.R1920BReactM.ups_mem' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStdlib.R1920BReactM.ups_mem

/-- info: 'SvelteStdlib.R1920BReactM.ups_of' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteStdlib.R1920BReactM.ups_of

/-- info: 'SvelteStdlib.R1920BReactM.setAll_mirror' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStdlib.R1920BReactM.setAll_mirror

/-- info: 'SvelteStdlib.R1920BReactM.minv_init' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteStdlib.R1920BReactM.minv_init

/-- info: 'SvelteStdlib.R1920BReactM.mstep_inv' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStdlib.R1920BReactM.mstep_inv

/-- info: 'SvelteStdlib.R1920BReactM.mrun_inv' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStdlib.R1920BReactM.mrun_inv

/-- info: 'SvelteStdlib.R1920BReactM.mem_pre' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteStdlib.R1920BReactM.mem_pre

/-- info: 'SvelteStdlib.R1920BReactM.machine_react_current' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStdlib.R1920BReactM.machine_react_current

/-- info: 'SvelteStdlib.R1920BReactM.machine_flush_fresh' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStdlib.R1920BReactM.machine_flush_fresh

/-- info: 'SvelteStdlib.R1920BReactM.machine_flush_seen' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStdlib.R1920BReactM.machine_flush_seen
