/-
  Annex D.10 (SvelteStdlib), area "r1920b": the axioms of every theorem of R1920BLoop.lean
  (sec-annex-d-stdlib-r1920b, sec-annex-d-core-axioms). Only the standard axioms propext,
  Classical.choice and Quot.sound may appear.
-/

import SvelteStdlib.R1920BLoop

/-- info: 'SvelteStdlib.R1920B.step_append' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStdlib.R1920B.step_append

/-- info: 'SvelteStdlib.R1920B.reachP_append' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStdlib.R1920B.reachP_append

/-- info: 'SvelteStdlib.R1920B.eReach_reachP' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStdlib.R1920B.eReach_reachP

/-- info: 'SvelteStdlib.R1920B.loop_value_mem' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStdlib.R1920B.loop_value_mem

/-- info: 'SvelteStdlib.R1920B.loop_value_nil' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStdlib.R1920B.loop_value_nil
