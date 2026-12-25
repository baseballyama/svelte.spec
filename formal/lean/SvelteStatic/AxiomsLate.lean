/-
  Annex D.5 (SvelteStatic): the axiom audit of `LateCommand.lean`.
-/
import SvelteStatic.LateCommand

/-- info: 'SvelteStatic.late_of_mem' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.late_of_mem

/-- info: 'SvelteStatic.mem_checkLate' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.mem_checkLate

/-- info: 'SvelteStatic.checkLate_other' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.checkLate_other

/-- info: 'SvelteStatic.checkAllLate_other' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.checkAllLate_other

/-- info: 'SvelteStatic.mem_moduleLate' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.mem_moduleLate

/-- info: 'SvelteStatic.moduleLate_other' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.moduleLate_other

/-- info: 'SvelteStatic.unifiedLate_other' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.unifiedLate_other

/-- info: 'SvelteStatic.moduleFullLate_other' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.moduleFullLate_other
