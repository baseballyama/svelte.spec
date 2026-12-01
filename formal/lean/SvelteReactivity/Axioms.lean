/-
  Annex D.1: axiom audit. Each `#guard_msgs` fails the build if a main theorem depends on
  anything beyond Lean's standard axioms (`propext`, `Classical.choice`, `Quot.sound`), for
  example `sorryAx`.
-/
import SvelteReactivity.Theorems

open SvelteReactivity

/-- info: 'SvelteReactivity.consistency' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms consistency

/-- info: 'SvelteReactivity.consistency_deps' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms consistency_deps

/-- info: 'SvelteReactivity.flush_consistent' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms flush_consistent

/-- info: 'SvelteReactivity.memo' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms memo

/-- info: 'SvelteReactivity.pull' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms pull

/-- info: 'SvelteReactivity.at_most_once_per_get' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms at_most_once_per_get

/-- info: 'SvelteReactivity.set_equal' depends on axioms: [propext] -/
#guard_msgs in #print axioms set_equal

/-- info: 'SvelteReactivity.round_at_most_once' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms round_at_most_once

/-- info: 'SvelteReactivity.flush_terminates_no_writes' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms flush_terminates_no_writes

/-- info: 'SvelteReactivity.flush_terminates' does not depend on any axioms -/
#guard_msgs in #print axioms flush_terminates

/-- info: 'SvelteReactivity.propagation_deriveds' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms propagation_deriveds

/-- info: 'SvelteReactivity.propagation_effects' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms propagation_effects

/-- info: 'SvelteReactivity.new_version' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms new_version

/-- info: 'SvelteReactivity.propagation_exact' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms propagation_exact

/-- info: 'SvelteReactivity.dirty_scheduled' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms dirty_scheduled
