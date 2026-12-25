/-
  Annex D.1: axiom audit. Each `#guard_msgs` fails the build if a main theorem depends on
  anything beyond Lean's standard axioms (`propext`, `Classical.choice`, `Quot.sound`), for
  example `sorryAx`.
-/
import SvelteReactivity.Theorems
import SvelteReactivity.Examples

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

/-- info: 'SvelteReactivity.flush_terminates' depends on axioms: [propext, Quot.sound] -/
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

/-- info: 'SvelteReactivity.clean_effects_current' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms clean_effects_current

/-- info: 'SvelteReactivity.no_lost_updates' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms no_lost_updates

/-- info: 'SvelteReactivity.lifecycle' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms lifecycle

/-- info: 'SvelteReactivity.destroyed_no_teardown' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms destroyed_no_teardown

/-- info: 'SvelteReactivity.destroyed_children' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms destroyed_children

/-- info: 'SvelteReactivity.effects_tracked' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms effects_tracked

/-- info: 'SvelteReactivity.clean_effect_current' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms clean_effect_current

/-- info: 'SvelteReactivity.flushLoop_terminates' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms flushLoop_terminates

/-- info: 'SvelteReactivity.flush_dropped' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms flush_dropped

/-- info: 'SvelteReactivity.flush_clears_held' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms flush_clears_held

/-- info: 'SvelteReactivity.no_lost_updates_batch' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms no_lost_updates_batch

/-- info: 'SvelteReactivity.flush_error_held' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms flush_error_held

/-- info: 'SvelteReactivity.InFlush.invF' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms InFlush.invF

/-- info: 'SvelteReactivity.Examples.noNegZero_std' depends on axioms: [propext] -/
#guard_msgs in #print axioms Examples.noNegZero_std

/-- info: 'SvelteReactivity.Examples.strictEq_eq' depends on axioms: [propext] -/
#guard_msgs in #print axioms Examples.strictEq_eq

/-- info: 'SvelteReactivity.setBy_status' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteReactivity.setBy_status

/-- info: 'SvelteReactivity.mem_setBy_sched' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteReactivity.mem_setBy_sched
