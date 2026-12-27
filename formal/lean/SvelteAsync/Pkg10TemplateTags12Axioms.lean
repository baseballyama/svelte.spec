/-
  Annex D.9 (SvelteAsync), package 10-template-tags-12: the axioms of the theorems that state the requirements.
  Only the axioms of Lean's core library occur (formal/lean/README.md).
-/
import SvelteAsync.Pkg10TemplateTags12Examples

/-! ## decl.await.once -/

/-- info: 'SvelteAsync.Pkg10TemplateTags12.await_at_most_once' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteAsync.Pkg10TemplateTags12.await_at_most_once

/-- info: 'SvelteAsync.Pkg10TemplateTags12.await_once' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteAsync.Pkg10TemplateTags12.await_once

/-- info: 'SvelteAsync.Pkg10TemplateTags12.await_keeps' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteAsync.Pkg10TemplateTags12.await_keeps

/-! ## decl.await.derived -/

/-- info: 'SvelteAsync.Pkg10TemplateTags12.derived_shown' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteAsync.Pkg10TemplateTags12.derived_shown

/-- info: 'SvelteAsync.Pkg10TemplateTags12.derived_again' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteAsync.Pkg10TemplateTags12.derived_again

/-- info: 'SvelteAsync.Pkg10TemplateTags12.derived_settled' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteAsync.Pkg10TemplateTags12.derived_settled

/-- info: 'SvelteAsync.Pkg10TemplateTags12.Gives.unique' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteAsync.Pkg10TemplateTags12.Gives.unique

/-! ## decl.await.context -/

/-- info: 'SvelteAsync.Pkg10TemplateTags12.context_restored' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteAsync.Pkg10TemplateTags12.context_restored

/-- info: 'SvelteAsync.Pkg10TemplateTags12.owner_restored' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteAsync.Pkg10TemplateTags12.owner_restored

/-- info: 'SvelteAsync.Pkg10TemplateTags12.no_context_error' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteAsync.Pkg10TemplateTags12.no_context_error

/-- info: 'SvelteAsync.Pkg10TemplateTags12.goes_on' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteAsync.Pkg10TemplateTags12.goes_on

/-- info: 'SvelteAsync.Pkg10TemplateTags12.goes_on_ordered' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteAsync.Pkg10TemplateTags12.goes_on_ordered

/-! ## The invariant -/

/-- info: 'SvelteAsync.Pkg10TemplateTags12.reach_inv' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteAsync.Pkg10TemplateTags12.reach_inv

/-- info: 'SvelteAsync.Pkg10TemplateTags12.entries_ok' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteAsync.Pkg10TemplateTags12.entries_ok

/-- info: 'SvelteAsync.Pkg10TemplateTags12.steps_grow' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteAsync.Pkg10TemplateTags12.steps_grow

/-- info: 'SvelteAsync.Pkg10TemplateTags12.drain_reach' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteAsync.Pkg10TemplateTags12.drain_reach

/-- info: 'SvelteAsync.Pkg10TemplateTags12.destroyed_stops' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteAsync.Pkg10TemplateTags12.destroyed_stops

/-- info: 'SvelteAsync.Pkg10TemplateTags12.dead_steps' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteAsync.Pkg10TemplateTags12.dead_steps
