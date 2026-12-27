/-
  Annex D.9 (SvelteAsync), work package 11-bindings-11: the axioms that each theorem of the package depends on.
  The build fails when one depends on another axiom.
-/
import SvelteAsync.Pkg11Bindings11Examples

namespace SvelteAsync.Full.Pkg11Bindings11

/-- info: 'SvelteAsync.Full.Pkg11Bindings11.effX_st' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in #print axioms effX_st

/-- info: 'SvelteAsync.Full.Pkg11Bindings11.stabX_st' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in #print axioms stabX_st

/-- info: 'SvelteAsync.Full.Pkg11Bindings11.feed_st' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in #print axioms feed_st

/-- info: 'SvelteAsync.Full.Pkg11Bindings11.runX_reach' depends on axioms: [Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms runX_reach

/-- info: 'SvelteAsync.Full.Pkg11Bindings11.advance_done' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms advance_done

/-- info: 'SvelteAsync.Full.Pkg11Bindings11.latest_ne_none' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms latest_ne_none

/-- info: 'SvelteAsync.Full.Pkg11Bindings11.focused_deferred' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms focused_deferred

/-- info: 'SvelteAsync.Full.Pkg11Bindings11.latest_new' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms latest_new

/-- info: 'SvelteAsync.Full.Pkg11Bindings11.effect_idle' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms effect_idle

/-- info: 'SvelteAsync.Full.Pkg11Bindings11.lastOf_snoc' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms lastOf_snoc

/-- info: 'SvelteAsync.Full.Pkg11Bindings11.actStep_own' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms actStep_own

/-- info: 'SvelteAsync.Full.Pkg11Bindings11.own_last' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms own_last

/-- info: 'SvelteAsync.Full.Pkg11Bindings11.mem_dedup' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms mem_dedup

/-- info: 'SvelteAsync.Full.Pkg11Bindings11.lastOf_none' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms lastOf_none

/-- info: 'SvelteAsync.Full.Pkg11Bindings11.latest_dedup' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms latest_dedup

/-- info: 'SvelteAsync.Full.Pkg11Bindings11.hist_task' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms hist_task

/-- info: 'SvelteAsync.Full.Pkg11Bindings11.advance_keep' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms advance_keep

/-- info: 'SvelteAsync.Full.Pkg11Bindings11.effX_own' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms effX_own

/-- info: 'SvelteAsync.Full.Pkg11Bindings11.stabX_own' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms stabX_own

/-- info: 'SvelteAsync.Full.Pkg11Bindings11.task_quiet' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms task_quiet

/-- info: 'SvelteAsync.Full.Pkg11Bindings11.stepX_own' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms stepX_own

/-- info: 'SvelteAsync.Full.Pkg11Bindings11.typed_stays' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms typed_stays

/-- info: 'SvelteAsync.Full.Pkg11Bindings11.numberInput_keeps' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms numberInput_keeps

/-- info: 'SvelteAsync.Full.Pkg11Bindings11.text_stays' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms text_stays

/-- info: 'SvelteAsync.Full.Pkg11Bindings11.number_stays' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms number_stays

/-- info: 'SvelteAsync.Full.Pkg11Bindings11.select_stays' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms select_stays

/-- info: 'SvelteAsync.Full.Pkg11Bindings11.start_quiet' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms start_quiet

/-- info: 'SvelteAsync.Full.Pkg11Bindings11.select_many_stays' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms select_many_stays

/-- info: 'SvelteAsync.Full.Pkg11Bindings11.stays_from_start' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms stays_from_start

end SvelteAsync.Full.Pkg11Bindings11
