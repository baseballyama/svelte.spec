/-
  Annex D.1, package 00-front-36: axiom audit of the theorems of `Pkg00Front36.lean`. Each `#guard_msgs` fails the build if a theorem depends on
  anything beyond Lean's standard axioms (`propext`, `Classical.choice`, `Quot.sound`), for example `sorryAx`. The checks of
  `Pkg00Front36Examples.lean` are imported so that they are built.
-/
import SvelteReactivity.Pkg00Front36Examples

/-- info: 'SvelteReactivity.Pkg00Front36.raises_thr' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg00Front36.raises_thr

/-- info: 'SvelteReactivity.Pkg00Front36.js_bring_raised' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg00Front36.js_bring_raised

/-- info: 'SvelteReactivity.Pkg00Front36.js_catch' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg00Front36.js_catch

/-- info: 'SvelteReactivity.Pkg00Front36.clean_keeps' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg00Front36.clean_keeps

/-- info: 'SvelteReactivity.Pkg00Front36.clean_ends' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg00Front36.clean_ends

/-- info: 'SvelteReactivity.Pkg00Front36.clean_stays' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg00Front36.clean_stays

/-- info: 'SvelteReactivity.Pkg00Front36.bring_ends' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg00Front36.bring_ends
