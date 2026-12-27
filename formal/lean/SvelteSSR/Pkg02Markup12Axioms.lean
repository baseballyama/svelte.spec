/-
  Annex D.7 (SvelteSSR): axiom audit of the package 02-markup-12, in the form of sec-annex-d-lean-checking. Each
  `#guard_msgs` fails the build if a theorem depends on anything beyond Lean's standard axioms (`propext`,
  `Classical.choice`, `Quot.sound`). Every theorem of the modules of the package in this library is listed.
-/
import SvelteSSR.Pkg02Markup12
import SvelteSSR.Pkg02Markup12Command
import SvelteSSR.Pkg02Markup12Examples

/-- info: 'SvelteSSR.Pkg02Markup12.aside_server' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSSR.Pkg02Markup12.aside_server

/-- info: 'SvelteSSR.Pkg02Markup12.run_both' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSSR.Pkg02Markup12.run_both

/-- info: 'SvelteSSR.Pkg02Markup12.runs_both' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSSR.Pkg02Markup12.runs_both

/-- info: 'SvelteSSR.Pkg02Markup12.laid_server' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSSR.Pkg02Markup12.laid_server

/-- info: 'SvelteSSR.Pkg02Markup12.server' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSSR.Pkg02Markup12.server

/-- info: 'SvelteSSR.Pkg02Markup12.hydrates' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSSR.Pkg02Markup12.hydrates

/-- info: 'SvelteSSR.Pkg02Markup12.pre_value_server' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSSR.Pkg02Markup12.pre_value_server

/-- info: 'SvelteSSR.Pkg02Markup12.Examples.lawful' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSSR.Pkg02Markup12.Examples.lawful

/-- info: 'SvelteSSR.Pkg02Markup12.Examples.hyps_ok' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSSR.Pkg02Markup12.Examples.hyps_ok
