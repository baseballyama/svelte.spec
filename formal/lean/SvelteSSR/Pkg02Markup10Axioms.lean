/-
  Annex D (SvelteSSR): axiom audit of the package 02-markup-10, in the form of sec-annex-d-lean-checking. Each
  `#guard_msgs` fails the build if a theorem depends on anything beyond Lean's standard axioms (`propext`,
  `Classical.choice`, `Quot.sound`). Every theorem of the modules of the package in this library is listed.
-/
import SvelteSSR.Pkg02Markup10
import SvelteSSR.Pkg02Markup10Command
import SvelteSSR.Pkg02Markup10Examples

/-- info: 'SvelteSSR.Pkg02Markup10.boolean_kept' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSSR.Pkg02Markup10.boolean_kept

/-- info: 'SvelteSSR.Pkg02Markup10.server_boolean_string' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSSR.Pkg02Markup10.server_boolean_string

/-- info: 'SvelteSSR.Pkg02Markup10.static_entry' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSSR.Pkg02Markup10.static_entry

/-- info: 'SvelteSSR.Pkg02Markup10.Examples.host_strings' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSSR.Pkg02Markup10.Examples.host_strings

/-- info: 'SvelteSSR.Pkg02Markup10.server_empty_string' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSSR.Pkg02Markup10.server_empty_string

/-- info: 'SvelteSSR.Pkg02Markup10.server_skipped' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSSR.Pkg02Markup10.server_skipped
