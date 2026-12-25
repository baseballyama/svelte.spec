/-
  Annex D.5 (SvelteStatic), work package 17-styling-01: axiom audit (sec-annex-d-lean-checking).
  `#guard_msgs` fails the build if a theorem depends on anything beyond Lean's standard axioms
  (`propext`, `Classical.choice`, `Quot.sound`). Every theorem of the modules is listed, in file
  order.
-/
import SvelteStatic.Pkg17Styling01


/-- info: 'SvelteStatic.Pkg17Styling01.sourceOf_style' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteStatic.Pkg17Styling01.sourceOf_style

/-- info: 'SvelteStatic.Pkg17Styling01.style_syntaxError_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg17Styling01.style_syntaxError_iff

/-- info: 'SvelteStatic.Pkg17Styling01.style_checked' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg17Styling01.style_checked
