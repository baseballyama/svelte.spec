/-
  Annex D.6 (SvelteRender): axiom audit of the work package 02-markup-02 (`Pkg02Markup02*.lean`), in
  the form of sec-annex-d-lean-checking. Each `#guard_msgs` fails the build if a theorem depends on
  anything beyond Lean's standard axioms (`propext`, `Classical.choice`, `Quot.sound`). Every
  theorem of the modules that is not private is listed, in file order.
-/
import SvelteRender.Pkg02Markup02

/-- info: 'SvelteRender.Pkg02Markup02.text_value' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg02Markup02.text_value

/-- info: 'SvelteRender.Pkg02Markup02.text_value_at' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg02Markup02.text_value_at

/-- info: 'SvelteRender.Pkg02Markup02.text_attribute' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg02Markup02.text_attribute
