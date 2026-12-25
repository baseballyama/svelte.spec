/-
  Annex D (SvelteRender): axiom audit of the package 05-derived-effects-01, in the form of
  sec-annex-d-lean-checking. Each `#guard_msgs` fails the build if a theorem depends on anything
  beyond Lean's standard axioms (`propext`, `Classical.choice`, `Quot.sound`). Every theorem of the
  modules `Pkg05DerivedEffects01*.lean` of the library is listed here, in file order.
-/
import SvelteRender.Pkg05DerivedEffects01ExportsCommand

/-- info: 'SvelteRender.Pkg05DerivedEffects01.find_unique' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg05DerivedEffects01.find_unique

/-- info: 'SvelteRender.Pkg05DerivedEffects01.read_is_get' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg05DerivedEffects01.read_is_get

/-- info: 'SvelteRender.Pkg05DerivedEffects01.export_value' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg05DerivedEffects01.export_value

/-- info: 'SvelteRender.Pkg05DerivedEffects01.export_current' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg05DerivedEffects01.export_current

/-- info: 'SvelteRender.Pkg05DerivedEffects01.stepOp_reach' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg05DerivedEffects01.stepOp_reach

/-- info: 'SvelteRender.Pkg05DerivedEffects01.runOps_reach' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg05DerivedEffects01.runOps_reach
