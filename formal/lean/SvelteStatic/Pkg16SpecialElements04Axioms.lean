/-
  Annex D.3 (SvelteStatic): axiom audit of the modules `Pkg16SpecialElements04*.lean`, in the form of
  sec-annex-d-lean-checking. Each `#guard_msgs` fails the build if a theorem depends on anything
  beyond Lean's standard axioms (`propext`, `Classical.choice`, `Quot.sound`). Every theorem of the
  modules is listed here.
-/
import SvelteStatic.Pkg16SpecialElements04Examples

/-- info: 'SvelteStatic.Pkg16SpecialElements04.no_error' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg16SpecialElements04.no_error

/-- info: 'SvelteStatic.Pkg16SpecialElements04.class_style_items_ok' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg16SpecialElements04.class_style_items_ok

/-- info: 'SvelteStatic.Pkg16SpecialElements04.class_style_accepted' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg16SpecialElements04.class_style_accepted

/-- info: 'SvelteStatic.Pkg16SpecialElements04.Examples.host_plain' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg16SpecialElements04.Examples.host_plain
