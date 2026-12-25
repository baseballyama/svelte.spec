/-
  Annex D.8 (SvelteStyle), work package 17-styling-01: axiom audit (sec-annex-d-lean-checking).
  `#guard_msgs` fails the build if a theorem depends on anything beyond Lean's standard axioms
  (`propext`, `Classical.choice`, `Quot.sound`). Every theorem of the modules is listed, in file
  order.
-/
import SvelteStyle.Pkg17Styling01


/-- info: 'SvelteStyle.Pkg17Styling01.simplesApply_nil' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStyle.Pkg17Styling01.simplesApply_nil

/-- info: 'SvelteStyle.Pkg17Styling01.class_by_value' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStyle.Pkg17Styling01.class_by_value

/-- info: 'SvelteStyle.Pkg17Styling01.id_by_value' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStyle.Pkg17Styling01.id_by_value

/-- info: 'SvelteStyle.Pkg17Styling01.type_by_value' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStyle.Pkg17Styling01.type_by_value

/-- info: 'SvelteStyle.Pkg17Styling01.type_ns_by_value' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStyle.Pkg17Styling01.type_ns_by_value

/-- info: 'SvelteStyle.Pkg17Styling01.any_ns_by_value' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStyle.Pkg17Styling01.any_ns_by_value

/-- info: 'SvelteStyle.Pkg17Styling01.attribute_by_value' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStyle.Pkg17Styling01.attribute_by_value

/-- info: 'SvelteStyle.Pkg17Styling01.class_spelling' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStyle.Pkg17Styling01.class_spelling

/-- info: 'SvelteStyle.Pkg17Styling01.static_class' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStyle.Pkg17Styling01.static_class

/-- info: 'SvelteStyle.Pkg17Styling01.static_id' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStyle.Pkg17Styling01.static_id

/-- info: 'SvelteStyle.Pkg17Styling01.static_attribute' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStyle.Pkg17Styling01.static_attribute
