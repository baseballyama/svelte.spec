/-
  Annex D (SvelteRender): axiom audit of the package 02-markup-11, in the form of sec-annex-d-lean-checking. Each
  `#guard_msgs` fails the build if a theorem depends on anything beyond Lean's standard axioms (`propext`,
  `Classical.choice`, `Quot.sound`). Every theorem of the modules of the package in this library is listed.
-/
import SvelteRender.Pkg02Markup11
import SvelteRender.Pkg02Markup11Clsx
import SvelteRender.Pkg02Markup11Reqs
import SvelteRender.Pkg02Markup11Effect
import SvelteRender.Pkg02Markup11Tiny
import SvelteRender.Pkg02Markup11Examples

/-- info: 'SvelteRender.Pkg02Markup11.bind_ok' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg02Markup11.bind_ok

/-- info: 'SvelteRender.Pkg02Markup11.pure_ok' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg02Markup11.pure_ok

/-- info: 'SvelteRender.Pkg02Markup11.parts_of' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg02Markup11.parts_of

/-- info: 'SvelteRender.Pkg02Markup11.clsx_sound' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg02Markup11.clsx_sound

/-- info: 'SvelteRender.Pkg02Markup11.clsx_complete' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg02Markup11.clsx_complete

/-- info: 'SvelteRender.Pkg02Markup11.parts_complete' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg02Markup11.parts_complete

/-- info: 'SvelteRender.Pkg02Markup11.clsx_unique' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg02Markup11.clsx_unique

/-- info: 'SvelteRender.Pkg02Markup11.clsx_arr' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg02Markup11.clsx_arr

/-- info: 'SvelteRender.Pkg02Markup11.clsx_obj' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg02Markup11.clsx_obj

/-- info: 'SvelteRender.Pkg02Markup11.clsx_text' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg02Markup11.clsx_text

/-- info: 'SvelteRender.Pkg02Markup11.parts_ne' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg02Markup11.parts_ne

/-- info: 'SvelteRender.Pkg02Markup11.class_template' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg02Markup11.class_template

/-- info: 'SvelteRender.Pkg02Markup11.style_template' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg02Markup11.style_template

/-- info: 'SvelteRender.Pkg02Markup11.writeClass_attr' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg02Markup11.writeClass_attr

/-- info: 'SvelteRender.Pkg02Markup11.setStyle_attr' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg02Markup11.setStyle_attr

/-- info: 'SvelteRender.Pkg02Markup11.reach_now' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg02Markup11.reach_now

/-- info: 'SvelteRender.Pkg02Markup11.writeClass_setClass' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg02Markup11.writeClass_setClass

/-- info: 'SvelteRender.Pkg02Markup11.classString_text' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg02Markup11.classString_text

/-- info: 'SvelteRender.Pkg02Markup11.class_of_value' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg02Markup11.class_of_value

/-- info: 'SvelteRender.Pkg02Markup11.attrOf_ne' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg02Markup11.attrOf_ne

/-- info: 'SvelteRender.Pkg02Markup11.class_string' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg02Markup11.class_string

/-- info: 'SvelteRender.Pkg02Markup11.class_string_forms' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg02Markup11.class_string_forms

/-- info: 'SvelteRender.Pkg02Markup11.class_static_empty' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg02Markup11.class_static_empty

/-- info: 'SvelteRender.Pkg02Markup11.class_nullish' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg02Markup11.class_nullish

/-- info: 'SvelteRender.Pkg02Markup11.class_removed' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg02Markup11.class_removed

/-- info: 'SvelteRender.Pkg02Markup11.classString_clsx' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg02Markup11.classString_clsx

/-- info: 'SvelteRender.Pkg02Markup11.class_object' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg02Markup11.class_object

/-- info: 'SvelteRender.Pkg02Markup11.class_array' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg02Markup11.class_array

/-- info: 'SvelteRender.Pkg02Markup11.class_quoted' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg02Markup11.class_quoted

/-- info: 'SvelteRender.Pkg02Markup11.class_primitive' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg02Markup11.class_primitive

/-- info: 'SvelteRender.Pkg02Markup11.class_update' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg02Markup11.class_update

/-- info: 'SvelteRender.Pkg02Markup11.writeClass_ns' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg02Markup11.writeClass_ns

/-- info: 'SvelteRender.Pkg02Markup11.reach_ns' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg02Markup11.reach_ns

/-- info: 'SvelteRender.Pkg02Markup11.class_svg' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg02Markup11.class_svg

/-- info: 'SvelteRender.Pkg02Markup11.declarations_nil' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg02Markup11.declarations_nil

/-- info: 'SvelteRender.Pkg02Markup11.style_of' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg02Markup11.style_of

/-- info: 'SvelteRender.Pkg02Markup11.ofString_nullish' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg02Markup11.ofString_nullish

/-- info: 'SvelteRender.Pkg02Markup11.styleOf_value' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg02Markup11.styleOf_value

/-- info: 'SvelteRender.Pkg02Markup11.style_value' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg02Markup11.style_value

/-- info: 'SvelteRender.Pkg02Markup11.style_string' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg02Markup11.style_string

/-- info: 'SvelteRender.Pkg02Markup11.style_nullish' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg02Markup11.style_nullish

/-- info: 'SvelteRender.Pkg02Markup11.style_removed' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg02Markup11.style_removed

/-- info: 'SvelteRender.Pkg02Markup11.style_update' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg02Markup11.style_update

/-- info: 'SvelteRender.Pkg02Markup11.rbind_eval' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg02Markup11.rbind_eval

/-- info: 'SvelteRender.Pkg02Markup11.mapRd_eval' depends on axioms: [Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg02Markup11.mapRd_eval

/-- info: 'SvelteRender.Pkg02Markup11.clsxRd_eval' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg02Markup11.clsxRd_eval

/-- info: 'SvelteRender.Pkg02Markup11.classRd_eval' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg02Markup11.classRd_eval

/-- info: 'SvelteRender.Pkg02Markup11.styleRd_eval' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg02Markup11.styleRd_eval

/-- info: 'SvelteRender.Pkg02Markup11.class_effect' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg02Markup11.class_effect

/-- info: 'SvelteRender.Pkg02Markup11.style_effect' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg02Markup11.style_effect

/-- info: 'SvelteRender.Pkg02Markup11.tiny_laws' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg02Markup11.tiny_laws

/-- info: 'SvelteRender.Pkg02Markup11.Examples.laws' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg02Markup11.Examples.laws

/-- info: 'SvelteRender.Pkg02Markup11.Examples.ok_of' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg02Markup11.Examples.ok_of

/-- info: 'SvelteRender.Pkg02Markup11.Examples.reaches' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg02Markup11.Examples.reaches

/-- info: 'SvelteRender.Pkg02Markup11.converted_object' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg02Markup11.converted_object

/-- info: 'SvelteRender.Pkg02Markup11.classRuns_cache' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg02Markup11.classRuns_cache

/-- info: 'SvelteRender.Pkg02Markup11.styleRuns_cache' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg02Markup11.styleRuns_cache

/-- info: 'SvelteRender.Pkg02Markup11.class_shown' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg02Markup11.class_shown

/-- info: 'SvelteRender.Pkg02Markup11.style_shown' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg02Markup11.style_shown

/-- info: 'SvelteRender.Pkg02Markup11.keysText_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg02Markup11.keysText_eq

/-- info: 'SvelteRender.Pkg02Markup11.merged_append' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg02Markup11.merged_append

/-- info: 'SvelteRender.Pkg02Markup11.merged_bare' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg02Markup11.merged_bare
