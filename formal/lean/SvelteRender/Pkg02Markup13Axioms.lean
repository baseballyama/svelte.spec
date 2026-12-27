/-
  Annex D.6 (SvelteRender): axiom audit of the package 02-markup-13, in the form of sec-annex-d-lean-checking. Each
  `#guard_msgs` fails the build if a theorem depends on anything beyond Lean's standard axioms (`propext`,
  `Classical.choice`, `Quot.sound`). The theorems that the requirement map cites are listed; the others of the package are
  used by them.
-/
import SvelteRender.Pkg02Markup13Breakout
import SvelteRender.Pkg02Markup13Fragment
import SvelteRender.Pkg02Markup13Command
import SvelteRender.Pkg02Markup13Examples

/-- info: 'SvelteRender.Pkg02Markup13.element_created' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg02Markup13.element_created

/-- info: 'SvelteRender.Pkg02Markup13.infer_ns' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg02Markup13.infer_ns

/-- info: 'SvelteRender.Pkg02Markup13.infer_unique' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg02Markup13.infer_unique

/-- info: 'SvelteRender.Pkg02Markup13.root_params' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg02Markup13.root_params

/-- info: 'SvelteRender.Pkg02Markup13.step_params' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg02Markup13.step_params

/-- info: 'SvelteRender.Pkg02Markup13.caseOk_of' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg02Markup13.caseOk_of

/-- info: 'SvelteRender.Pkg02Markup13.creates' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg02Markup13.creates

/-- info: 'SvelteRender.Pkg02Markup13.leaves_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg02Markup13.leaves_eq

/-- info: 'SvelteRender.Pkg02Markup13.walk_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg02Markup13.walk_eq

/-- info: 'SvelteRender.Pkg02Markup13.cls_svg' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg02Markup13.cls_svg

/-- info: 'SvelteRender.Pkg02Markup13.cls_mathml' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg02Markup13.cls_mathml

/-- info: 'SvelteRender.Pkg02Markup13.cls_html' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg02Markup13.cls_html

/-- info: 'SvelteRender.Pkg02Markup13.isSvg_iff' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg02Markup13.isSvg_iff

/-- info: 'SvelteRender.Pkg02Markup13.svg_through' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg02Markup13.svg_through

/-- info: 'SvelteRender.Pkg02Markup13.element_ns' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg02Markup13.element_ns

/-- info: 'SvelteRender.Pkg02Markup13.svg_root_element' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg02Markup13.svg_root_element

/-- info: 'SvelteRender.Pkg02Markup13.children_svg' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg02Markup13.children_svg

/-- info: 'SvelteRender.Pkg02Markup13.children_mathml' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg02Markup13.children_mathml

/-- info: 'SvelteRender.Pkg02Markup13.foreign_object' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg02Markup13.foreign_object

/-- info: 'SvelteRender.Pkg02Markup13.children_html' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg02Markup13.children_html

/-- info: 'SvelteRender.Pkg02Markup13.nested_foreign' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg02Markup13.nested_foreign

/-- info: 'SvelteRender.Pkg02Markup13.svg_names' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg02Markup13.svg_names

/-- info: 'SvelteRender.Pkg02Markup13.svg_a_title' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg02Markup13.svg_a_title

/-- info: 'SvelteRender.Pkg02Markup13.svg_a_children' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg02Markup13.svg_a_children

/-- info: 'SvelteRender.Pkg02Markup13.mathml_names' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg02Markup13.mathml_names

/-- info: 'SvelteRender.Pkg02Markup13.root_inferred' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg02Markup13.root_inferred

/-- info: 'SvelteRender.Pkg02Markup13.branch_inferred' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg02Markup13.branch_inferred

/-- info: 'SvelteRender.Pkg02Markup13.ns_option' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg02Markup13.ns_option

/-- info: 'SvelteRender.Pkg02Markup13.block_inherits' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg02Markup13.block_inherits

/-- info: 'SvelteRender.Pkg02Markup13.orderL_parse' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg02Markup13.orderL_parse

/-- info: 'SvelteRender.Pkg02Markup13.outside_html' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg02Markup13.outside_html

/-- info: 'SvelteRender.Pkg02Markup13.inside_stays' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg02Markup13.inside_stays

/-- info: 'SvelteRender.Pkg02Markup13.static_attr' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg02Markup13.static_attr

/-- info: 'SvelteRender.Pkg02Markup13.no_attr' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg02Markup13.no_attr

/-- info: 'SvelteRender.Pkg02Markup13.foreign_breakout' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg02Markup13.foreign_breakout

/-- info: 'SvelteRender.Pkg02Markup13.children_layout' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg02Markup13.children_layout

/-- info: 'SvelteRender.Pkg02Markup13.breakout_render' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg02Markup13.breakout_render

/-- info: 'SvelteRender.Pkg02Markup13.Ctx.enclosed' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg02Markup13.Ctx.enclosed

/-- info: 'SvelteRender.Pkg02Markup13.elementNs_total' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg02Markup13.elementNs_total

/-- info: 'SvelteRender.Pkg02Markup13.annotation_child' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg02Markup13.annotation_child

