/-
  Annex D.6 (SvelteRender), work package 02-markup-07: the axioms that the theorems of the package depend
  on. The build fails if a theorem depends on anything other than `propext`, `Classical.choice` and
  `Quot.sound`.
-/
import SvelteRender.Pkg02Markup07

/-- info: 'SvelteRender.Pkg02Markup07.r_bind' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg02Markup07.r_bind

/-- info: 'SvelteRender.Pkg02Markup07.slot_creates' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg02Markup07.slot_creates

/-- info: 'SvelteRender.Pkg02Markup07.dropQuotes_quoted' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg02Markup07.dropQuotes_quoted

/-- info: 'SvelteRender.Pkg02Markup07.single_unquote' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg02Markup07.single_unquote

/-- info: 'SvelteRender.Pkg02Markup07.quoted_attrs' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg02Markup07.quoted_attrs

/-- info: 'SvelteRender.Pkg02Markup07.quoted_type' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg02Markup07.quoted_type

/-- info: 'SvelteRender.Pkg02Markup07.quoted_bindings' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg02Markup07.quoted_bindings

/-- info: 'SvelteRender.Pkg02Markup07.quoted_same' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg02Markup07.quoted_same
