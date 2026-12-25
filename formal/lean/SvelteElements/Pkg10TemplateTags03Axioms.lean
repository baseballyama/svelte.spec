/-
  Annex D.12 (SvelteElements), package 10-template-tags-03: the axioms that the theorems of the package depend
  on. The build fails if a theorem depends on anything other than `propext`, `Classical.choice` and
  `Quot.sound`.
-/
import SvelteElements.Pkg10TemplateTags03Html

/-- info: 'SvelteElements.Pkg10TemplateTags03.occurs_iff_inTree' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteElements.Pkg10TemplateTags03.occurs_iff_inTree

/-- info: 'SvelteElements.Pkg10TemplateTags03.html_custom_renderer_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteElements.Pkg10TemplateTags03.html_custom_renderer_iff

/-- info: 'SvelteElements.Pkg10TemplateTags03.html_custom_renderer_error' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteElements.Pkg10TemplateTags03.html_custom_renderer_error

/-- info: 'SvelteElements.Pkg10TemplateTags03.html_dom_accepted' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteElements.Pkg10TemplateTags03.html_dom_accepted

/-- info: 'SvelteElements.Pkg10TemplateTags03.tag_in' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteElements.Pkg10TemplateTags03.tag_in
