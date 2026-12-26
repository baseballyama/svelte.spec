/-
  The axioms that the theorems of package 10-template-tags-06 (SvelteSSR) depend on, checked when the
  library is built (formal/lean/README.md).
-/
import SvelteSSR.Pkg10TemplateTags06

/-- info: 'SvelteSSR.Pkg10TemplateTags06.ssr_tag' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteSSR.Pkg10TemplateTags06.ssr_tag
