/-
  The axioms of the theorems of work package 14-element-directives-02 in SvelteRender
  (formal/lean/README.md, sec-annex-d-lean-checking).
-/
import SvelteRender.Pkg14ElementDirectives02

/-- info: 'SvelteRender.Pkg14ElementDirectives02.single' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg14ElementDirectives02.single
/-- info: 'SvelteRender.Pkg14ElementDirectives02.quoted_lowered' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg14ElementDirectives02.quoted_lowered
/-- info: 'SvelteRender.Pkg14ElementDirectives02.quoted_action' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg14ElementDirectives02.quoted_action
