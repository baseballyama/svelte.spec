/-
  Annex D.1, package 00-front-33: axiom audit of the theorems of `Pkg00Front33Mean.lean`. Each `#guard_msgs` fails the build if a theorem depends on
  anything beyond Lean's standard axioms (`propext`, `Classical.choice`, `Quot.sound`), for example `sorryAx`. The checks of
  `Pkg00Front33Examples.lean` are imported so that they are built.
-/
import SvelteReactivity.Pkg00Front33Examples

/-- info: 'SvelteReactivity.Pkg00Front33Mean.right_ok' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg00Front33Mean.right_ok

/-- info: 'SvelteReactivity.Pkg00Front33Mean.means_ok' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg00Front33Mean.means_ok

/-- info: 'SvelteReactivity.Pkg00Front33Mean.means_new' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg00Front33Mean.means_new

/-- info: 'SvelteReactivity.Pkg00Front33Mean.means_ret' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg00Front33Mean.means_ret

/-- info: 'SvelteReactivity.Pkg00Front33Mean.hit_away' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg00Front33Mean.hit_away

/-- info: 'SvelteReactivity.Pkg00Front33Mean.mark_away' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg00Front33Mean.mark_away

/-- info: 'SvelteReactivity.Pkg00Front33Mean.Says.imp' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg00Front33Mean.Says.imp

/-- info: 'SvelteReactivity.Pkg00Front33Mean.gr_src' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg00Front33Mean.gr_src

/-- info: 'SvelteReactivity.Pkg00Front33Mean.ran_mark' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg00Front33Mean.ran_mark

/-- info: 'SvelteReactivity.Pkg00Front33Mean.ran_two' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg00Front33Mean.ran_two

/-- info: 'SvelteReactivity.Pkg00Front33Mean.ran_expr' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg00Front33Mean.ran_expr

/-- info: 'SvelteReactivity.Pkg00Front33Mean.ran_tag' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg00Front33Mean.ran_tag

/-- info: 'SvelteReactivity.Pkg00Front33Mean.ran_attr' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg00Front33Mean.ran_attr

/-- info: 'SvelteReactivity.Pkg00Front33Mean.calm_from' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg00Front33Mean.calm_from

/-- info: 'SvelteReactivity.Pkg00Front33Mean.Right.weaken' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg00Front33Mean.Right.weaken

/-- info: 'SvelteReactivity.Pkg00Front33Mean.Means.weaken' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg00Front33Mean.Means.weaken

/-- info: 'SvelteReactivity.Pkg00Front33Mean.firm_end' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg00Front33Mean.firm_end

/-- info: 'SvelteReactivity.Pkg00Front33Mean.ran_firm' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg00Front33Mean.ran_firm

/-- info: 'SvelteReactivity.Pkg00Front33Examples.weak' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg00Front33Examples.weak

/-- info: 'SvelteReactivity.Pkg00Front33Examples.strong' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg00Front33Examples.strong
