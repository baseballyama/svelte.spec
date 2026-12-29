/-
  Annex D.7 (SvelteSSR), package 00-front-30: axiom audit of the theorems of `Pkg00Front30*.lean`. Each `#guard_msgs` fails the build if a theorem depends on
  anything beyond Lean's standard axioms (`propext`, `Classical.choice`, `Quot.sound`), for example `sorryAx`. The checks of
  `Pkg00Front30Examples.lean` are imported so that they are built.
-/
import SvelteSSR.Pkg00Front30Examples

/-- info: 'SvelteSSR.Pkg00Front30.num_known' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSSR.Pkg00Front30.num_known

/-- info: 'SvelteSSR.Pkg00Front30.calm_bind' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSSR.Pkg00Front30.calm_bind

/-- info: 'SvelteSSR.Pkg00Front30.calm_ret' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSSR.Pkg00Front30.calm_ret

/-- info: 'SvelteSSR.Pkg00Front30.oP_calm' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSSR.Pkg00Front30.oP_calm

/-- info: 'SvelteSSR.Pkg00Front30.nameP_calm' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSSR.Pkg00Front30.nameP_calm

/-- info: 'SvelteSSR.Pkg00Front30.same_v' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSSR.Pkg00Front30.same_v

/-- info: 'SvelteSSR.Pkg00Front30.shows_valOf' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSSR.Pkg00Front30.shows_valOf

/-- info: 'SvelteSSR.Pkg00Front30.unV_app' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSSR.Pkg00Front30.unV_app

/-- info: 'SvelteSSR.Pkg00Front30.pv_says' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSSR.Pkg00Front30.pv_says

/-- info: 'SvelteSSR.Pkg00Front30.derived_says' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSSR.Pkg00Front30.derived_says

/-- info: 'SvelteSSR.Pkg00Front30.key_block' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSSR.Pkg00Front30.key_block

/-- info: 'SvelteSSR.Pkg00Front30.old_congr' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSSR.Pkg00Front30.old_congr
