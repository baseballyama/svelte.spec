/-
  Annex D.7 (SvelteSSR), package 00-front-36: axiom audit of the theorems of `Pkg00Front36.lean`. Each `#guard_msgs` fails the build if a theorem depends on
  anything beyond Lean's standard axioms (`propext`, `Classical.choice`, `Quot.sound`), for example `sorryAx`. The checks of
  `Pkg00Front36Examples.lean` are imported so that they are built.
-/
import SvelteSSR.Pkg00Front36Examples

/-- info: 'SvelteSSR.Pkg00Front36.dyn_shows' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSSR.Pkg00Front36.dyn_shows

/-- info: 'SvelteSSR.Pkg00Front36.dyn_congr' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSSR.Pkg00Front36.dyn_congr

/-- info: 'SvelteSSR.Pkg00Front36.dyn_none' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSSR.Pkg00Front36.dyn_none

/-- info: 'SvelteSSR.Pkg00Front36.dyn_static' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSSR.Pkg00Front36.dyn_static

/-- info: 'SvelteSSR.Pkg00Front36.dyn_ifb' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSSR.Pkg00Front36.dyn_ifb

/-- info: 'SvelteSSR.Pkg00Front36.dyn_cond' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSSR.Pkg00Front36.dyn_cond

/-- info: 'SvelteSSR.Pkg00Front36.next_keeps' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSSR.Pkg00Front36.next_keeps

/-- info: 'SvelteSSR.Pkg00Front36.next_makes' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSSR.Pkg00Front36.next_makes

/-- info: 'SvelteSSR.Pkg00Front36.next_shows' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSSR.Pkg00Front36.next_shows

/-- info: 'SvelteSSR.Pkg00Front36.next_val' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSSR.Pkg00Front36.next_val

/-- info: 'SvelteSSR.Pkg00Front36.Const.means' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSSR.Pkg00Front36.Const.means

/-- info: 'SvelteSSR.Pkg00Front36.says_bind' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSSR.Pkg00Front36.says_bind

/-- info: 'SvelteSSR.Pkg00Front36.dyn_cond_static' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSSR.Pkg00Front36.dyn_cond_static

/-- info: 'SvelteSSR.Pkg00Front36.js_const' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSSR.Pkg00Front36.js_const

/-- info: 'SvelteSSR.Pkg00Front36.next_bench' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSSR.Pkg00Front36.next_bench
