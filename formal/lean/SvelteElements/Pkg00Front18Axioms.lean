/-
  Annex D.12 (SvelteElements), work package 00-front-18: axiom audit of the files `SvelteElements/Pkg00Front18*.lean`. Each
  `#guard_msgs` fails the build if a theorem depends on anything beyond the standard axioms (`propext`,
  `Classical.choice`, `Quot.sound`). Every theorem of these files is listed here (sec-annex-d-lean-checking).
-/
import SvelteElements.Pkg00Front18

/-- info: 'SvelteElements.Pkg00Front18.required_exports' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in #print axioms SvelteElements.Pkg00Front18.required_exports

/-- info: 'SvelteElements.Pkg00Front18.unspecified' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in #print axioms SvelteElements.Pkg00Front18.unspecified

/-- info: 'SvelteElements.Pkg00Front18.same_modules' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteElements.Pkg00Front18.same_modules

/-- info: 'SvelteElements.Pkg00Front18.behaves_of_check' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteElements.Pkg00Front18.behaves_of_check

/-- info: 'SvelteElements.Pkg00Front18.exports_behave' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteElements.Pkg00Front18.exports_behave

/-- info: 'SvelteElements.Pkg00Front18.claimed_exports' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteElements.Pkg00Front18.claimed_exports

/-- info: 'SvelteElements.Pkg00Front18.listed_all' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in #print axioms SvelteElements.Pkg00Front18.listed_all
