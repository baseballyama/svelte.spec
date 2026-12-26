/-
  Annex D.5 (SvelteStatic): axiom audit of the package 00-front-08 (the runtime codes), in the form of
  sec-annex-d-lean-checking. Each `#guard_msgs` fails the build if a theorem depends on anything beyond
  Lean's standard axioms (`propext`, `Classical.choice`, `Quot.sound`).
-/

import SvelteStatic.Pkg00Front08Catalogue

/-- info: 'SvelteStatic.Pkg00Front08.every_code_form' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg00Front08.every_code_form
