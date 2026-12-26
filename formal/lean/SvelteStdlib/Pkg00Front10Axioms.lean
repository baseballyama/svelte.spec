/-
  Annex D.10 (SvelteStdlib), work package 00-front-10: axiom audit of `Pkg00Front10.lean`
  (sec-annex-d-guarantees).
-/
import SvelteStdlib.Pkg00Front10Examples

/-- info: 'SvelteStdlib.Pkg00Front10.target_mem' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStdlib.Pkg00Front10.target_mem

/-- info: 'SvelteStdlib.Pkg00Front10.every_condition' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStdlib.Pkg00Front10.every_condition

/-- info: 'SvelteStdlib.Pkg00Front10.provides' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStdlib.Pkg00Front10.provides

/-- info: 'SvelteStdlib.Pkg00Front10.runtimes' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStdlib.Pkg00Front10.runtimes

/-- info: 'SvelteStdlib.Pkg00Front10.core_exports' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStdlib.Pkg00Front10.core_exports

/-- info: 'SvelteStdlib.Pkg00Front10.ssr_exports' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStdlib.Pkg00Front10.ssr_exports

/-- info: 'SvelteStdlib.Pkg00Front10.hydration_exports' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStdlib.Pkg00Front10.hydration_exports

/-- info: 'SvelteStdlib.Pkg00Front10.legacy_exports' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStdlib.Pkg00Front10.legacy_exports

/-- info: 'SvelteStdlib.Pkg00Front10.async_exports' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStdlib.Pkg00Front10.async_exports

/-- info: 'SvelteStdlib.Pkg00Front10.renderer_exports' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStdlib.Pkg00Front10.renderer_exports

/-- info: 'SvelteStdlib.Pkg00Front10.table_exports' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStdlib.Pkg00Front10.table_exports

/-- info: 'SvelteStdlib.Pkg00Front10.depth_suffices' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStdlib.Pkg00Front10.depth_suffices

/-- info: 'SvelteStdlib.Pkg00Front10.other_exports' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStdlib.Pkg00Front10.other_exports

/-- info: 'SvelteStdlib.Pkg00Front10.other_agree' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStdlib.Pkg00Front10.other_agree

/-- info: 'SvelteStdlib.Pkg00Front10.Examples.not_provides' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStdlib.Pkg00Front10.Examples.not_provides
