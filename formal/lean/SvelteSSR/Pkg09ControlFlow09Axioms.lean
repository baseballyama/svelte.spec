/-
  Annex D.7 (SvelteSSR): axiom audit of the modules `Pkg09ControlFlow09*.lean`, in the form of
  sec-annex-d-lean-checking. Each `#guard_msgs` fails the build if a theorem depends on anything
  beyond Lean's standard axioms (`propext`, `Classical.choice`, `Quot.sound`). Every theorem of
  the modules is listed here, in file order.
-/
import SvelteSSR.Pkg09ControlFlow09Hydrate
import SvelteSSR.Pkg09ControlFlow09Examples

/-- info: 'SvelteSSR.Pkg09ControlFlow09.start_pending' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs(whitespace := lax) in #print axioms SvelteSSR.Pkg09ControlFlow09.start_pending

/-- info: 'SvelteSSR.Pkg09ControlFlow09.hydrate_pending' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs(whitespace := lax) in #print axioms SvelteSSR.Pkg09ControlFlow09.hydrate_pending

/-- info: 'SvelteSSR.Pkg09ControlFlow09.hydrate_continues' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs(whitespace := lax) in #print axioms SvelteSSR.Pkg09ControlFlow09.hydrate_continues

/-- info: 'SvelteSSR.Pkg09ControlFlow09.Examples.lawful' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs(whitespace := lax) in #print axioms SvelteSSR.Pkg09ControlFlow09.Examples.lawful
