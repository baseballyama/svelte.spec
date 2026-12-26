/-
  Annex D.10 (SvelteStdlib), work package 00-front-10: axiom audit of `Pkg00Front10Behaviour.lean`
  (sec-annex-d-guarantees).
-/
import SvelteElements.Pkg00Front10Behaviour

/-- info: 'SvelteElements.Pkg00Front10.ClientFlushSync.holds' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteElements.Pkg00Front10.ClientFlushSync.holds

/-- info: 'SvelteElements.Pkg00Front10.ClientTick.holds' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteElements.Pkg00Front10.ClientTick.holds

/-- info: 'SvelteElements.Pkg00Front10.ClientSettled.holds' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteElements.Pkg00Front10.ClientSettled.holds

/-- info: 'SvelteElements.Pkg00Front10.ClientUntrack.holds' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteElements.Pkg00Front10.ClientUntrack.holds

/-- info: 'SvelteElements.Pkg00Front10.ClientOnMount.holds' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteElements.Pkg00Front10.ClientOnMount.holds

/-- info: 'SvelteElements.Pkg00Front10.ClientOnDestroy.holds' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteElements.Pkg00Front10.ClientOnDestroy.holds

/-- info: 'SvelteElements.Pkg00Front10.ClientGetContext.holds' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteElements.Pkg00Front10.ClientGetContext.holds

/-- info: 'SvelteElements.Pkg00Front10.ClientSetContext.holds' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteElements.Pkg00Front10.ClientSetContext.holds

/-- info: 'SvelteElements.Pkg00Front10.ClientHasContext.holds' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteElements.Pkg00Front10.ClientHasContext.holds

/-- info: 'SvelteElements.Pkg00Front10.ClientGetAllContexts.holds' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteElements.Pkg00Front10.ClientGetAllContexts.holds

/-- info: 'SvelteElements.Pkg00Front10.ClientCreateContext.holds' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteElements.Pkg00Front10.ClientCreateContext.holds

/-- info: 'SvelteElements.Pkg00Front10.ClientHydrate.holds' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteElements.Pkg00Front10.ClientHydrate.holds

/-- info: 'SvelteElements.Pkg00Front10.ClientFork.holds' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteElements.Pkg00Front10.ClientFork.holds

/-- info: 'SvelteElements.Pkg00Front10.ClientHydratable.holds' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteElements.Pkg00Front10.ClientHydratable.holds

/-- info: 'SvelteElements.Pkg00Front10.ClientModifiers.holds' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteElements.Pkg00Front10.ClientModifiers.holds

/-- info: 'SvelteElements.Pkg00Front10.ServerRender.holds' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteElements.Pkg00Front10.ServerRender.holds

/-- info: 'SvelteElements.Pkg00Front10.ServerOnDestroy.holds' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteElements.Pkg00Front10.ServerOnDestroy.holds

/-- info: 'SvelteElements.Pkg00Front10.ServerFork.holds' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteElements.Pkg00Front10.ServerFork.holds

/-- info: 'SvelteElements.Pkg00Front10.ServerHydratable.holds' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteElements.Pkg00Front10.ServerHydratable.holds

/-- info: 'SvelteElements.Pkg00Front10.ServerCreateRenderer.holds' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteElements.Pkg00Front10.ServerCreateRenderer.holds

/-- info: 'SvelteElements.Pkg00Front10.specified_listed' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in #print axioms SvelteElements.Pkg00Front10.specified_listed

/-- info: 'SvelteElements.Pkg00Front10.exports_behave' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteElements.Pkg00Front10.exports_behave

/-- info: 'SvelteElements.Pkg00Front10.accounted' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteElements.Pkg00Front10.accounted

/-- info: 'SvelteElements.Pkg00Front10.pending_open' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteElements.Pkg00Front10.pending_open
