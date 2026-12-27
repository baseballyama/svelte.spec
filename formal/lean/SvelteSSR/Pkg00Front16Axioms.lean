/-
  Annex D.7 (SvelteSSR), work package 00-front-16: axiom audit of the modules `SvelteSSR/Pkg00Front16*.lean`
  (notation.tests.whitespace-insignificant), in the form of sec-annex-d-lean-checking. Each `#guard_msgs`
  fails the build if a theorem depends on anything beyond Lean's standard axioms (`propext`,
  `Classical.choice`, `Quot.sound`). Every theorem that is written in the modules is listed, in file order; those
  that the command `param` proves (SvelteStatic/Pkg00Front16Tool.lean) are used by the listed ones.
-/
import SvelteSSR.Pkg00Front16Same

/-- info: 'SvelteSSR.Pkg00Front16.srv_j' does not depend on any axioms -/
#guard_msgs in #print axioms SvelteSSR.Pkg00Front16.srv_j

/-- info: 'SvelteSSR.Pkg00Front16.serializeAttr_j' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteSSR.Pkg00Front16.serializeAttr_j

/-- info: 'SvelteSSR.Pkg00Front16.boolCovered_j' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteSSR.Pkg00Front16.boolCovered_j

/-- info: 'SvelteSSR.Pkg00Front16.attrStep_j'' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteSSR.Pkg00Front16.attrStep_j'

/-- info: 'SvelteSSR.Pkg00Front16.srvStep_j' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteSSR.Pkg00Front16.srvStep_j

/-- info: 'SvelteSSR.Pkg00Front16.srvData_j' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteSSR.Pkg00Front16.srvData_j

/-- info: 'SvelteSSR.Pkg00Front16.sList_j' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteSSR.Pkg00Front16.sList_j

/-- info: 'SvelteSSR.Pkg00Front16.sNode_j' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteSSR.Pkg00Front16.sNode_j

/-- info: 'SvelteSSR.Pkg00Front16.sRender_j' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteSSR.Pkg00Front16.sRender_j

/-- info: 'SvelteSSR.Pkg00Front16.attrAdm_j' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteSSR.Pkg00Front16.attrAdm_j

/-- info: 'SvelteSSR.Pkg00Front16.tadm_j' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteSSR.Pkg00Front16.tadm_j

/-- info: 'SvelteSSR.Pkg00Front16.tadmList_j' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteSSR.Pkg00Front16.tadmList_j

/-- info: 'SvelteSSR.Pkg00Front16.progAdmB_j' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteSSR.Pkg00Front16.progAdmB_j

/-- info: 'SvelteSSR.Pkg00Front16.tinyS_text' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteSSR.Pkg00Front16.tinyS_text

/-- info: 'SvelteSSR.Pkg00Front16.TextOnlyS.srv'' does not depend on any axioms -/
#guard_msgs in #print axioms SvelteSSR.Pkg00Front16.TextOnlyS.srv'

/-- info: 'SvelteSSR.Pkg00Front16.TextOnlyS.client' does not depend on any axioms -/
#guard_msgs in #print axioms SvelteSSR.Pkg00Front16.TextOnlyS.client

/-- info: 'SvelteSSR.Pkg00Front16.ssrTree_same' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteSSR.Pkg00Front16.ssrTree_same

/-- info: 'SvelteSSR.Pkg00Front16.hydrate_same' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteSSR.Pkg00Front16.hydrate_same

/-- info: 'SvelteSSR.Pkg00Front16.SameLowered.prog' does not depend on any axioms -/
#guard_msgs in #print axioms SvelteSSR.Pkg00Front16.SameLowered.prog

/-- info: 'SvelteSSR.Pkg00Front16.SameLowered.body' does not depend on any axioms -/
#guard_msgs in #print axioms SvelteSSR.Pkg00Front16.SameLowered.body

/-- info: 'SvelteSSR.Pkg00Front16.SameLowered.fuel' does not depend on any axioms -/
#guard_msgs in #print axioms SvelteSSR.Pkg00Front16.SameLowered.fuel

/-- info: 'SvelteSSR.Pkg00Front16.SameLowered.scopes' does not depend on any axioms -/
#guard_msgs in #print axioms SvelteSSR.Pkg00Front16.SameLowered.scopes

/-- info: 'SvelteSSR.Pkg00Front16.lowerInput_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteSSR.Pkg00Front16.lowerInput_eq

/-- info: 'SvelteSSR.Pkg00Front16.lowerInput_in' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteSSR.Pkg00Front16.lowerInput_in

/-- info: 'SvelteSSR.Pkg00Front16.lowerIn_same' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteSSR.Pkg00Front16.lowerIn_same

/-- info: 'SvelteSSR.Pkg00Front16.serverOf_same' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteSSR.Pkg00Front16.serverOf_same

/-- info: 'SvelteSSR.Pkg00Front16.hydrateJson_same' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteSSR.Pkg00Front16.hydrateJson_same

/-- info: 'SvelteSSR.Pkg00Front16.hypsJson_same' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteSSR.Pkg00Front16.hypsJson_same

/-- info: 'SvelteSSR.Pkg00Front16.runSsr_in' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteSSR.Pkg00Front16.runSsr_in

/-- info: 'SvelteSSR.Pkg00Front16.ssrIn_same' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteSSR.Pkg00Front16.ssrIn_same

/-- info: 'SvelteSSR.Pkg00Front16.runSsr_same' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteSSR.Pkg00Front16.runSsr_same

/-- info: 'SvelteSSR.Pkg00Front16.runHydrate_same' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteSSR.Pkg00Front16.runHydrate_same
