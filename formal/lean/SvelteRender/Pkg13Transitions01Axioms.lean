/-
  Annex D.6 (SvelteRender): axiom audit of the package 13-transitions-01, in the form of
  sec-annex-d-lean-checking. Each `#guard_msgs` fails the build if a theorem depends on anything
  beyond Lean's standard axioms (`propext`, `Classical.choice`, `Quot.sound`). Every theorem of the
  modules `Pkg13Transitions01*.lean` of this library is listed here, in file order.
-/

import SvelteRender.Pkg13Transitions01Examples


/-- info: 'SvelteRender.Pkg13Transitions01.stripL_append' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteRender.Pkg13Transitions01.stripL_append

/-- info: 'SvelteRender.Pkg13Transitions01.stripL_length' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteRender.Pkg13Transitions01.stripL_length

/-- info: 'SvelteRender.Pkg13Transitions01.bodyAnim_strip' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg13Transitions01.bodyAnim_strip

/-- info: 'SvelteRender.Pkg13Transitions01.slotUpd_prog' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg13Transitions01.slotUpd_prog

/-- info: 'SvelteRender.Pkg13Transitions01.eachUpd_prog' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg13Transitions01.eachUpd_prog

/-- info: 'SvelteRender.Pkg13Transitions01.intros_prog' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteRender.Pkg13Transitions01.intros_prog

/-- info: 'SvelteRender.Pkg13Transitions01.settle_prog' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg13Transitions01.settle_prog

/-- info: 'SvelteRender.Pkg13Transitions01.finish_prog' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg13Transitions01.finish_prog

/-- info: 'SvelteRender.Pkg13Transitions01.frame_prog' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg13Transitions01.frame_prog

/-- info: 'SvelteRender.Pkg13Transitions01.instL_strip' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg13Transitions01.instL_strip

/-- info: 'SvelteRender.Pkg13Transitions01.updL_each' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg13Transitions01.updL_each

/-- info: 'SvelteRender.Pkg13Transitions01.updL_strip' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg13Transitions01.updL_strip

/-- info: 'SvelteRender.Pkg13Transitions01.resolveL_strip' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg13Transitions01.resolveL_strip

/-- info: 'SvelteRender.Pkg13Transitions01.stepU_strip' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg13Transitions01.stepU_strip

/-- info: 'SvelteRender.Pkg13Transitions01.run_strip' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg13Transitions01.run_strip

/-- info: 'SvelteRender.Pkg13Transitions01.strip_noAnimate' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteRender.Pkg13Transitions01.strip_noAnimate

/-- info: 'SvelteRender.Pkg13Transitions01.lower_dropElse_length' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteRender.Pkg13Transitions01.lower_dropElse_length

/-- info: 'SvelteRender.Pkg13Transitions01.lowerL_dropElse_length' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteRender.Pkg13Transitions01.lowerL_dropElse_length

/-- info: 'SvelteRender.Pkg13Transitions01.strip_dropElse' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteRender.Pkg13Transitions01.strip_dropElse

/-- info: 'SvelteRender.Pkg13Transitions01.stripL_dropElse' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteRender.Pkg13Transitions01.stripL_dropElse

/-- info: 'SvelteRender.Pkg13Transitions01.else_animate_no_effect' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg13Transitions01.else_animate_no_effect
