/-
  Annex D.6 (SvelteRender), work package 16-special-elements-11: the axioms of its theorems. They use only
  the axioms of Lean's core library, and no `sorry`.
-/
import SvelteRender.Pkg16SpecialElements11Reqs
import SvelteRender.Pkg16SpecialElements11Examples

/-- info: 'SvelteRender.Pkg16SpecialElements11.firstAble_some' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg16SpecialElements11.firstAble_some

/-- info: 'SvelteRender.Pkg16SpecialElements11.firstAble_none' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg16SpecialElements11.firstAble_none

/-- info: 'SvelteRender.Pkg16SpecialElements11.Closed.append' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteRender.Pkg16SpecialElements11.Closed.append

/-- info: 'SvelteRender.Pkg16SpecialElements11.Fits.refl' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteRender.Pkg16SpecialElements11.Fits.refl

/-- info: 'SvelteRender.Pkg16SpecialElements11.Fits.trans' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteRender.Pkg16SpecialElements11.Fits.trans

/-- info: 'SvelteRender.Pkg16SpecialElements11.FitsE.trans' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteRender.Pkg16SpecialElements11.FitsE.trans

/-- info: 'SvelteRender.Pkg16SpecialElements11.Fits.plain' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteRender.Pkg16SpecialElements11.Fits.plain

/-- info: 'SvelteRender.Pkg16SpecialElements11.FitsE.threw' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg16SpecialElements11.FitsE.threw

/-- info: 'SvelteRender.Pkg16SpecialElements11.Fits.any' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteRender.Pkg16SpecialElements11.Fits.any

/-- info: 'SvelteRender.Pkg16SpecialElements11.Fits.catch' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg16SpecialElements11.Fits.catch

/-- info: 'SvelteRender.Pkg16SpecialElements11.OkScope.nil' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg16SpecialElements11.OkScope.nil

/-- info: 'SvelteRender.Pkg16SpecialElements11.OkScope.cons' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteRender.Pkg16SpecialElements11.OkScope.cons

/-- info: 'SvelteRender.Pkg16SpecialElements11.OkScope.weaken' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteRender.Pkg16SpecialElements11.OkScope.weaken

/-- info: 'SvelteRender.Pkg16SpecialElements11.runEx_fits' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteRender.Pkg16SpecialElements11.runEx_fits

/-- info: 'SvelteRender.Pkg16SpecialElements11.readSig_fits' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteRender.Pkg16SpecialElements11.readSig_fits

/-- info: 'SvelteRender.Pkg16SpecialElements11.evalD_fits' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg16SpecialElements11.evalD_fits

/-- info: 'SvelteRender.Pkg16SpecialElements11.chk_fits' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteRender.Pkg16SpecialElements11.chk_fits

/-- info: 'SvelteRender.Pkg16SpecialElements11.dirty_fits' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteRender.Pkg16SpecialElements11.dirty_fits

/-- info: 'SvelteRender.Pkg16SpecialElements11.touch_fits' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg16SpecialElements11.touch_fits

/-- info: 'SvelteRender.Pkg16SpecialElements11.call_fits' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg16SpecialElements11.call_fits

/-- info: 'SvelteRender.Pkg16SpecialElements11.runR_fits' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg16SpecialElements11.runR_fits

/-- info: 'SvelteRender.Pkg16SpecialElements11.react_fits' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg16SpecialElements11.react_fits

/-- info: 'SvelteRender.Pkg16SpecialElements11.mkS_scope' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteRender.Pkg16SpecialElements11.mkS_scope

/-- info: 'SvelteRender.Pkg16SpecialElements11.mkS_fits' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg16SpecialElements11.mkS_fits

/-- info: 'SvelteRender.Pkg16SpecialElements11.mkB_fits' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg16SpecialElements11.mkB_fits

/-- info: 'SvelteRender.Pkg16SpecialElements11.mkN_fits' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg16SpecialElements11.mkN_fits

/-- info: 'SvelteRender.Pkg16SpecialElements11.mkL_fits' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg16SpecialElements11.mkL_fits

/-- info: 'SvelteRender.Pkg16SpecialElements11.mkT_fits' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg16SpecialElements11.mkT_fits

/-- info: 'SvelteRender.Pkg16SpecialElements11.codeAt_fits' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg16SpecialElements11.codeAt_fits

/-- info: 'SvelteRender.Pkg16SpecialElements11.handlerAt_fits' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg16SpecialElements11.handlerAt_fits

/-- info: 'SvelteRender.Pkg16SpecialElements11.visit_fits' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg16SpecialElements11.visit_fits

/-- info: 'SvelteRender.Pkg16SpecialElements11.scopeOf_ok' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteRender.Pkg16SpecialElements11.scopeOf_ok

/-- info: 'SvelteRender.Pkg16SpecialElements11.stepS_fits' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg16SpecialElements11.stepS_fits

/-- info: 'SvelteRender.Pkg16SpecialElements11.callOnerror_fits' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg16SpecialElements11.callOnerror_fits

/-- info: 'SvelteRender.Pkg16SpecialElements11.failB_fits' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg16SpecialElements11.failB_fits

/-- info: 'SvelteRender.Pkg16SpecialElements11.guardB_fits' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg16SpecialElements11.guardB_fits

/-- info: 'SvelteRender.Pkg16SpecialElements11.stepN_fits' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg16SpecialElements11.stepN_fits

/-- info: 'SvelteRender.Pkg16SpecialElements11.stepL_fits' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg16SpecialElements11.stepL_fits

/-- info: 'SvelteRender.Pkg16SpecialElements11.Ends.pre' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteRender.Pkg16SpecialElements11.Ends.pre

/-- info: 'SvelteRender.Pkg16SpecialElements11.Fits.root' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg16SpecialElements11.Fits.root

/-- info: 'SvelteRender.Pkg16SpecialElements11.settle_fits' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg16SpecialElements11.settle_fits

/-- info: 'SvelteRender.Pkg16SpecialElements11.mount_fits' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg16SpecialElements11.mount_fits

/-- info: 'SvelteRender.Pkg16SpecialElements11.lookup_nop' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteRender.Pkg16SpecialElements11.lookup_nop

/-- info: 'SvelteRender.Pkg16SpecialElements11.mkN_nop' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg16SpecialElements11.mkN_nop

/-- info: 'SvelteRender.Pkg16SpecialElements11.mkL_nop' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg16SpecialElements11.mkL_nop

/-- info: 'SvelteRender.Pkg16SpecialElements11.guardB_nop' does not depend on any axioms -/
#guard_msgs in #print axioms SvelteRender.Pkg16SpecialElements11.guardB_nop

/-- info: 'SvelteRender.Pkg16SpecialElements11.failB_nop' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg16SpecialElements11.failB_nop

/-- info: 'SvelteRender.Pkg16SpecialElements11.stepN_nop' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg16SpecialElements11.stepN_nop

/-- info: 'SvelteRender.Pkg16SpecialElements11.stepL_nop' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg16SpecialElements11.stepL_nop

/-- info: 'SvelteRender.Pkg16SpecialElements11.settle_nop' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg16SpecialElements11.settle_nop

/-- info: 'SvelteRender.Pkg16SpecialElements11.mount_nop' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg16SpecialElements11.mount_nop

/-- info: 'SvelteRender.Pkg16SpecialElements11.step_nop' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg16SpecialElements11.step_nop

/-- info: 'SvelteRender.Pkg16SpecialElements11.run_nop' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg16SpecialElements11.run_nop

/-- info: 'SvelteRender.Pkg16SpecialElements11.dom_nop' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteRender.Pkg16SpecialElements11.dom_nop

/-- info: 'SvelteRender.Pkg16SpecialElements11.domL_nop' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteRender.Pkg16SpecialElements11.domL_nop

/-- info: 'SvelteRender.Pkg16SpecialElements11.dom_strip' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteRender.Pkg16SpecialElements11.dom_strip

/-- info: 'SvelteRender.Pkg16SpecialElements11.domL_strip' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteRender.Pkg16SpecialElements11.domL_strip

/-- info: 'SvelteRender.Pkg16SpecialElements11.Quiet.left' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteRender.Pkg16SpecialElements11.Quiet.left

/-- info: 'SvelteRender.Pkg16SpecialElements11.SimS.emit' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteRender.Pkg16SpecialElements11.SimS.emit

/-- info: 'SvelteRender.Pkg16SpecialElements11.SimS.emit2' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteRender.Pkg16SpecialElements11.SimS.emit2

/-- info: 'SvelteRender.Pkg16SpecialElements11.SimS.put' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg16SpecialElements11.SimS.put

/-- info: 'SvelteRender.Pkg16SpecialElements11.Sim.elim' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteRender.Pkg16SpecialElements11.Sim.elim

/-- info: 'SvelteRender.Pkg16SpecialElements11.Sim.same' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteRender.Pkg16SpecialElements11.Sim.same

/-- info: 'SvelteRender.Pkg16SpecialElements11.runEx_sim' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg16SpecialElements11.runEx_sim

/-- info: 'SvelteRender.Pkg16SpecialElements11.readSig_sim' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteRender.Pkg16SpecialElements11.readSig_sim

/-- info: 'SvelteRender.Pkg16SpecialElements11.evalD_sim' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg16SpecialElements11.evalD_sim

/-- info: 'SvelteRender.Pkg16SpecialElements11.chk_sim' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteRender.Pkg16SpecialElements11.chk_sim

/-- info: 'SvelteRender.Pkg16SpecialElements11.dirty_sim' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteRender.Pkg16SpecialElements11.dirty_sim

/-- info: 'SvelteRender.Pkg16SpecialElements11.touch_sim' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg16SpecialElements11.touch_sim

/-- info: 'SvelteRender.Pkg16SpecialElements11.call_sim' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg16SpecialElements11.call_sim

/-- info: 'SvelteRender.Pkg16SpecialElements11.runR_sim' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg16SpecialElements11.runR_sim

/-- info: 'SvelteRender.Pkg16SpecialElements11.react_sim' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg16SpecialElements11.react_sim

/-- info: 'SvelteRender.Pkg16SpecialElements11.mkS_sim' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg16SpecialElements11.mkS_sim

/-- info: 'SvelteRender.Pkg16SpecialElements11.Fits.quiet' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteRender.Pkg16SpecialElements11.Fits.quiet

/-- info: 'SvelteRender.Pkg16SpecialElements11.SimR.elim' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteRender.Pkg16SpecialElements11.SimR.elim

/-- info: 'SvelteRender.Pkg16SpecialElements11.not_quiet_take' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteRender.Pkg16SpecialElements11.not_quiet_take

/-- info: 'SvelteRender.Pkg16SpecialElements11.pend_not_quiet' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteRender.Pkg16SpecialElements11.pend_not_quiet

/-- info: 'SvelteRender.Pkg16SpecialElements11.mkN_sim' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg16SpecialElements11.mkN_sim

/-- info: 'SvelteRender.Pkg16SpecialElements11.mkL_sim' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg16SpecialElements11.mkL_sim

/-- info: 'SvelteRender.Pkg16SpecialElements11.SimW.elim' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteRender.Pkg16SpecialElements11.SimW.elim

/-- info: 'SvelteRender.Pkg16SpecialElements11.codeAt_sim' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg16SpecialElements11.codeAt_sim

/-- info: 'SvelteRender.Pkg16SpecialElements11.handlerAt_sim' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg16SpecialElements11.handlerAt_sim

/-- info: 'SvelteRender.Pkg16SpecialElements11.visit_sim' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg16SpecialElements11.visit_sim

/-- info: 'SvelteRender.Pkg16SpecialElements11.scopeOf_bare' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteRender.Pkg16SpecialElements11.scopeOf_bare

/-- info: 'SvelteRender.Pkg16SpecialElements11.stepS_sim' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg16SpecialElements11.stepS_sim

/-- info: 'SvelteRender.Pkg16SpecialElements11.stepN_group' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteRender.Pkg16SpecialElements11.stepN_group

/-- info: 'SvelteRender.Pkg16SpecialElements11.stepN_sim' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg16SpecialElements11.stepN_sim

/-- info: 'SvelteRender.Pkg16SpecialElements11.stepL_sim' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg16SpecialElements11.stepL_sim

/-- info: 'SvelteRender.Pkg16SpecialElements11.Fits.not_to' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteRender.Pkg16SpecialElements11.Fits.not_to

/-- info: 'SvelteRender.Pkg16SpecialElements11.settle_sim' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg16SpecialElements11.settle_sim

/-- info: 'SvelteRender.Pkg16SpecialElements11.mount_sim' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg16SpecialElements11.mount_sim

/-- info: 'SvelteRender.Pkg16SpecialElements11.step_log' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg16SpecialElements11.step_log

/-- info: 'SvelteRender.Pkg16SpecialElements11.step_sim' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg16SpecialElements11.step_sim

/-- info: 'SvelteRender.Pkg16SpecialElements11.run_strip' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg16SpecialElements11.run_strip

/-- info: 'SvelteRender.Pkg16SpecialElements11.Cut.boundary' does not depend on any axioms -/
#guard_msgs in #print axioms SvelteRender.Pkg16SpecialElements11.Cut.boundary

/-- info: 'SvelteRender.Pkg16SpecialElements11.domL_append' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteRender.Pkg16SpecialElements11.domL_append

/-- info: 'SvelteRender.Pkg16SpecialElements11.CutAt.cut' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteRender.Pkg16SpecialElements11.CutAt.cut

/-- info: 'SvelteRender.Pkg16SpecialElements11.stepN_cut' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg16SpecialElements11.stepN_cut

/-- info: 'SvelteRender.Pkg16SpecialElements11.stepL_cut' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg16SpecialElements11.stepL_cut

/-- info: 'SvelteRender.Pkg16SpecialElements11.settle_throws' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg16SpecialElements11.settle_throws

/-- info: 'SvelteRender.Pkg16SpecialElements11.settle_not_reported' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteRender.Pkg16SpecialElements11.settle_not_reported

/-- info: 'SvelteRender.Pkg16SpecialElements11.Der.refl' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg16SpecialElements11.Der.refl

/-- info: 'SvelteRender.Pkg16SpecialElements11.Der.trans' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteRender.Pkg16SpecialElements11.Der.trans

/-- info: 'SvelteRender.Pkg16SpecialElements11.Der.emit' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg16SpecialElements11.Der.emit

/-- info: 'SvelteRender.Pkg16SpecialElements11.runEx_der' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg16SpecialElements11.runEx_der

/-- info: 'SvelteRender.Pkg16SpecialElements11.readSig_der' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg16SpecialElements11.readSig_der

/-- info: 'SvelteRender.Pkg16SpecialElements11.evalD_der' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg16SpecialElements11.evalD_der

/-- info: 'SvelteRender.Pkg16SpecialElements11.chk_der' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg16SpecialElements11.chk_der

/-- info: 'SvelteRender.Pkg16SpecialElements11.touch_der' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg16SpecialElements11.touch_der

/-- info: 'SvelteRender.Pkg16SpecialElements11.call_der' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg16SpecialElements11.call_der

/-- info: 'SvelteRender.Pkg16SpecialElements11.Outer.refl' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg16SpecialElements11.Outer.refl

/-- info: 'SvelteRender.Pkg16SpecialElements11.Outer.seq' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteRender.Pkg16SpecialElements11.Outer.seq

/-- info: 'SvelteRender.Pkg16SpecialElements11.Outer.map' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteRender.Pkg16SpecialElements11.Outer.map

/-- info: 'SvelteRender.Pkg16SpecialElements11.codeAt_outer' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg16SpecialElements11.codeAt_outer

/-- info: 'SvelteRender.Pkg16SpecialElements11.handlerAt_outer' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg16SpecialElements11.handlerAt_outer

/-- info: 'SvelteRender.Pkg16SpecialElements11.stepS_outer' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg16SpecialElements11.stepS_outer

/-- info: 'SvelteRender.Pkg16SpecialElements11.guardB_outer' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg16SpecialElements11.guardB_outer

/-- info: 'SvelteRender.Pkg16SpecialElements11.stepN_outer' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg16SpecialElements11.stepN_outer

/-- info: 'SvelteRender.Pkg16SpecialElements11.stepL_outer' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg16SpecialElements11.stepL_outer

/-- info: 'SvelteRender.Pkg16SpecialElements11.mkL_split' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteRender.Pkg16SpecialElements11.mkL_split

/-- info: 'SvelteRender.Pkg16SpecialElements11.mkN_bnd_error' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteRender.Pkg16SpecialElements11.mkN_bnd_error

/-- info: 'SvelteRender.Pkg16SpecialElements11.Cr.fails' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteRender.Pkg16SpecialElements11.Cr.fails

/-- info: 'SvelteRender.Pkg16SpecialElements11.CrL.fails' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteRender.Pkg16SpecialElements11.CrL.fails

/-- info: 'SvelteRender.Pkg16SpecialElements11.catches_up' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteRender.Pkg16SpecialElements11.catches_up

/-- info: 'SvelteRender.Pkg16SpecialElements11.Cr.up' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg16SpecialElements11.Cr.up

/-- info: 'SvelteRender.Pkg16SpecialElements11.CrL.up' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg16SpecialElements11.CrL.up

/-- info: 'SvelteRender.Pkg16SpecialElements11.stepL_split' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteRender.Pkg16SpecialElements11.stepL_split

/-- info: 'SvelteRender.Pkg16SpecialElements11.Wk.fails' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg16SpecialElements11.Wk.fails

/-- info: 'SvelteRender.Pkg16SpecialElements11.WkL.fails' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg16SpecialElements11.WkL.fails

/-- info: 'SvelteRender.Pkg16SpecialElements11.Wk.up' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg16SpecialElements11.Wk.up

/-- info: 'SvelteRender.Pkg16SpecialElements11.WkL.up' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg16SpecialElements11.WkL.up

/-- info: 'SvelteRender.Pkg16SpecialElements11.lowerL_map' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg16SpecialElements11.lowerL_map

/-- info: 'SvelteRender.Pkg16SpecialElements11.nopL_map' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteRender.Pkg16SpecialElements11.nopL_map

/-- info: 'SvelteRender.Pkg16SpecialElements11.isSnip_lower' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg16SpecialElements11.isSnip_lower

/-- info: 'SvelteRender.Pkg16SpecialElements11.isSnip_nop' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg16SpecialElements11.isSnip_nop

/-- info: 'SvelteRender.Pkg16SpecialElements11.any_lower' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg16SpecialElements11.any_lower

/-- info: 'SvelteRender.Pkg16SpecialElements11.lower_own' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg16SpecialElements11.lower_own

/-- info: 'SvelteRender.Pkg16SpecialElements11.lowerL_own' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg16SpecialElements11.lowerL_own

/-- info: 'SvelteRender.Pkg16SpecialElements11.use_filter' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg16SpecialElements11.use_filter

/-- info: 'SvelteRender.Pkg16SpecialElements11.snips_filter' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg16SpecialElements11.snips_filter

/-- info: 'SvelteRender.Pkg16SpecialElements11.content_filter' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg16SpecialElements11.content_filter

/-- info: 'SvelteRender.Pkg16SpecialElements11.lowerL_filter' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg16SpecialElements11.lowerL_filter

/-- info: 'SvelteRender.Pkg16SpecialElements11.lower_drop' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg16SpecialElements11.lower_drop

/-- info: 'SvelteRender.Pkg16SpecialElements11.lowerL_drop' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg16SpecialElements11.lowerL_drop

/-- info: 'SvelteRender.Pkg16SpecialElements11.lookup_filter' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg16SpecialElements11.lookup_filter

/-- info: 'SvelteRender.Pkg16SpecialElements11.lookup_child' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg16SpecialElements11.lookup_child

/-- info: 'SvelteRender.Pkg16SpecialElements11.use_child' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg16SpecialElements11.use_child

/-- info: 'SvelteRender.Pkg16SpecialElements11.content_child' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg16SpecialElements11.content_child

/-- info: 'SvelteRender.Pkg16SpecialElements11.mkT_lookup' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteRender.Pkg16SpecialElements11.mkT_lookup

/-- info: 'SvelteRender.Pkg16SpecialElements11.srvT_lookup' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteRender.Pkg16SpecialElements11.srvT_lookup

/-- info: 'SvelteRender.Pkg16SpecialElements11.Throws.runR' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteRender.Pkg16SpecialElements11.Throws.runR

/-- info: 'SvelteRender.Pkg16SpecialElements11.Throws.react' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteRender.Pkg16SpecialElements11.Throws.react

/-- info: 'SvelteRender.Pkg16SpecialElements11.create_text' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteRender.Pkg16SpecialElements11.create_text

/-- info: 'SvelteRender.Pkg16SpecialElements11.create_block' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteRender.Pkg16SpecialElements11.create_block

/-- info: 'SvelteRender.Pkg16SpecialElements11.mkS_split' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteRender.Pkg16SpecialElements11.mkS_split

/-- info: 'SvelteRender.Pkg16SpecialElements11.create_script' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteRender.Pkg16SpecialElements11.create_script

/-- info: 'SvelteRender.Pkg16SpecialElements11.create_pre' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteRender.Pkg16SpecialElements11.create_pre

/-- info: 'SvelteRender.Pkg16SpecialElements11.rerun_text' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteRender.Pkg16SpecialElements11.rerun_text

/-- info: 'SvelteRender.Pkg16SpecialElements11.rerun_block' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteRender.Pkg16SpecialElements11.rerun_block

/-- info: 'SvelteRender.Pkg16SpecialElements11.switch_block' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteRender.Pkg16SpecialElements11.switch_block

/-- info: 'SvelteRender.Pkg16SpecialElements11.stepS_split' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteRender.Pkg16SpecialElements11.stepS_split

/-- info: 'SvelteRender.Pkg16SpecialElements11.rerun_pre' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteRender.Pkg16SpecialElements11.rerun_pre

/-- info: 'SvelteRender.Pkg16SpecialElements11.effect_fails' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteRender.Pkg16SpecialElements11.effect_fails

/-- info: 'SvelteRender.Pkg16SpecialElements11.handler_fails' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteRender.Pkg16SpecialElements11.handler_fails

/-- info: 'SvelteRender.Pkg16SpecialElements11.timer_fails' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteRender.Pkg16SpecialElements11.timer_fails

/-- info: 'SvelteRender.Pkg16SpecialElements11.Owned.cons' does not depend on any axioms -/
#guard_msgs in #print axioms SvelteRender.Pkg16SpecialElements11.Owned.cons

/-- info: 'SvelteRender.Pkg16SpecialElements11.Owned.none' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg16SpecialElements11.Owned.none

/-- info: 'SvelteRender.Pkg16SpecialElements11.Owned.up' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg16SpecialElements11.Owned.up

/-- info: 'SvelteRender.Pkg16SpecialElements11.runEx_owned' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg16SpecialElements11.runEx_owned

/-- info: 'SvelteRender.Pkg16SpecialElements11.readSig_owned' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg16SpecialElements11.readSig_owned

/-- info: 'SvelteRender.Pkg16SpecialElements11.evalD_owned' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg16SpecialElements11.evalD_owned

/-- info: 'SvelteRender.Pkg16SpecialElements11.chk_owned' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg16SpecialElements11.chk_owned

/-- info: 'SvelteRender.Pkg16SpecialElements11.dirty_owned' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg16SpecialElements11.dirty_owned

/-- info: 'SvelteRender.Pkg16SpecialElements11.touch_owned' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg16SpecialElements11.touch_owned

/-- info: 'SvelteRender.Pkg16SpecialElements11.react_owner' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg16SpecialElements11.react_owner

/-- info: 'SvelteRender.Pkg16SpecialElements11.step_ends' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg16SpecialElements11.step_ends

/-- info: 'SvelteRender.Pkg16SpecialElements11.content_in_place' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg16SpecialElements11.content_in_place

/-- info: 'SvelteRender.Pkg16SpecialElements11.snippet_not_content' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg16SpecialElements11.snippet_not_content

/-- info: 'SvelteRender.Pkg16SpecialElements11.snippet_failed' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg16SpecialElements11.snippet_failed

/-- info: 'SvelteRender.Pkg16SpecialElements11.snippet_pending' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg16SpecialElements11.snippet_pending

/-- info: 'SvelteRender.Pkg16SpecialElements11.snippet_failed_server' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg16SpecialElements11.snippet_failed_server

/-- info: 'SvelteRender.Pkg16SpecialElements11.snippet_pending_server' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg16SpecialElements11.snippet_pending_server

/-- info: 'SvelteRender.Pkg16SpecialElements11.snippet_wins' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg16SpecialElements11.snippet_wins

/-- info: 'SvelteRender.Pkg16SpecialElements11.pending_sync_create' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteRender.Pkg16SpecialElements11.pending_sync_create

/-- info: 'SvelteRender.Pkg16SpecialElements11.pending_sync' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg16SpecialElements11.pending_sync

/-- info: 'SvelteRender.Pkg16SpecialElements11.able_create' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteRender.Pkg16SpecialElements11.able_create

/-- info: 'SvelteRender.Pkg16SpecialElements11.able_update' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteRender.Pkg16SpecialElements11.able_update

/-- info: 'SvelteRender.Pkg16SpecialElements11.catch_render' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteRender.Pkg16SpecialElements11.catch_render

/-- info: 'SvelteRender.Pkg16SpecialElements11.catch_update' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg16SpecialElements11.catch_update

/-- info: 'SvelteRender.Pkg16SpecialElements11.pending_update' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg16SpecialElements11.pending_update

/-- info: 'SvelteRender.Pkg16SpecialElements11.pending_create' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteRender.Pkg16SpecialElements11.pending_create

/-- info: 'SvelteRender.Pkg16SpecialElements11.catch_effect' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg16SpecialElements11.catch_effect

/-- info: 'SvelteRender.Pkg16SpecialElements11.catch_pre_create' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteRender.Pkg16SpecialElements11.catch_pre_create

/-- info: 'SvelteRender.Pkg16SpecialElements11.catch_pre_update' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg16SpecialElements11.catch_pre_update

/-- info: 'SvelteRender.Pkg16SpecialElements11.Closed.next' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg16SpecialElements11.Closed.next

/-- info: 'SvelteRender.Pkg16SpecialElements11.Ends.handled' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg16SpecialElements11.Ends.handled

/-- info: 'SvelteRender.Pkg16SpecialElements11.mount_handled' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg16SpecialElements11.mount_handled

/-- info: 'SvelteRender.Pkg16SpecialElements11.step_handled' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg16SpecialElements11.step_handled

/-- info: 'SvelteRender.Pkg16SpecialElements11.no_handler_mount' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg16SpecialElements11.no_handler_mount

/-- info: 'SvelteRender.Pkg16SpecialElements11.no_handler_next' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg16SpecialElements11.no_handler_next

/-- info: 'SvelteRender.Pkg16SpecialElements11.no_handler_flush' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg16SpecialElements11.no_handler_flush

/-- info: 'SvelteRender.Pkg16SpecialElements11.no_handler_keeps' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg16SpecialElements11.no_handler_keeps

/-- info: 'SvelteRender.Pkg16SpecialElements11.no_handler_update' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg16SpecialElements11.no_handler_update

/-- info: 'SvelteRender.Pkg16SpecialElements11.outside_check' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg16SpecialElements11.outside_check

/-- info: 'SvelteRender.Pkg16SpecialElements11.outside_passes' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteRender.Pkg16SpecialElements11.outside_passes

/-- info: 'SvelteRender.Pkg16SpecialElements11.outside_text' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg16SpecialElements11.outside_text

/-- info: 'SvelteRender.Pkg16SpecialElements11.outside_uncaught' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg16SpecialElements11.outside_uncaught

/-- info: 'SvelteRender.Pkg16SpecialElements11.outside_flush' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg16SpecialElements11.outside_flush

/-- info: 'SvelteRender.Pkg16SpecialElements11.outside_known_dirty' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg16SpecialElements11.outside_known_dirty

/-- info: 'SvelteRender.Pkg16SpecialElements11.outside_owner' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg16SpecialElements11.outside_owner

/-- info: 'SvelteRender.Pkg16SpecialElements11.not_caught' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg16SpecialElements11.not_caught

/-- info: 'SvelteRender.Pkg16SpecialElements11.not_caught_unchanged' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg16SpecialElements11.not_caught_unchanged

/-- info: 'SvelteRender.Pkg16SpecialElements11.DCut.eq' does not depend on any axioms -/
#guard_msgs in #print axioms SvelteRender.Pkg16SpecialElements11.DCut.eq

/-- info: 'SvelteRender.Pkg16SpecialElements11.Cut.doc' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteRender.Pkg16SpecialElements11.Cut.doc

/-- info: 'SvelteRender.Pkg16SpecialElements11.CutL.doc' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteRender.Pkg16SpecialElements11.CutL.doc

/-- info: 'SvelteRender.Pkg16SpecialElements11.Wk.route' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg16SpecialElements11.Wk.route

/-- info: 'SvelteRender.Pkg16SpecialElements11.WkL.route' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg16SpecialElements11.WkL.route

/-- info: 'SvelteRender.Pkg16SpecialElements11.visit_text' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteRender.Pkg16SpecialElements11.visit_text

/-- info: 'SvelteRender.Pkg16SpecialElements11.visit_block' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteRender.Pkg16SpecialElements11.visit_block

/-- info: 'SvelteRender.Pkg16SpecialElements11.visit_pre' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteRender.Pkg16SpecialElements11.visit_pre

/-- info: 'SvelteRender.Pkg16SpecialElements11.visit_effect' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteRender.Pkg16SpecialElements11.visit_effect

/-- info: 'SvelteRender.Pkg16SpecialElements11.chk_append' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteRender.Pkg16SpecialElements11.chk_append

/-- info: 'SvelteRender.Pkg16SpecialElements11.outside_route' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg16SpecialElements11.outside_route

/-- info: 'SvelteRender.Pkg16SpecialElements11.outside_not_handled' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg16SpecialElements11.outside_not_handled

/-- info: 'SvelteRender.Pkg16SpecialElements11.outside_taken' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg16SpecialElements11.outside_taken
