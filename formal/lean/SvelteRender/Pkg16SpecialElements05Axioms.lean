/-
  Annex D.6 (SvelteRender): axiom audit of the package 16-special-elements-05, in the form of
  sec-annex-d-lean-checking. Each `#guard_msgs` fails the build if a theorem depends on anything
  beyond Lean's standard axioms (`propext`, `Classical.choice`, `Quot.sound`). Every theorem of
  `Pkg16SpecialElements05.lean`, `...Moves.lean`, `...Inv.lean`, `...Flush.lean`, `...Reqs.lean`, `...Page.lean`,
  `...Command.lean` and `...Examples.lean` is listed here, in file order.
-/

import SvelteRender.Pkg16SpecialElements05Examples

/-- info: 'SvelteRender.Pkg16SpecialElements05.HProp.n_inj' does not depend on any axioms -/
#guard_msgs in #print axioms SvelteRender.Pkg16SpecialElements05.HProp.n_inj

/-- info: 'SvelteRender.Pkg16SpecialElements05.HProp.n_lt' does not depend on any axioms -/
#guard_msgs in #print axioms SvelteRender.Pkg16SpecialElements05.HProp.n_lt

/-- info: 'SvelteRender.Pkg16SpecialElements05.ix_inj' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg16SpecialElements05.ix_inj

/-- info: 'SvelteRender.Pkg16SpecialElements05.ix_ne_var' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg16SpecialElements05.ix_ne_var

/-- info: 'SvelteRender.Pkg16SpecialElements05.var_ne_ix' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg16SpecialElements05.var_ne_ix

/-- info: 'SvelteRender.Pkg16SpecialElements05.var_inj' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg16SpecialElements05.var_inj

/-- info: 'SvelteRender.Pkg16SpecialElements05.ix_odd' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg16SpecialElements05.ix_odd

/-- info: 'SvelteRender.Pkg16SpecialElements05.var_even' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg16SpecialElements05.var_even

/-- info: 'SvelteRender.Pkg16SpecialElements05.Writes.mono' does not depend on any axioms -/
#guard_msgs in #print axioms SvelteRender.Pkg16SpecialElements05.Writes.mono

/-- info: 'SvelteRender.Pkg16SpecialElements05.Writes.and' does not depend on any axioms -/
#guard_msgs in #print axioms SvelteRender.Pkg16SpecialElements05.Writes.and

/-- info: 'SvelteRender.Pkg16SpecialElements05.set_val' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg16SpecialElements05.set_val

/-- info: 'SvelteRender.Pkg16SpecialElements05.set_clean' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg16SpecialElements05.set_clean

/-- info: 'SvelteRender.Pkg16SpecialElements05.set_ver_ne' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg16SpecialElements05.set_ver_ne

/-- info: 'SvelteRender.Pkg16SpecialElements05.Frm.refl' does not depend on any axioms -/
#guard_msgs in #print axioms SvelteRender.Pkg16SpecialElements05.Frm.refl

/-- info: 'SvelteRender.Pkg16SpecialElements05.Frm.trans' does not depend on any axioms -/
#guard_msgs in #print axioms SvelteRender.Pkg16SpecialElements05.Frm.trans

/-- info: 'SvelteRender.Pkg16SpecialElements05.set_frm' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg16SpecialElements05.set_frm

/-- info: 'SvelteRender.Pkg16SpecialElements05.setBy_frm' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg16SpecialElements05.setBy_frm

/-- info: 'SvelteRender.Pkg16SpecialElements05.exec_frm' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg16SpecialElements05.exec_frm

/-- info: 'SvelteRender.Pkg16SpecialElements05.exec_plain' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg16SpecialElements05.exec_plain

/-- info: 'SvelteRender.Pkg16SpecialElements05.runTd_frm' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg16SpecialElements05.runTd_frm

/-- info: 'SvelteRender.Pkg16SpecialElements05.set_nonclean' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteRender.Pkg16SpecialElements05.set_nonclean

/-- info: 'SvelteRender.Pkg16SpecialElements05.runEff_quiet' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg16SpecialElements05.runEff_quiet

/-- info: 'SvelteRender.Pkg16SpecialElements05.cr_of_life' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteRender.Pkg16SpecialElements05.cr_of_life

/-- info: 'SvelteRender.Pkg16SpecialElements05.td_of_life' does not depend on any axioms -/
#guard_msgs in #print axioms SvelteRender.Pkg16SpecialElements05.td_of_life

/-- info: 'SvelteRender.Pkg16SpecialElements05.Steps.trans' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteRender.Pkg16SpecialElements05.Steps.trans

/-- info: 'SvelteRender.Pkg16SpecialElements05.Steps.keep' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteRender.Pkg16SpecialElements05.Steps.keep

/-- info: 'SvelteRender.Pkg16SpecialElements05.Go.refl' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteRender.Pkg16SpecialElements05.Go.refl

/-- info: 'SvelteRender.Pkg16SpecialElements05.Go.trans' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteRender.Pkg16SpecialElements05.Go.trans

/-- info: 'SvelteRender.Pkg16SpecialElements05.Go.foldl' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteRender.Pkg16SpecialElements05.Go.foldl

/-- info: 'SvelteRender.Pkg16SpecialElements05.Oth.all' does not depend on any axioms -/
#guard_msgs in #print axioms SvelteRender.Pkg16SpecialElements05.Oth.all

/-- info: 'SvelteRender.Pkg16SpecialElements05.Go.same' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteRender.Pkg16SpecialElements05.Go.same

/-- info: 'SvelteRender.Pkg16SpecialElements05.Go.pre' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteRender.Pkg16SpecialElements05.Go.pre

/-- info: 'SvelteRender.Pkg16SpecialElements05.Go.post' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteRender.Pkg16SpecialElements05.Go.post

/-- info: 'SvelteRender.Pkg16SpecialElements05.setupAll_plain' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteRender.Pkg16SpecialElements05.setupAll_plain

/-- info: 'SvelteRender.Pkg16SpecialElements05.removeAll_plain' does not depend on any axioms -/
#guard_msgs in #print axioms SvelteRender.Pkg16SpecialElements05.removeAll_plain

/-- info: 'SvelteRender.Pkg16SpecialElements05.removeAll_writes' does not depend on any axioms -/
#guard_msgs in #print axioms SvelteRender.Pkg16SpecialElements05.removeAll_writes

/-- info: 'SvelteRender.Pkg16SpecialElements05.mem_own' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg16SpecialElements05.mem_own

/-- info: 'SvelteRender.Pkg16SpecialElements05.setupAll_writes' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg16SpecialElements05.setupAll_writes

/-- info: 'SvelteRender.Pkg16SpecialElements05.role_eff' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg16SpecialElements05.role_eff

/-- info: 'SvelteRender.Pkg16SpecialElements05.rv_remove_ne' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteRender.Pkg16SpecialElements05.rv_remove_ne

/-- info: 'SvelteRender.Pkg16SpecialElements05.rv_remove_lis' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg16SpecialElements05.rv_remove_lis

/-- info: 'SvelteRender.Pkg16SpecialElements05.rv_setup_ne' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteRender.Pkg16SpecialElements05.rv_setup_ne

/-- info: 'SvelteRender.Pkg16SpecialElements05.rv_setup_lis' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg16SpecialElements05.rv_setup_lis

/-- info: 'SvelteRender.Pkg16SpecialElements05.rv_setup_scroll' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg16SpecialElements05.rv_setup_scroll

/-- info: 'SvelteRender.Pkg16SpecialElements05.rv_setup_var' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg16SpecialElements05.rv_setup_var

/-- info: 'SvelteRender.Pkg16SpecialElements05.rv_scr' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteRender.Pkg16SpecialElements05.rv_scr

/-- info: 'SvelteRender.Pkg16SpecialElements05.rv_usr' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteRender.Pkg16SpecialElements05.rv_usr

/-- info: 'SvelteRender.Pkg16SpecialElements05.rv_txt' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteRender.Pkg16SpecialElements05.rv_txt

/-- info: 'SvelteRender.Pkg16SpecialElements05.before_ne' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg16SpecialElements05.before_ne

/-- info: 'SvelteRender.Pkg16SpecialElements05.cnt_of_cr' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteRender.Pkg16SpecialElements05.cnt_of_cr

/-- info: 'SvelteRender.Pkg16SpecialElements05.cnt_create' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteRender.Pkg16SpecialElements05.cnt_create

/-- info: 'SvelteRender.Pkg16SpecialElements05.before_first' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg16SpecialElements05.before_first

/-- info: 'SvelteRender.Pkg16SpecialElements05.pend_mv' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg16SpecialElements05.pend_mv

/-- info: 'SvelteRender.Pkg16SpecialElements05.runTeardown_cr' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg16SpecialElements05.runTeardown_cr

/-- info: 'SvelteRender.Pkg16SpecialElements05.destroy_cr' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg16SpecialElements05.destroy_cr

/-- info: 'SvelteRender.Pkg16SpecialElements05.destroyKids_cr' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg16SpecialElements05.destroyKids_cr

/-- info: 'SvelteRender.Pkg16SpecialElements05.runBody_cr' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg16SpecialElements05.runBody_cr

/-- info: 'SvelteRender.Pkg16SpecialElements05.boundaryUp_cr' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg16SpecialElements05.boundaryUp_cr

/-- info: 'SvelteRender.Pkg16SpecialElements05.handleError_cr' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg16SpecialElements05.handleError_cr

/-- info: 'SvelteRender.Pkg16SpecialElements05.runEffect_cnt' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg16SpecialElements05.runEffect_cnt

/-- info: 'SvelteRender.Pkg16SpecialElements05.eqOk' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteRender.Pkg16SpecialElements05.eqOk

/-- info: 'SvelteRender.Pkg16SpecialElements05.runEff_role' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg16SpecialElements05.runEff_role

/-- info: 'SvelteRender.Pkg16SpecialElements05.mv_uset' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteRender.Pkg16SpecialElements05.mv_uset

/-- info: 'SvelteRender.Pkg16SpecialElements05.exec_go' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg16SpecialElements05.exec_go

/-- info: 'SvelteRender.Pkg16SpecialElements05.runTd_go' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg16SpecialElements05.runTd_go

/-- info: 'SvelteRender.Pkg16SpecialElements05.runTd_remove' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg16SpecialElements05.runTd_remove

/-- info: 'SvelteRender.Pkg16SpecialElements05.off_odd' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg16SpecialElements05.off_odd

/-- info: 'SvelteRender.Pkg16SpecialElements05.cr_append' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg16SpecialElements05.cr_append

/-- info: 'SvelteRender.Pkg16SpecialElements05.destroyTail_go' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg16SpecialElements05.destroyTail_go

/-- info: 'SvelteRender.Pkg16SpecialElements05.destroy_go' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg16SpecialElements05.destroy_go

/-- info: 'SvelteRender.Pkg16SpecialElements05.destroyKids_go' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg16SpecialElements05.destroyKids_go

/-- info: 'SvelteRender.Pkg16SpecialElements05.fresh_go' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg16SpecialElements05.fresh_go

/-- info: 'SvelteRender.Pkg16SpecialElements05.no_children' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg16SpecialElements05.no_children

/-- info: 'SvelteRender.Pkg16SpecialElements05.runBody_role'' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg16SpecialElements05.runBody_role'

/-- info: 'SvelteRender.Pkg16SpecialElements05.runBody_role' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg16SpecialElements05.runBody_role

/-- info: 'SvelteRender.Pkg16SpecialElements05.runBody_prog' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg16SpecialElements05.runBody_prog

/-- info: 'SvelteRender.Pkg16SpecialElements05.runBody_go' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg16SpecialElements05.runBody_go

/-- info: 'SvelteRender.Pkg16SpecialElements05.exc_go' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteRender.Pkg16SpecialElements05.exc_go

/-- info: 'SvelteRender.Pkg16SpecialElements05.boundaryUp_go' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg16SpecialElements05.boundaryUp_go

/-- info: 'SvelteRender.Pkg16SpecialElements05.invokeBoundary_go' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg16SpecialElements05.invokeBoundary_go

/-- info: 'SvelteRender.Pkg16SpecialElements05.handleError_go' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg16SpecialElements05.handleError_go

/-- info: 'SvelteRender.Pkg16SpecialElements05.runBody_pend' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg16SpecialElements05.runBody_pend

/-- info: 'SvelteRender.Pkg16SpecialElements05.createAll_go' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg16SpecialElements05.createAll_go

/-- info: 'SvelteRender.Pkg16SpecialElements05.runEffect_go' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg16SpecialElements05.runEffect_go

/-- info: 'SvelteRender.Pkg16SpecialElements05.isDirty_go' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteRender.Pkg16SpecialElements05.isDirty_go

/-- info: 'SvelteRender.Pkg16SpecialElements05.isDirty_status' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteRender.Pkg16SpecialElements05.isDirty_status

/-- info: 'SvelteRender.Pkg16SpecialElements05.visit_go' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg16SpecialElements05.visit_go

/-- info: 'SvelteRender.Pkg16SpecialElements05.pass_go' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg16SpecialElements05.pass_go

/-- info: 'SvelteRender.Pkg16SpecialElements05.step_go' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg16SpecialElements05.step_go

/-- info: 'SvelteRender.Pkg16SpecialElements05.flushed_go' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg16SpecialElements05.flushed_go

/-- info: 'SvelteRender.Pkg16SpecialElements05.destroyTop_go' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg16SpecialElements05.destroyTop_go

/-- info: 'SvelteRender.Pkg16SpecialElements05.createTop_go' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg16SpecialElements05.createTop_go

/-- info: 'SvelteRender.Pkg16SpecialElements05.pause_go' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg16SpecialElements05.pause_go

/-- info: 'SvelteRender.Pkg16SpecialElements05.resumeRec_go' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg16SpecialElements05.resumeRec_go

/-- info: 'SvelteRender.Pkg16SpecialElements05.resume_go' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg16SpecialElements05.resume_go

/-- info: 'SvelteRender.Pkg16SpecialElements05.posAt_snoc' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg16SpecialElements05.posAt_snoc

/-- info: 'SvelteRender.Pkg16SpecialElements05.Rep.snoc' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg16SpecialElements05.Rep.snoc

/-- info: 'SvelteRender.Pkg16SpecialElements05.Rep.same' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteRender.Pkg16SpecialElements05.Rep.same

/-- info: 'SvelteRender.Pkg16SpecialElements05.Tim.same' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteRender.Pkg16SpecialElements05.Tim.same

/-- info: 'SvelteRender.Pkg16SpecialElements05.Tim.start' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg16SpecialElements05.Tim.start

/-- info: 'SvelteRender.Pkg16SpecialElements05.before_cell' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg16SpecialElements05.before_cell

/-- info: 'SvelteRender.Pkg16SpecialElements05.before_var' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg16SpecialElements05.before_var

/-- info: 'SvelteRender.Pkg16SpecialElements05.before_lis_ne' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg16SpecialElements05.before_lis_ne

/-- info: 'SvelteRender.Pkg16SpecialElements05.role_cell' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg16SpecialElements05.role_cell

/-- info: 'SvelteRender.Pkg16SpecialElements05.mv_cell' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg16SpecialElements05.mv_cell

/-- info: 'SvelteRender.Pkg16SpecialElements05.lis_mv' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg16SpecialElements05.lis_mv

/-- info: 'SvelteRender.Pkg16SpecialElements05.now_mv' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg16SpecialElements05.now_mv

/-- info: 'SvelteRender.Pkg16SpecialElements05.win_role' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg16SpecialElements05.win_role

/-- info: 'SvelteRender.Pkg16SpecialElements05.win_mv' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg16SpecialElements05.win_mv

/-- info: 'SvelteRender.Pkg16SpecialElements05.rep_mv' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg16SpecialElements05.rep_mv

/-- info: 'SvelteRender.Pkg16SpecialElements05.tim_mv' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg16SpecialElements05.tim_mv

/-- info: 'SvelteRender.Pkg16SpecialElements05.fst_mv' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg16SpecialElements05.fst_mv

/-- info: 'SvelteRender.Pkg16SpecialElements05.usr_mv' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteRender.Pkg16SpecialElements05.usr_mv

/-- info: 'SvelteRender.Pkg16SpecialElements05.shown_mv' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg16SpecialElements05.shown_mv

/-- info: 'SvelteRender.Pkg16SpecialElements05.fail_mv' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteRender.Pkg16SpecialElements05.fail_mv

/-- info: 'SvelteRender.Pkg16SpecialElements05.susp_mv' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteRender.Pkg16SpecialElements05.susp_mv

/-- info: 'SvelteRender.Pkg16SpecialElements05.good_steps' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg16SpecialElements05.good_steps

/-- info: 'SvelteRender.Pkg16SpecialElements05.good_go' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg16SpecialElements05.good_go

/-- info: 'SvelteRender.Pkg16SpecialElements05.Hf.refl' does not depend on any axioms -/
#guard_msgs in #print axioms SvelteRender.Pkg16SpecialElements05.Hf.refl

/-- info: 'SvelteRender.Pkg16SpecialElements05.Hf.trans' does not depend on any axioms -/
#guard_msgs in #print axioms SvelteRender.Pkg16SpecialElements05.Hf.trans

/-- info: 'SvelteRender.Pkg16SpecialElements05.set_hf' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg16SpecialElements05.set_hf

/-- info: 'SvelteRender.Pkg16SpecialElements05.put_hf' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg16SpecialElements05.put_hf

/-- info: 'SvelteRender.Pkg16SpecialElements05.put_cel' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg16SpecialElements05.put_cel

/-- info: 'SvelteRender.Pkg16SpecialElements05.put_vr' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg16SpecialElements05.put_vr

/-- info: 'SvelteRender.Pkg16SpecialElements05.setv_cel' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg16SpecialElements05.setv_cel

/-- info: 'SvelteRender.Pkg16SpecialElements05.setv_vr' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg16SpecialElements05.setv_vr

/-- info: 'SvelteRender.Pkg16SpecialElements05.Good.host' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg16SpecialElements05.Good.host

/-- info: 'SvelteRender.Pkg16SpecialElements05.Good.quiet' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg16SpecialElements05.Good.quiet

/-- info: 'SvelteRender.Pkg16SpecialElements05.handler_cel' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg16SpecialElements05.handler_cel

/-- info: 'SvelteRender.Pkg16SpecialElements05.handler_vr' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg16SpecialElements05.handler_vr

/-- info: 'SvelteRender.Pkg16SpecialElements05.handler_hf' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg16SpecialElements05.handler_hf

/-- info: 'SvelteRender.Pkg16SpecialElements05.listens_scroll' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg16SpecialElements05.listens_scroll

/-- info: 'SvelteRender.Pkg16SpecialElements05.fired_good' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg16SpecialElements05.fired_good

/-- info: 'SvelteRender.Pkg16SpecialElements05.fire_good' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg16SpecialElements05.fire_good

/-- info: 'SvelteRender.Pkg16SpecialElements05.advance_facts' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg16SpecialElements05.advance_facts

/-- info: 'SvelteRender.Pkg16SpecialElements05.advance_good' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg16SpecialElements05.advance_good

/-- info: 'SvelteRender.Pkg16SpecialElements05.move_cel' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg16SpecialElements05.move_cel

/-- info: 'SvelteRender.Pkg16SpecialElements05.good_step' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg16SpecialElements05.good_step

/-- info: 'SvelteRender.Pkg16SpecialElements05.good_reach' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg16SpecialElements05.good_reach

/-- info: 'SvelteRender.Pkg16SpecialElements05.reach_machine' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg16SpecialElements05.reach_machine

/-- info: 'SvelteRender.Pkg16SpecialElements05.kind_mv' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg16SpecialElements05.kind_mv

/-- info: 'SvelteRender.Pkg16SpecialElements05.prop_mv' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg16SpecialElements05.prop_mv

/-- info: 'SvelteRender.Pkg16SpecialElements05.var_run' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg16SpecialElements05.var_run

/-- info: 'SvelteRender.Pkg16SpecialElements05.scr_run' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg16SpecialElements05.scr_run

/-- info: 'SvelteRender.Pkg16SpecialElements05.ro_flush' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg16SpecialElements05.ro_flush

/-- info: 'SvelteRender.Pkg16SpecialElements05.calls_append' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteRender.Pkg16SpecialElements05.calls_append

/-- info: 'SvelteRender.Pkg16SpecialElements05.Added.trans' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg16SpecialElements05.Added.trans

/-- info: 'SvelteRender.Pkg16SpecialElements05.km_mv' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg16SpecialElements05.km_mv

/-- info: 'SvelteRender.Pkg16SpecialElements05.clean_mv' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg16SpecialElements05.clean_mv

/-- info: 'SvelteRender.Pkg16SpecialElements05.ran_clean' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteRender.Pkg16SpecialElements05.ran_clean

/-- info: 'SvelteRender.Pkg16SpecialElements05.cnt_le' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg16SpecialElements05.cnt_le

/-- info: 'SvelteRender.Pkg16SpecialElements05.init_flush' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg16SpecialElements05.init_flush

/-- info: 'SvelteRender.Pkg16SpecialElements05.write_flush' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg16SpecialElements05.write_flush

/-- info: 'SvelteRender.Pkg16SpecialElements05.null_flush' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg16SpecialElements05.null_flush

/-- info: 'SvelteRender.Pkg16SpecialElements05.calm_flush' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg16SpecialElements05.calm_flush

/-- info: 'SvelteRender.Pkg16SpecialElements05.gone_flush' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg16SpecialElements05.gone_flush

/-- info: 'SvelteRender.Pkg16SpecialElements05.foldl_facts_mem' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteRender.Pkg16SpecialElements05.foldl_facts_mem

/-- info: 'SvelteRender.Pkg16SpecialElements05.fire_facts' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg16SpecialElements05.fire_facts

/-- info: 'SvelteRender.Pkg16SpecialElements05.event_tracks' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg16SpecialElements05.event_tracks

/-- info: 'SvelteRender.Pkg16SpecialElements05.event_ignored' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg16SpecialElements05.event_ignored

/-- info: 'SvelteRender.Pkg16SpecialElements05.td_reach' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg16SpecialElements05.td_reach

/-- info: 'SvelteRender.Pkg16SpecialElements05.flush_steps' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg16SpecialElements05.flush_steps

/-- info: 'SvelteRender.Pkg16SpecialElements05.flush_tracks' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg16SpecialElements05.flush_tracks

/-- info: 'SvelteRender.Pkg16SpecialElements05.instance_assigns' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg16SpecialElements05.instance_assigns

/-- info: 'SvelteRender.Pkg16SpecialElements05.tracks' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg16SpecialElements05.tracks

/-- info: 'SvelteRender.Pkg16SpecialElements05.outer_width' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg16SpecialElements05.outer_width

/-- info: 'SvelteRender.Pkg16SpecialElements05.outer_height' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg16SpecialElements05.outer_height

/-- info: 'SvelteRender.Pkg16SpecialElements05.device_pixel_ratio' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg16SpecialElements05.device_pixel_ratio

/-- info: 'SvelteRender.Pkg16SpecialElements05.active_element' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg16SpecialElements05.active_element

/-- info: 'SvelteRender.Pkg16SpecialElements05.prop_step' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg16SpecialElements05.prop_step

/-- info: 'SvelteRender.Pkg16SpecialElements05.reach_run' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg16SpecialElements05.reach_run

/-- info: 'SvelteRender.Pkg16SpecialElements05.prop_run' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg16SpecialElements05.prop_run

/-- info: 'SvelteRender.Pkg16SpecialElements05.assign_ro' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg16SpecialElements05.assign_ro

/-- info: 'SvelteRender.Pkg16SpecialElements05.window_readonly' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg16SpecialElements05.window_readonly

/-- info: 'SvelteRender.Pkg16SpecialElements05.document_readonly' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg16SpecialElements05.document_readonly

/-- info: 'SvelteRender.Pkg16SpecialElements05.role_current' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg16SpecialElements05.role_current

/-- info: 'SvelteRender.Pkg16SpecialElements05.text_current' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg16SpecialElements05.text_current

/-- info: 'SvelteRender.Pkg16SpecialElements05.prop_axis' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteRender.Pkg16SpecialElements05.prop_axis

/-- info: 'SvelteRender.Pkg16SpecialElements05.sole_still' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteRender.Pkg16SpecialElements05.sole_still

/-- info: 'SvelteRender.Pkg16SpecialElements05.scroll_initial' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg16SpecialElements05.scroll_initial

/-- info: 'SvelteRender.Pkg16SpecialElements05.scroll_event' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg16SpecialElements05.scroll_event

/-- info: 'SvelteRender.Pkg16SpecialElements05.settled_flush' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg16SpecialElements05.settled_flush

/-- info: 'SvelteRender.Pkg16SpecialElements05.idle_not_scrolling' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg16SpecialElements05.idle_not_scrolling

/-- info: 'SvelteRender.Pkg16SpecialElements05.scroll_flush' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg16SpecialElements05.scroll_flush

/-- info: 'SvelteRender.Pkg16SpecialElements05.scroll_write' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg16SpecialElements05.scroll_write

/-- info: 'SvelteRender.Pkg16SpecialElements05.scroll_write_null' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg16SpecialElements05.scroll_write_null

/-- info: 'SvelteRender.Pkg16SpecialElements05.calls_right' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg16SpecialElements05.calls_right

/-- info: 'SvelteRender.Pkg16SpecialElements05.destroyed_gone' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg16SpecialElements05.destroyed_gone

/-- info: 'SvelteRender.Pkg16SpecialElements05.gone_step' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg16SpecialElements05.gone_step

/-- info: 'SvelteRender.Pkg16SpecialElements05.teardown' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg16SpecialElements05.teardown

/-- info: 'SvelteRender.Pkg16SpecialElements05.window_teardown' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg16SpecialElements05.window_teardown

/-- info: 'SvelteRender.Pkg16SpecialElements05.document_teardown' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg16SpecialElements05.document_teardown

/-- info: 'SvelteRender.Pkg16SpecialElements05.startVals_start' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg16SpecialElements05.startVals_start

/-- info: 'SvelteRender.Pkg16SpecialElements05.startVals_prop' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteRender.Pkg16SpecialElements05.startVals_prop

/-- info: 'SvelteRender.Pkg16SpecialElements05.hydrate_start' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg16SpecialElements05.hydrate_start

/-- info: 'SvelteRender.Pkg16SpecialElements05.content_tracks' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg16SpecialElements05.content_tracks

/-- info: 'SvelteRender.Pkg16SpecialElements05.hydrate' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg16SpecialElements05.hydrate

/-- info: 'SvelteRender.Pkg16SpecialElements05.content_current' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg16SpecialElements05.content_current

/-- info: 'SvelteRender.Pkg16SpecialElements05.hydrate_content' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg16SpecialElements05.hydrate_content

/-- info: 'SvelteRender.Pkg16SpecialElements05.Page.eff_writes' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg16SpecialElements05.Page.eff_writes

/-- info: 'SvelteRender.Pkg16SpecialElements05.Page.only' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg16SpecialElements05.Page.only

/-- info: 'SvelteRender.Pkg16SpecialElements05.Page.wf' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg16SpecialElements05.Page.wf

/-- info: 'SvelteRender.Pkg16SpecialElements05.Cmd.runStep_step' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg16SpecialElements05.Cmd.runStep_step

/-- info: 'SvelteRender.Pkg16SpecialElements05.Ex.wf' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg16SpecialElements05.Ex.wf

/-- info: 'SvelteRender.Pkg16SpecialElements05.Ex.only' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg16SpecialElements05.Ex.only

/-- info: 'SvelteRender.Pkg16SpecialElements05.Ex.start_reach' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg16SpecialElements05.Ex.start_reach

/-- info: 'SvelteRender.Pkg16SpecialElements05.Ex.ready_reach' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg16SpecialElements05.Ex.ready_reach

/-- info: 'SvelteRender.Pkg16SpecialElements05.Ex.flushed_ok' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg16SpecialElements05.Ex.flushed_ok

/-- info: 'SvelteRender.Pkg16SpecialElements05.Ex.later_reach' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg16SpecialElements05.Ex.later_reach

/-- info: 'SvelteRender.Pkg16SpecialElements05.Ex.later_settled' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg16SpecialElements05.Ex.later_settled
