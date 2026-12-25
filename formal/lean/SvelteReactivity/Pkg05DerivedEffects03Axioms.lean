/-
  Annex D.1, package 05-derived-effects-03 (sec-evaluatederived): axiom audit of the theorems of
  `Pkg05DerivedEffects03*.lean`. Each `#guard_msgs` fails the build if a theorem depends on anything beyond
  Lean's standard axioms (`propext`, `Classical.choice`, `Quot.sound`), for example `sorryAx`. The
  checks of `Pkg05DerivedEffects03Examples.lean` are imported so that they are built.
-/
import SvelteReactivity.Pkg05DerivedEffects03Examples

/-- info: 'SvelteReactivity.Pkg05DerivedEffects03.scan_append' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg05DerivedEffects03.scan_append

/-- info: 'SvelteReactivity.Pkg05DerivedEffects03.ScanOk.nil' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg05DerivedEffects03.ScanOk.nil

/-- info: 'SvelteReactivity.Pkg05DerivedEffects03.ScanOk.append' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg05DerivedEffects03.ScanOk.append

/-- info: 'SvelteReactivity.Pkg05DerivedEffects03.EffLe.refl' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg05DerivedEffects03.EffLe.refl

/-- info: 'SvelteReactivity.Pkg05DerivedEffects03.EffLe.trans' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg05DerivedEffects03.EffLe.trans

/-- info: 'SvelteReactivity.Pkg05DerivedEffects03.EffLe.stopped' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg05DerivedEffects03.EffLe.stopped

/-- info: 'SvelteReactivity.Pkg05DerivedEffects03.EffLe.isDead' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg05DerivedEffects03.EffLe.isDead

/-- info: 'SvelteReactivity.Pkg05DerivedEffects03.Cur.lt' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg05DerivedEffects03.Cur.lt

/-- info: 'SvelteReactivity.Pkg05DerivedEffects03.Frozen.lt' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg05DerivedEffects03.Frozen.lt

/-- info: 'SvelteReactivity.Pkg05DerivedEffects03.Open.not_cur' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg05DerivedEffects03.Open.not_cur

/-- info: 'SvelteReactivity.Pkg05DerivedEffects03.Cur.mono' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg05DerivedEffects03.Cur.mono

/-- info: 'SvelteReactivity.Pkg05DerivedEffects03.Fr.refl' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg05DerivedEffects03.Fr.refl

/-- info: 'SvelteReactivity.Pkg05DerivedEffects03.Fr.curKeep' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg05DerivedEffects03.Fr.curKeep

/-- info: 'SvelteReactivity.Pkg05DerivedEffects03.Fr.curVerLe' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg05DerivedEffects03.Fr.curVerLe

/-- info: 'SvelteReactivity.Pkg05DerivedEffects03.Fr.has' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg05DerivedEffects03.Fr.has

/-- info: 'SvelteReactivity.Pkg05DerivedEffects03.Fr.frozenKeep' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg05DerivedEffects03.Fr.frozenKeep

/-- info: 'SvelteReactivity.Pkg05DerivedEffects03.Fr.openKeep' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg05DerivedEffects03.Fr.openKeep

/-- info: 'SvelteReactivity.Pkg05DerivedEffects03.Fr.trans' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg05DerivedEffects03.Fr.trans

/-- info: 'SvelteReactivity.Pkg05DerivedEffects03.Cl.split' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg05DerivedEffects03.Cl.split

/-- info: 'SvelteReactivity.Pkg05DerivedEffects03.Fr.emit' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg05DerivedEffects03.Fr.emit

/-- info: 'SvelteReactivity.Pkg05DerivedEffects03.Cl.emit_iff' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg05DerivedEffects03.Cl.emit_iff

/-- info: 'SvelteReactivity.Pkg05DerivedEffects03.fr_create' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg05DerivedEffects03.fr_create

/-- info: 'SvelteReactivity.Pkg05DerivedEffects03.effLe_failB' depends on axioms: [Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg05DerivedEffects03.effLe_failB

/-- info: 'SvelteReactivity.Pkg05DerivedEffects03.fr_failB' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg05DerivedEffects03.fr_failB

/-- info: 'SvelteReactivity.Pkg05DerivedEffects03.fr_handle' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg05DerivedEffects03.fr_handle

/-- info: 'SvelteReactivity.Pkg05DerivedEffects03.Opens.keep' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg05DerivedEffects03.Opens.keep

/-- info: 'SvelteReactivity.Pkg05DerivedEffects03.AccOk.keep' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg05DerivedEffects03.AccOk.keep

/-- info: 'SvelteReactivity.Pkg05DerivedEffects03.Fr.curVerEq' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg05DerivedEffects03.Fr.curVerEq

/-- info: 'SvelteReactivity.Pkg05DerivedEffects03.AccCur.keep' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg05DerivedEffects03.AccCur.keep

/-- info: 'SvelteReactivity.Pkg05DerivedEffects03.mem_note' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg05DerivedEffects03.mem_note

/-- info: 'SvelteReactivity.Pkg05DerivedEffects03.mem_stamp' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg05DerivedEffects03.mem_stamp

/-- info: 'SvelteReactivity.Pkg05DerivedEffects03.accOk_read' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg05DerivedEffects03.accOk_read

/-- info: 'SvelteReactivity.Pkg05DerivedEffects03.accCur_read' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg05DerivedEffects03.accCur_read

/-- info: 'SvelteReactivity.Pkg05DerivedEffects03.fr_rd' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg05DerivedEffects03.fr_rd

/-- info: 'SvelteReactivity.Pkg05DerivedEffects03.tracks_has' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg05DerivedEffects03.tracks_has

/-- info: 'SvelteReactivity.Pkg05DerivedEffects03.run_ok' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg05DerivedEffects03.run_ok

/-- info: 'SvelteReactivity.Pkg05DerivedEffects03.readerOk' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg05DerivedEffects03.readerOk

/-- info: 'SvelteReactivity.Pkg05DerivedEffects03.check_ok' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg05DerivedEffects03.check_ok

/-- info: 'SvelteReactivity.Pkg05DerivedEffects03.isDirty_ok' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg05DerivedEffects03.isDirty_ok

/-- info: 'SvelteReactivity.Pkg05DerivedEffects03.commit_other' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg05DerivedEffects03.commit_other

/-- info: 'SvelteReactivity.Pkg05DerivedEffects03.commit_self' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg05DerivedEffects03.commit_self

/-- info: 'SvelteReactivity.Pkg05DerivedEffects03.commit_ver' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg05DerivedEffects03.commit_ver

/-- info: 'SvelteReactivity.Pkg05DerivedEffects03.commit_rest' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg05DerivedEffects03.commit_rest

/-- info: 'SvelteReactivity.Pkg05DerivedEffects03.inv_commit' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg05DerivedEffects03.inv_commit

/-- info: 'SvelteReactivity.Pkg05DerivedEffects03.fr_eval' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg05DerivedEffects03.fr_eval

/-- info: 'SvelteReactivity.Pkg05DerivedEffects03.finishD_spec' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg05DerivedEffects03.finishD_spec

/-- info: 'SvelteReactivity.Pkg05DerivedEffects03.Fr.mono' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg05DerivedEffects03.Fr.mono

/-- info: 'SvelteReactivity.Pkg05DerivedEffects03.Opens.push' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg05DerivedEffects03.Opens.push

/-- info: 'SvelteReactivity.Pkg05DerivedEffects03.LastWarn.of' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg05DerivedEffects03.LastWarn.of

/-- info: 'SvelteReactivity.Pkg05DerivedEffects03.warnS_cases' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg05DerivedEffects03.warnS_cases

/-- info: 'SvelteReactivity.Pkg05DerivedEffects03.warnS_ders' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg05DerivedEffects03.warnS_ders

/-- info: 'SvelteReactivity.Pkg05DerivedEffects03.fr_warnS' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg05DerivedEffects03.fr_warnS

/-- info: 'SvelteReactivity.Pkg05DerivedEffects03.exec_ok' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg05DerivedEffects03.exec_ok

/-- info: 'SvelteReactivity.Pkg05DerivedEffects03.upd_ok' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg05DerivedEffects03.upd_ok

/-- info: 'SvelteReactivity.Pkg05DerivedEffects03.FrT.refl' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg05DerivedEffects03.FrT.refl

/-- info: 'SvelteReactivity.Pkg05DerivedEffects03.fixed_lt' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg05DerivedEffects03.fixed_lt

/-- info: 'SvelteReactivity.Pkg05DerivedEffects03.FrT.trans' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg05DerivedEffects03.FrT.trans

/-- info: 'SvelteReactivity.Pkg05DerivedEffects03.FrT.emit' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg05DerivedEffects03.FrT.emit

/-- info: 'SvelteReactivity.Pkg05DerivedEffects03.FrT.pop' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg05DerivedEffects03.FrT.pop

/-- info: 'SvelteReactivity.Pkg05DerivedEffects03.FrT.tver' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg05DerivedEffects03.FrT.tver

/-- info: 'SvelteReactivity.Pkg05DerivedEffects03.FrT.openKeep' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg05DerivedEffects03.FrT.openKeep

/-- info: 'SvelteReactivity.Pkg05DerivedEffects03.OpensT.fr' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg05DerivedEffects03.OpensT.fr

/-- info: 'SvelteReactivity.Pkg05DerivedEffects03.frT_create' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg05DerivedEffects03.frT_create

/-- info: 'SvelteReactivity.Pkg05DerivedEffects03.frT_handle' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg05DerivedEffects03.frT_handle

/-- info: 'SvelteReactivity.Pkg05DerivedEffects03.runT_ok' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg05DerivedEffects03.runT_ok

/-- info: 'SvelteReactivity.Pkg05DerivedEffects03.getT_some' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg05DerivedEffects03.getT_some

/-- info: 'SvelteReactivity.Pkg05DerivedEffects03.getT_none' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg05DerivedEffects03.getT_none

/-- info: 'SvelteReactivity.Pkg05DerivedEffects03.readerOkT' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg05DerivedEffects03.readerOkT

/-- info: 'SvelteReactivity.Pkg05DerivedEffects03.checkT_ok' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg05DerivedEffects03.checkT_ok

/-- info: 'SvelteReactivity.Pkg05DerivedEffects03.frT_hold' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg05DerivedEffects03.frT_hold

/-- info: 'SvelteReactivity.Pkg05DerivedEffects03.execT_ok' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg05DerivedEffects03.execT_ok

/-- info: 'SvelteReactivity.Pkg05DerivedEffects03.updT_ok' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg05DerivedEffects03.updT_ok

/-- info: 'SvelteReactivity.Pkg05DerivedEffects03.runTd_fr' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg05DerivedEffects03.runTd_fr

/-- info: 'SvelteReactivity.Pkg05DerivedEffects03.td_no_warning' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg05DerivedEffects03.td_no_warning

/-- info: 'SvelteReactivity.Pkg05DerivedEffects03.teardown_unchanged' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg05DerivedEffects03.teardown_unchanged

/-- info: 'SvelteReactivity.Pkg05DerivedEffects03.teardown_changed' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg05DerivedEffects03.teardown_changed

/-- info: 'SvelteReactivity.Pkg05DerivedEffects03.teardown_check' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg05DerivedEffects03.teardown_check

/-- info: 'SvelteReactivity.Pkg05DerivedEffects03.teardown_again' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg05DerivedEffects03.teardown_again

/-- info: 'SvelteReactivity.Pkg05DerivedEffects03.checkT_sources' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg05DerivedEffects03.checkT_sources

/-- info: 'SvelteReactivity.Pkg05DerivedEffects03.Fixed.cur' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg05DerivedEffects03.Fixed.cur

/-- info: 'SvelteReactivity.Pkg05DerivedEffects03.Nx.refl' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg05DerivedEffects03.Nx.refl

/-- info: 'SvelteReactivity.Pkg05DerivedEffects03.Nx.trans' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg05DerivedEffects03.Nx.trans

/-- info: 'SvelteReactivity.Pkg05DerivedEffects03.nx_of' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg05DerivedEffects03.nx_of

/-- info: 'SvelteReactivity.Pkg05DerivedEffects03.Fr.nx' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg05DerivedEffects03.Fr.nx

/-- info: 'SvelteReactivity.Pkg05DerivedEffects03.FrT.nx' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg05DerivedEffects03.FrT.nx

/-- info: 'SvelteReactivity.Pkg05DerivedEffects03.opens_nil' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg05DerivedEffects03.opens_nil

/-- info: 'SvelteReactivity.Pkg05DerivedEffects03.updsOk_nil' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg05DerivedEffects03.updsOk_nil

/-- info: 'SvelteReactivity.Pkg05DerivedEffects03.run_top' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg05DerivedEffects03.run_top

/-- info: 'SvelteReactivity.Pkg05DerivedEffects03.runTd_nx' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg05DerivedEffects03.runTd_nx

/-- info: 'SvelteReactivity.Pkg05DerivedEffects03.runTds_nx' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg05DerivedEffects03.runTds_nx

/-- info: 'SvelteReactivity.Pkg05DerivedEffects03.markUnder_nx' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg05DerivedEffects03.markUnder_nx

/-- info: 'SvelteReactivity.Pkg05DerivedEffects03.destroy_nx' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg05DerivedEffects03.destroy_nx

/-- info: 'SvelteReactivity.Pkg05DerivedEffects03.runE_nx' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg05DerivedEffects03.runE_nx

/-- info: 'SvelteReactivity.Pkg05DerivedEffects03.visit_nx' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg05DerivedEffects03.visit_nx

/-- info: 'SvelteReactivity.Pkg05DerivedEffects03.visits_nx' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg05DerivedEffects03.visits_nx

/-- info: 'SvelteReactivity.Pkg05DerivedEffects03.write_nx' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg05DerivedEffects03.write_nx

/-- info: 'SvelteReactivity.Pkg05DerivedEffects03.step_nx' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg05DerivedEffects03.step_nx

/-- info: 'SvelteReactivity.Pkg05DerivedEffects03.steps_nx' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg05DerivedEffects03.steps_nx

/-- info: 'SvelteReactivity.Pkg05DerivedEffects03.init_good' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg05DerivedEffects03.init_good

/-- info: 'SvelteReactivity.Pkg05DerivedEffects03.steps_good' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg05DerivedEffects03.steps_good

/-- info: 'SvelteReactivity.Pkg05DerivedEffects03.self_reference' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg05DerivedEffects03.self_reference

/-- info: 'SvelteReactivity.Pkg05DerivedEffects03.fixed_forever' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg05DerivedEffects03.fixed_forever

/-- info: 'SvelteReactivity.Pkg05DerivedEffects03.Quiet.refl' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg05DerivedEffects03.Quiet.refl

/-- info: 'SvelteReactivity.Pkg05DerivedEffects03.Quiet.trans' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg05DerivedEffects03.Quiet.trans

/-- info: 'SvelteReactivity.Pkg05DerivedEffects03.Quiet.emit' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg05DerivedEffects03.Quiet.emit

/-- info: 'SvelteReactivity.Pkg05DerivedEffects03.quiet_run' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg05DerivedEffects03.quiet_run

/-- info: 'SvelteReactivity.Pkg05DerivedEffects03.quiet_get' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg05DerivedEffects03.quiet_get

/-- info: 'SvelteReactivity.Pkg05DerivedEffects03.quiet_check' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg05DerivedEffects03.quiet_check

/-- info: 'SvelteReactivity.Pkg05DerivedEffects03.quiet_handle' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg05DerivedEffects03.quiet_handle

/-- info: 'SvelteReactivity.Pkg05DerivedEffects03.quiet_finish' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg05DerivedEffects03.quiet_finish

/-- info: 'SvelteReactivity.Pkg05DerivedEffects03.quiet_upd' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg05DerivedEffects03.quiet_upd

/-- info: 'SvelteReactivity.Pkg05DerivedEffects03.Mu.same' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg05DerivedEffects03.Mu.same

/-- info: 'SvelteReactivity.Pkg05DerivedEffects03.Mu.refl' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg05DerivedEffects03.Mu.refl

/-- info: 'SvelteReactivity.Pkg05DerivedEffects03.Mu.emit' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg05DerivedEffects03.Mu.emit

/-- info: 'SvelteReactivity.Pkg05DerivedEffects03.Mu.trans' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg05DerivedEffects03.Mu.trans

/-- info: 'SvelteReactivity.Pkg05DerivedEffects03.mu_run' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg05DerivedEffects03.mu_run

/-- info: 'SvelteReactivity.Pkg05DerivedEffects03.mu_handle' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg05DerivedEffects03.mu_handle

/-- info: 'SvelteReactivity.Pkg05DerivedEffects03.mu_get' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg05DerivedEffects03.mu_get

/-- info: 'SvelteReactivity.Pkg05DerivedEffects03.mu_check' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg05DerivedEffects03.mu_check

/-- info: 'SvelteReactivity.Pkg05DerivedEffects03.mu_finish' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg05DerivedEffects03.mu_finish

/-- info: 'SvelteReactivity.Pkg05DerivedEffects03.mu_upd' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg05DerivedEffects03.mu_upd

/-- info: 'SvelteReactivity.Pkg05DerivedEffects03.mu_updT' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg05DerivedEffects03.mu_updT

/-- info: 'SvelteReactivity.Pkg05DerivedEffects03.mu_runTd' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg05DerivedEffects03.mu_runTd

/-- info: 'SvelteReactivity.Pkg05DerivedEffects03.mu_runTds' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg05DerivedEffects03.mu_runTds

/-- info: 'SvelteReactivity.Pkg05DerivedEffects03.mu_drop' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg05DerivedEffects03.mu_drop

/-- info: 'SvelteReactivity.Pkg05DerivedEffects03.mu_runE' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg05DerivedEffects03.mu_runE

/-- info: 'SvelteReactivity.Pkg05DerivedEffects03.mu_visit' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg05DerivedEffects03.mu_visit

/-- info: 'SvelteReactivity.Pkg05DerivedEffects03.mu_visits' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg05DerivedEffects03.mu_visits

/-- info: 'SvelteReactivity.Pkg05DerivedEffects03.muted_steps' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg05DerivedEffects03.muted_steps

/-- info: 'SvelteReactivity.Pkg05DerivedEffects03.PathTo.reaches' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg05DerivedEffects03.PathTo.reaches

/-- info: 'SvelteReactivity.Pkg05DerivedEffects03.PathTo.drop' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg05DerivedEffects03.PathTo.drop

/-- info: 'SvelteReactivity.Pkg05DerivedEffects03.DependsOn.path' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg05DerivedEffects03.DependsOn.path

/-- info: 'SvelteReactivity.Pkg05DerivedEffects03.PathTo.lt' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg05DerivedEffects03.PathTo.lt

/-- info: 'SvelteReactivity.Pkg05DerivedEffects03.nodup_bound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg05DerivedEffects03.nodup_bound

/-- info: 'SvelteReactivity.Pkg05DerivedEffects03.write_unmutes' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg05DerivedEffects03.write_unmutes

/-- info: 'SvelteReactivity.Pkg05DerivedEffects03.getM_some' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg05DerivedEffects03.getM_some

/-- info: 'SvelteReactivity.Pkg05DerivedEffects03.getM_none' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg05DerivedEffects03.getM_none

/-- info: 'SvelteReactivity.Pkg05DerivedEffects03.check_passes' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg05DerivedEffects03.check_passes

/-- info: 'SvelteReactivity.Pkg05DerivedEffects03.check_changed' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg05DerivedEffects03.check_changed

/-- info: 'SvelteReactivity.Pkg05DerivedEffects03.check_cases' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg05DerivedEffects03.check_cases

/-- info: 'SvelteReactivity.Pkg05DerivedEffects03.Opens.check' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg05DerivedEffects03.Opens.check

/-- info: 'SvelteReactivity.Pkg05DerivedEffects03.frozen_dirty' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg05DerivedEffects03.frozen_dirty

/-- info: 'SvelteReactivity.Pkg05DerivedEffects03.frozen_check' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg05DerivedEffects03.frozen_check

/-- info: 'SvelteReactivity.Pkg05DerivedEffects03.inert_changed' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg05DerivedEffects03.inert_changed

/-- info: 'SvelteReactivity.Pkg05DerivedEffects03.inert_unchanged' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg05DerivedEffects03.inert_unchanged

/-- info: 'SvelteReactivity.Pkg05DerivedEffects03.inert_never_evaluated' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg05DerivedEffects03.inert_never_evaluated

/-- info: 'SvelteReactivity.Pkg05DerivedEffects03.quiet_outcome' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg05DerivedEffects03.quiet_outcome

/-- info: 'SvelteReactivity.Pkg05DerivedEffects03.inert_warns_once' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg05DerivedEffects03.inert_warns_once

/-- info: 'SvelteReactivity.Pkg05DerivedEffects03.inert_silent' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg05DerivedEffects03.inert_silent

/-- info: 'SvelteReactivity.Pkg05DerivedEffects03.read_unchanged' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg05DerivedEffects03.read_unchanged

/-- info: 'SvelteReactivity.Pkg05DerivedEffects03.check_sources' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg05DerivedEffects03.check_sources

/-- info: 'SvelteReactivity.Pkg05DerivedEffects03.inert_sources' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg05DerivedEffects03.inert_sources

/-- info: 'SvelteReactivity.Pkg05DerivedEffects03.inert_dep_changed' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg05DerivedEffects03.inert_dep_changed

/-- info: 'SvelteReactivity.Pkg05DerivedEffects03.runTds_keep' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg05DerivedEffects03.runTds_keep

/-- info: 'SvelteReactivity.Pkg05DerivedEffects03.destroy_freezes' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg05DerivedEffects03.destroy_freezes

/-- info: 'SvelteReactivity.Pkg05DerivedEffects03.pause_freezes' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg05DerivedEffects03.pause_freezes

/-- info: 'SvelteReactivity.Pkg05DerivedEffects03.read_eval' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg05DerivedEffects03.read_eval

/-- info: 'SvelteReactivity.Pkg05DerivedEffects03.runD_ok' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg05DerivedEffects03.runD_ok

/-- info: 'SvelteReactivity.Pkg05DerivedEffects03.run_dead' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg05DerivedEffects03.run_dead

/-- info: 'SvelteReactivity.Pkg05DerivedEffects03.finishD_deps' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg05DerivedEffects03.finishD_deps

/-- info: 'SvelteReactivity.Pkg05DerivedEffects03.unevaluated_first' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg05DerivedEffects03.unevaluated_first

/-- info: 'SvelteReactivity.Pkg05DerivedEffects03.fixed_read' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg05DerivedEffects03.fixed_read

/-- info: 'SvelteReactivity.Pkg05DerivedEffects03.climb_iff' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg05DerivedEffects03.climb_iff

/-- info: 'SvelteReactivity.Pkg05DerivedEffects03.commit_val' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg05DerivedEffects03.commit_val

/-- info: 'SvelteReactivity.Pkg05DerivedEffects03.error_boundary' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg05DerivedEffects03.error_boundary

/-- info: 'SvelteReactivity.Pkg05DerivedEffects03.finishD_throw' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg05DerivedEffects03.finishD_throw

/-- info: 'SvelteReactivity.Pkg05DerivedEffects03.error_unowned' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg05DerivedEffects03.error_unowned

/-- info: 'SvelteReactivity.Pkg05DerivedEffects03.error_first_run' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg05DerivedEffects03.error_first_run

/-- info: 'SvelteReactivity.Pkg05DerivedEffects03.error_no_boundary' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg05DerivedEffects03.error_no_boundary

/-- info: 'SvelteReactivity.Pkg05DerivedEffects03.error_dead_owner' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg05DerivedEffects03.error_dead_owner

/-- info: 'SvelteReactivity.Pkg05DerivedEffects03.on_stack_throws' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg05DerivedEffects03.on_stack_throws

/-- info: 'SvelteReactivity.Pkg05DerivedEffects03.read_on_stack' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg05DerivedEffects03.read_on_stack

/-- info: 'SvelteReactivity.Pkg05DerivedEffects03.acc_mem_read' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg05DerivedEffects03.acc_mem_read

/-- info: 'SvelteReactivity.Pkg05DerivedEffects03.mem_read_self' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg05DerivedEffects03.mem_read_self

/-- info: 'SvelteReactivity.Pkg05DerivedEffects03.read_mem' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg05DerivedEffects03.read_mem

/-- info: 'SvelteReactivity.Pkg05DerivedEffects03.acc_grows' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg05DerivedEffects03.acc_grows

/-- info: 'SvelteReactivity.Pkg05DerivedEffects03.own_not_recorded' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg05DerivedEffects03.own_not_recorded

/-- info: 'SvelteReactivity.Pkg05DerivedEffects03.created_not_dep' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg05DerivedEffects03.created_not_dep

/-- info: 'SvelteReactivity.Pkg05DerivedEffects03.created_dep_async' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg05DerivedEffects03.created_dep_async

/-- info: 'SvelteReactivity.Pkg05DerivedEffects03.reaction_deps' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg05DerivedEffects03.reaction_deps

/-- info: 'SvelteReactivity.Pkg05DerivedEffects03.visit_runs' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg05DerivedEffects03.visit_runs

/-- info: 'SvelteReactivity.Pkg05DerivedEffects03.create_lazy' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg05DerivedEffects03.create_lazy

/-- info: 'SvelteReactivity.Pkg05DerivedEffects03.write_lazy' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg05DerivedEffects03.write_lazy

/-- info: 'SvelteReactivity.Pkg05DerivedEffects03.recompute' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg05DerivedEffects03.recompute

/-- info: 'SvelteReactivity.Pkg05DerivedEffects03.open_needs' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg05DerivedEffects03.open_needs

/-- info: 'SvelteReactivity.Pkg05DerivedEffects03.unowned_needs' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg05DerivedEffects03.unowned_needs

/-- info: 'SvelteReactivity.Pkg05DerivedEffects03.memo' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg05DerivedEffects03.memo

/-- info: 'SvelteReactivity.Pkg05DerivedEffects03.unowned_never_warns' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg05DerivedEffects03.unowned_never_warns

/-- info: 'SvelteReactivity.Pkg05DerivedEffects03.FrS.refl' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg05DerivedEffects03.FrS.refl

/-- info: 'SvelteReactivity.Pkg05DerivedEffects03.FrS.trans' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg05DerivedEffects03.FrS.trans

/-- info: 'SvelteReactivity.Pkg05DerivedEffects03.FrS.emit' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg05DerivedEffects03.FrS.emit

/-- info: 'SvelteReactivity.Pkg05DerivedEffects03.OpenS.fr' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg05DerivedEffects03.OpenS.fr

/-- info: 'SvelteReactivity.Pkg05DerivedEffects03.runS_ok' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg05DerivedEffects03.runS_ok

/-- info: 'SvelteReactivity.Pkg05DerivedEffects03.getS_ok' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg05DerivedEffects03.getS_ok

/-- info: 'SvelteReactivity.Pkg05DerivedEffects03.server_self_reference' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg05DerivedEffects03.server_self_reference

/-- info: 'SvelteReactivity.Pkg05DerivedEffects03.server_read_on_stack' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg05DerivedEffects03.server_read_on_stack

/-- info: 'SvelteReactivity.Pkg05DerivedEffects03.Cmd.runOps_steps' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg05DerivedEffects03.Cmd.runOps_steps

/-- info: 'SvelteReactivity.Pkg05DerivedEffects03.Cmd.runSOps_steps' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg05DerivedEffects03.Cmd.runSOps_steps

/-- info: 'SvelteReactivity.Pkg05DerivedEffects03.Ex.st_inv' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg05DerivedEffects03.Ex.st_inv

/-- info: 'SvelteReactivity.Pkg05DerivedEffects03.Ex.no' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg05DerivedEffects03.Ex.no

/-- info: 'SvelteReactivity.Pkg05DerivedEffects03.Ex.handled' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg05DerivedEffects03.Ex.handled

/-- info: 'SvelteReactivity.Pkg05DerivedEffects03.Ex.handledUser' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg05DerivedEffects03.Ex.handledUser
