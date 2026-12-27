/-
  Annex D (SvelteLegacy, package 91-annex-b-legacy-16): the axiom audit of the theorems of
  SvelteLegacy/Pkg91AnnexBLegacy16*.lean. Each `#guard_msgs` fails the build if a theorem depends on
  anything beyond the standard axioms (`propext`, `Classical.choice`, `Quot.sound`). Every theorem
  of these files is listed here (sec-annex-d-lean-checking).
-/
import SvelteLegacy.Pkg91AnnexBLegacy16Command
import SvelteLegacy.Pkg91AnnexBLegacy16Examples

/-- info: 'SvelteLegacy.Pkg91AnnexBLegacy16.src_cases'
  depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteLegacy.Pkg91AnnexBLegacy16.src_cases

/-- info: 'SvelteLegacy.Pkg91AnnexBLegacy16.owner_unbound'
  depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteLegacy.Pkg91AnnexBLegacy16.owner_unbound

/-- info: 'SvelteLegacy.Pkg91AnnexBLegacy16.src_unbound'
  depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteLegacy.Pkg91AnnexBLegacy16.src_unbound

/-- info: 'SvelteLegacy.Pkg91AnnexBLegacy16.src_ne'
  depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteLegacy.Pkg91AnnexBLegacy16.src_ne

/-- info: 'SvelteLegacy.Pkg91AnnexBLegacy16.sig_cases'
  depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteLegacy.Pkg91AnnexBLegacy16.sig_cases

/-- info: 'SvelteLegacy.Pkg91AnnexBLegacy16.sig_signal'
  depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteLegacy.Pkg91AnnexBLegacy16.sig_signal

/-- info: 'SvelteLegacy.Pkg91AnnexBLegacy16.mem_sigT'
  depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteLegacy.Pkg91AnnexBLegacy16.mem_sigT

/-- info: 'SvelteLegacy.Pkg91AnnexBLegacy16.sigT_mem'
  depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteLegacy.Pkg91AnnexBLegacy16.sigT_mem

/-- info: 'SvelteLegacy.Pkg91AnnexBLegacy16.src_free'
  depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteLegacy.Pkg91AnnexBLegacy16.src_free

/-- info: 'SvelteLegacy.Pkg91AnnexBLegacy16.assignW_free'
  depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteLegacy.Pkg91AnnexBLegacy16.assignW_free

/-- info: 'SvelteLegacy.Pkg91AnnexBLegacy16.invalidateW_free'
  depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteLegacy.Pkg91AnnexBLegacy16.invalidateW_free

/-- info: 'SvelteLegacy.Pkg91AnnexBLegacy16.stmtW_free'
  depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteLegacy.Pkg91AnnexBLegacy16.stmtW_free

/-- info: 'SvelteLegacy.Pkg91AnnexBLegacy16.itemW_free'
  depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteLegacy.Pkg91AnnexBLegacy16.itemW_free

/-- info: 'SvelteLegacy.Pkg91AnnexBLegacy16.bodyL_free'
  depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteLegacy.Pkg91AnnexBLegacy16.bodyL_free

/-- info: 'SvelteLegacy.Pkg91AnnexBLegacy16.pre_par'
  depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteLegacy.Pkg91AnnexBLegacy16.pre_par

/-- info: 'SvelteLegacy.Pkg91AnnexBLegacy16.pre_bind'
  depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteLegacy.Pkg91AnnexBLegacy16.pre_bind

/-- info: 'SvelteLegacy.Pkg91AnnexBLegacy16.pre_owner'
  depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteLegacy.Pkg91AnnexBLegacy16.pre_owner

/-- info: 'SvelteLegacy.Pkg91AnnexBLegacy16.flat_par_eq'
  depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteLegacy.Pkg91AnnexBLegacy16.flat_par_eq

/-- info: 'SvelteLegacy.Pkg91AnnexBLegacy16.owner_ne'
  depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteLegacy.Pkg91AnnexBLegacy16.owner_ne

/-- info: 'SvelteLegacy.Pkg91AnnexBLegacy16.look_eq'
  depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteLegacy.Pkg91AnnexBLegacy16.look_eq

/-- info: 'SvelteLegacy.Pkg91AnnexBLegacy16.tabulate_eq'
  depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteLegacy.Pkg91AnnexBLegacy16.tabulate_eq

/-- info: 'SvelteLegacy.Pkg91AnnexBLegacy16.server_eq'
  depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteLegacy.Pkg91AnnexBLegacy16.server_eq

/-- info: 'SvelteLegacy.Pkg91AnnexBLegacy16.prop_earlier'
  depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteLegacy.Pkg91AnnexBLegacy16.prop_earlier

/-- info: 'SvelteLegacy.Pkg91AnnexBLegacy16.prop_ver'
  depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteLegacy.Pkg91AnnexBLegacy16.prop_ver

/-- info: 'SvelteLegacy.Pkg91AnnexBLegacy16.tgt_ver'
  depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteLegacy.Pkg91AnnexBLegacy16.tgt_ver

/-- info: 'SvelteLegacy.Pkg91AnnexBLegacy16.tgt_prop'
  depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteLegacy.Pkg91AnnexBLegacy16.tgt_prop

/-- info: 'SvelteLegacy.Pkg91AnnexBLegacy16.der_role'
  depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteLegacy.Pkg91AnnexBLegacy16.der_role

/-- info: 'SvelteLegacy.Pkg91AnnexBLegacy16.dreads_split'
  depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteLegacy.Pkg91AnnexBLegacy16.dreads_split

/-- info: 'SvelteLegacy.Pkg91AnnexBLegacy16.dneeds_prop'
  depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteLegacy.Pkg91AnnexBLegacy16.dneeds_prop

/-- info: 'SvelteLegacy.Pkg91AnnexBLegacy16.needs_earlier'
  depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteLegacy.Pkg91AnnexBLegacy16.needs_earlier

/-- info: 'SvelteLegacy.Pkg91AnnexBLegacy16.dneeds_signal'
  depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteLegacy.Pkg91AnnexBLegacy16.dneeds_signal

/-- info: 'SvelteLegacy.Pkg91AnnexBLegacy16.dreads_ne'
  depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteLegacy.Pkg91AnnexBLegacy16.dreads_ne

/-- info: 'SvelteLegacy.Pkg91AnnexBLegacy16.ordered'
  depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteLegacy.Pkg91AnnexBLegacy16.ordered

/-- info: 'SvelteLegacy.Pkg91AnnexBLegacy16.write_env'
  depends on axioms: [Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteLegacy.Pkg91AnnexBLegacy16.write_env

/-- info: 'SvelteLegacy.Pkg91AnnexBLegacy16.write_der'
  does not depend on any axioms -/
#guard_msgs (whitespace := lax) in #print axioms SvelteLegacy.Pkg91AnnexBLegacy16.write_der

/-- info: 'SvelteLegacy.Pkg91AnnexBLegacy16.write_le'
  depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteLegacy.Pkg91AnnexBLegacy16.write_le

/-- info: 'SvelteLegacy.Pkg91AnnexBLegacy16.write_ne'
  depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteLegacy.Pkg91AnnexBLegacy16.write_ne

/-- info: 'SvelteLegacy.Pkg91AnnexBLegacy16.write_changes'
  depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteLegacy.Pkg91AnnexBLegacy16.write_changes

/-- info: 'SvelteLegacy.Pkg91AnnexBLegacy16.write_same'
  depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteLegacy.Pkg91AnnexBLegacy16.write_same

/-- info: 'SvelteLegacy.Pkg91AnnexBLegacy16.assign_env'
  depends on axioms: [Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteLegacy.Pkg91AnnexBLegacy16.assign_env

/-- info: 'SvelteLegacy.Pkg91AnnexBLegacy16.assign_wv'
  does not depend on any axioms -/
#guard_msgs (whitespace := lax) in #print axioms SvelteLegacy.Pkg91AnnexBLegacy16.assign_wv

/-- info: 'SvelteLegacy.Pkg91AnnexBLegacy16.assign_der_ne'
  depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteLegacy.Pkg91AnnexBLegacy16.assign_der_ne

/-- info: 'SvelteLegacy.Pkg91AnnexBLegacy16.fold_env'
  depends on axioms: [Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteLegacy.Pkg91AnnexBLegacy16.fold_env

/-- info: 'SvelteLegacy.Pkg91AnnexBLegacy16.fold_der'
  does not depend on any axioms -/
#guard_msgs (whitespace := lax) in #print axioms SvelteLegacy.Pkg91AnnexBLegacy16.fold_der

/-- info: 'SvelteLegacy.Pkg91AnnexBLegacy16.fold_le'
  depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteLegacy.Pkg91AnnexBLegacy16.fold_le

/-- info: 'SvelteLegacy.Pkg91AnnexBLegacy16.fold_ne'
  depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteLegacy.Pkg91AnnexBLegacy16.fold_ne

/-- info: 'SvelteLegacy.Pkg91AnnexBLegacy16.rders_der'
  depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteLegacy.Pkg91AnnexBLegacy16.rders_der

/-- info: 'SvelteLegacy.Pkg91AnnexBLegacy16.compW_tgt'
  depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteLegacy.Pkg91AnnexBLegacy16.compW_tgt

/-- info: 'SvelteLegacy.Pkg91AnnexBLegacy16.comp_ne'
  depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteLegacy.Pkg91AnnexBLegacy16.comp_ne

/-- info: 'SvelteLegacy.Pkg91AnnexBLegacy16.comp_le'
  depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteLegacy.Pkg91AnnexBLegacy16.comp_le

/-- info: 'SvelteLegacy.Pkg91AnnexBLegacy16.comp_der_ne'
  depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteLegacy.Pkg91AnnexBLegacy16.comp_der_ne

/-- info: 'SvelteLegacy.Pkg91AnnexBLegacy16.comp_der'
  depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteLegacy.Pkg91AnnexBLegacy16.comp_der

/-- info: 'SvelteLegacy.Pkg91AnnexBLegacy16.recomp_or'
  depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteLegacy.Pkg91AnnexBLegacy16.recomp_or

/-- info: 'SvelteLegacy.Pkg91AnnexBLegacy16.outdated_false'
  depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteLegacy.Pkg91AnnexBLegacy16.outdated_false

/-- info: 'SvelteLegacy.Pkg91AnnexBLegacy16.ensure_le'
  depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteLegacy.Pkg91AnnexBLegacy16.ensure_le

/-- info: 'SvelteLegacy.Pkg91AnnexBLegacy16.tgt_inj'
  depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteLegacy.Pkg91AnnexBLegacy16.tgt_inj

/-- info: 'SvelteLegacy.Pkg91AnnexBLegacy16.MInv.deps'
  depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteLegacy.Pkg91AnnexBLegacy16.MInv.deps

/-- info: 'SvelteLegacy.Pkg91AnnexBLegacy16.props_congr'
  depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteLegacy.Pkg91AnnexBLegacy16.props_congr

/-- info: 'SvelteLegacy.Pkg91AnnexBLegacy16.ver_deps'
  depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteLegacy.Pkg91AnnexBLegacy16.ver_deps

/-- info: 'SvelteLegacy.Pkg91AnnexBLegacy16.rec_ver'
  depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteLegacy.Pkg91AnnexBLegacy16.rec_ver

/-- info: 'SvelteLegacy.Pkg91AnnexBLegacy16.cur_write'
  depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteLegacy.Pkg91AnnexBLegacy16.cur_write

/-- info: 'SvelteLegacy.Pkg91AnnexBLegacy16.MInv.write'
  depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteLegacy.Pkg91AnnexBLegacy16.MInv.write

/-- info: 'SvelteLegacy.Pkg91AnnexBLegacy16.MInv.assign'
  depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteLegacy.Pkg91AnnexBLegacy16.MInv.assign

/-- info: 'SvelteLegacy.Pkg91AnnexBLegacy16.comp_minv'
  depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteLegacy.Pkg91AnnexBLegacy16.comp_minv

/-- info: 'SvelteLegacy.Pkg91AnnexBLegacy16.recomp_minv'
  depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteLegacy.Pkg91AnnexBLegacy16.recomp_minv

/-- info: 'SvelteLegacy.Pkg91AnnexBLegacy16.ensureR_minv'
  depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteLegacy.Pkg91AnnexBLegacy16.ensureR_minv

/-- info: 'SvelteLegacy.Pkg91AnnexBLegacy16.ensure_minv'
  depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteLegacy.Pkg91AnnexBLegacy16.ensure_minv

/-- info: 'SvelteLegacy.Pkg91AnnexBLegacy16.fresh_mono'
  depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteLegacy.Pkg91AnnexBLegacy16.fresh_mono

/-- info: 'SvelteLegacy.Pkg91AnnexBLegacy16.fresh_append'
  depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteLegacy.Pkg91AnnexBLegacy16.fresh_append

/-- info: 'SvelteLegacy.Pkg91AnnexBLegacy16.ensureR_other'
  depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteLegacy.Pkg91AnnexBLegacy16.ensureR_other

/-- info: 'SvelteLegacy.Pkg91AnnexBLegacy16.ensure_other'
  depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteLegacy.Pkg91AnnexBLegacy16.ensure_other

/-- info: 'SvelteLegacy.Pkg91AnnexBLegacy16.deps_split'
  depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteLegacy.Pkg91AnnexBLegacy16.deps_split

/-- info: 'SvelteLegacy.Pkg91AnnexBLegacy16.fresh_comp'
  depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteLegacy.Pkg91AnnexBLegacy16.fresh_comp

/-- info: 'SvelteLegacy.Pkg91AnnexBLegacy16.ensureR_fresh'
  depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteLegacy.Pkg91AnnexBLegacy16.ensureR_fresh

/-- info: 'SvelteLegacy.Pkg91AnnexBLegacy16.ensure_fresh'
  depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteLegacy.Pkg91AnnexBLegacy16.ensure_fresh

/-- info: 'SvelteLegacy.Pkg91AnnexBLegacy16.ensureR_keep'
  depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteLegacy.Pkg91AnnexBLegacy16.ensureR_keep

/-- info: 'SvelteLegacy.Pkg91AnnexBLegacy16.ensure_keep'
  depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteLegacy.Pkg91AnnexBLegacy16.ensure_keep

/-- info: 'SvelteLegacy.Pkg91AnnexBLegacy16.closR_sub'
  depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteLegacy.Pkg91AnnexBLegacy16.closR_sub

/-- info: 'SvelteLegacy.Pkg91AnnexBLegacy16.closR_mono'
  depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteLegacy.Pkg91AnnexBLegacy16.closR_mono

/-- info: 'SvelteLegacy.Pkg91AnnexBLegacy16.fresh_assign'
  depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteLegacy.Pkg91AnnexBLegacy16.fresh_assign

/-- info: 'SvelteLegacy.Pkg91AnnexBLegacy16.mem_rders'
  depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteLegacy.Pkg91AnnexBLegacy16.mem_rders

/-- info: 'SvelteLegacy.Pkg91AnnexBLegacy16.comp_ver'
  depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteLegacy.Pkg91AnnexBLegacy16.comp_ver

/-- info: 'SvelteLegacy.Pkg91AnnexBLegacy16.comp_not_ver'
  depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteLegacy.Pkg91AnnexBLegacy16.comp_not_ver

/-- info: 'SvelteLegacy.Pkg91AnnexBLegacy16.ensureR_no_ver'
  depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteLegacy.Pkg91AnnexBLegacy16.ensureR_no_ver

/-- info: 'SvelteLegacy.Pkg91AnnexBLegacy16.ensureR_ver'
  depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteLegacy.Pkg91AnnexBLegacy16.ensureR_ver

/-- info: 'SvelteLegacy.Pkg91AnnexBLegacy16.ensure_ver'
  depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteLegacy.Pkg91AnnexBLegacy16.ensure_ver

/-- info: 'SvelteLegacy.Pkg91AnnexBLegacy16.fresh_cur'
  depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteLegacy.Pkg91AnnexBLegacy16.fresh_cur

/-- info: 'SvelteLegacy.Pkg91AnnexBLegacy16.lastOf_since'
  depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteLegacy.Pkg91AnnexBLegacy16.lastOf_since

/-- info: 'SvelteLegacy.Pkg91AnnexBLegacy16.mem_signals'
  depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteLegacy.Pkg91AnnexBLegacy16.mem_signals

/-- info: 'SvelteLegacy.Pkg91AnnexBLegacy16.sigT_ne'
  depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteLegacy.Pkg91AnnexBLegacy16.sigT_ne

/-- info: 'SvelteLegacy.Pkg91AnnexBLegacy16.signals_signal'
  depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteLegacy.Pkg91AnnexBLegacy16.signals_signal

/-- info: 'SvelteLegacy.Pkg91AnnexBLegacy16.signals_ver'
  depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteLegacy.Pkg91AnnexBLegacy16.signals_ver

/-- info: 'SvelteLegacy.Pkg91AnnexBLegacy16.ver_signals'
  depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteLegacy.Pkg91AnnexBLegacy16.ver_signals

/-- info: 'SvelteLegacy.Pkg91AnnexBLegacy16.sig_code'
  depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteLegacy.Pkg91AnnexBLegacy16.sig_code

/-- info: 'SvelteLegacy.Pkg91AnnexBLegacy16.sigC_code'
  depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteLegacy.Pkg91AnnexBLegacy16.sigC_code

/-- info: 'SvelteLegacy.Pkg91AnnexBLegacy16.sigT_code'
  depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteLegacy.Pkg91AnnexBLegacy16.sigT_code

/-- info: 'SvelteLegacy.Pkg91AnnexBLegacy16.stmtReads_code'
  depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteLegacy.Pkg91AnnexBLegacy16.stmtReads_code

/-- info: 'SvelteLegacy.Pkg91AnnexBLegacy16.stmtSteps_ok'
  depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteLegacy.Pkg91AnnexBLegacy16.stmtSteps_ok

/-- info: 'SvelteLegacy.Pkg91AnnexBLegacy16.mem_callSteps'
  depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteLegacy.Pkg91AnnexBLegacy16.mem_callSteps

/-- info: 'SvelteLegacy.Pkg91AnnexBLegacy16.callSteps_ok'
  depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteLegacy.Pkg91AnnexBLegacy16.callSteps_ok

/-- info: 'SvelteLegacy.Pkg91AnnexBLegacy16.steps_ok'
  depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteLegacy.Pkg91AnnexBLegacy16.steps_ok

/-- info: 'SvelteLegacy.Pkg91AnnexBLegacy16.not_plain_prev'
  depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteLegacy.Pkg91AnnexBLegacy16.not_plain_prev

/-- info: 'SvelteLegacy.Pkg91AnnexBLegacy16.mine_lab'
  depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteLegacy.Pkg91AnnexBLegacy16.mine_lab

/-- info: 'SvelteLegacy.Pkg91AnnexBLegacy16.ensure_no_ver'
  depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteLegacy.Pkg91AnnexBLegacy16.ensure_no_ver

/-- info: 'SvelteLegacy.Pkg91AnnexBLegacy16.ensure_nil'
  depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteLegacy.Pkg91AnnexBLegacy16.ensure_nil

/-- info: 'SvelteLegacy.Pkg91AnnexBLegacy16.inv_ensure'
  depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteLegacy.Pkg91AnnexBLegacy16.inv_ensure

/-- info: 'SvelteLegacy.Pkg91AnnexBLegacy16.inv_wr'
  depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteLegacy.Pkg91AnnexBLegacy16.inv_wr

/-- info: 'SvelteLegacy.Pkg91AnnexBLegacy16.inv_wrs'
  depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteLegacy.Pkg91AnnexBLegacy16.inv_wrs

/-- info: 'SvelteLegacy.Pkg91AnnexBLegacy16.inv_doStep'
  depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteLegacy.Pkg91AnnexBLegacy16.inv_doStep

/-- info: 'SvelteLegacy.Pkg91AnnexBLegacy16.wr_hist'
  depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteLegacy.Pkg91AnnexBLegacy16.wr_hist

/-- info: 'SvelteLegacy.Pkg91AnnexBLegacy16.wrs_hist'
  depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteLegacy.Pkg91AnnexBLegacy16.wrs_hist

/-- info: 'SvelteLegacy.Pkg91AnnexBLegacy16.doSteps_deps'
  depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteLegacy.Pkg91AnnexBLegacy16.doSteps_deps

/-- info: 'SvelteLegacy.Pkg91AnnexBLegacy16.inv_doSteps'
  depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteLegacy.Pkg91AnnexBLegacy16.inv_doSteps

/-- info: 'SvelteLegacy.Pkg91AnnexBLegacy16.compared_two'
  depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteLegacy.Pkg91AnnexBLegacy16.compared_two

/-- info: 'SvelteLegacy.Pkg91AnnexBLegacy16.ver_lab'
  depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteLegacy.Pkg91AnnexBLegacy16.ver_lab

/-- info: 'SvelteLegacy.Pkg91AnnexBLegacy16.inv_begin'
  depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteLegacy.Pkg91AnnexBLegacy16.inv_begin

/-- info: 'SvelteLegacy.Pkg91AnnexBLegacy16.inv_run'
  depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteLegacy.Pkg91AnnexBLegacy16.inv_run

/-- info: 'SvelteLegacy.Pkg91AnnexBLegacy16.inv_check'
  depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteLegacy.Pkg91AnnexBLegacy16.inv_check

/-- info: 'SvelteLegacy.Pkg91AnnexBLegacy16.inv_visit'
  depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteLegacy.Pkg91AnnexBLegacy16.inv_visit

/-- info: 'SvelteLegacy.Pkg91AnnexBLegacy16.exec_batch'
  depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteLegacy.Pkg91AnnexBLegacy16.exec_batch

/-- info: 'SvelteLegacy.Pkg91AnnexBLegacy16.exec_flush'
  depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteLegacy.Pkg91AnnexBLegacy16.exec_flush

/-- info: 'SvelteLegacy.Pkg91AnnexBLegacy16.states_exec'
  depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteLegacy.Pkg91AnnexBLegacy16.states_exec

/-- info: 'SvelteLegacy.Pkg91AnnexBLegacy16.run_eq'
  depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteLegacy.Pkg91AnnexBLegacy16.run_eq

/-- info: 'SvelteLegacy.Pkg91AnnexBLegacy16.inv_start'
  depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteLegacy.Pkg91AnnexBLegacy16.inv_start

/-- info: 'SvelteLegacy.Pkg91AnnexBLegacy16.foldl_inv'
  does not depend on any axioms -/
#guard_msgs (whitespace := lax) in #print axioms SvelteLegacy.Pkg91AnnexBLegacy16.foldl_inv

/-- info: 'SvelteLegacy.Pkg91AnnexBLegacy16.inv_mounted'
  depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteLegacy.Pkg91AnnexBLegacy16.inv_mounted

/-- info: 'SvelteLegacy.Pkg91AnnexBLegacy16.Exec.inv'
  depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteLegacy.Pkg91AnnexBLegacy16.Exec.inv

/-- info: 'SvelteLegacy.Pkg91AnnexBLegacy16.plain_of'
  depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteLegacy.Pkg91AnnexBLegacy16.plain_of

/-- info: 'SvelteLegacy.Pkg91AnnexBLegacy16.ensure_log'
  depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteLegacy.Pkg91AnnexBLegacy16.ensure_log

/-- info: 'SvelteLegacy.Pkg91AnnexBLegacy16.wr_env'
  depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteLegacy.Pkg91AnnexBLegacy16.wr_env

/-- info: 'SvelteLegacy.Pkg91AnnexBLegacy16.wrs_env'
  depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteLegacy.Pkg91AnnexBLegacy16.wrs_env

/-- info: 'SvelteLegacy.Pkg91AnnexBLegacy16.doStep_tags'
  depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteLegacy.Pkg91AnnexBLegacy16.doStep_tags

/-- info: 'SvelteLegacy.Pkg91AnnexBLegacy16.doSteps_keep'
  depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteLegacy.Pkg91AnnexBLegacy16.doSteps_keep

/-- info: 'SvelteLegacy.Pkg91AnnexBLegacy16.stmtSteps_log'
  depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteLegacy.Pkg91AnnexBLegacy16.stmtSteps_log

/-- info: 'SvelteLegacy.Pkg91AnnexBLegacy16.callSteps_tags'
  depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteLegacy.Pkg91AnnexBLegacy16.callSteps_tags

/-- info: 'SvelteLegacy.Pkg91AnnexBLegacy16.run_tags'
  depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteLegacy.Pkg91AnnexBLegacy16.run_tags

/-- info: 'SvelteLegacy.Pkg91AnnexBLegacy16.run_hist'
  depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteLegacy.Pkg91AnnexBLegacy16.run_hist

/-- info: 'SvelteLegacy.Pkg91AnnexBLegacy16.logged_run'
  depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteLegacy.Pkg91AnnexBLegacy16.logged_run

/-- info: 'SvelteLegacy.Pkg91AnnexBLegacy16.active_der'
  depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteLegacy.Pkg91AnnexBLegacy16.active_der

/-- info: 'SvelteLegacy.Pkg91AnnexBLegacy16.logged_visit'
  depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteLegacy.Pkg91AnnexBLegacy16.logged_visit

/-- info: 'SvelteLegacy.Pkg91AnnexBLegacy16.Exec.logged'
  depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteLegacy.Pkg91AnnexBLegacy16.Exec.logged

/-- info: 'SvelteLegacy.Pkg91AnnexBLegacy16.Ran.called'
  depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteLegacy.Pkg91AnnexBLegacy16.Ran.called

/-- info: 'SvelteLegacy.Pkg91AnnexBLegacy16.NotRan.called'
  depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteLegacy.Pkg91AnnexBLegacy16.NotRan.called

/-- info: 'SvelteLegacy.Pkg91AnnexBLegacy16.Same.refl'
  does not depend on any axioms -/
#guard_msgs (whitespace := lax) in #print axioms SvelteLegacy.Pkg91AnnexBLegacy16.Same.refl

/-- info: 'SvelteLegacy.Pkg91AnnexBLegacy16.NotRan.trans'
  depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteLegacy.Pkg91AnnexBLegacy16.NotRan.trans

/-- info: 'SvelteLegacy.Pkg91AnnexBLegacy16.Same.trans'
  depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteLegacy.Pkg91AnnexBLegacy16.Same.trans

/-- info: 'SvelteLegacy.Pkg91AnnexBLegacy16.same_fold'
  depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteLegacy.Pkg91AnnexBLegacy16.same_fold

/-- info: 'SvelteLegacy.Pkg91AnnexBLegacy16.same_wr'
  depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteLegacy.Pkg91AnnexBLegacy16.same_wr

/-- info: 'SvelteLegacy.Pkg91AnnexBLegacy16.same_doStep'
  depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteLegacy.Pkg91AnnexBLegacy16.same_doStep

/-- info: 'SvelteLegacy.Pkg91AnnexBLegacy16.same_run'
  depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteLegacy.Pkg91AnnexBLegacy16.same_run

/-- info: 'SvelteLegacy.Pkg91AnnexBLegacy16.same_check'
  depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteLegacy.Pkg91AnnexBLegacy16.same_check

/-- info: 'SvelteLegacy.Pkg91AnnexBLegacy16.same_visit'
  depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteLegacy.Pkg91AnnexBLegacy16.same_visit

/-- info: 'SvelteLegacy.Pkg91AnnexBLegacy16.same_event'
  depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteLegacy.Pkg91AnnexBLegacy16.same_event

/-- info: 'SvelteLegacy.Pkg91AnnexBLegacy16.visit_runs'
  depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteLegacy.Pkg91AnnexBLegacy16.visit_runs

/-- info: 'SvelteLegacy.Pkg91AnnexBLegacy16.range_split'
  depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteLegacy.Pkg91AnnexBLegacy16.range_split

/-- info: 'SvelteLegacy.Pkg91AnnexBLegacy16.same_foldl'
  depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteLegacy.Pkg91AnnexBLegacy16.same_foldl

/-- info: 'SvelteLegacy.Pkg91AnnexBLegacy16.batch_visit'
  depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteLegacy.Pkg91AnnexBLegacy16.batch_visit

/-- info: 'SvelteLegacy.Pkg91AnnexBLegacy16.signals_tgt'
  depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteLegacy.Pkg91AnnexBLegacy16.signals_tgt

/-- info: 'SvelteLegacy.Pkg91AnnexBLegacy16.log_clos'
  depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteLegacy.Pkg91AnnexBLegacy16.log_clos

/-- info: 'SvelteLegacy.Pkg91AnnexBLegacy16.not_log'
  depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteLegacy.Pkg91AnnexBLegacy16.not_log

/-- info: 'SvelteLegacy.Pkg91AnnexBLegacy16.quiet_steps'
  depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteLegacy.Pkg91AnnexBLegacy16.quiet_steps

/-- info: 'SvelteLegacy.Pkg91AnnexBLegacy16.hold_run'
  depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteLegacy.Pkg91AnnexBLegacy16.hold_run

/-- info: 'SvelteLegacy.Pkg91AnnexBLegacy16.hold_same'
  depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteLegacy.Pkg91AnnexBLegacy16.hold_same

/-- info: 'SvelteLegacy.Pkg91AnnexBLegacy16.qinv_wr'
  depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteLegacy.Pkg91AnnexBLegacy16.qinv_wr

/-- info: 'SvelteLegacy.Pkg91AnnexBLegacy16.qinv_doStep'
  depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteLegacy.Pkg91AnnexBLegacy16.qinv_doStep

/-- info: 'SvelteLegacy.Pkg91AnnexBLegacy16.qinv_doSteps'
  depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteLegacy.Pkg91AnnexBLegacy16.qinv_doSteps

/-- info: 'SvelteLegacy.Pkg91AnnexBLegacy16.qinv_run'
  depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteLegacy.Pkg91AnnexBLegacy16.qinv_run

/-- info: 'SvelteLegacy.Pkg91AnnexBLegacy16.qinv_visit'
  depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteLegacy.Pkg91AnnexBLegacy16.qinv_visit

/-- info: 'SvelteLegacy.Pkg91AnnexBLegacy16.Exec.quiet'
  depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteLegacy.Pkg91AnnexBLegacy16.Exec.quiet

/-- info: 'SvelteLegacy.Pkg91AnnexBLegacy16.Later.refl'
  does not depend on any axioms -/
#guard_msgs (whitespace := lax) in #print axioms SvelteLegacy.Pkg91AnnexBLegacy16.Later.refl

/-- info: 'SvelteLegacy.Pkg91AnnexBLegacy16.Later.trans'
  depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteLegacy.Pkg91AnnexBLegacy16.Later.trans

/-- info: 'SvelteLegacy.Pkg91AnnexBLegacy16.later_write'
  depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteLegacy.Pkg91AnnexBLegacy16.later_write

/-- info: 'SvelteLegacy.Pkg91AnnexBLegacy16.later_fold'
  depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteLegacy.Pkg91AnnexBLegacy16.later_fold

/-- info: 'SvelteLegacy.Pkg91AnnexBLegacy16.later_ensure'
  depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteLegacy.Pkg91AnnexBLegacy16.later_ensure

/-- info: 'SvelteLegacy.Pkg91AnnexBLegacy16.later_wr'
  depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteLegacy.Pkg91AnnexBLegacy16.later_wr

/-- info: 'SvelteLegacy.Pkg91AnnexBLegacy16.later_stfold'
  depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteLegacy.Pkg91AnnexBLegacy16.later_stfold

/-- info: 'SvelteLegacy.Pkg91AnnexBLegacy16.later_doStep'
  depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteLegacy.Pkg91AnnexBLegacy16.later_doStep

/-- info: 'SvelteLegacy.Pkg91AnnexBLegacy16.later_run'
  depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteLegacy.Pkg91AnnexBLegacy16.later_run

/-- info: 'SvelteLegacy.Pkg91AnnexBLegacy16.later_visit'
  depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteLegacy.Pkg91AnnexBLegacy16.later_visit

/-- info: 'SvelteLegacy.Pkg91AnnexBLegacy16.later_event'
  depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteLegacy.Pkg91AnnexBLegacy16.later_event

/-- info: 'SvelteLegacy.Pkg91AnnexBLegacy16.later_batch'
  depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteLegacy.Pkg91AnnexBLegacy16.later_batch

/-- info: 'SvelteLegacy.Pkg91AnnexBLegacy16.later_flush'
  depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteLegacy.Pkg91AnnexBLegacy16.later_flush

/-- info: 'SvelteLegacy.Pkg91AnnexBLegacy16.signals_imports'
  depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteLegacy.Pkg91AnnexBLegacy16.signals_imports

/-- info: 'SvelteLegacy.Pkg91AnnexBLegacy16.at_lab'
  depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteLegacy.Pkg91AnnexBLegacy16.at_lab

/-- info: 'SvelteLegacy.Pkg91AnnexBLegacy16.list_active'
  depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteLegacy.Pkg91AnnexBLegacy16.list_active

/-- info: 'SvelteLegacy.Pkg91AnnexBLegacy16.signals_recorded'
  depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteLegacy.Pkg91AnnexBLegacy16.signals_recorded

/-- info: 'SvelteLegacy.Pkg91AnnexBLegacy16.pending_mark'
  depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteLegacy.Pkg91AnnexBLegacy16.pending_mark

/-- info: 'SvelteLegacy.Pkg91AnnexBLegacy16.settled_mark'
  depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteLegacy.Pkg91AnnexBLegacy16.settled_mark

/-- info: 'SvelteLegacy.Pkg91AnnexBLegacy16.settled_ran'
  depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteLegacy.Pkg91AnnexBLegacy16.settled_ran

/-- info: 'SvelteLegacy.Pkg91AnnexBLegacy16.Grow.trans'
  depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteLegacy.Pkg91AnnexBLegacy16.Grow.trans

/-- info: 'SvelteLegacy.Pkg91AnnexBLegacy16.ran_grow'
  depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteLegacy.Pkg91AnnexBLegacy16.ran_grow

/-- info: 'SvelteLegacy.Pkg91AnnexBLegacy16.grow_ran'
  depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteLegacy.Pkg91AnnexBLegacy16.grow_ran

/-- info: 'SvelteLegacy.Pkg91AnnexBLegacy16.NotRan.grow'
  does not depend on any axioms -/
#guard_msgs (whitespace := lax) in #print axioms SvelteLegacy.Pkg91AnnexBLegacy16.NotRan.grow

/-- info: 'SvelteLegacy.Pkg91AnnexBLegacy16.flush_ran'
  depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteLegacy.Pkg91AnnexBLegacy16.flush_ran

/-- info: 'SvelteLegacy.Pkg91AnnexBLegacy16.batch_runs_iff'
  depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteLegacy.Pkg91AnnexBLegacy16.batch_runs_iff

/-- info: 'SvelteLegacy.Pkg91AnnexBLegacy16.marked_runs'
  depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteLegacy.Pkg91AnnexBLegacy16.marked_runs

/-- info: 'SvelteLegacy.Pkg91AnnexBLegacy16.change_calls'
  depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteLegacy.Pkg91AnnexBLegacy16.change_calls

/-- info: 'SvelteLegacy.Pkg91AnnexBLegacy16.update_signal_calls'
  depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteLegacy.Pkg91AnnexBLegacy16.update_signal_calls

/-- info: 'SvelteLegacy.Pkg91AnnexBLegacy16.write_marks'
  depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteLegacy.Pkg91AnnexBLegacy16.write_marks

/-- info: 'SvelteLegacy.Pkg91AnnexBLegacy16.own_prop_calls'
  depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteLegacy.Pkg91AnnexBLegacy16.own_prop_calls

/-- info: 'SvelteLegacy.Pkg91AnnexBLegacy16.Same.kept'
  does not depend on any axioms -/
#guard_msgs (whitespace := lax) in #print axioms SvelteLegacy.Pkg91AnnexBLegacy16.Same.kept

/-- info: 'SvelteLegacy.Pkg91AnnexBLegacy16.Kept.grow'
  does not depend on any axioms -/
#guard_msgs (whitespace := lax) in #print axioms SvelteLegacy.Pkg91AnnexBLegacy16.Kept.grow

/-- info: 'SvelteLegacy.Pkg91AnnexBLegacy16.Kept.trans'
  depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteLegacy.Pkg91AnnexBLegacy16.Kept.trans

/-- info: 'SvelteLegacy.Pkg91AnnexBLegacy16.kept_visit'
  depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteLegacy.Pkg91AnnexBLegacy16.kept_visit

/-- info: 'SvelteLegacy.Pkg91AnnexBLegacy16.kept_flush'
  depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteLegacy.Pkg91AnnexBLegacy16.kept_flush

/-- info: 'SvelteLegacy.Pkg91AnnexBLegacy16.settled_hold'
  depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteLegacy.Pkg91AnnexBLegacy16.settled_hold

/-- info: 'SvelteLegacy.Pkg91AnnexBLegacy16.called_or_same'
  depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteLegacy.Pkg91AnnexBLegacy16.called_or_same

/-- info: 'SvelteLegacy.Pkg91AnnexBLegacy16.mine_at'
  depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteLegacy.Pkg91AnnexBLegacy16.mine_at

/-- info: 'SvelteLegacy.Pkg91AnnexBLegacy16.ver_recorded'
  depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteLegacy.Pkg91AnnexBLegacy16.ver_recorded

/-- info: 'SvelteLegacy.Pkg91AnnexBLegacy16.immutable_previous'
  depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteLegacy.Pkg91AnnexBLegacy16.immutable_previous

/-- info: 'SvelteLegacy.Pkg91AnnexBLegacy16.immutable_changed_iff'
  depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteLegacy.Pkg91AnnexBLegacy16.immutable_changed_iff

/-- info: 'SvelteLegacy.Pkg91AnnexBLegacy16.since_nil'
  depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteLegacy.Pkg91AnnexBLegacy16.since_nil

/-- info: 'SvelteLegacy.Pkg91AnnexBLegacy16.immutable_single'
  depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteLegacy.Pkg91AnnexBLegacy16.immutable_single

/-- info: 'SvelteLegacy.Pkg91AnnexBLegacy16.immutable_runs_iff'
  depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteLegacy.Pkg91AnnexBLegacy16.immutable_runs_iff

/-- info: 'SvelteLegacy.Pkg91AnnexBLegacy16.immutable_settled'
  depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteLegacy.Pkg91AnnexBLegacy16.immutable_settled

/-- info: 'SvelteLegacy.Pkg91AnnexBLegacy16.immutable_change_calls'
  depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteLegacy.Pkg91AnnexBLegacy16.immutable_change_calls

/-- info: 'SvelteLegacy.Pkg91AnnexBLegacy16.path_suffix'
  depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteLegacy.Pkg91AnnexBLegacy16.path_suffix

/-- info: 'SvelteLegacy.Pkg91AnnexBLegacy16.reach_path'
  depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteLegacy.Pkg91AnnexBLegacy16.reach_path

/-- info: 'SvelteLegacy.Pkg91AnnexBLegacy16.keys_lt'
  depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteLegacy.Pkg91AnnexBLegacy16.keys_lt

/-- info: 'SvelteLegacy.Pkg91AnnexBLegacy16.path_lt'
  depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteLegacy.Pkg91AnnexBLegacy16.path_lt

/-- info: 'SvelteLegacy.Pkg91AnnexBLegacy16.path_deep'
  depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteLegacy.Pkg91AnnexBLegacy16.path_deep

/-- info: 'SvelteLegacy.Pkg91AnnexBLegacy16.deep_reach'
  depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteLegacy.Pkg91AnnexBLegacy16.deep_reach

/-- info: 'SvelteLegacy.Pkg91AnnexBLegacy16.mem_nestedProxy'
  depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteLegacy.Pkg91AnnexBLegacy16.mem_nestedProxy

/-- info: 'SvelteLegacy.Pkg91AnnexBLegacy16.nested_calls'
  depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteLegacy.Pkg91AnnexBLegacy16.nested_calls

/-- info: 'SvelteLegacy.Pkg91AnnexBLegacy16.AttrOf.tgt'
  depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteLegacy.Pkg91AnnexBLegacy16.AttrOf.tgt

/-- info: 'SvelteLegacy.Pkg91AnnexBLegacy16.holds_write'
  depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteLegacy.Pkg91AnnexBLegacy16.holds_write

/-- info: 'SvelteLegacy.Pkg91AnnexBLegacy16.holds_der'
  depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteLegacy.Pkg91AnnexBLegacy16.holds_der

/-- info: 'SvelteLegacy.Pkg91AnnexBLegacy16.holds_fold'
  depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteLegacy.Pkg91AnnexBLegacy16.holds_fold

/-- info: 'SvelteLegacy.Pkg91AnnexBLegacy16.tgt_not_need'
  depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteLegacy.Pkg91AnnexBLegacy16.tgt_not_need

/-- info: 'SvelteLegacy.Pkg91AnnexBLegacy16.holds_comp'
  depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteLegacy.Pkg91AnnexBLegacy16.holds_comp

/-- info: 'SvelteLegacy.Pkg91AnnexBLegacy16.holds_ensureR'
  depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteLegacy.Pkg91AnnexBLegacy16.holds_ensureR

/-- info: 'SvelteLegacy.Pkg91AnnexBLegacy16.holds_ensure'
  depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteLegacy.Pkg91AnnexBLegacy16.holds_ensure

/-- info: 'SvelteLegacy.Pkg91AnnexBLegacy16.holds_wr'
  depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteLegacy.Pkg91AnnexBLegacy16.holds_wr

/-- info: 'SvelteLegacy.Pkg91AnnexBLegacy16.stmtW_prop'
  depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteLegacy.Pkg91AnnexBLegacy16.stmtW_prop

/-- info: 'SvelteLegacy.Pkg91AnnexBLegacy16.stmts_avoid'
  depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteLegacy.Pkg91AnnexBLegacy16.stmts_avoid

/-- info: 'SvelteLegacy.Pkg91AnnexBLegacy16.cb_stmts'
  depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteLegacy.Pkg91AnnexBLegacy16.cb_stmts

/-- info: 'SvelteLegacy.Pkg91AnnexBLegacy16.calls_avoid'
  depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteLegacy.Pkg91AnnexBLegacy16.calls_avoid

/-- info: 'SvelteLegacy.Pkg91AnnexBLegacy16.src_declared'
  depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteLegacy.Pkg91AnnexBLegacy16.src_declared

/-- info: 'SvelteLegacy.Pkg91AnnexBLegacy16.steps_avoid'
  depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteLegacy.Pkg91AnnexBLegacy16.steps_avoid

/-- info: 'SvelteLegacy.Pkg91AnnexBLegacy16.event_avoid'
  depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteLegacy.Pkg91AnnexBLegacy16.event_avoid

/-- info: 'SvelteLegacy.Pkg91AnnexBLegacy16.holds_doStep'
  depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteLegacy.Pkg91AnnexBLegacy16.holds_doStep

/-- info: 'SvelteLegacy.Pkg91AnnexBLegacy16.holds_doSteps'
  depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteLegacy.Pkg91AnnexBLegacy16.holds_doSteps

/-- info: 'SvelteLegacy.Pkg91AnnexBLegacy16.holds_run'
  depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteLegacy.Pkg91AnnexBLegacy16.holds_run

/-- info: 'SvelteLegacy.Pkg91AnnexBLegacy16.holds_visit'
  depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteLegacy.Pkg91AnnexBLegacy16.holds_visit

/-- info: 'SvelteLegacy.Pkg91AnnexBLegacy16.Exec.holds'
  depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteLegacy.Pkg91AnnexBLegacy16.Exec.holds

/-- info: 'SvelteLegacy.Pkg91AnnexBLegacy16.fresh_der'
  depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteLegacy.Pkg91AnnexBLegacy16.fresh_der

/-- info: 'SvelteLegacy.Pkg91AnnexBLegacy16.fresh_need'
  depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteLegacy.Pkg91AnnexBLegacy16.fresh_need

/-- info: 'SvelteLegacy.Pkg91AnnexBLegacy16.evalE_congr'
  depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteLegacy.Pkg91AnnexBLegacy16.evalE_congr

/-- info: 'SvelteLegacy.Pkg91AnnexBLegacy16.prop_value'
  depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteLegacy.Pkg91AnnexBLegacy16.prop_value

/-- info: 'SvelteLegacy.Pkg91AnnexBLegacy16.prop_current'
  depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteLegacy.Pkg91AnnexBLegacy16.prop_current

/-- info: 'SvelteLegacy.Pkg91AnnexBLegacy16.immutable_attr_calls'
  depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteLegacy.Pkg91AnnexBLegacy16.immutable_attr_calls

/-- info: 'SvelteLegacy.Pkg91AnnexBLegacy16.Examples.prog_wf'
  depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteLegacy.Pkg91AnnexBLegacy16.Examples.prog_wf

/-- info: 'SvelteLegacy.Pkg91AnnexBLegacy16.Examples.st1_exec'
  depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteLegacy.Pkg91AnnexBLegacy16.Examples.st1_exec

/-- info: 'SvelteLegacy.Pkg91AnnexBLegacy16.Examples.st1_settled'
  depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteLegacy.Pkg91AnnexBLegacy16.Examples.st1_settled

/-- info: 'SvelteLegacy.Pkg91AnnexBLegacy16.Examples.at_entry'
  depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteLegacy.Pkg91AnnexBLegacy16.Examples.at_entry

/-- info: 'SvelteLegacy.Pkg91AnnexBLegacy16.Examples.before0'
  depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteLegacy.Pkg91AnnexBLegacy16.Examples.before0

/-- info: 'SvelteLegacy.Pkg91AnnexBLegacy16.Examples.after1'
  depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteLegacy.Pkg91AnnexBLegacy16.Examples.after1

/-- info: 'SvelteLegacy.Pkg91AnnexBLegacy16.Examples.after2'
  depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteLegacy.Pkg91AnnexBLegacy16.Examples.after2

/-- info: 'SvelteLegacy.Pkg91AnnexBLegacy16.Examples.before2'
  depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteLegacy.Pkg91AnnexBLegacy16.Examples.before2

/-- info: 'SvelteLegacy.Pkg91AnnexBLegacy16.Examples.own_wf'
  depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteLegacy.Pkg91AnnexBLegacy16.Examples.own_wf

/-- info: 'SvelteLegacy.Pkg91AnnexBLegacy16.Examples.own1_exec'
  depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteLegacy.Pkg91AnnexBLegacy16.Examples.own1_exec

/-- info: 'SvelteLegacy.Pkg91AnnexBLegacy16.Examples.own1_settled'
  depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteLegacy.Pkg91AnnexBLegacy16.Examples.own1_settled

/-- info: 'SvelteLegacy.Pkg91AnnexBLegacy16.Examples.own_at'
  depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteLegacy.Pkg91AnnexBLegacy16.Examples.own_at

/-- info: 'SvelteLegacy.Pkg91AnnexBLegacy16.Examples.bound_wf'
  depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteLegacy.Pkg91AnnexBLegacy16.Examples.bound_wf

/-- info: 'SvelteLegacy.Pkg91AnnexBLegacy16.Examples.bound1_exec'
  depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteLegacy.Pkg91AnnexBLegacy16.Examples.bound1_exec

/-- info: 'SvelteLegacy.Pkg91AnnexBLegacy16.Examples.bound1_settled'
  depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteLegacy.Pkg91AnnexBLegacy16.Examples.bound1_settled

/-- info: 'SvelteLegacy.Pkg91AnnexBLegacy16.Examples.bound_at'
  depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteLegacy.Pkg91AnnexBLegacy16.Examples.bound_at

/-- info: 'SvelteLegacy.Pkg91AnnexBLegacy16.Examples.imports_wf'
  depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteLegacy.Pkg91AnnexBLegacy16.Examples.imports_wf

/-- info: 'SvelteLegacy.Pkg91AnnexBLegacy16.Examples.pass_wf'
  depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteLegacy.Pkg91AnnexBLegacy16.Examples.pass_wf

/-- info: 'SvelteLegacy.Pkg91AnnexBLegacy16.Examples.pass_attr'
  depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteLegacy.Pkg91AnnexBLegacy16.Examples.pass_attr

/-- info: 'SvelteLegacy.Pkg91AnnexBLegacy16.Examples.pass_unassigned'
  depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteLegacy.Pkg91AnnexBLegacy16.Examples.pass_unassigned

/-- info: 'SvelteLegacy.Pkg91AnnexBLegacy16.Examples.cyc_wf'
  depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteLegacy.Pkg91AnnexBLegacy16.Examples.cyc_wf

/-- info: 'SvelteLegacy.Pkg91AnnexBLegacy16.Examples.cyc1_exec'
  depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteLegacy.Pkg91AnnexBLegacy16.Examples.cyc1_exec
