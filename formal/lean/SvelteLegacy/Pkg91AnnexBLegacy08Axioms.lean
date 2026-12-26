/-
  Annex D (SvelteLegacy, package 91-annex-b-legacy-08): the axiom audit of the theorems of
  SvelteLegacy/Pkg91AnnexBLegacy08*.lean. Each `#guard_msgs` fails the build if a theorem depends on
  anything beyond the standard axioms (`propext`, `Classical.choice`, `Quot.sound`). Every theorem
  of these files is listed here (sec-annex-d-lean-checking).
-/
import SvelteLegacy.Pkg91AnnexBLegacy08Command
import SvelteLegacy.Pkg91AnnexBLegacy08Examples

/-- info: 'SvelteLegacy.Pkg91AnnexBLegacy08.isUndefined_iff'
  depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteLegacy.Pkg91AnnexBLegacy08.isUndefined_iff

/-- info: 'SvelteLegacy.Pkg91AnnexBLegacy08.isUndefined_false'
  depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteLegacy.Pkg91AnnexBLegacy08.isUndefined_false

/-- info: 'SvelteLegacy.Pkg91AnnexBLegacy08.nodup_map_inj'
  depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteLegacy.Pkg91AnnexBLegacy08.nodup_map_inj

/-- info: 'SvelteLegacy.Pkg91AnnexBLegacy08.find_unique'
  depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteLegacy.Pkg91AnnexBLegacy08.find_unique

/-- info: 'SvelteLegacy.Pkg91AnnexBLegacy08.lookup_eq_none_iff'
  depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteLegacy.Pkg91AnnexBLegacy08.lookup_eq_none_iff

/-- info: 'SvelteLegacy.Pkg91AnnexBLegacy08.lookup_mem'
  depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteLegacy.Pkg91AnnexBLegacy08.lookup_mem

/-- info: 'SvelteLegacy.Pkg91AnnexBLegacy08.lookup_unique'
  depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteLegacy.Pkg91AnnexBLegacy08.lookup_unique

/-- info: 'SvelteLegacy.Pkg91AnnexBLegacy08.isLetVar_iff'
  depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteLegacy.Pkg91AnnexBLegacy08.isLetVar_iff

/-- info: 'SvelteLegacy.Pkg91AnnexBLegacy08.mem_props'
  depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteLegacy.Pkg91AnnexBLegacy08.mem_props

/-- info: 'SvelteLegacy.Pkg91AnnexBLegacy08.mem_exports'
  depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteLegacy.Pkg91AnnexBLegacy08.mem_exports

/-- info: 'SvelteLegacy.Pkg91AnnexBLegacy08.mem_bindings'
  depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteLegacy.Pkg91AnnexBLegacy08.mem_bindings

/-- info: 'SvelteLegacy.Pkg91AnnexBLegacy08.mem_vars_bindings'
  depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteLegacy.Pkg91AnnexBLegacy08.mem_vars_bindings

/-- info: 'SvelteLegacy.Pkg91AnnexBLegacy08.lookupBinding_eq'
  depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteLegacy.Pkg91AnnexBLegacy08.lookupBinding_eq

/-- info: 'SvelteLegacy.Pkg91AnnexBLegacy08.fallbackOf_eq'
  depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteLegacy.Pkg91AnnexBLegacy08.fallbackOf_eq

/-- info: 'SvelteLegacy.Pkg91AnnexBLegacy08.not_letVar'
  depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteLegacy.Pkg91AnnexBLegacy08.not_letVar

/-- info: 'SvelteLegacy.Pkg91AnnexBLegacy08.prop_letVar'
  depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteLegacy.Pkg91AnnexBLegacy08.prop_letVar

/-- info: 'SvelteLegacy.Pkg91AnnexBLegacy08.export_not_letVar'
  depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteLegacy.Pkg91AnnexBLegacy08.export_not_letVar

/-- info: 'SvelteLegacy.Pkg91AnnexBLegacy08.propOf_eq'
  depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteLegacy.Pkg91AnnexBLegacy08.propOf_eq

/-- info: 'SvelteLegacy.Pkg91AnnexBLegacy08.propOf_mem'
  depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteLegacy.Pkg91AnnexBLegacy08.propOf_mem

/-- info: 'SvelteLegacy.Pkg91AnnexBLegacy08.propOf_export'
  depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteLegacy.Pkg91AnnexBLegacy08.propOf_export

/-- info: 'SvelteLegacy.Pkg91AnnexBLegacy08.names_disjoint'
  depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteLegacy.Pkg91AnnexBLegacy08.names_disjoint

/-- info: 'SvelteLegacy.Pkg91AnnexBLegacy08.keys_toList'
  depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteLegacy.Pkg91AnnexBLegacy08.keys_toList

/-- info: 'SvelteLegacy.Pkg91AnnexBLegacy08.length_toList'
  depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteLegacy.Pkg91AnnexBLegacy08.length_toList

/-- info: 'SvelteLegacy.Pkg91AnnexBLegacy08.Pat.bind_spec'
  depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteLegacy.Pkg91AnnexBLegacy08.Pat.bind_spec

/-- info: 'SvelteLegacy.Pkg91AnnexBLegacy08.PatFields.bind_spec'
  depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteLegacy.Pkg91AnnexBLegacy08.PatFields.bind_spec

/-- info: 'SvelteLegacy.Pkg91AnnexBLegacy08.PatElems.bind_spec'
  depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteLegacy.Pkg91AnnexBLegacy08.PatElems.bind_spec

/-- info: 'SvelteLegacy.Pkg91AnnexBLegacy08.declValue_reaches'
  depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteLegacy.Pkg91AnnexBLegacy08.declValue_reaches

/-- info: 'SvelteLegacy.Pkg91AnnexBLegacy08.lookup_put'
  depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteLegacy.Pkg91AnnexBLegacy08.lookup_put

/-- info: 'SvelteLegacy.Pkg91AnnexBLegacy08.keys_put'
  depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteLegacy.Pkg91AnnexBLegacy08.keys_put

/-- info: 'SvelteLegacy.Pkg91AnnexBLegacy08.keys_putAll'
  depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteLegacy.Pkg91AnnexBLegacy08.keys_putAll

/-- info: 'SvelteLegacy.Pkg91AnnexBLegacy08.lookup_putAll'
  depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteLegacy.Pkg91AnnexBLegacy08.lookup_putAll

/-- info: 'SvelteLegacy.Pkg91AnnexBLegacy08.putAll_append'
  depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteLegacy.Pkg91AnnexBLegacy08.putAll_append

/-- info: 'SvelteLegacy.Pkg91AnnexBLegacy08.reservedEntries_keys'
  depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteLegacy.Pkg91AnnexBLegacy08.reservedEntries_keys

/-- info: 'SvelteLegacy.Pkg91AnnexBLegacy08.mem_propKeys'
  depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteLegacy.Pkg91AnnexBLegacy08.mem_propKeys

/-- info: 'SvelteLegacy.Pkg91AnnexBLegacy08.setterOf_mem'
  depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteLegacy.Pkg91AnnexBLegacy08.setterOf_mem

/-- info: 'SvelteLegacy.Pkg91AnnexBLegacy08.boundKey_unique'
  depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteLegacy.Pkg91AnnexBLegacy08.boundKey_unique

/-- info: 'SvelteLegacy.Pkg91AnnexBLegacy08.setterOf_eq'
  depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteLegacy.Pkg91AnnexBLegacy08.setterOf_eq

/-- info: 'SvelteLegacy.Pkg91AnnexBLegacy08.passed_bound'
  depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteLegacy.Pkg91AnnexBLegacy08.passed_bound

/-- info: 'SvelteLegacy.Pkg91AnnexBLegacy08.passed_attr'
  depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteLegacy.Pkg91AnnexBLegacy08.passed_attr

/-- info: 'SvelteLegacy.Pkg91AnnexBLegacy08.readVal_view'
  depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteLegacy.Pkg91AnnexBLegacy08.readVal_view

/-- info: 'SvelteLegacy.Pkg91AnnexBLegacy08.lookup_filter'
  depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteLegacy.Pkg91AnnexBLegacy08.lookup_filter

/-- info: 'SvelteLegacy.Pkg91AnnexBLegacy08.fold_parent'
  depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteLegacy.Pkg91AnnexBLegacy08.fold_parent

/-- info: 'SvelteLegacy.Pkg91AnnexBLegacy08.mem_changedKeys'
  depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteLegacy.Pkg91AnnexBLegacy08.mem_changedKeys

/-- info: 'SvelteLegacy.Pkg91AnnexBLegacy08.passed_eq'
  depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteLegacy.Pkg91AnnexBLegacy08.passed_eq

/-- info: 'SvelteLegacy.Pkg91AnnexBLegacy08.deliver_view'
  depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteLegacy.Pkg91AnnexBLegacy08.deliver_view

/-- info: 'SvelteLegacy.Pkg91AnnexBLegacy08.vget_eq'
  depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteLegacy.Pkg91AnnexBLegacy08.vget_eq

/-- info: 'SvelteLegacy.Pkg91AnnexBLegacy08.vget_absent'
  depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteLegacy.Pkg91AnnexBLegacy08.vget_absent

/-- info: 'SvelteLegacy.Pkg91AnnexBLegacy08.mem_vkeys'
  depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteLegacy.Pkg91AnnexBLegacy08.mem_vkeys

/-- info: 'SvelteLegacy.Pkg91AnnexBLegacy08.deliver_vget'
  depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteLegacy.Pkg91AnnexBLegacy08.deliver_vget

/-- info: 'SvelteLegacy.Pkg91AnnexBLegacy08.Adv.of_views'
  depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteLegacy.Pkg91AnnexBLegacy08.Adv.of_views

/-- info: 'SvelteLegacy.Pkg91AnnexBLegacy08.Adv.refl'
  depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteLegacy.Pkg91AnnexBLegacy08.Adv.refl

/-- info: 'SvelteLegacy.Pkg91AnnexBLegacy08.Adv.trans'
  depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteLegacy.Pkg91AnnexBLegacy08.Adv.trans

/-- info: 'SvelteLegacy.Pkg91AnnexBLegacy08.deliver_adv'
  depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteLegacy.Pkg91AnnexBLegacy08.deliver_adv

/-- info: 'SvelteLegacy.Pkg91AnnexBLegacy08.viewSet_views'
  depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteLegacy.Pkg91AnnexBLegacy08.viewSet_views

/-- info: 'SvelteLegacy.Pkg91AnnexBLegacy08.viewSet_adv'
  depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteLegacy.Pkg91AnnexBLegacy08.viewSet_adv

/-- info: 'SvelteLegacy.Pkg91AnnexBLegacy08.viewDelete_adv'
  depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteLegacy.Pkg91AnnexBLegacy08.viewDelete_adv

/-- info: 'SvelteLegacy.Pkg91AnnexBLegacy08.runWriter_adv'
  depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteLegacy.Pkg91AnnexBLegacy08.runWriter_adv

/-- info: 'SvelteLegacy.Pkg91AnnexBLegacy08.runWriter_props'
  depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteLegacy.Pkg91AnnexBLegacy08.runWriter_props

/-- info: 'SvelteLegacy.Pkg91AnnexBLegacy08.runWriter_last'
  depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteLegacy.Pkg91AnnexBLegacy08.runWriter_last

/-- info: 'SvelteLegacy.Pkg91AnnexBLegacy08.viewDelete_props'
  depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteLegacy.Pkg91AnnexBLegacy08.viewDelete_props

/-- info: 'SvelteLegacy.Pkg91AnnexBLegacy08.viewDelete_last'
  depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteLegacy.Pkg91AnnexBLegacy08.viewDelete_last

/-- info: 'SvelteLegacy.Pkg91AnnexBLegacy08.readDep_side'
  depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteLegacy.Pkg91AnnexBLegacy08.readDep_side

/-- info: 'SvelteLegacy.Pkg91AnnexBLegacy08.good_now'
  depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteLegacy.Pkg91AnnexBLegacy08.good_now

/-- info: 'SvelteLegacy.Pkg91AnnexBLegacy08.Good.adv'
  depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteLegacy.Pkg91AnnexBLegacy08.Good.adv

/-- info: 'SvelteLegacy.Pkg91AnnexBLegacy08.Good.val'
  depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteLegacy.Pkg91AnnexBLegacy08.Good.val

/-- info: 'SvelteLegacy.Pkg91AnnexBLegacy08.InstInv.adv'
  depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteLegacy.Pkg91AnnexBLegacy08.InstInv.adv

/-- info: 'SvelteLegacy.Pkg91AnnexBLegacy08.readVal_last'
  depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteLegacy.Pkg91AnnexBLegacy08.readVal_last

/-- info: 'SvelteLegacy.Pkg91AnnexBLegacy08.readDep_last'
  depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteLegacy.Pkg91AnnexBLegacy08.readDep_last

/-- info: 'SvelteLegacy.Pkg91AnnexBLegacy08.SameCore.readVal'
  depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteLegacy.Pkg91AnnexBLegacy08.SameCore.readVal

/-- info: 'SvelteLegacy.Pkg91AnnexBLegacy08.SameCore.readDep'
  depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteLegacy.Pkg91AnnexBLegacy08.SameCore.readDep

/-- info: 'SvelteLegacy.Pkg91AnnexBLegacy08.visit_core'
  depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteLegacy.Pkg91AnnexBLegacy08.visit_core

/-- info: 'SvelteLegacy.Pkg91AnnexBLegacy08.visits_core'
  depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteLegacy.Pkg91AnnexBLegacy08.visits_core

/-- info: 'SvelteLegacy.Pkg91AnnexBLegacy08.visit_inv'
  depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteLegacy.Pkg91AnnexBLegacy08.visit_inv

/-- info: 'SvelteLegacy.Pkg91AnnexBLegacy08.visit_current'
  depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteLegacy.Pkg91AnnexBLegacy08.visit_current

/-- info: 'SvelteLegacy.Pkg91AnnexBLegacy08.visit_keeps'
  depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteLegacy.Pkg91AnnexBLegacy08.visit_keeps

/-- info: 'SvelteLegacy.Pkg91AnnexBLegacy08.visits_inv'
  depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteLegacy.Pkg91AnnexBLegacy08.visits_inv

/-- info: 'SvelteLegacy.Pkg91AnnexBLegacy08.visits_keep'
  depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteLegacy.Pkg91AnnexBLegacy08.visits_keep

/-- info: 'SvelteLegacy.Pkg91AnnexBLegacy08.visits_current'
  depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteLegacy.Pkg91AnnexBLegacy08.visits_current

/-- info: 'SvelteLegacy.Pkg91AnnexBLegacy08.visit_last_ne'
  depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteLegacy.Pkg91AnnexBLegacy08.visit_last_ne

/-- info: 'SvelteLegacy.Pkg91AnnexBLegacy08.stale_visit'
  depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteLegacy.Pkg91AnnexBLegacy08.stale_visit

/-- info: 'SvelteLegacy.Pkg91AnnexBLegacy08.visits_log'
  depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteLegacy.Pkg91AnnexBLegacy08.visits_log

/-- info: 'SvelteLegacy.Pkg91AnnexBLegacy08.readers_nodup'
  depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteLegacy.Pkg91AnnexBLegacy08.readers_nodup

/-- info: 'SvelteLegacy.Pkg91AnnexBLegacy08.clear_propVal'
  depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteLegacy.Pkg91AnnexBLegacy08.clear_propVal

/-- info: 'SvelteLegacy.Pkg91AnnexBLegacy08.clear_readVal'
  depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteLegacy.Pkg91AnnexBLegacy08.clear_readVal

/-- info: 'SvelteLegacy.Pkg91AnnexBLegacy08.flushInst_vars_adv'
  depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteLegacy.Pkg91AnnexBLegacy08.flushInst_vars_adv

/-- info: 'SvelteLegacy.Pkg91AnnexBLegacy08.flushInst_inv'
  depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteLegacy.Pkg91AnnexBLegacy08.flushInst_inv

/-- info: 'SvelteLegacy.Pkg91AnnexBLegacy08.flushInst_current'
  depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteLegacy.Pkg91AnnexBLegacy08.flushInst_current

/-- info: 'SvelteLegacy.Pkg91AnnexBLegacy08.mem_flushInst'
  depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteLegacy.Pkg91AnnexBLegacy08.mem_flushInst

/-- info: 'SvelteLegacy.Pkg91AnnexBLegacy08.stale_of_lt'
  depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteLegacy.Pkg91AnnexBLegacy08.stale_of_lt

/-- info: 'SvelteLegacy.Pkg91AnnexBLegacy08.parentVisits_eq'
  does not depend on any axioms -/
#guard_msgs (whitespace := lax) in #print axioms SvelteLegacy.Pkg91AnnexBLegacy08.parentVisits_eq

/-- info: 'SvelteLegacy.Pkg91AnnexBLegacy08.flush_vars'
  depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteLegacy.Pkg91AnnexBLegacy08.flush_vars

/-- info: 'SvelteLegacy.Pkg91AnnexBLegacy08.flush_inst'
  depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteLegacy.Pkg91AnnexBLegacy08.flush_inst

/-- info: 'SvelteLegacy.Pkg91AnnexBLegacy08.parentVisits_log'
  depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteLegacy.Pkg91AnnexBLegacy08.parentVisits_log

/-- info: 'SvelteLegacy.Pkg91AnnexBLegacy08.flush_log'
  depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteLegacy.Pkg91AnnexBLegacy08.flush_log

/-- info: 'SvelteLegacy.Pkg91AnnexBLegacy08.flush_parent'
  depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteLegacy.Pkg91AnnexBLegacy08.flush_parent

/-- info: 'SvelteLegacy.Pkg91AnnexBLegacy08.setVar_inv'
  depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteLegacy.Pkg91AnnexBLegacy08.setVar_inv

/-- info: 'SvelteLegacy.Pkg91AnnexBLegacy08.setVars_inv'
  depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteLegacy.Pkg91AnnexBLegacy08.setVars_inv

/-- info: 'SvelteLegacy.Pkg91AnnexBLegacy08.assignProp_inv'
  depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteLegacy.Pkg91AnnexBLegacy08.assignProp_inv

/-- info: 'SvelteLegacy.Pkg91AnnexBLegacy08.flush_inv'
  depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteLegacy.Pkg91AnnexBLegacy08.flush_inv

/-- info: 'SvelteLegacy.Pkg91AnnexBLegacy08.create_inv'
  depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteLegacy.Pkg91AnnexBLegacy08.create_inv

/-- info: 'SvelteLegacy.Pkg91AnnexBLegacy08.destroy_inst'
  depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteLegacy.Pkg91AnnexBLegacy08.destroy_inst

/-- info: 'SvelteLegacy.Pkg91AnnexBLegacy08.step_inv'
  depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteLegacy.Pkg91AnnexBLegacy08.step_inv

/-- info: 'SvelteLegacy.Pkg91AnnexBLegacy08.steps_append'
  depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteLegacy.Pkg91AnnexBLegacy08.steps_append

/-- info: 'SvelteLegacy.Pkg91AnnexBLegacy08.steps_inv'
  depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteLegacy.Pkg91AnnexBLegacy08.steps_inv

/-- info: 'SvelteLegacy.Pkg91AnnexBLegacy08.exec_inv'
  depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteLegacy.Pkg91AnnexBLegacy08.exec_inv

/-- info: 'SvelteLegacy.Pkg91AnnexBLegacy08.setVar_vars'
  depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteLegacy.Pkg91AnnexBLegacy08.setVar_vars

/-- info: 'SvelteLegacy.Pkg91AnnexBLegacy08.setVars_hit'
  depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteLegacy.Pkg91AnnexBLegacy08.setVars_hit

/-- info: 'SvelteLegacy.Pkg91AnnexBLegacy08.setVars_miss'
  depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteLegacy.Pkg91AnnexBLegacy08.setVars_miss

/-- info: 'SvelteLegacy.Pkg91AnnexBLegacy08.setVars_inst'
  depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteLegacy.Pkg91AnnexBLegacy08.setVars_inst

/-- info: 'SvelteLegacy.Pkg91AnnexBLegacy08.nameVal_props'
  depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteLegacy.Pkg91AnnexBLegacy08.nameVal_props

/-- info: 'SvelteLegacy.Pkg91AnnexBLegacy08.flushInst_readVal'
  depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteLegacy.Pkg91AnnexBLegacy08.flushInst_readVal

/-- info: 'SvelteLegacy.Pkg91AnnexBLegacy08.flushInst_nameVal'
  depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteLegacy.Pkg91AnnexBLegacy08.flushInst_nameVal

/-- info: 'SvelteLegacy.Pkg91AnnexBLegacy08.nameVal_prop'
  depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteLegacy.Pkg91AnnexBLegacy08.nameVal_prop

/-- info: 'SvelteLegacy.Pkg91AnnexBLegacy08.propVal_passed'
  depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteLegacy.Pkg91AnnexBLegacy08.propVal_passed

/-- info: 'SvelteLegacy.Pkg91AnnexBLegacy08.deliver_propVal'
  depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteLegacy.Pkg91AnnexBLegacy08.deliver_propVal

/-- info: 'SvelteLegacy.Pkg91AnnexBLegacy08.prop_follows'
  depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteLegacy.Pkg91AnnexBLegacy08.prop_follows

/-- info: 'SvelteLegacy.Pkg91AnnexBLegacy08.createProps_over'
  depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteLegacy.Pkg91AnnexBLegacy08.createProps_over

/-- info: 'SvelteLegacy.Pkg91AnnexBLegacy08.deliver_over'
  depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteLegacy.Pkg91AnnexBLegacy08.deliver_over

/-- info: 'SvelteLegacy.Pkg91AnnexBLegacy08.flushInst_over'
  depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteLegacy.Pkg91AnnexBLegacy08.flushInst_over

/-- info: 'SvelteLegacy.Pkg91AnnexBLegacy08.exportsObject_acc'
  depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteLegacy.Pkg91AnnexBLegacy08.exportsObject_acc

/-- info: 'SvelteLegacy.Pkg91AnnexBLegacy08.assignProp_over'
  depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteLegacy.Pkg91AnnexBLegacy08.assignProp_over

/-- info: 'SvelteLegacy.Pkg91AnnexBLegacy08.flush_over'
  depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteLegacy.Pkg91AnnexBLegacy08.flush_over

/-- info: 'SvelteLegacy.Pkg91AnnexBLegacy08.setVars_over'
  depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteLegacy.Pkg91AnnexBLegacy08.setVars_over

/-- info: 'SvelteLegacy.Pkg91AnnexBLegacy08.create_over'
  depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteLegacy.Pkg91AnnexBLegacy08.create_over

/-- info: 'SvelteLegacy.Pkg91AnnexBLegacy08.step_over'
  depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteLegacy.Pkg91AnnexBLegacy08.step_over

/-- info: 'SvelteLegacy.Pkg91AnnexBLegacy08.exec_over'
  depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteLegacy.Pkg91AnnexBLegacy08.exec_over

/-- info: 'SvelteLegacy.Pkg91AnnexBLegacy08.declared_prop'
  depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteLegacy.Pkg91AnnexBLegacy08.declared_prop

/-- info: 'SvelteLegacy.Pkg91AnnexBLegacy08.createProps_value'
  depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteLegacy.Pkg91AnnexBLegacy08.createProps_value

/-- info: 'SvelteLegacy.Pkg91AnnexBLegacy08.created_value'
  depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteLegacy.Pkg91AnnexBLegacy08.created_value

/-- info: 'SvelteLegacy.Pkg91AnnexBLegacy08.mount_value'
  depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteLegacy.Pkg91AnnexBLegacy08.mount_value

/-- info: 'SvelteLegacy.Pkg91AnnexBLegacy08.assignProp_unbound'
  depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteLegacy.Pkg91AnnexBLegacy08.assignProp_unbound

/-- info: 'SvelteLegacy.Pkg91AnnexBLegacy08.assignProp_bound'
  depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteLegacy.Pkg91AnnexBLegacy08.assignProp_bound

/-- info: 'SvelteLegacy.Pkg91AnnexBLegacy08.specifier_prop'
  depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteLegacy.Pkg91AnnexBLegacy08.specifier_prop

/-- info: 'SvelteLegacy.Pkg91AnnexBLegacy08.export_var_prop'
  depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteLegacy.Pkg91AnnexBLegacy08.export_var_prop

/-- info: 'SvelteLegacy.Pkg91AnnexBLegacy08.destructured_prop'
  depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteLegacy.Pkg91AnnexBLegacy08.destructured_prop

/-- info: 'SvelteLegacy.Pkg91AnnexBLegacy08.lookup_export'
  depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteLegacy.Pkg91AnnexBLegacy08.lookup_export

/-- info: 'SvelteLegacy.Pkg91AnnexBLegacy08.lookup_accessor'
  depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteLegacy.Pkg91AnnexBLegacy08.lookup_accessor

/-- info: 'SvelteLegacy.Pkg91AnnexBLegacy08.mem_keys'
  depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteLegacy.Pkg91AnnexBLegacy08.mem_keys

/-- info: 'SvelteLegacy.Pkg91AnnexBLegacy08.declared_function'
  depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteLegacy.Pkg91AnnexBLegacy08.declared_function

/-- info: 'SvelteLegacy.Pkg91AnnexBLegacy08.declared_const'
  depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteLegacy.Pkg91AnnexBLegacy08.declared_const

/-- info: 'SvelteLegacy.Pkg91AnnexBLegacy08.export_property'
  depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteLegacy.Pkg91AnnexBLegacy08.export_property

/-- info: 'SvelteLegacy.Pkg91AnnexBLegacy08.prop_no_property'
  depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteLegacy.Pkg91AnnexBLegacy08.prop_no_property

/-- info: 'SvelteLegacy.Pkg91AnnexBLegacy08.specifier_class'
  depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteLegacy.Pkg91AnnexBLegacy08.specifier_class

/-- info: 'SvelteLegacy.Pkg91AnnexBLegacy08.mem_exportBinds'
  depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteLegacy.Pkg91AnnexBLegacy08.mem_exportBinds

/-- info: 'SvelteLegacy.Pkg91AnnexBLegacy08.create_bind'
  depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteLegacy.Pkg91AnnexBLegacy08.create_bind

/-- info: 'SvelteLegacy.Pkg91AnnexBLegacy08.bind_export'
  depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteLegacy.Pkg91AnnexBLegacy08.bind_export

/-- info: 'SvelteLegacy.Pkg91AnnexBLegacy08.bind_export_destroy'
  depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteLegacy.Pkg91AnnexBLegacy08.bind_export_destroy

/-- info: 'SvelteLegacy.Pkg91AnnexBLegacy08.hasAccessors_iff'
  depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteLegacy.Pkg91AnnexBLegacy08.hasAccessors_iff

/-- info: 'SvelteLegacy.Pkg91AnnexBLegacy08.Current.shows'
  depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteLegacy.Pkg91AnnexBLegacy08.Current.shows

/-- info: 'SvelteLegacy.Pkg91AnnexBLegacy08.flush_shows'
  depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteLegacy.Pkg91AnnexBLegacy08.flush_shows

/-- info: 'SvelteLegacy.Pkg91AnnexBLegacy08.accessor'
  depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteLegacy.Pkg91AnnexBLegacy08.accessor

/-- info: 'SvelteLegacy.Pkg91AnnexBLegacy08.no_accessor_set'
  depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteLegacy.Pkg91AnnexBLegacy08.no_accessor_set

/-- info: 'SvelteLegacy.Pkg91AnnexBLegacy08.runes_no_accessors'
  depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteLegacy.Pkg91AnnexBLegacy08.runes_no_accessors

/-- info: 'SvelteLegacy.Pkg91AnnexBLegacy08.flushInst_views'
  depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteLegacy.Pkg91AnnexBLegacy08.flushInst_views

/-- info: 'SvelteLegacy.Pkg91AnnexBLegacy08.runWriter_kept'
  depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteLegacy.Pkg91AnnexBLegacy08.runWriter_kept

/-- info: 'SvelteLegacy.Pkg91AnnexBLegacy08.setVar_kept'
  depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteLegacy.Pkg91AnnexBLegacy08.setVar_kept

/-- info: 'SvelteLegacy.Pkg91AnnexBLegacy08.assignProp_kept'
  depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteLegacy.Pkg91AnnexBLegacy08.assignProp_kept

/-- info: 'SvelteLegacy.Pkg91AnnexBLegacy08.flush_kept'
  depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteLegacy.Pkg91AnnexBLegacy08.flush_kept

/-- info: 'SvelteLegacy.Pkg91AnnexBLegacy08.create_kept'
  depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteLegacy.Pkg91AnnexBLegacy08.create_kept

/-- info: 'SvelteLegacy.Pkg91AnnexBLegacy08.step_kept'
  depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteLegacy.Pkg91AnnexBLegacy08.step_kept

/-- info: 'SvelteLegacy.Pkg91AnnexBLegacy08.steps_kept'
  depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteLegacy.Pkg91AnnexBLegacy08.steps_kept

/-- info: 'SvelteLegacy.Pkg91AnnexBLegacy08.exec_kept'
  depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteLegacy.Pkg91AnnexBLegacy08.exec_kept

/-- info: 'SvelteLegacy.Pkg91AnnexBLegacy08.step_alive'
  depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteLegacy.Pkg91AnnexBLegacy08.step_alive

/-- info: 'SvelteLegacy.Pkg91AnnexBLegacy08.deliver_deleted'
  depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteLegacy.Pkg91AnnexBLegacy08.deliver_deleted

/-- info: 'SvelteLegacy.Pkg91AnnexBLegacy08.viewSet_deleted'
  depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteLegacy.Pkg91AnnexBLegacy08.viewSet_deleted

/-- info: 'SvelteLegacy.Pkg91AnnexBLegacy08.viewSet_lookup'
  depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteLegacy.Pkg91AnnexBLegacy08.viewSet_lookup

/-- info: 'SvelteLegacy.Pkg91AnnexBLegacy08.viewDelete_views'
  depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteLegacy.Pkg91AnnexBLegacy08.viewDelete_views

/-- info: 'SvelteLegacy.Pkg91AnnexBLegacy08.untouched_kept'
  depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteLegacy.Pkg91AnnexBLegacy08.untouched_kept

/-- info: 'SvelteLegacy.Pkg91AnnexBLegacy08.view_content'
  depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteLegacy.Pkg91AnnexBLegacy08.view_content

/-- info: 'SvelteLegacy.Pkg91AnnexBLegacy08.excluded_props'
  depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteLegacy.Pkg91AnnexBLegacy08.excluded_props

/-- info: 'SvelteLegacy.Pkg91AnnexBLegacy08.excluded_rest'
  depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteLegacy.Pkg91AnnexBLegacy08.excluded_rest

/-- info: 'SvelteLegacy.Pkg91AnnexBLegacy08.dollar_props'
  depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteLegacy.Pkg91AnnexBLegacy08.dollar_props

/-- info: 'SvelteLegacy.Pkg91AnnexBLegacy08.reserved_absent'
  depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteLegacy.Pkg91AnnexBLegacy08.reserved_absent

/-- info: 'SvelteLegacy.Pkg91AnnexBLegacy08.undeleted_kept'
  depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteLegacy.Pkg91AnnexBLegacy08.undeleted_kept

/-- info: 'SvelteLegacy.Pkg91AnnexBLegacy08.view_order'
  depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteLegacy.Pkg91AnnexBLegacy08.view_order

/-- info: 'SvelteLegacy.Pkg91AnnexBLegacy08.rest_props'
  depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteLegacy.Pkg91AnnexBLegacy08.rest_props

/-- info: 'SvelteLegacy.Pkg91AnnexBLegacy08.readers_current'
  depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteLegacy.Pkg91AnnexBLegacy08.readers_current

/-- info: 'SvelteLegacy.Pkg91AnnexBLegacy08.flush_runs'
  depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteLegacy.Pkg91AnnexBLegacy08.flush_runs

/-- info: 'SvelteLegacy.Pkg91AnnexBLegacy08.view_write'
  depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteLegacy.Pkg91AnnexBLegacy08.view_write

/-- info: 'SvelteLegacy.Pkg91AnnexBLegacy08.deliver_Over'
  depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteLegacy.Pkg91AnnexBLegacy08.deliver_Over

/-- info: 'SvelteLegacy.Pkg91AnnexBLegacy08.viewSet_Over'
  depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteLegacy.Pkg91AnnexBLegacy08.viewSet_Over

/-- info: 'SvelteLegacy.Pkg91AnnexBLegacy08.flushInst_Over'
  depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteLegacy.Pkg91AnnexBLegacy08.flushInst_Over

/-- info: 'SvelteLegacy.Pkg91AnnexBLegacy08.flush_Over'
  depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteLegacy.Pkg91AnnexBLegacy08.flush_Over

/-- info: 'SvelteLegacy.Pkg91AnnexBLegacy08.assignProp_Over'
  depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteLegacy.Pkg91AnnexBLegacy08.assignProp_Over

/-- info: 'SvelteLegacy.Pkg91AnnexBLegacy08.step_Over'
  depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteLegacy.Pkg91AnnexBLegacy08.step_Over

/-- info: 'SvelteLegacy.Pkg91AnnexBLegacy08.override_lasts'
  depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteLegacy.Pkg91AnnexBLegacy08.override_lasts

/-- info: 'SvelteLegacy.Pkg91AnnexBLegacy08.viewSet_has'
  depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteLegacy.Pkg91AnnexBLegacy08.viewSet_has

/-- info: 'SvelteLegacy.Pkg91AnnexBLegacy08.parent_replaces'
  depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteLegacy.Pkg91AnnexBLegacy08.parent_replaces

/-- info: 'SvelteLegacy.Pkg91AnnexBLegacy08.statement_write'
  depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteLegacy.Pkg91AnnexBLegacy08.statement_write

/-- info: 'SvelteLegacy.Pkg91AnnexBLegacy08.deleted_kept'
  depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteLegacy.Pkg91AnnexBLegacy08.deleted_kept

/-- info: 'SvelteLegacy.Pkg91AnnexBLegacy08.view_delete'
  depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteLegacy.Pkg91AnnexBLegacy08.view_delete

/-- info: 'SvelteLegacy.Pkg91AnnexBLegacy08.view_delete_absent'
  depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteLegacy.Pkg91AnnexBLegacy08.view_delete_absent

/-- info: 'SvelteLegacy.Pkg91AnnexBLegacy08.runSegs_state'
  depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteLegacy.Pkg91AnnexBLegacy08.runSegs_state

/-- info: 'SvelteLegacy.Pkg91AnnexBLegacy08.Examples.wfE'
  depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteLegacy.Pkg91AnnexBLegacy08.Examples.wfE

/-- info: 'SvelteLegacy.Pkg91AnnexBLegacy08.Examples.aliveE'
  depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteLegacy.Pkg91AnnexBLegacy08.Examples.aliveE

/-- info: 'SvelteLegacy.Pkg91AnnexBLegacy08.Examples.propA'
  depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteLegacy.Pkg91AnnexBLegacy08.Examples.propA

/-- info: 'SvelteLegacy.Pkg91AnnexBLegacy08.Examples.propL'
  depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteLegacy.Pkg91AnnexBLegacy08.Examples.propL

/-- info: 'SvelteLegacy.Pkg91AnnexBLegacy08.Examples.expK'
  depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteLegacy.Pkg91AnnexBLegacy08.Examples.expK

/-- info: 'SvelteLegacy.Pkg91AnnexBLegacy08.Examples.wfD'
  depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteLegacy.Pkg91AnnexBLegacy08.Examples.wfD

/-- info: 'SvelteLegacy.Pkg91AnnexBLegacy08.Examples.wfR'
  depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteLegacy.Pkg91AnnexBLegacy08.Examples.wfR

/-- info: 'SvelteLegacy.Pkg91AnnexBLegacy08.Examples.untouchedO'
  depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteLegacy.Pkg91AnnexBLegacy08.Examples.untouchedO

/-- info: 'SvelteLegacy.Pkg91AnnexBLegacy08.accessor_parent'
  depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteLegacy.Pkg91AnnexBLegacy08.accessor_parent

/-- info: 'SvelteLegacy.Pkg91AnnexBLegacy08.declared_import'
  depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteLegacy.Pkg91AnnexBLegacy08.declared_import

/-- info: 'SvelteLegacy.Pkg91AnnexBLegacy08.passed_absent'
  depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteLegacy.Pkg91AnnexBLegacy08.passed_absent

/-- info: 'SvelteLegacy.Pkg91AnnexBLegacy08.createProp_fb'
  depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteLegacy.Pkg91AnnexBLegacy08.createProp_fb

/-- info: 'SvelteLegacy.Pkg91AnnexBLegacy08.createProps_fb'
  depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteLegacy.Pkg91AnnexBLegacy08.createProps_fb

/-- info: 'SvelteLegacy.Pkg91AnnexBLegacy08.deliver_fb'
  depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteLegacy.Pkg91AnnexBLegacy08.deliver_fb

/-- info: 'SvelteLegacy.Pkg91AnnexBLegacy08.setVar_default'
  depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteLegacy.Pkg91AnnexBLegacy08.setVar_default

/-- info: 'SvelteLegacy.Pkg91AnnexBLegacy08.setVars_default'
  depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteLegacy.Pkg91AnnexBLegacy08.setVars_default

/-- info: 'SvelteLegacy.Pkg91AnnexBLegacy08.assignProp_default'
  depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteLegacy.Pkg91AnnexBLegacy08.assignProp_default

/-- info: 'SvelteLegacy.Pkg91AnnexBLegacy08.flush_default'
  depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteLegacy.Pkg91AnnexBLegacy08.flush_default

/-- info: 'SvelteLegacy.Pkg91AnnexBLegacy08.create_default'
  depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteLegacy.Pkg91AnnexBLegacy08.create_default

/-- info: 'SvelteLegacy.Pkg91AnnexBLegacy08.step_default'
  depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteLegacy.Pkg91AnnexBLegacy08.step_default

/-- info: 'SvelteLegacy.Pkg91AnnexBLegacy08.default_lasts'
  depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteLegacy.Pkg91AnnexBLegacy08.default_lasts

/-- info: 'SvelteLegacy.Pkg91AnnexBLegacy08.destructured_default'
  depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteLegacy.Pkg91AnnexBLegacy08.destructured_default

/-- info: 'SvelteLegacy.Pkg91AnnexBLegacy08.statement_write_runs'
  depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteLegacy.Pkg91AnnexBLegacy08.statement_write_runs

/-- info: 'SvelteLegacy.Pkg91AnnexBLegacy08.Examples.wfB'
  depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteLegacy.Pkg91AnnexBLegacy08.Examples.wfB

/-- info: 'SvelteLegacy.Pkg91AnnexBLegacy08.Examples.absentZ'
  depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteLegacy.Pkg91AnnexBLegacy08.Examples.absentZ
