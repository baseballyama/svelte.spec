/-
  Annex D (SvelteLegacy, package 91-annex-b-legacy-13): the axiom audit of the theorems of
  SvelteLegacy/Pkg91AnnexBLegacy13*.lean. Each `#guard_msgs` fails the build if a theorem depends on
  anything beyond the standard axioms (`propext`, `Classical.choice`, `Quot.sound`). Every theorem
  of these files is listed here (sec-annex-d-lean-checking).
-/
import SvelteLegacy.Pkg91AnnexBLegacy13Command
import SvelteLegacy.Pkg91AnnexBLegacy13Examples

/-- info: 'SvelteLegacy.Pkg91AnnexBLegacy13.upd_same'
  depends on axioms: [Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteLegacy.Pkg91AnnexBLegacy13.upd_same

/-- info: 'SvelteLegacy.Pkg91AnnexBLegacy13.applyW_append'
  depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteLegacy.Pkg91AnnexBLegacy13.applyW_append

/-- info: 'SvelteLegacy.Pkg91AnnexBLegacy13.applyW_nil'
  does not depend on any axioms -/
#guard_msgs (whitespace := lax) in #print axioms SvelteLegacy.Pkg91AnnexBLegacy13.applyW_nil

/-- info: 'SvelteLegacy.Pkg91AnnexBLegacy13.applyW_cons'
  does not depend on any axioms -/
#guard_msgs (whitespace := lax) in #print axioms SvelteLegacy.Pkg91AnnexBLegacy13.applyW_cons

/-- info: 'SvelteLegacy.Pkg91AnnexBLegacy13.applyW_keep'
  does not depend on any axioms -/
#guard_msgs (whitespace := lax) in #print axioms SvelteLegacy.Pkg91AnnexBLegacy13.applyW_keep

/-- info: 'SvelteLegacy.Pkg91AnnexBLegacy13.applyW_some'
  does not depend on any axioms -/
#guard_msgs (whitespace := lax) in #print axioms SvelteLegacy.Pkg91AnnexBLegacy13.applyW_some

/-- info: 'SvelteLegacy.Pkg91AnnexBLegacy13.applyW_mem'
  depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteLegacy.Pkg91AnnexBLegacy13.applyW_mem

/-- info: 'SvelteLegacy.Pkg91AnnexBLegacy13.not_changed'
  depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteLegacy.Pkg91AnnexBLegacy13.not_changed

/-- info: 'SvelteLegacy.Pkg91AnnexBLegacy13.changed_mem'
  depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteLegacy.Pkg91AnnexBLegacy13.changed_mem

/-- info: 'SvelteLegacy.Pkg91AnnexBLegacy13.changed_of_ne'
  depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteLegacy.Pkg91AnnexBLegacy13.changed_of_ne

/-- info: 'SvelteLegacy.Pkg91AnnexBLegacy13.hit_iff'
  depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteLegacy.Pkg91AnnexBLegacy13.hit_iff

/-- info: 'SvelteLegacy.Pkg91AnnexBLegacy13.writes_eq'
  depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteLegacy.Pkg91AnnexBLegacy13.writes_eq

/-- info: 'SvelteLegacy.Pkg91AnnexBLegacy13.runEff_env'
  depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteLegacy.Pkg91AnnexBLegacy13.runEff_env

/-- info: 'SvelteLegacy.Pkg91AnnexBLegacy13.runEff_deps'
  depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteLegacy.Pkg91AnnexBLegacy13.runEff_deps

/-- info: 'SvelteLegacy.Pkg91AnnexBLegacy13.runEff_last'
  depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteLegacy.Pkg91AnnexBLegacy13.runEff_last

/-- info: 'SvelteLegacy.Pkg91AnnexBLegacy13.runEff_trace'
  depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteLegacy.Pkg91AnnexBLegacy13.runEff_trace

/-- info: 'SvelteLegacy.Pkg91AnnexBLegacy13.runEff_self'
  depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteLegacy.Pkg91AnnexBLegacy13.runEff_self

/-- info: 'SvelteLegacy.Pkg91AnnexBLegacy13.runEff_stale'
  depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteLegacy.Pkg91AnnexBLegacy13.runEff_stale

/-- info: 'SvelteLegacy.Pkg91AnnexBLegacy13.runEff_next'
  depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteLegacy.Pkg91AnnexBLegacy13.runEff_next

/-- info: 'SvelteLegacy.Pkg91AnnexBLegacy13.external_eq'
  depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteLegacy.Pkg91AnnexBLegacy13.external_eq

/-- info: 'SvelteLegacy.Pkg91AnnexBLegacy13.external_stale'
  depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteLegacy.Pkg91AnnexBLegacy13.external_stale

/-- info: 'SvelteLegacy.Pkg91AnnexBLegacy13.Path.trans'
  depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteLegacy.Pkg91AnnexBLegacy13.Path.trans

/-- info: 'SvelteLegacy.Pkg91AnnexBLegacy13.Path.trace'
  depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteLegacy.Pkg91AnnexBLegacy13.Path.trace

/-- info: 'SvelteLegacy.Pkg91AnnexBLegacy13.foldl_path'
  depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteLegacy.Pkg91AnnexBLegacy13.foldl_path

/-- info: 'SvelteLegacy.Pkg91AnnexBLegacy13.travStep_cases'
  depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteLegacy.Pkg91AnnexBLegacy13.travStep_cases

/-- info: 'SvelteLegacy.Pkg91AnnexBLegacy13.userStep_cases'
  depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteLegacy.Pkg91AnnexBLegacy13.userStep_cases

/-- info: 'SvelteLegacy.Pkg91AnnexBLegacy13.batch_clean'
  depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteLegacy.Pkg91AnnexBLegacy13.batch_clean

/-- info: 'SvelteLegacy.Pkg91AnnexBLegacy13.batch_path'
  depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteLegacy.Pkg91AnnexBLegacy13.batch_path

/-- info: 'SvelteLegacy.Pkg91AnnexBLegacy13.flush_path'
  depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteLegacy.Pkg91AnnexBLegacy13.flush_path

/-- info: 'SvelteLegacy.Pkg91AnnexBLegacy13.Path.marked'
  depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteLegacy.Pkg91AnnexBLegacy13.Path.marked

/-- info: 'SvelteLegacy.Pkg91AnnexBLegacy13.Path.cause'
  depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteLegacy.Pkg91AnnexBLegacy13.Path.cause

/-- info: 'SvelteLegacy.Pkg91AnnexBLegacy13.Path.rerun'
  depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteLegacy.Pkg91AnnexBLegacy13.Path.rerun

/-- info: 'SvelteLegacy.Pkg91AnnexBLegacy13.foldl_visit'
  depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteLegacy.Pkg91AnnexBLegacy13.foldl_visit

/-- info: 'SvelteLegacy.Pkg91AnnexBLegacy13.travStep_pre'
  depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteLegacy.Pkg91AnnexBLegacy13.travStep_pre

/-- info: 'SvelteLegacy.Pkg91AnnexBLegacy13.userStep_pre'
  depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteLegacy.Pkg91AnnexBLegacy13.userStep_pre

/-- info: 'SvelteLegacy.Pkg91AnnexBLegacy13.travStep_keep'
  depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteLegacy.Pkg91AnnexBLegacy13.travStep_keep

/-- info: 'SvelteLegacy.Pkg91AnnexBLegacy13.userStep_keep'
  depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteLegacy.Pkg91AnnexBLegacy13.userStep_keep

/-- info: 'SvelteLegacy.Pkg91AnnexBLegacy13.batch_runs'
  depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteLegacy.Pkg91AnnexBLegacy13.batch_runs

/-- info: 'SvelteLegacy.Pkg91AnnexBLegacy13.pending_iff'
  depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteLegacy.Pkg91AnnexBLegacy13.pending_iff

/-- info: 'SvelteLegacy.Pkg91AnnexBLegacy13.flush_runs'
  depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteLegacy.Pkg91AnnexBLegacy13.flush_runs

/-- info: 'SvelteLegacy.Pkg91AnnexBLegacy13.flush_idle'
  depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteLegacy.Pkg91AnnexBLegacy13.flush_idle

/-- info: 'SvelteLegacy.Pkg91AnnexBLegacy13.Reach.flush'
  depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteLegacy.Pkg91AnnexBLegacy13.Reach.flush

/-- info: 'SvelteLegacy.Pkg91AnnexBLegacy13.Reach.induct'
  depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteLegacy.Pkg91AnnexBLegacy13.Reach.induct

/-- info: 'SvelteLegacy.Pkg91AnnexBLegacy13.Reach.recorded'
  depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteLegacy.Pkg91AnnexBLegacy13.Reach.recorded

/-- info: 'SvelteLegacy.Pkg91AnnexBLegacy13.Reach.next'
  depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteLegacy.Pkg91AnnexBLegacy13.Reach.next

/-- info: 'SvelteLegacy.Pkg91AnnexBLegacy13.runEff_agrees'
  depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteLegacy.Pkg91AnnexBLegacy13.runEff_agrees

/-- info: 'SvelteLegacy.Pkg91AnnexBLegacy13.runEff_other_agrees'
  depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteLegacy.Pkg91AnnexBLegacy13.runEff_other_agrees

/-- info: 'SvelteLegacy.Pkg91AnnexBLegacy13.run_ok'
  depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteLegacy.Pkg91AnnexBLegacy13.run_ok

/-- info: 'SvelteLegacy.Pkg91AnnexBLegacy13.foldl_range_inv'
  depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteLegacy.Pkg91AnnexBLegacy13.foldl_range_inv

/-- info: 'SvelteLegacy.Pkg91AnnexBLegacy13.batch_ok'
  depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteLegacy.Pkg91AnnexBLegacy13.batch_ok

/-- info: 'SvelteLegacy.Pkg91AnnexBLegacy13.Reach.good'
  depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteLegacy.Pkg91AnnexBLegacy13.Reach.good

/-- info: 'SvelteLegacy.Pkg91AnnexBLegacy13.Reach.created'
  depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteLegacy.Pkg91AnnexBLegacy13.Reach.created

/-- info: 'SvelteLegacy.Pkg91AnnexBLegacy13.creation_absent'
  depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteLegacy.Pkg91AnnexBLegacy13.creation_absent

/-- info: 'SvelteLegacy.Pkg91AnnexBLegacy13.Path.last_some'
  depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteLegacy.Pkg91AnnexBLegacy13.Path.last_some

/-- info: 'SvelteLegacy.Pkg91AnnexBLegacy13.Path.not_run'
  depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteLegacy.Pkg91AnnexBLegacy13.Path.not_run

/-- info: 'SvelteLegacy.Pkg91AnnexBLegacy13.Path.log'
  depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteLegacy.Pkg91AnnexBLegacy13.Path.log

/-- info: 'SvelteLegacy.Pkg91AnnexBLegacy13.user_write_next'
  depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteLegacy.Pkg91AnnexBLegacy13.user_write_next

/-- info: 'SvelteLegacy.Pkg91AnnexBLegacy13.changed_append'
  depends on axioms: [Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteLegacy.Pkg91AnnexBLegacy13.changed_append

/-- info: 'SvelteLegacy.Pkg91AnnexBLegacy13.Path.hit_later'
  depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteLegacy.Pkg91AnnexBLegacy13.Path.hit_later

/-- info: 'SvelteLegacy.Pkg91AnnexBLegacy13.Path.changer'
  depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteLegacy.Pkg91AnnexBLegacy13.Path.changer

/-- info: 'SvelteLegacy.Pkg91AnnexBLegacy13.Path.effects'
  depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteLegacy.Pkg91AnnexBLegacy13.Path.effects

/-- info: 'SvelteLegacy.Pkg91AnnexBLegacy13.Path.inv'
  depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteLegacy.Pkg91AnnexBLegacy13.Path.inv

/-- info: 'SvelteLegacy.Pkg91AnnexBLegacy13.Path.closed'
  depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteLegacy.Pkg91AnnexBLegacy13.Path.closed

/-- info: 'SvelteLegacy.Pkg91AnnexBLegacy13.flush_dirty'
  depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteLegacy.Pkg91AnnexBLegacy13.flush_dirty

/-- info: 'SvelteLegacy.Pkg91AnnexBLegacy13.Reach.ran'
  depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteLegacy.Pkg91AnnexBLegacy13.Reach.ran

/-- info: 'SvelteLegacy.Pkg91AnnexBLegacy13.Reach.exist'
  depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteLegacy.Pkg91AnnexBLegacy13.Reach.exist

/-- info: 'SvelteLegacy.Pkg91AnnexBLegacy13.Path.quiet'
  depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteLegacy.Pkg91AnnexBLegacy13.Path.quiet

/-- info: 'SvelteLegacy.Pkg91AnnexBLegacy13.Reach.quiet'
  depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteLegacy.Pkg91AnnexBLegacy13.Reach.quiet

/-- info: 'SvelteLegacy.Pkg91AnnexBLegacy13.Reach.induct_ord'
  depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteLegacy.Pkg91AnnexBLegacy13.Reach.induct_ord

/-- info: 'SvelteLegacy.Pkg91AnnexBLegacy13.mem_preE'
  depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteLegacy.Pkg91AnnexBLegacy13.mem_preE

/-- info: 'SvelteLegacy.Pkg91AnnexBLegacy13.mem_postE'
  depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteLegacy.Pkg91AnnexBLegacy13.mem_postE

/-- info: 'SvelteLegacy.Pkg91AnnexBLegacy13.preE_sorted'
  depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteLegacy.Pkg91AnnexBLegacy13.preE_sorted

/-- info: 'SvelteLegacy.Pkg91AnnexBLegacy13.sorted_earlier'
  depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteLegacy.Pkg91AnnexBLegacy13.sorted_earlier

/-- info: 'SvelteLegacy.Pkg91AnnexBLegacy13.Earlier.left'
  depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteLegacy.Pkg91AnnexBLegacy13.Earlier.left

/-- info: 'SvelteLegacy.Pkg91AnnexBLegacy13.Earlier.right'
  depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteLegacy.Pkg91AnnexBLegacy13.Earlier.right

/-- info: 'SvelteLegacy.Pkg91AnnexBLegacy13.Earlier.of_mem'
  depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteLegacy.Pkg91AnnexBLegacy13.Earlier.of_mem

/-- info: 'SvelteLegacy.Pkg91AnnexBLegacy13.flat_mem'
  depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteLegacy.Pkg91AnnexBLegacy13.flat_mem

/-- info: 'SvelteLegacy.Pkg91AnnexBLegacy13.flat_order'
  depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteLegacy.Pkg91AnnexBLegacy13.flat_order

/-- info: 'SvelteLegacy.Pkg91AnnexBLegacy13.flat_has'
  depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteLegacy.Pkg91AnnexBLegacy13.flat_has

/-- info: 'SvelteLegacy.Pkg91AnnexBLegacy13.range_map_nodup'
  depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteLegacy.Pkg91AnnexBLegacy13.range_map_nodup

/-- info: 'SvelteLegacy.Pkg91AnnexBLegacy13.flat_nodup'
  depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteLegacy.Pkg91AnnexBLegacy13.flat_nodup

/-- info: 'SvelteLegacy.Pkg91AnnexBLegacy13.flat_par_unique'
  depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteLegacy.Pkg91AnnexBLegacy13.flat_par_unique

/-- info: 'SvelteLegacy.Pkg91AnnexBLegacy13.entries_unique'
  depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteLegacy.Pkg91AnnexBLegacy13.entries_unique

/-- info: 'SvelteLegacy.Pkg91AnnexBLegacy13.sys_lt'
  depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteLegacy.Pkg91AnnexBLegacy13.sys_lt

/-- info: 'SvelteLegacy.Pkg91AnnexBLegacy13.sys_label'
  depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteLegacy.Pkg91AnnexBLegacy13.sys_label

/-- info: 'SvelteLegacy.Pkg91AnnexBLegacy13.sys_user'
  depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteLegacy.Pkg91AnnexBLegacy13.sys_user

/-- info: 'SvelteLegacy.Pkg91AnnexBLegacy13.sys_once'
  depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteLegacy.Pkg91AnnexBLegacy13.sys_once

/-- info: 'SvelteLegacy.Pkg91AnnexBLegacy13.sys_reads'
  depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteLegacy.Pkg91AnnexBLegacy13.sys_reads

/-- info: 'SvelteLegacy.Pkg91AnnexBLegacy13.sys_body'
  depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteLegacy.Pkg91AnnexBLegacy13.sys_body

/-- info: 'SvelteLegacy.Pkg91AnnexBLegacy13.sys_body_none'
  depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteLegacy.Pkg91AnnexBLegacy13.sys_body_none

/-- info: 'SvelteLegacy.Pkg91AnnexBLegacy13.mem_seqW'
  depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteLegacy.Pkg91AnnexBLegacy13.mem_seqW

/-- info: 'SvelteLegacy.Pkg91AnnexBLegacy13.seqW_inv'
  depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteLegacy.Pkg91AnnexBLegacy13.seqW_inv

/-- info: 'SvelteLegacy.Pkg91AnnexBLegacy13.seqW_some'
  depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteLegacy.Pkg91AnnexBLegacy13.seqW_some

/-- info: 'SvelteLegacy.Pkg91AnnexBLegacy13.src_cases'
  depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteLegacy.Pkg91AnnexBLegacy13.src_cases

/-- info: 'SvelteLegacy.Pkg91AnnexBLegacy13.reactive_of_updated'
  depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteLegacy.Pkg91AnnexBLegacy13.reactive_of_updated

/-- info: 'SvelteLegacy.Pkg91AnnexBLegacy13.mem_regs'
  depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteLegacy.Pkg91AnnexBLegacy13.mem_regs

/-- info: 'SvelteLegacy.Pkg91AnnexBLegacy13.cb_fnStmts'
  depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteLegacy.Pkg91AnnexBLegacy13.cb_fnStmts

/-- info: 'SvelteLegacy.Pkg91AnnexBLegacy13.assigned_updated'
  depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteLegacy.Pkg91AnnexBLegacy13.assigned_updated

/-- info: 'SvelteLegacy.Pkg91AnnexBLegacy13.assignW_fst'
  depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteLegacy.Pkg91AnnexBLegacy13.assignW_fst

/-- info: 'SvelteLegacy.Pkg91AnnexBLegacy13.invalidateW_fst'
  depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteLegacy.Pkg91AnnexBLegacy13.invalidateW_fst

/-- info: 'SvelteLegacy.Pkg91AnnexBLegacy13.stmtW_tgt'
  depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteLegacy.Pkg91AnnexBLegacy13.stmtW_tgt

/-- info: 'SvelteLegacy.Pkg91AnnexBLegacy13.mem_callsW'
  depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteLegacy.Pkg91AnnexBLegacy13.mem_callsW

/-- info: 'SvelteLegacy.Pkg91AnnexBLegacy13.teSubW_fst'
  depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteLegacy.Pkg91AnnexBLegacy13.teSubW_fst

/-- info: 'SvelteLegacy.Pkg91AnnexBLegacy13.calls_target'
  depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteLegacy.Pkg91AnnexBLegacy13.calls_target

/-- info: 'SvelteLegacy.Pkg91AnnexBLegacy13.body_target'
  depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteLegacy.Pkg91AnnexBLegacy13.body_target

/-- info: 'SvelteLegacy.Pkg91AnnexBLegacy13.src_eq_raw'
  depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteLegacy.Pkg91AnnexBLegacy13.src_eq_raw

/-- info: 'SvelteLegacy.Pkg91AnnexBLegacy13.src_eq_var'
  depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteLegacy.Pkg91AnnexBLegacy13.src_eq_var

/-- info: 'SvelteLegacy.Pkg91AnnexBLegacy13.Target.raw'
  depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteLegacy.Pkg91AnnexBLegacy13.Target.raw

/-- info: 'SvelteLegacy.Pkg91AnnexBLegacy13.src_ne'
  depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteLegacy.Pkg91AnnexBLegacy13.src_ne

/-- info: 'SvelteLegacy.Pkg91AnnexBLegacy13.StmtTgt.ne'
  depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteLegacy.Pkg91AnnexBLegacy13.StmtTgt.ne

/-- info: 'SvelteLegacy.Pkg91AnnexBLegacy13.Target.dom_role'
  depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteLegacy.Pkg91AnnexBLegacy13.Target.dom_role

/-- info: 'SvelteLegacy.Pkg91AnnexBLegacy13.Target.ver_role'
  depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteLegacy.Pkg91AnnexBLegacy13.Target.ver_role

/-- info: 'SvelteLegacy.Pkg91AnnexBLegacy13.Target.prev_role'
  depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteLegacy.Pkg91AnnexBLegacy13.Target.prev_role

/-- info: 'SvelteLegacy.Pkg91AnnexBLegacy13.sig_signal'
  depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteLegacy.Pkg91AnnexBLegacy13.sig_signal

/-- info: 'SvelteLegacy.Pkg91AnnexBLegacy13.deep_signal'
  depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteLegacy.Pkg91AnnexBLegacy13.deep_signal

/-- info: 'SvelteLegacy.Pkg91AnnexBLegacy13.nestedProxy_signal'
  depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteLegacy.Pkg91AnnexBLegacy13.nestedProxy_signal

/-- info: 'SvelteLegacy.Pkg91AnnexBLegacy13.nested_signal'
  depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteLegacy.Pkg91AnnexBLegacy13.nested_signal

/-- info: 'SvelteLegacy.Pkg91AnnexBLegacy13.mem_sigT'
  depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteLegacy.Pkg91AnnexBLegacy13.mem_sigT

/-- info: 'SvelteLegacy.Pkg91AnnexBLegacy13.sigT_mem'
  depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteLegacy.Pkg91AnnexBLegacy13.sigT_mem

/-- info: 'SvelteLegacy.Pkg91AnnexBLegacy13.sigC_signal'
  depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteLegacy.Pkg91AnnexBLegacy13.sigC_signal

/-- info: 'SvelteLegacy.Pkg91AnnexBLegacy13.sigT_signal'
  depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteLegacy.Pkg91AnnexBLegacy13.sigT_signal

/-- info: 'SvelteLegacy.Pkg91AnnexBLegacy13.cbReads_signal'
  depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteLegacy.Pkg91AnnexBLegacy13.cbReads_signal

/-- info: 'SvelteLegacy.Pkg91AnnexBLegacy13.mem_updateSignals'
  depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteLegacy.Pkg91AnnexBLegacy13.mem_updateSignals

/-- info: 'SvelteLegacy.Pkg91AnnexBLegacy13.updateSignals_signal'
  depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteLegacy.Pkg91AnnexBLegacy13.updateSignals_signal

/-- info: 'SvelteLegacy.Pkg91AnnexBLegacy13.reads_signal'
  depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteLegacy.Pkg91AnnexBLegacy13.reads_signal

/-- info: 'SvelteLegacy.Pkg91AnnexBLegacy13.evalE_congr'
  depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteLegacy.Pkg91AnnexBLegacy13.evalE_congr

/-- info: 'SvelteLegacy.Pkg91AnnexBLegacy13.valOf_congr'
  depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteLegacy.Pkg91AnnexBLegacy13.valOf_congr

/-- info: 'SvelteLegacy.Pkg91AnnexBLegacy13.tags_keep'
  depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteLegacy.Pkg91AnnexBLegacy13.tags_keep

/-- info: 'SvelteLegacy.Pkg91AnnexBLegacy13.tags_log'
  depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteLegacy.Pkg91AnnexBLegacy13.tags_log

/-- info: 'SvelteLegacy.Pkg91AnnexBLegacy13.tags_seq_keep'
  depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteLegacy.Pkg91AnnexBLegacy13.tags_seq_keep

/-- info: 'SvelteLegacy.Pkg91AnnexBLegacy13.seqW_append'
  depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteLegacy.Pkg91AnnexBLegacy13.seqW_append

/-- info: 'SvelteLegacy.Pkg91AnnexBLegacy13.tags_calls'
  depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteLegacy.Pkg91AnnexBLegacy13.tags_calls

/-- info: 'SvelteLegacy.Pkg91AnnexBLegacy13.Target.not_log'
  depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteLegacy.Pkg91AnnexBLegacy13.Target.not_log

/-- info: 'SvelteLegacy.Pkg91AnnexBLegacy13.body_tags'
  depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteLegacy.Pkg91AnnexBLegacy13.body_tags

/-- info: 'SvelteLegacy.Pkg91AnnexBLegacy13.mem_derLabs'
  depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteLegacy.Pkg91AnnexBLegacy13.mem_derLabs

/-- info: 'SvelteLegacy.Pkg91AnnexBLegacy13.der_tgt'
  depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteLegacy.Pkg91AnnexBLegacy13.der_tgt

/-- info: 'SvelteLegacy.Pkg91AnnexBLegacy13.mem_derGo'
  depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteLegacy.Pkg91AnnexBLegacy13.mem_derGo

/-- info: 'SvelteLegacy.Pkg91AnnexBLegacy13.derGo_nil'
  depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteLegacy.Pkg91AnnexBLegacy13.derGo_nil

/-- info: 'SvelteLegacy.Pkg91AnnexBLegacy13.mem_derReads'
  depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteLegacy.Pkg91AnnexBLegacy13.mem_derReads

/-- info: 'SvelteLegacy.Pkg91AnnexBLegacy13.derReads_shape'
  depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteLegacy.Pkg91AnnexBLegacy13.derReads_shape

/-- info: 'SvelteLegacy.Pkg91AnnexBLegacy13.mem_total'
  depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteLegacy.Pkg91AnnexBLegacy13.mem_total

/-- info: 'SvelteLegacy.Pkg91AnnexBLegacy13.total_eq'
  depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteLegacy.Pkg91AnnexBLegacy13.total_eq

/-- info: 'SvelteLegacy.Pkg91AnnexBLegacy13.changed_total'
  depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteLegacy.Pkg91AnnexBLegacy13.changed_total

/-- info: 'SvelteLegacy.Pkg91AnnexBLegacy13.DerTgt.ne'
  depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteLegacy.Pkg91AnnexBLegacy13.DerTgt.ne

/-- info: 'SvelteLegacy.Pkg91AnnexBLegacy13.mem_bodyT'
  depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteLegacy.Pkg91AnnexBLegacy13.mem_bodyT

/-- info: 'SvelteLegacy.Pkg91AnnexBLegacy13.bodyT_some'
  depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteLegacy.Pkg91AnnexBLegacy13.bodyT_some

/-- info: 'SvelteLegacy.Pkg91AnnexBLegacy13.total_keep'
  depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteLegacy.Pkg91AnnexBLegacy13.total_keep

/-- info: 'SvelteLegacy.Pkg91AnnexBLegacy13.bodyT_keep'
  depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteLegacy.Pkg91AnnexBLegacy13.bodyT_keep

/-- info: 'SvelteLegacy.Pkg91AnnexBLegacy13.bodyT_tags'
  depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteLegacy.Pkg91AnnexBLegacy13.bodyT_tags

/-- info: 'SvelteLegacy.Pkg91AnnexBLegacy13.mounted_reach'
  depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteLegacy.Pkg91AnnexBLegacy13.mounted_reach

/-- info: 'SvelteLegacy.Pkg91AnnexBLegacy13.event_reach'
  depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteLegacy.Pkg91AnnexBLegacy13.event_reach

/-- info: 'SvelteLegacy.Pkg91AnnexBLegacy13.flush_reach'
  depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteLegacy.Pkg91AnnexBLegacy13.flush_reach

/-- info: 'SvelteLegacy.Pkg91AnnexBLegacy13.Settled.clean'
  depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteLegacy.Pkg91AnnexBLegacy13.Settled.clean

/-- info: 'SvelteLegacy.Pkg91AnnexBLegacy13.at_which'
  depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteLegacy.Pkg91AnnexBLegacy13.at_which

/-- info: 'SvelteLegacy.Pkg91AnnexBLegacy13.at_script'
  depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteLegacy.Pkg91AnnexBLegacy13.at_script

/-- info: 'SvelteLegacy.Pkg91AnnexBLegacy13.at_tmpl'
  depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteLegacy.Pkg91AnnexBLegacy13.at_tmpl

/-- info: 'SvelteLegacy.Pkg91AnnexBLegacy13.At.lt'
  depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteLegacy.Pkg91AnnexBLegacy13.At.lt

/-- info: 'SvelteLegacy.Pkg91AnnexBLegacy13.At.once'
  depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteLegacy.Pkg91AnnexBLegacy13.At.once

/-- info: 'SvelteLegacy.Pkg91AnnexBLegacy13.At.user'
  depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteLegacy.Pkg91AnnexBLegacy13.At.user

/-- info: 'SvelteLegacy.Pkg91AnnexBLegacy13.At.ids'
  depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteLegacy.Pkg91AnnexBLegacy13.At.ids

/-- info: 'SvelteLegacy.Pkg91AnnexBLegacy13.At.unique'
  depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteLegacy.Pkg91AnnexBLegacy13.At.unique

/-- info: 'SvelteLegacy.Pkg91AnnexBLegacy13.At.after_script'
  depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteLegacy.Pkg91AnnexBLegacy13.At.after_script

/-- info: 'SvelteLegacy.Pkg91AnnexBLegacy13.Which.rank'
  does not depend on any axioms -/
#guard_msgs (whitespace := lax) in #print axioms SvelteLegacy.Pkg91AnnexBLegacy13.Which.rank

/-- info: 'SvelteLegacy.Pkg91AnnexBLegacy13.Which.ne_script'
  depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteLegacy.Pkg91AnnexBLegacy13.Which.ne_script

/-- info: 'SvelteLegacy.Pkg91AnnexBLegacy13.path_tags'
  depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteLegacy.Pkg91AnnexBLegacy13.path_tags

/-- info: 'SvelteLegacy.Pkg91AnnexBLegacy13.At.tags'
  depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteLegacy.Pkg91AnnexBLegacy13.At.tags

/-- info: 'SvelteLegacy.Pkg91AnnexBLegacy13.mem_entryTags'
  depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteLegacy.Pkg91AnnexBLegacy13.mem_entryTags

/-- info: 'SvelteLegacy.Pkg91AnnexBLegacy13.mem_labTags'
  depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteLegacy.Pkg91AnnexBLegacy13.mem_labTags

/-- info: 'SvelteLegacy.Pkg91AnnexBLegacy13.path_calls'
  depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteLegacy.Pkg91AnnexBLegacy13.path_calls

/-- info: 'SvelteLegacy.Pkg91AnnexBLegacy13.path_noCalls'
  depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteLegacy.Pkg91AnnexBLegacy13.path_noCalls

/-- info: 'SvelteLegacy.Pkg91AnnexBLegacy13.ev_target0'
  depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteLegacy.Pkg91AnnexBLegacy13.ev_target0

/-- info: 'SvelteLegacy.Pkg91AnnexBLegacy13.ev_target'
  depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteLegacy.Pkg91AnnexBLegacy13.ev_target

/-- info: 'SvelteLegacy.Pkg91AnnexBLegacy13.event_tags'
  depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteLegacy.Pkg91AnnexBLegacy13.event_tags

/-- info: 'SvelteLegacy.Pkg91AnnexBLegacy13.Calls.of_event'
  depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteLegacy.Pkg91AnnexBLegacy13.Calls.of_event

/-- info: 'SvelteLegacy.Pkg91AnnexBLegacy13.NoCalls.of_event'
  depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteLegacy.Pkg91AnnexBLegacy13.NoCalls.of_event

/-- info: 'SvelteLegacy.Pkg91AnnexBLegacy13.recorded_or_stale'
  depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteLegacy.Pkg91AnnexBLegacy13.recorded_or_stale

/-- info: 'SvelteLegacy.Pkg91AnnexBLegacy13.change_dirties'
  depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteLegacy.Pkg91AnnexBLegacy13.change_dirties

/-- info: 'SvelteLegacy.Pkg91AnnexBLegacy13.stale_calls'
  depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteLegacy.Pkg91AnnexBLegacy13.stale_calls

/-- info: 'SvelteLegacy.Pkg91AnnexBLegacy13.StateVar.src'
  depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteLegacy.Pkg91AnnexBLegacy13.StateVar.src

/-- info: 'SvelteLegacy.Pkg91AnnexBLegacy13.script_creates'
  depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteLegacy.Pkg91AnnexBLegacy13.script_creates

/-- info: 'SvelteLegacy.Pkg91AnnexBLegacy13.state_exists'
  depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteLegacy.Pkg91AnnexBLegacy13.state_exists

/-- info: 'SvelteLegacy.Pkg91AnnexBLegacy13.teSubW_creates'
  depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteLegacy.Pkg91AnnexBLegacy13.teSubW_creates

/-- info: 'SvelteLegacy.Pkg91AnnexBLegacy13.sub_creator'
  depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteLegacy.Pkg91AnnexBLegacy13.sub_creator

/-- info: 'SvelteLegacy.Pkg91AnnexBLegacy13.sub_exists'
  depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteLegacy.Pkg91AnnexBLegacy13.sub_exists

/-- info: 'SvelteLegacy.Pkg91AnnexBLegacy13.scoped_declares'
  depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteLegacy.Pkg91AnnexBLegacy13.scoped_declares

/-- info: 'SvelteLegacy.Pkg91AnnexBLegacy13.raw_unassigned'
  depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteLegacy.Pkg91AnnexBLegacy13.raw_unassigned

/-- info: 'SvelteLegacy.Pkg91AnnexBLegacy13.src_eq_prop'
  depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteLegacy.Pkg91AnnexBLegacy13.src_eq_prop

/-- info: 'SvelteLegacy.Pkg91AnnexBLegacy13.StmtTgt.updated'
  depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteLegacy.Pkg91AnnexBLegacy13.StmtTgt.updated

/-- info: 'SvelteLegacy.Pkg91AnnexBLegacy13.body_prop'
  depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteLegacy.Pkg91AnnexBLegacy13.body_prop

/-- info: 'SvelteLegacy.Pkg91AnnexBLegacy13.script_not_prop'
  depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteLegacy.Pkg91AnnexBLegacy13.script_not_prop

/-- info: 'SvelteLegacy.Pkg91AnnexBLegacy13.priv_private'
  depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteLegacy.Pkg91AnnexBLegacy13.priv_private

/-- info: 'SvelteLegacy.Pkg91AnnexBLegacy13.settled_agrees'
  depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteLegacy.Pkg91AnnexBLegacy13.settled_agrees

/-- info: 'SvelteLegacy.Pkg91AnnexBLegacy13.Which.kind_cases'
  depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteLegacy.Pkg91AnnexBLegacy13.Which.kind_cases

/-- info: 'SvelteLegacy.Pkg91AnnexBLegacy13.evalT_congr'
  depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteLegacy.Pkg91AnnexBLegacy13.evalT_congr

/-- info: 'SvelteLegacy.Pkg91AnnexBLegacy13.agrees_var'
  depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteLegacy.Pkg91AnnexBLegacy13.agrees_var

/-- info: 'SvelteLegacy.Pkg91AnnexBLegacy13.template_current'
  depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteLegacy.Pkg91AnnexBLegacy13.template_current

/-- info: 'SvelteLegacy.Pkg91AnnexBLegacy13.which_reads'
  depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteLegacy.Pkg91AnnexBLegacy13.which_reads

/-- info: 'SvelteLegacy.Pkg91AnnexBLegacy13.update_signals'
  depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteLegacy.Pkg91AnnexBLegacy13.update_signals

/-- info: 'SvelteLegacy.Pkg91AnnexBLegacy13.update_signals_dirty'
  depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteLegacy.Pkg91AnnexBLegacy13.update_signals_dirty

/-- info: 'SvelteLegacy.Pkg91AnnexBLegacy13.update_signals_imports'
  depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteLegacy.Pkg91AnnexBLegacy13.update_signals_imports

/-- info: 'SvelteLegacy.Pkg91AnnexBLegacy13.propsChanged_false'
  depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteLegacy.Pkg91AnnexBLegacy13.propsChanged_false

/-- info: 'SvelteLegacy.Pkg91AnnexBLegacy13.update_signals_version'
  depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteLegacy.Pkg91AnnexBLegacy13.update_signals_version

/-- info: 'SvelteLegacy.Pkg91AnnexBLegacy13.triggers_state'
  depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteLegacy.Pkg91AnnexBLegacy13.triggers_state

/-- info: 'SvelteLegacy.Pkg91AnnexBLegacy13.event_env'
  depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteLegacy.Pkg91AnnexBLegacy13.event_env

/-- info: 'SvelteLegacy.Pkg91AnnexBLegacy13.triggers_state_value'
  depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteLegacy.Pkg91AnnexBLegacy13.triggers_state_value

/-- info: 'SvelteLegacy.Pkg91AnnexBLegacy13.par_kids'
  depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteLegacy.Pkg91AnnexBLegacy13.par_kids

/-- info: 'SvelteLegacy.Pkg91AnnexBLegacy13.roots_ids'
  depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteLegacy.Pkg91AnnexBLegacy13.roots_ids

/-- info: 'SvelteLegacy.Pkg91AnnexBLegacy13.kids_ne'
  depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteLegacy.Pkg91AnnexBLegacy13.kids_ne

/-- info: 'SvelteLegacy.Pkg91AnnexBLegacy13.flat_par'
  depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteLegacy.Pkg91AnnexBLegacy13.flat_par

/-- info: 'SvelteLegacy.Pkg91AnnexBLegacy13.child_entry'
  depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteLegacy.Pkg91AnnexBLegacy13.child_entry

/-- info: 'SvelteLegacy.Pkg91AnnexBLegacy13.triggers_getter'
  depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteLegacy.Pkg91AnnexBLegacy13.triggers_getter

/-- info: 'SvelteLegacy.Pkg91AnnexBLegacy13.triggers_prop'
  depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteLegacy.Pkg91AnnexBLegacy13.triggers_prop

/-- info: 'SvelteLegacy.Pkg91AnnexBLegacy13.inTemplate_attr'
  depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteLegacy.Pkg91AnnexBLegacy13.inTemplate_attr

/-- info: 'SvelteLegacy.Pkg91AnnexBLegacy13.event_raw'
  depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteLegacy.Pkg91AnnexBLegacy13.event_raw

/-- info: 'SvelteLegacy.Pkg91AnnexBLegacy13.triggers_prop_value'
  depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteLegacy.Pkg91AnnexBLegacy13.triggers_prop_value

/-- info: 'SvelteLegacy.Pkg91AnnexBLegacy13.not_state_raw'
  depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteLegacy.Pkg91AnnexBLegacy13.not_state_raw

/-- info: 'SvelteLegacy.Pkg91AnnexBLegacy13.triggers_not'
  depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteLegacy.Pkg91AnnexBLegacy13.triggers_not

/-- info: 'SvelteLegacy.Pkg91AnnexBLegacy13.triggers_cause'
  depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteLegacy.Pkg91AnnexBLegacy13.triggers_cause

/-- info: 'SvelteLegacy.Pkg91AnnexBLegacy13.store_after'
  depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteLegacy.Pkg91AnnexBLegacy13.store_after

/-- info: 'SvelteLegacy.Pkg91AnnexBLegacy13.sub_recorded'
  depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteLegacy.Pkg91AnnexBLegacy13.sub_recorded

/-- info: 'SvelteLegacy.Pkg91AnnexBLegacy13.stores_changed'
  depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteLegacy.Pkg91AnnexBLegacy13.stores_changed

/-- info: 'SvelteLegacy.Pkg91AnnexBLegacy13.store_before'
  depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteLegacy.Pkg91AnnexBLegacy13.store_before

/-- info: 'SvelteLegacy.Pkg91AnnexBLegacy13.store_before_runs'
  depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteLegacy.Pkg91AnnexBLegacy13.store_before_runs

/-- info: 'SvelteLegacy.Pkg91AnnexBLegacy13.mem_seqW_inv'
  depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteLegacy.Pkg91AnnexBLegacy13.mem_seqW_inv

/-- info: 'SvelteLegacy.Pkg91AnnexBLegacy13.silent_calls'
  depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteLegacy.Pkg91AnnexBLegacy13.silent_calls

/-- info: 'SvelteLegacy.Pkg91AnnexBLegacy13.silent_target0'
  depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteLegacy.Pkg91AnnexBLegacy13.silent_target0

/-- info: 'SvelteLegacy.Pkg91AnnexBLegacy13.silent_target'
  depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteLegacy.Pkg91AnnexBLegacy13.silent_target

/-- info: 'SvelteLegacy.Pkg91AnnexBLegacy13.der_quiet'
  depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteLegacy.Pkg91AnnexBLegacy13.der_quiet

/-- info: 'SvelteLegacy.Pkg91AnnexBLegacy13.path_effect'
  depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteLegacy.Pkg91AnnexBLegacy13.path_effect

/-- info: 'SvelteLegacy.Pkg91AnnexBLegacy13.silent_no_run'
  depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteLegacy.Pkg91AnnexBLegacy13.silent_no_run

/-- info: 'SvelteLegacy.Pkg91AnnexBLegacy13.store_before_not'
  depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteLegacy.Pkg91AnnexBLegacy13.store_before_not

/-- info: 'SvelteLegacy.Pkg91AnnexBLegacy13.subW_keeps'
  depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteLegacy.Pkg91AnnexBLegacy13.subW_keeps

/-- info: 'SvelteLegacy.Pkg91AnnexBLegacy13.keep_of'
  does not depend on any axioms -/
#guard_msgs (whitespace := lax) in #print axioms SvelteLegacy.Pkg91AnnexBLegacy13.keep_of

/-- info: 'SvelteLegacy.Pkg91AnnexBLegacy13.stmtW_no_sub'
  depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteLegacy.Pkg91AnnexBLegacy13.stmtW_no_sub

/-- info: 'SvelteLegacy.Pkg91AnnexBLegacy13.calls_no_sub'
  depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteLegacy.Pkg91AnnexBLegacy13.calls_no_sub

/-- info: 'SvelteLegacy.Pkg91AnnexBLegacy13.store_template_only'
  depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteLegacy.Pkg91AnnexBLegacy13.store_template_only

/-- info: 'SvelteLegacy.Pkg91AnnexBLegacy13.store_after_rerun'
  depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteLegacy.Pkg91AnnexBLegacy13.store_after_rerun

/-- info: 'SvelteLegacy.Pkg91AnnexBLegacy13.self_write'
  depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteLegacy.Pkg91AnnexBLegacy13.self_write

/-- info: 'SvelteLegacy.Pkg91AnnexBLegacy13.count_flatMap_le'
  depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteLegacy.Pkg91AnnexBLegacy13.count_flatMap_le

/-- info: 'SvelteLegacy.Pkg91AnnexBLegacy13.count_cbTags'
  depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteLegacy.Pkg91AnnexBLegacy13.count_cbTags

/-- info: 'SvelteLegacy.Pkg91AnnexBLegacy13.two_runs'
  depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteLegacy.Pkg91AnnexBLegacy13.two_runs

/-- info: 'SvelteLegacy.Pkg91AnnexBLegacy13.silent_rerun'
  depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteLegacy.Pkg91AnnexBLegacy13.silent_rerun

/-- info: 'SvelteLegacy.Pkg91AnnexBLegacy13.calls_le_runs'
  depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteLegacy.Pkg91AnnexBLegacy13.calls_le_runs

/-- info: 'SvelteLegacy.Pkg91AnnexBLegacy13.self_write_once'
  depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteLegacy.Pkg91AnnexBLegacy13.self_write_once

/-- info: 'SvelteLegacy.Pkg91AnnexBLegacy13.self_write_before_twice'
  depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteLegacy.Pkg91AnnexBLegacy13.self_write_before_twice

/-- info: 'SvelteLegacy.Pkg91AnnexBLegacy13.self_write_after'
  depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteLegacy.Pkg91AnnexBLegacy13.self_write_after

/-- info: 'SvelteLegacy.Pkg91AnnexBLegacy13.server_regs'
  depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteLegacy.Pkg91AnnexBLegacy13.server_regs

/-- info: 'SvelteLegacy.Pkg91AnnexBLegacy13.server_none'
  depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteLegacy.Pkg91AnnexBLegacy13.server_none

/-- info: 'SvelteLegacy.Pkg91AnnexBLegacy13.states_reach'
  depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteLegacy.Pkg91AnnexBLegacy13.states_reach

/-- info: 'SvelteLegacy.Pkg91AnnexBLegacy13.jsSet_val'
  depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteLegacy.Pkg91AnnexBLegacy13.jsSet_val

/-- info: 'SvelteLegacy.Pkg91AnnexBLegacy13.jsSet_same'
  depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteLegacy.Pkg91AnnexBLegacy13.jsSet_same

/-- info: 'SvelteLegacy.Pkg91AnnexBLegacy13.jsSet_obj'
  depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteLegacy.Pkg91AnnexBLegacy13.jsSet_obj

/-- info: 'SvelteLegacy.Pkg91AnnexBLegacy13.setCell_val'
  depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteLegacy.Pkg91AnnexBLegacy13.setCell_val

/-- info: 'SvelteLegacy.Pkg91AnnexBLegacy13.changed_seqW'
  depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteLegacy.Pkg91AnnexBLegacy13.changed_seqW

/-- info: 'SvelteLegacy.Pkg91AnnexBLegacy13.mutate_changes'
  depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteLegacy.Pkg91AnnexBLegacy13.mutate_changes

/-- info: 'SvelteLegacy.Pkg91AnnexBLegacy13.mut_not_raw'
  depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteLegacy.Pkg91AnnexBLegacy13.mut_not_raw

/-- info: 'SvelteLegacy.Pkg91AnnexBLegacy13.mutation_runs'
  depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteLegacy.Pkg91AnnexBLegacy13.mutation_runs

/-- info: 'SvelteLegacy.Pkg91AnnexBLegacy13.par_script'
  depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteLegacy.Pkg91AnnexBLegacy13.par_script

/-- info: 'SvelteLegacy.Pkg91AnnexBLegacy13.argsAt_some'
  depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteLegacy.Pkg91AnnexBLegacy13.argsAt_some

/-- info: 'SvelteLegacy.Pkg91AnnexBLegacy13.propVals_some'
  depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteLegacy.Pkg91AnnexBLegacy13.propVals_some

/-- info: 'SvelteLegacy.Pkg91AnnexBLegacy13.verW_prev'
  depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteLegacy.Pkg91AnnexBLegacy13.verW_prev

/-- info: 'SvelteLegacy.Pkg91AnnexBLegacy13.derArgs_mem'
  depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteLegacy.Pkg91AnnexBLegacy13.derArgs_mem

/-- info: 'SvelteLegacy.Pkg91AnnexBLegacy13.derReads_mem'
  depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteLegacy.Pkg91AnnexBLegacy13.derReads_mem

/-- info: 'SvelteLegacy.Pkg91AnnexBLegacy13.bodyL_loc'
  depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteLegacy.Pkg91AnnexBLegacy13.bodyL_loc

/-- info: 'SvelteLegacy.Pkg91AnnexBLegacy13.entry_eq'
  depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteLegacy.Pkg91AnnexBLegacy13.entry_eq

/-- info: 'SvelteLegacy.Pkg91AnnexBLegacy13.loc_unique'
  depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteLegacy.Pkg91AnnexBLegacy13.loc_unique

/-- info: 'SvelteLegacy.Pkg91AnnexBLegacy13.par_before'
  depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteLegacy.Pkg91AnnexBLegacy13.par_before

/-- info: 'SvelteLegacy.Pkg91AnnexBLegacy13.inPre_prop'
  depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteLegacy.Pkg91AnnexBLegacy13.inPre_prop

/-- info: 'SvelteLegacy.Pkg91AnnexBLegacy13.derLabs_split'
  depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteLegacy.Pkg91AnnexBLegacy13.derLabs_split

/-- info: 'SvelteLegacy.Pkg91AnnexBLegacy13.derGo_append'
  depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteLegacy.Pkg91AnnexBLegacy13.derGo_append

/-- info: 'SvelteLegacy.Pkg91AnnexBLegacy13.Cur.keep'
  depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteLegacy.Pkg91AnnexBLegacy13.Cur.keep

/-- info: 'SvelteLegacy.Pkg91AnnexBLegacy13.own_refs'
  depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteLegacy.Pkg91AnnexBLegacy13.own_refs

/-- info: 'SvelteLegacy.Pkg91AnnexBLegacy13.Cur.self'
  depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteLegacy.Pkg91AnnexBLegacy13.Cur.self

/-- info: 'SvelteLegacy.Pkg91AnnexBLegacy13.Cur.done'
  depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteLegacy.Pkg91AnnexBLegacy13.Cur.done

/-- info: 'SvelteLegacy.Pkg91AnnexBLegacy13.derGo_refs'
  depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteLegacy.Pkg91AnnexBLegacy13.derGo_refs

/-- info: 'SvelteLegacy.Pkg91AnnexBLegacy13.derGo_loc'
  depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteLegacy.Pkg91AnnexBLegacy13.derGo_loc

/-- info: 'SvelteLegacy.Pkg91AnnexBLegacy13.Cur.total'
  depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteLegacy.Pkg91AnnexBLegacy13.Cur.total

/-- info: 'SvelteLegacy.Pkg91AnnexBLegacy13.cur_reach'
  depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteLegacy.Pkg91AnnexBLegacy13.cur_reach

/-- info: 'SvelteLegacy.Pkg91AnnexBLegacy13.der_lab'
  depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteLegacy.Pkg91AnnexBLegacy13.der_lab

/-- info: 'SvelteLegacy.Pkg91AnnexBLegacy13.prop_current'
  depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteLegacy.Pkg91AnnexBLegacy13.prop_current

/-- info: 'SvelteLegacy.Pkg91AnnexBLegacy13.prev_current'
  depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteLegacy.Pkg91AnnexBLegacy13.prev_current

/-- info: 'SvelteLegacy.Pkg91AnnexBLegacy13.Mono.trans'
  depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteLegacy.Pkg91AnnexBLegacy13.Mono.trans

/-- info: 'SvelteLegacy.Pkg91AnnexBLegacy13.VerStep.trans'
  depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteLegacy.Pkg91AnnexBLegacy13.VerStep.trans

/-- info: 'SvelteLegacy.Pkg91AnnexBLegacy13.VerStep.keep'
  does not depend on any axioms -/
#guard_msgs (whitespace := lax) in #print axioms SvelteLegacy.Pkg91AnnexBLegacy13.VerStep.keep

/-- info: 'SvelteLegacy.Pkg91AnnexBLegacy13.der_ver'
  depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteLegacy.Pkg91AnnexBLegacy13.der_ver

/-- info: 'SvelteLegacy.Pkg91AnnexBLegacy13.derGo_ver'
  depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteLegacy.Pkg91AnnexBLegacy13.derGo_ver

/-- info: 'SvelteLegacy.Pkg91AnnexBLegacy13.total_ver'
  depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteLegacy.Pkg91AnnexBLegacy13.total_ver

/-- info: 'SvelteLegacy.Pkg91AnnexBLegacy13.run_ver'
  depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteLegacy.Pkg91AnnexBLegacy13.run_ver

/-- info: 'SvelteLegacy.Pkg91AnnexBLegacy13.ev_ver'
  depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteLegacy.Pkg91AnnexBLegacy13.ev_ver

/-- info: 'SvelteLegacy.Pkg91AnnexBLegacy13.ver_exists'
  depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteLegacy.Pkg91AnnexBLegacy13.ver_exists

/-- info: 'SvelteLegacy.Pkg91AnnexBLegacy13.path_ver'
  depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteLegacy.Pkg91AnnexBLegacy13.path_ver

/-- info: 'SvelteLegacy.Pkg91AnnexBLegacy13.immutable_new'
  depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteLegacy.Pkg91AnnexBLegacy13.immutable_new

/-- info: 'SvelteLegacy.Pkg91AnnexBLegacy13.immutable_reads'
  depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteLegacy.Pkg91AnnexBLegacy13.immutable_reads

/-- info: 'SvelteLegacy.Pkg91AnnexBLegacy13.mut_keeps'
  depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteLegacy.Pkg91AnnexBLegacy13.mut_keeps

/-- info: 'SvelteLegacy.Pkg91AnnexBLegacy13.der_unchanged'
  depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteLegacy.Pkg91AnnexBLegacy13.der_unchanged

/-- info: 'SvelteLegacy.Pkg91AnnexBLegacy13.immutable_same'
  depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteLegacy.Pkg91AnnexBLegacy13.immutable_same

/-- info: 'SvelteLegacy.Pkg91AnnexBLegacy13.immutable_mutation'
  depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteLegacy.Pkg91AnnexBLegacy13.immutable_mutation

/-- info: 'SvelteLegacy.Pkg91AnnexBLegacy13.Dyn.mkComp_ok'
  depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteLegacy.Pkg91AnnexBLegacy13.Dyn.mkComp_ok

/-- info: 'SvelteLegacy.Pkg91AnnexBLegacy13.Dyn.mkBlock_ok'
  depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteLegacy.Pkg91AnnexBLegacy13.Dyn.mkBlock_ok

/-- info: 'SvelteLegacy.Pkg91AnnexBLegacy13.Dyn.slot_current'
  depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteLegacy.Pkg91AnnexBLegacy13.Dyn.slot_current

/-- info: 'SvelteLegacy.Pkg91AnnexBLegacy13.Dyn.mkView_current'
  depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteLegacy.Pkg91AnnexBLegacy13.Dyn.mkView_current

/-- info: 'SvelteLegacy.Pkg91AnnexBLegacy13.Dyn.mkInst_ok'
  depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteLegacy.Pkg91AnnexBLegacy13.Dyn.mkInst_ok

/-- info: 'SvelteLegacy.Pkg91AnnexBLegacy13.Dyn.upComp_current'
  depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteLegacy.Pkg91AnnexBLegacy13.Dyn.upComp_current

/-- info: 'SvelteLegacy.Pkg91AnnexBLegacy13.Dyn.next_current'
  depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteLegacy.Pkg91AnnexBLegacy13.Dyn.next_current

/-- info: 'SvelteLegacy.Pkg91AnnexBLegacy13.Dyn.upView_current'
  depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteLegacy.Pkg91AnnexBLegacy13.Dyn.upView_current

/-- info: 'SvelteLegacy.Pkg91AnnexBLegacy13.Dyn.upInst_ok'
  depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteLegacy.Pkg91AnnexBLegacy13.Dyn.upInst_ok

/-- info: 'SvelteLegacy.Pkg91AnnexBLegacy13.Dyn.run_current'
  depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteLegacy.Pkg91AnnexBLegacy13.Dyn.run_current

/-- info: 'SvelteLegacy.Pkg91AnnexBLegacy13.Dyn.dyn_current'
  depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteLegacy.Pkg91AnnexBLegacy13.Dyn.dyn_current

/-- info: 'SvelteLegacy.Pkg91AnnexBLegacy13.Dyn.toBool_false_iff'
  depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteLegacy.Pkg91AnnexBLegacy13.Dyn.toBool_false_iff

/-- info: 'SvelteLegacy.Pkg91AnnexBLegacy13.Dyn.ssr_falsy'
  depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteLegacy.Pkg91AnnexBLegacy13.Dyn.ssr_falsy

/-- info: 'SvelteLegacy.Pkg91AnnexBLegacy13.Dyn.dyn_as_component'
  depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteLegacy.Pkg91AnnexBLegacy13.Dyn.dyn_as_component

/-- info: 'SvelteLegacy.Pkg91AnnexBLegacy13.Dyn.mkView_html'
  depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteLegacy.Pkg91AnnexBLegacy13.Dyn.mkView_html

/-- info: 'SvelteLegacy.Pkg91AnnexBLegacy13.Dyn.ssrInst_eq'
  depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteLegacy.Pkg91AnnexBLegacy13.Dyn.ssrInst_eq

/-- info: 'SvelteLegacy.Pkg91AnnexBLegacy13.Dyn.ssr_eq_mount'
  depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteLegacy.Pkg91AnnexBLegacy13.Dyn.ssr_eq_mount

/-- info: 'SvelteLegacy.Pkg91AnnexBLegacy13.Dyn.legacy_static'
  depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteLegacy.Pkg91AnnexBLegacy13.Dyn.legacy_static

/-- info: 'SvelteLegacy.Pkg91AnnexBLegacy13.Dyn.static_instantiated'
  depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteLegacy.Pkg91AnnexBLegacy13.Dyn.static_instantiated

/-- info: 'SvelteLegacy.Pkg91AnnexBLegacy13.Dyn.slotVal_block'
  depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteLegacy.Pkg91AnnexBLegacy13.Dyn.slotVal_block

/-- info: 'SvelteLegacy.Pkg91AnnexBLegacy13.Dyn.upComp_keeps'
  depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteLegacy.Pkg91AnnexBLegacy13.Dyn.upComp_keeps

/-- info: 'SvelteLegacy.Pkg91AnnexBLegacy13.Dyn.upView_keeps'
  depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteLegacy.Pkg91AnnexBLegacy13.Dyn.upView_keeps

/-- info: 'SvelteLegacy.Pkg91AnnexBLegacy13.Dyn.upInst_keeps'
  depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteLegacy.Pkg91AnnexBLegacy13.Dyn.upInst_keeps

/-- info: 'SvelteLegacy.Pkg91AnnexBLegacy13.Dyn.step_keeps'
  depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteLegacy.Pkg91AnnexBLegacy13.Dyn.step_keeps

/-- info: 'SvelteLegacy.Pkg91AnnexBLegacy13.Dyn.Fixed.trans'
  depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteLegacy.Pkg91AnnexBLegacy13.Dyn.Fixed.trans

/-- info: 'SvelteLegacy.Pkg91AnnexBLegacy13.Dyn.Current.fixed'
  depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteLegacy.Pkg91AnnexBLegacy13.Dyn.Current.fixed

/-- info: 'SvelteLegacy.Pkg91AnnexBLegacy13.Dyn.Keeps.fixed'
  depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteLegacy.Pkg91AnnexBLegacy13.Dyn.Keeps.fixed

/-- info: 'SvelteLegacy.Pkg91AnnexBLegacy13.Dyn.steps_run'
  depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteLegacy.Pkg91AnnexBLegacy13.Dyn.steps_run

/-- info: 'SvelteLegacy.Pkg91AnnexBLegacy13.Dyn.static_never_replaced'
  depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteLegacy.Pkg91AnnexBLegacy13.Dyn.static_never_replaced

/-- info: 'SvelteLegacy.Pkg91AnnexBLegacy13.Dyn.static_first'
  depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteLegacy.Pkg91AnnexBLegacy13.Dyn.static_first

/-- info: 'SvelteLegacy.Pkg91AnnexBLegacy13.Dyn.compAt_noSelf'
  depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteLegacy.Pkg91AnnexBLegacy13.Dyn.compAt_noSelf

/-- info: 'SvelteLegacy.Pkg91AnnexBLegacy13.Dyn.isDynamic_tpl'
  does not depend on any axioms -/
#guard_msgs (whitespace := lax) in #print axioms SvelteLegacy.Pkg91AnnexBLegacy13.Dyn.isDynamic_tpl

/-- info: 'SvelteLegacy.Pkg91AnnexBLegacy13.Dyn.mkView_noSelf'
  depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteLegacy.Pkg91AnnexBLegacy13.Dyn.mkView_noSelf

/-- info: 'SvelteLegacy.Pkg91AnnexBLegacy13.Dyn.upView_noSelf'
  depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteLegacy.Pkg91AnnexBLegacy13.Dyn.upView_noSelf

/-- info: 'SvelteLegacy.Pkg91AnnexBLegacy13.Dyn.ssrTpl_noSelf'
  depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteLegacy.Pkg91AnnexBLegacy13.Dyn.ssrTpl_noSelf

/-- info: 'SvelteLegacy.Pkg91AnnexBLegacy13.Dyn.mkInst_noSelf'
  depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteLegacy.Pkg91AnnexBLegacy13.Dyn.mkInst_noSelf

/-- info: 'SvelteLegacy.Pkg91AnnexBLegacy13.Dyn.upInst_noSelf'
  depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteLegacy.Pkg91AnnexBLegacy13.Dyn.upInst_noSelf

/-- info: 'SvelteLegacy.Pkg91AnnexBLegacy13.Dyn.ssrInst_noSelf'
  depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteLegacy.Pkg91AnnexBLegacy13.Dyn.ssrInst_noSelf

/-- info: 'SvelteLegacy.Pkg91AnnexBLegacy13.Dyn.noSelf_no_self'
  depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteLegacy.Pkg91AnnexBLegacy13.Dyn.noSelf_no_self

/-- info: 'SvelteLegacy.Pkg91AnnexBLegacy13.Dyn.self_eq_component'
  depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteLegacy.Pkg91AnnexBLegacy13.Dyn.self_eq_component

/-- info: 'SvelteLegacy.Pkg91AnnexBLegacy13.Dyn.self_current'
  depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteLegacy.Pkg91AnnexBLegacy13.Dyn.self_current

/-- info: 'SvelteLegacy.Pkg91AnnexBLegacy13.Dyn.self_created'
  depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteLegacy.Pkg91AnnexBLegacy13.Dyn.self_created

/-- info: 'SvelteLegacy.Pkg91AnnexBLegacy13.Examples.st1_reach'
  depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteLegacy.Pkg91AnnexBLegacy13.Examples.st1_reach

/-- info: 'SvelteLegacy.Pkg91AnnexBLegacy13.Examples.st1_settled'
  depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteLegacy.Pkg91AnnexBLegacy13.Examples.st1_settled

/-- info: 'SvelteLegacy.Pkg91AnnexBLegacy13.Examples.prog_distinct'
  does not depend on any axioms -/
#guard_msgs (whitespace := lax) in #print axioms SvelteLegacy.Pkg91AnnexBLegacy13.Examples.prog_distinct

/-- info: 'SvelteLegacy.Pkg91AnnexBLegacy13.Examples.prog_wf'
  depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteLegacy.Pkg91AnnexBLegacy13.Examples.prog_wf

/-- info: 'SvelteLegacy.Pkg91AnnexBLegacy13.Examples.prog_silent'
  depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteLegacy.Pkg91AnnexBLegacy13.Examples.prog_silent

/-- info: 'SvelteLegacy.Pkg91AnnexBLegacy13.Examples.before_at'
  depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteLegacy.Pkg91AnnexBLegacy13.Examples.before_at

/-- info: 'SvelteLegacy.Pkg91AnnexBLegacy13.Examples.existed_some'
  depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteLegacy.Pkg91AnnexBLegacy13.Examples.existed_some

/-- info: 'SvelteLegacy.Pkg91AnnexBLegacy13.Examples.writer_silent'
  depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteLegacy.Pkg91AnnexBLegacy13.Examples.writer_silent

/-- info: 'SvelteLegacy.Pkg91AnnexBLegacy13.Examples.selfProg_silent'
  depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteLegacy.Pkg91AnnexBLegacy13.Examples.selfProg_silent

/-- info: 'SvelteLegacy.Pkg91AnnexBLegacy13.Examples.chain_silent'
  depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteLegacy.Pkg91AnnexBLegacy13.Examples.chain_silent

/-- info: 'SvelteLegacy.Pkg91AnnexBLegacy13.Examples.chain_wf'
  depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteLegacy.Pkg91AnnexBLegacy13.Examples.chain_wf

/-- info: 'SvelteLegacy.Pkg91AnnexBLegacy13.triggers_own' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteLegacy.Pkg91AnnexBLegacy13.triggers_own
