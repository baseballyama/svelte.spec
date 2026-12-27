/-
  Annex D (SvelteLegacy, package 91-annex-b-legacy-14): the axiom audit of the theorems of
  SvelteLegacy/Pkg91AnnexBLegacy14*.lean. Each `#guard_msgs` fails the build if a theorem depends on
  anything beyond the standard axioms (`propext`, `Classical.choice`, `Quot.sound`). Every theorem
  of these files is listed here (sec-annex-d-lean-checking).
-/
import SvelteLegacy.Pkg91AnnexBLegacy14Command
import SvelteLegacy.Pkg91AnnexBLegacy14Examples

/-- info: 'SvelteLegacy.Pkg91AnnexBLegacy14.write1_frame'
  depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteLegacy.Pkg91AnnexBLegacy14.write1_frame

/-- info: 'SvelteLegacy.Pkg91AnnexBLegacy14.writes_seen'
  depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteLegacy.Pkg91AnnexBLegacy14.writes_seen

/-- info: 'SvelteLegacy.Pkg91AnnexBLegacy14.write1_total'
  depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteLegacy.Pkg91AnnexBLegacy14.write1_total

/-- info: 'SvelteLegacy.Pkg91AnnexBLegacy14.write1_inv'
  depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteLegacy.Pkg91AnnexBLegacy14.write1_inv

/-- info: 'SvelteLegacy.Pkg91AnnexBLegacy14.writes_inv'
  depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteLegacy.Pkg91AnnexBLegacy14.writes_inv

/-- info: 'SvelteLegacy.Pkg91AnnexBLegacy14.lastSeen_snoc'
  depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteLegacy.Pkg91AnnexBLegacy14.lastSeen_snoc

/-- info: 'SvelteLegacy.Pkg91AnnexBLegacy14.runEff_seen'
  depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteLegacy.Pkg91AnnexBLegacy14.runEff_seen

/-- info: 'SvelteLegacy.Pkg91AnnexBLegacy14.runEff_inv'
  depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteLegacy.Pkg91AnnexBLegacy14.runEff_inv

/-- info: 'SvelteLegacy.Pkg91AnnexBLegacy14.runEff_total'
  depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteLegacy.Pkg91AnnexBLegacy14.runEff_total

/-- info: 'SvelteLegacy.Pkg91AnnexBLegacy14.fold_keeps'
  does not depend on any axioms -/
#guard_msgs (whitespace := lax) in #print axioms SvelteLegacy.Pkg91AnnexBLegacy14.fold_keeps

/-- info: 'SvelteLegacy.Pkg91AnnexBLegacy14.travStep_or'
  depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteLegacy.Pkg91AnnexBLegacy14.travStep_or

/-- info: 'SvelteLegacy.Pkg91AnnexBLegacy14.userStep_or'
  depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteLegacy.Pkg91AnnexBLegacy14.userStep_or

/-- info: 'SvelteLegacy.Pkg91AnnexBLegacy14.createStep_or'
  depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteLegacy.Pkg91AnnexBLegacy14.createStep_or

/-- info: 'SvelteLegacy.Pkg91AnnexBLegacy14.phases_keep'
  depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteLegacy.Pkg91AnnexBLegacy14.phases_keep

/-- info: 'SvelteLegacy.Pkg91AnnexBLegacy14.writes_stale_same'
  depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteLegacy.Pkg91AnnexBLegacy14.writes_stale_same

/-- info: 'SvelteLegacy.Pkg91AnnexBLegacy14.runEff_stale_same'
  depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteLegacy.Pkg91AnnexBLegacy14.runEff_stale_same

/-- info: 'SvelteLegacy.Pkg91AnnexBLegacy14.batch_clean'
  depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteLegacy.Pkg91AnnexBLegacy14.batch_clean

/-- info: 'SvelteLegacy.Pkg91AnnexBLegacy14.batch_inv'
  depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteLegacy.Pkg91AnnexBLegacy14.batch_inv

/-- info: 'SvelteLegacy.Pkg91AnnexBLegacy14.flushL_inv'
  depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteLegacy.Pkg91AnnexBLegacy14.flushL_inv

/-- info: 'SvelteLegacy.Pkg91AnnexBLegacy14.flushL_keeps'
  depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteLegacy.Pkg91AnnexBLegacy14.flushL_keeps

/-- info: 'SvelteLegacy.Pkg91AnnexBLegacy14.external_inv'
  depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteLegacy.Pkg91AnnexBLegacy14.external_inv

/-- info: 'SvelteLegacy.Pkg91AnnexBLegacy14.writes_create_next'
  depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteLegacy.Pkg91AnnexBLegacy14.writes_create_next

/-- info: 'SvelteLegacy.Pkg91AnnexBLegacy14.external_rest'
  depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteLegacy.Pkg91AnnexBLegacy14.external_rest

/-- info: 'SvelteLegacy.Pkg91AnnexBLegacy14.creation_rest'
  depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteLegacy.Pkg91AnnexBLegacy14.creation_rest

/-- info: 'SvelteLegacy.Pkg91AnnexBLegacy14.settled_seen'
  depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteLegacy.Pkg91AnnexBLegacy14.settled_seen

/-- info: 'SvelteLegacy.Pkg91AnnexBLegacy14.creation_seen'
  depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteLegacy.Pkg91AnnexBLegacy14.creation_seen

/-- info: 'SvelteLegacy.Pkg91AnnexBLegacy14.writes_env_other'
  depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteLegacy.Pkg91AnnexBLegacy14.writes_env_other

/-- info: 'SvelteLegacy.Pkg91AnnexBLegacy14.runEff_env_other'
  depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteLegacy.Pkg91AnnexBLegacy14.runEff_env_other

/-- info: 'SvelteLegacy.Pkg91AnnexBLegacy14.flushL_env'
  depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteLegacy.Pkg91AnnexBLegacy14.flushL_env

/-- info: 'SvelteLegacy.Pkg91AnnexBLegacy14.creation_env'
  depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteLegacy.Pkg91AnnexBLegacy14.creation_env

/-- info: 'SvelteLegacy.Pkg91AnnexBLegacy14.flushL_trace_prefix'
  depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteLegacy.Pkg91AnnexBLegacy14.flushL_trace_prefix

/-- info: 'SvelteLegacy.Pkg91AnnexBLegacy14.flushL_runs'
  depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteLegacy.Pkg91AnnexBLegacy14.flushL_runs

/-- info: 'SvelteLegacy.Pkg91AnnexBLegacy14.creation_user_stale'
  depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteLegacy.Pkg91AnnexBLegacy14.creation_user_stale

/-- info: 'SvelteLegacy.Pkg91AnnexBLegacy14.quiet_settles'
  depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteLegacy.Pkg91AnnexBLegacy14.quiet_settles

/-- info: 'SvelteLegacy.Pkg91AnnexBLegacy14.flushL_idle'
  depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteLegacy.Pkg91AnnexBLegacy14.flushL_idle

/-- info: 'SvelteLegacy.Pkg91AnnexBLegacy14.ents_eq'
  depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteLegacy.Pkg91AnnexBLegacy14.ents_eq

/-- info: 'SvelteLegacy.Pkg91AnnexBLegacy14.after_user'
  depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteLegacy.Pkg91AnnexBLegacy14.after_user

/-- info: 'SvelteLegacy.Pkg91AnnexBLegacy14.effs_length'
  depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteLegacy.Pkg91AnnexBLegacy14.effs_length

/-- info: 'SvelteLegacy.Pkg91AnnexBLegacy14.tpl_lt'
  depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteLegacy.Pkg91AnnexBLegacy14.tpl_lt

/-- info: 'SvelteLegacy.Pkg91AnnexBLegacy14.ents_tpl'
  depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteLegacy.Pkg91AnnexBLegacy14.ents_tpl

/-- info: 'SvelteLegacy.Pkg91AnnexBLegacy14.userAt_ents'
  depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteLegacy.Pkg91AnnexBLegacy14.userAt_ents

/-- info: 'SvelteLegacy.Pkg91AnnexBLegacy14.userAt_tpl'
  depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteLegacy.Pkg91AnnexBLegacy14.userAt_tpl

/-- info: 'SvelteLegacy.Pkg91AnnexBLegacy14.readsAt_tpl'
  depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteLegacy.Pkg91AnnexBLegacy14.readsAt_tpl

/-- info: 'SvelteLegacy.Pkg91AnnexBLegacy14.userAt_after'
  depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteLegacy.Pkg91AnnexBLegacy14.userAt_after

/-- info: 'SvelteLegacy.Pkg91AnnexBLegacy14.splitParts_flat'
  depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteLegacy.Pkg91AnnexBLegacy14.splitParts_flat

/-- info: 'SvelteLegacy.Pkg91AnnexBLegacy14.texts_env'
  depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteLegacy.Pkg91AnnexBLegacy14.texts_env

/-- info: 'SvelteLegacy.Pkg91AnnexBLegacy14.body_tpl'
  depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteLegacy.Pkg91AnnexBLegacy14.body_tpl

/-- info: 'SvelteLegacy.Pkg91AnnexBLegacy14.calm_tpl'
  depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteLegacy.Pkg91AnnexBLegacy14.calm_tpl

/-- info: 'SvelteLegacy.Pkg91AnnexBLegacy14.synced_of_seen'
  depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteLegacy.Pkg91AnnexBLegacy14.synced_of_seen

/-- info: 'SvelteLegacy.Pkg91AnnexBLegacy14.Good.synced'
  depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteLegacy.Pkg91AnnexBLegacy14.Good.synced

/-- info: 'SvelteLegacy.Pkg91AnnexBLegacy14.Good.flush'
  depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteLegacy.Pkg91AnnexBLegacy14.Good.flush

/-- info: 'SvelteLegacy.Pkg91AnnexBLegacy14.Good.write'
  depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteLegacy.Pkg91AnnexBLegacy14.Good.write

/-- info: 'SvelteLegacy.Pkg91AnnexBLegacy14.Good.assign'
  depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteLegacy.Pkg91AnnexBLegacy14.Good.assign

/-- info: 'SvelteLegacy.Pkg91AnnexBLegacy14.Good.setKey'
  depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteLegacy.Pkg91AnnexBLegacy14.Good.setKey

/-- info: 'SvelteLegacy.Pkg91AnnexBLegacy14.Good.set'
  depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteLegacy.Pkg91AnnexBLegacy14.Good.set

/-- info: 'SvelteLegacy.Pkg91AnnexBLegacy14.Good.destroy'
  depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteLegacy.Pkg91AnnexBLegacy14.Good.destroy

/-- info: 'SvelteLegacy.Pkg91AnnexBLegacy14.Good.step'
  depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteLegacy.Pkg91AnnexBLegacy14.Good.step

/-- info: 'SvelteLegacy.Pkg91AnnexBLegacy14.env0_some'
  depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteLegacy.Pkg91AnnexBLegacy14.env0_some

/-- info: 'SvelteLegacy.Pkg91AnnexBLegacy14.inv_start'
  depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteLegacy.Pkg91AnnexBLegacy14.inv_start

/-- info: 'SvelteLegacy.Pkg91AnnexBLegacy14.mount_facts'
  depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteLegacy.Pkg91AnnexBLegacy14.mount_facts

/-- info: 'SvelteLegacy.Pkg91AnnexBLegacy14.look_own'
  depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteLegacy.Pkg91AnnexBLegacy14.look_own

/-- info: 'SvelteLegacy.Pkg91AnnexBLegacy14.look_isOwn'
  depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteLegacy.Pkg91AnnexBLegacy14.look_isOwn

/-- info: 'SvelteLegacy.Pkg91AnnexBLegacy14.isOwn_new'
  depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteLegacy.Pkg91AnnexBLegacy14.isOwn_new

/-- info: 'SvelteLegacy.Pkg91AnnexBLegacy14.isOwn_claim'
  depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteLegacy.Pkg91AnnexBLegacy14.isOwn_claim

/-- info: 'SvelteLegacy.Pkg91AnnexBLegacy14.look_still'
  depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteLegacy.Pkg91AnnexBLegacy14.look_still

/-- info: 'SvelteLegacy.Pkg91AnnexBLegacy14.place_spec'
  depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteLegacy.Pkg91AnnexBLegacy14.place_spec

/-- info: 'SvelteLegacy.Pkg91AnnexBLegacy14.place_ok'
  depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteLegacy.Pkg91AnnexBLegacy14.place_ok

/-- info: 'SvelteLegacy.Pkg91AnnexBLegacy14.hydrate_ok_iff'
  depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteLegacy.Pkg91AnnexBLegacy14.hydrate_ok_iff

/-- info: 'SvelteLegacy.Pkg91AnnexBLegacy14.view_placed'
  depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteLegacy.Pkg91AnnexBLegacy14.view_placed

/-- info: 'SvelteLegacy.Pkg91AnnexBLegacy14.ents_writes'
  depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteLegacy.Pkg91AnnexBLegacy14.ents_writes

/-- info: 'SvelteLegacy.Pkg91AnnexBLegacy14.body_mem'
  depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteLegacy.Pkg91AnnexBLegacy14.body_mem

/-- info: 'SvelteLegacy.Pkg91AnnexBLegacy14.unwritten_prop'
  depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteLegacy.Pkg91AnnexBLegacy14.unwritten_prop

/-- info: 'SvelteLegacy.Pkg91AnnexBLegacy14.unwritten_ctx'
  depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteLegacy.Pkg91AnnexBLegacy14.unwritten_ctx

/-- info: 'SvelteLegacy.Pkg91AnnexBLegacy14.quiet_body'
  depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteLegacy.Pkg91AnnexBLegacy14.quiet_body

/-- info: 'SvelteLegacy.Pkg91AnnexBLegacy14.settled_quiet'
  depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteLegacy.Pkg91AnnexBLegacy14.settled_quiet

/-- info: 'SvelteLegacy.Pkg91AnnexBLegacy14.flush_fields'
  depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteLegacy.Pkg91AnnexBLegacy14.flush_fields

/-- info: 'SvelteLegacy.Pkg91AnnexBLegacy14.flush_env'
  depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteLegacy.Pkg91AnnexBLegacy14.flush_env

/-- info: 'SvelteLegacy.Pkg91AnnexBLegacy14.write_flush_env'
  depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteLegacy.Pkg91AnnexBLegacy14.write_flush_env

/-- info: 'SvelteLegacy.Pkg91AnnexBLegacy14.write_seen'
  depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteLegacy.Pkg91AnnexBLegacy14.write_seen

/-- info: 'SvelteLegacy.Pkg91AnnexBLegacy14.write_shown'
  depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteLegacy.Pkg91AnnexBLegacy14.write_shown

/-- info: 'SvelteLegacy.Pkg91AnnexBLegacy14.write1_env'
  depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteLegacy.Pkg91AnnexBLegacy14.write1_env

/-- info: 'SvelteLegacy.Pkg91AnnexBLegacy14.write_asg_env'
  depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteLegacy.Pkg91AnnexBLegacy14.write_asg_env

/-- info: 'SvelteLegacy.Pkg91AnnexBLegacy14.asgWrites_linked'
  depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteLegacy.Pkg91AnnexBLegacy14.asgWrites_linked

/-- info: 'SvelteLegacy.Pkg91AnnexBLegacy14.flush_linked'
  depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteLegacy.Pkg91AnnexBLegacy14.flush_linked

/-- info: 'SvelteLegacy.Pkg91AnnexBLegacy14.write_linked'
  depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteLegacy.Pkg91AnnexBLegacy14.write_linked

/-- info: 'SvelteLegacy.Pkg91AnnexBLegacy14.setKey_env'
  depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteLegacy.Pkg91AnnexBLegacy14.setKey_env

/-- info: 'SvelteLegacy.Pkg91AnnexBLegacy14.setKey_fields'
  depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteLegacy.Pkg91AnnexBLegacy14.setKey_fields

/-- info: 'SvelteLegacy.Pkg91AnnexBLegacy14.setKey_linked'
  depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteLegacy.Pkg91AnnexBLegacy14.setKey_linked

/-- info: 'SvelteLegacy.Pkg91AnnexBLegacy14.assign_fields'
  depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteLegacy.Pkg91AnnexBLegacy14.assign_fields

/-- info: 'SvelteLegacy.Pkg91AnnexBLegacy14.assign_linked'
  depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteLegacy.Pkg91AnnexBLegacy14.assign_linked

/-- info: 'SvelteLegacy.Pkg91AnnexBLegacy14.linked_step'
  depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteLegacy.Pkg91AnnexBLegacy14.linked_step

/-- info: 'SvelteLegacy.Pkg91AnnexBLegacy14.linked_mount'
  depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteLegacy.Pkg91AnnexBLegacy14.linked_mount

/-- info: 'SvelteLegacy.Pkg91AnnexBLegacy14.createInst_ok'
  depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteLegacy.Pkg91AnnexBLegacy14.createInst_ok

/-- info: 'SvelteLegacy.Pkg91AnnexBLegacy14.createInst_isOk'
  depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteLegacy.Pkg91AnnexBLegacy14.createInst_isOk

/-- info: 'SvelteLegacy.Pkg91AnnexBLegacy14.createInst_facts'
  depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteLegacy.Pkg91AnnexBLegacy14.createInst_facts

/-- info: 'SvelteLegacy.Pkg91AnnexBLegacy14.createInst_env'
  depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteLegacy.Pkg91AnnexBLegacy14.createInst_env

/-- info: 'SvelteLegacy.Pkg91AnnexBLegacy14.create_dom'
  depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteLegacy.Pkg91AnnexBLegacy14.create_dom

/-- info: 'SvelteLegacy.Pkg91AnnexBLegacy14.create_effects_ran'
  depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteLegacy.Pkg91AnnexBLegacy14.create_effects_ran

/-- info: 'SvelteLegacy.Pkg91AnnexBLegacy14.create_no_sync'
  depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteLegacy.Pkg91AnnexBLegacy14.create_no_sync

/-- info: 'SvelteLegacy.Pkg91AnnexBLegacy14.setFold_fields'
  depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteLegacy.Pkg91AnnexBLegacy14.setFold_fields

/-- info: 'SvelteLegacy.Pkg91AnnexBLegacy14.setFold_other'
  depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteLegacy.Pkg91AnnexBLegacy14.setFold_other

/-- info: 'SvelteLegacy.Pkg91AnnexBLegacy14.setFold_env'
  depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteLegacy.Pkg91AnnexBLegacy14.setFold_env

/-- info: 'SvelteLegacy.Pkg91AnnexBLegacy14.set_class'
  depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteLegacy.Pkg91AnnexBLegacy14.set_class

/-- info: 'SvelteLegacy.Pkg91AnnexBLegacy14.reachable'
  depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteLegacy.Pkg91AnnexBLegacy14.reachable

/-- info: 'SvelteLegacy.Pkg91AnnexBLegacy14.set_given'
  depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteLegacy.Pkg91AnnexBLegacy14.set_given

/-- info: 'SvelteLegacy.Pkg91AnnexBLegacy14.accessors'
  depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteLegacy.Pkg91AnnexBLegacy14.accessors

/-- info: 'SvelteLegacy.Pkg91AnnexBLegacy14.no_accessors'
  depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteLegacy.Pkg91AnnexBLegacy14.no_accessors

/-- info: 'SvelteLegacy.Pkg91AnnexBLegacy14.destroy_spec'
  depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteLegacy.Pkg91AnnexBLegacy14.destroy_spec

/-- info: 'SvelteLegacy.Pkg91AnnexBLegacy14.setKeys_fields'
  depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteLegacy.Pkg91AnnexBLegacy14.setKeys_fields

/-- info: 'SvelteLegacy.Pkg91AnnexBLegacy14.assign_data'
  depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteLegacy.Pkg91AnnexBLegacy14.assign_data

/-- info: 'SvelteLegacy.Pkg91AnnexBLegacy14.setKeys_has'
  depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteLegacy.Pkg91AnnexBLegacy14.setKeys_has

/-- info: 'SvelteLegacy.Pkg91AnnexBLegacy14.forIn_nodup'
  depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteLegacy.Pkg91AnnexBLegacy14.forIn_nodup

/-- info: 'SvelteLegacy.Pkg91AnnexBLegacy14.forIn_mem'
  depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteLegacy.Pkg91AnnexBLegacy14.forIn_mem

/-- info: 'SvelteLegacy.Pkg91AnnexBLegacy14.set_mounted'
  depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteLegacy.Pkg91AnnexBLegacy14.set_mounted

/-- info: 'SvelteLegacy.Pkg91AnnexBLegacy14.mounted_has'
  depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteLegacy.Pkg91AnnexBLegacy14.mounted_has

/-- info: 'SvelteLegacy.Pkg91AnnexBLegacy14.lookup_filter_keep'
  depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteLegacy.Pkg91AnnexBLegacy14.lookup_filter_keep

/-- info: 'SvelteLegacy.Pkg91AnnexBLegacy14.lookup_filter_drop'
  depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteLegacy.Pkg91AnnexBLegacy14.lookup_filter_drop

/-- info: 'SvelteLegacy.Pkg91AnnexBLegacy14.spread_lookup'
  depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteLegacy.Pkg91AnnexBLegacy14.spread_lookup

/-- info: 'SvelteLegacy.Pkg91AnnexBLegacy14.readOpts_congr'
  depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteLegacy.Pkg91AnnexBLegacy14.readOpts_congr

/-- info: 'SvelteLegacy.Pkg91AnnexBLegacy14.as_class_eq'
  depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteLegacy.Pkg91AnnexBLegacy14.as_class_eq

/-- info: 'SvelteLegacy.Pkg91AnnexBLegacy14.new_eq'
  depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteLegacy.Pkg91AnnexBLegacy14.new_eq

/-- info: 'SvelteLegacy.Pkg91AnnexBLegacy14.new_options'
  depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteLegacy.Pkg91AnnexBLegacy14.new_options

/-- info: 'SvelteLegacy.Pkg91AnnexBLegacy14.intros_iff'
  depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteLegacy.Pkg91AnnexBLegacy14.intros_iff

/-- info: 'SvelteLegacy.Pkg91AnnexBLegacy14.Run.agree_setAt'
  depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteLegacy.Pkg91AnnexBLegacy14.Run.agree_setAt

/-- info: 'SvelteLegacy.Pkg91AnnexBLegacy14.Run.runX_agree'
  depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteLegacy.Pkg91AnnexBLegacy14.Run.runX_agree

/-- info: 'SvelteLegacy.Pkg91AnnexBLegacy14.Run.runX_trace'
  depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteLegacy.Pkg91AnnexBLegacy14.Run.runX_trace

/-- info: 'SvelteLegacy.Pkg91AnnexBLegacy14.Run.runX_inv'
  depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteLegacy.Pkg91AnnexBLegacy14.Run.runX_inv

/-- info: 'SvelteLegacy.Pkg91AnnexBLegacy14.Run.createStepX_or'
  depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteLegacy.Pkg91AnnexBLegacy14.Run.createStepX_or

/-- info: 'SvelteLegacy.Pkg91AnnexBLegacy14.Run.creationX_trace'
  depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteLegacy.Pkg91AnnexBLegacy14.Run.creationX_trace

/-- info: 'SvelteLegacy.Pkg91AnnexBLegacy14.Run.creationX_deps'
  depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteLegacy.Pkg91AnnexBLegacy14.Run.creationX_deps

/-- info: 'SvelteLegacy.Pkg91AnnexBLegacy14.Run.writes_env_of_unchanged'
  depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteLegacy.Pkg91AnnexBLegacy14.Run.writes_env_of_unchanged

/-- info: 'SvelteLegacy.Pkg91AnnexBLegacy14.Run.flushL_not_run'
  depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteLegacy.Pkg91AnnexBLegacy14.Run.flushL_not_run

/-- info: 'SvelteLegacy.Pkg91AnnexBLegacy14.Run.entries_early'
  depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteLegacy.Pkg91AnnexBLegacy14.Run.entries_early

/-- info: 'SvelteLegacy.Pkg91AnnexBLegacy14.Run.entries_tpl'
  depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteLegacy.Pkg91AnnexBLegacy14.Run.entries_tpl

/-- info: 'SvelteLegacy.Pkg91AnnexBLegacy14.Run.effs_get'
  depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteLegacy.Pkg91AnnexBLegacy14.Run.effs_get

/-- info: 'SvelteLegacy.Pkg91AnnexBLegacy14.Run.run_reads'
  depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteLegacy.Pkg91AnnexBLegacy14.Run.run_reads

/-- info: 'SvelteLegacy.Pkg91AnnexBLegacy14.Run.entries_mem'
  depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteLegacy.Pkg91AnnexBLegacy14.Run.entries_mem

/-- info: 'SvelteLegacy.Pkg91AnnexBLegacy14.Run.run_entry'
  depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteLegacy.Pkg91AnnexBLegacy14.Run.run_entry

/-- info: 'SvelteLegacy.Pkg91AnnexBLegacy14.Run.tpl_lt''
  depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteLegacy.Pkg91AnnexBLegacy14.Run.tpl_lt'

/-- info: 'SvelteLegacy.Pkg91AnnexBLegacy14.Run.userAt_early'
  depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteLegacy.Pkg91AnnexBLegacy14.Run.userAt_early

/-- info: 'SvelteLegacy.Pkg91AnnexBLegacy14.Run.userAt_late'
  depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteLegacy.Pkg91AnnexBLegacy14.Run.userAt_late

/-- info: 'SvelteLegacy.Pkg91AnnexBLegacy14.Run.noSelf'
  depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteLegacy.Pkg91AnnexBLegacy14.Run.noSelf

/-- info: 'SvelteLegacy.Pkg91AnnexBLegacy14.Run.ranInv_flush'
  depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteLegacy.Pkg91AnnexBLegacy14.Run.ranInv_flush

/-- info: 'SvelteLegacy.Pkg91AnnexBLegacy14.Run.runX_rest'
  depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteLegacy.Pkg91AnnexBLegacy14.Run.runX_rest

/-- info: 'SvelteLegacy.Pkg91AnnexBLegacy14.Run.flushL_rest'
  depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteLegacy.Pkg91AnnexBLegacy14.Run.flushL_rest

/-- info: 'SvelteLegacy.Pkg91AnnexBLegacy14.Run.mount_ran'
  depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteLegacy.Pkg91AnnexBLegacy14.Run.mount_ran

/-- info: 'SvelteLegacy.Pkg91AnnexBLegacy14.Run.reach_ran'
  depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteLegacy.Pkg91AnnexBLegacy14.Run.reach_ran

/-- info: 'SvelteLegacy.Pkg91AnnexBLegacy14.Run.reach_inv'
  depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteLegacy.Pkg91AnnexBLegacy14.Run.reach_inv

/-- info: 'SvelteLegacy.Pkg91AnnexBLegacy14.Run.run_mount'
  depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteLegacy.Pkg91AnnexBLegacy14.Run.run_mount

/-- info: 'SvelteLegacy.Pkg91AnnexBLegacy14.Run.run_again'
  depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteLegacy.Pkg91AnnexBLegacy14.Run.run_again

/-- info: 'SvelteLegacy.Pkg91AnnexBLegacy14.Run.run_not_again'
  depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteLegacy.Pkg91AnnexBLegacy14.Run.run_not_again

/-- info: 'SvelteLegacy.Pkg91AnnexBLegacy14.Run.run_current'
  depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteLegacy.Pkg91AnnexBLegacy14.Run.run_current

/-- info: 'SvelteLegacy.Pkg91AnnexBLegacy14.Run.run_server'
  depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteLegacy.Pkg91AnnexBLegacy14.Run.run_server

/-- info: 'SvelteLegacy.Pkg91AnnexBLegacy14.set_same'
  depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteLegacy.Pkg91AnnexBLegacy14.set_same

/-- info: 'SvelteLegacy.Pkg91AnnexBLegacy14.step_keeps'
  depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteLegacy.Pkg91AnnexBLegacy14.step_keeps

/-- info: 'SvelteLegacy.Pkg91AnnexBLegacy14.destroy_created'
  depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteLegacy.Pkg91AnnexBLegacy14.destroy_created

/-- info: 'SvelteLegacy.Pkg91AnnexBLegacy14.Reads.write1_frame'
  depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteLegacy.Pkg91AnnexBLegacy14.Reads.write1_frame

/-- info: 'SvelteLegacy.Pkg91AnnexBLegacy14.Reads.writes_frame'
  depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteLegacy.Pkg91AnnexBLegacy14.Reads.writes_frame

/-- info: 'SvelteLegacy.Pkg91AnnexBLegacy14.Reads.writes_stale'
  depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteLegacy.Pkg91AnnexBLegacy14.Reads.writes_stale

/-- info: 'SvelteLegacy.Pkg91AnnexBLegacy14.Reads.writes_not_now'
  depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteLegacy.Pkg91AnnexBLegacy14.Reads.writes_not_now

/-- info: 'SvelteLegacy.Pkg91AnnexBLegacy14.Reads.writes_next'
  depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteLegacy.Pkg91AnnexBLegacy14.Reads.writes_next

/-- info: 'SvelteLegacy.Pkg91AnnexBLegacy14.Reads.writes_fresh'
  depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteLegacy.Pkg91AnnexBLegacy14.Reads.writes_fresh

/-- info: 'SvelteLegacy.Pkg91AnnexBLegacy14.Reads.runEnt_trace'
  depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteLegacy.Pkg91AnnexBLegacy14.Reads.runEnt_trace

/-- info: 'SvelteLegacy.Pkg91AnnexBLegacy14.Reads.runEnt_stale'
  depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteLegacy.Pkg91AnnexBLegacy14.Reads.runEnt_stale

/-- info: 'SvelteLegacy.Pkg91AnnexBLegacy14.Reads.runEnt_recorded'
  depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteLegacy.Pkg91AnnexBLegacy14.Reads.runEnt_recorded

/-- info: 'SvelteLegacy.Pkg91AnnexBLegacy14.Reads.runEnt_fresh'
  depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteLegacy.Pkg91AnnexBLegacy14.Reads.runEnt_fresh

/-- info: 'SvelteLegacy.Pkg91AnnexBLegacy14.Reads.createStep_or'
  depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteLegacy.Pkg91AnnexBLegacy14.Reads.createStep_or

/-- info: 'SvelteLegacy.Pkg91AnnexBLegacy14.Reads.travStep_or'
  depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteLegacy.Pkg91AnnexBLegacy14.Reads.travStep_or

/-- info: 'SvelteLegacy.Pkg91AnnexBLegacy14.Reads.userStep_or'
  depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteLegacy.Pkg91AnnexBLegacy14.Reads.userStep_or

/-- info: 'SvelteLegacy.Pkg91AnnexBLegacy14.Reads.phases'
  depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteLegacy.Pkg91AnnexBLegacy14.Reads.phases

/-- info: 'SvelteLegacy.Pkg91AnnexBLegacy14.Reads.batch_clean'
  depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteLegacy.Pkg91AnnexBLegacy14.Reads.batch_clean

/-- info: 'SvelteLegacy.Pkg91AnnexBLegacy14.Reads.runEnt_ran'
  depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteLegacy.Pkg91AnnexBLegacy14.Reads.runEnt_ran

/-- info: 'SvelteLegacy.Pkg91AnnexBLegacy14.Reads.flushN_keeps'
  depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteLegacy.Pkg91AnnexBLegacy14.Reads.flushN_keeps

/-- info: 'SvelteLegacy.Pkg91AnnexBLegacy14.Reads.tpl_lt'
  depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteLegacy.Pkg91AnnexBLegacy14.Reads.tpl_lt

/-- info: 'SvelteLegacy.Pkg91AnnexBLegacy14.Reads.entry_early'
  depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteLegacy.Pkg91AnnexBLegacy14.Reads.entry_early

/-- info: 'SvelteLegacy.Pkg91AnnexBLegacy14.Reads.reach_good'
  depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteLegacy.Pkg91AnnexBLegacy14.Reads.reach_good

/-- info: 'SvelteLegacy.Pkg91AnnexBLegacy14.Reads.write_marks'
  depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteLegacy.Pkg91AnnexBLegacy14.Reads.write_marks

/-- info: 'SvelteLegacy.Pkg91AnnexBLegacy14.Reads.reads_again'
  depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteLegacy.Pkg91AnnexBLegacy14.Reads.reads_again

/-- info: 'SvelteLegacy.Pkg91AnnexBLegacy14.Reads.reads_current'
  depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteLegacy.Pkg91AnnexBLegacy14.Reads.reads_current
