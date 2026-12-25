/-
  Annex D (SvelteStdlib, area "full"): axiom audit of the files SvelteStdlib/Full*.lean. Each
  `#guard_msgs` fails the build if a theorem depends on anything beyond Lean's standard axioms
  (`propext`, `Classical.choice`, `Quot.sound`), for example `sorryAx`. Every theorem of these
  files is listed here, in the order of its source file (sec-annex-d-lean-checking). See
  spec/93-annex-d-formal/10-stdlib.md.
-/
import SvelteStdlib.FullURL
import SvelteStdlib.FullURLProofs
import SvelteStdlib.FullTween
import SvelteStdlib.FullTweenProofs
import SvelteStdlib.FullInterp
import SvelteStdlib.FullInterpProofs
import SvelteStdlib.FullSpring
import SvelteStdlib.FullSpringProofs
import SvelteStdlib.FullEasing
import SvelteStdlib.FullStore
import SvelteStdlib.FullStoreProofs
import SvelteStdlib.FullMap
import SvelteStdlib.FullMapProofs
import SvelteStdlib.FullWindow
import SvelteStdlib.FullWindowProofs
import SvelteStdlib.FullEvents
import SvelteStdlib.FullEventsProofs
import SvelteStdlib.FullShapeProofs

/-! ### SvelteStdlib.FullURL -/

/-- info: 'SvelteStdlib.FullURL.Comp.mem_all' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteStdlib.FullURL.Comp.mem_all

/-! ### SvelteStdlib.FullURLProofs -/

/-- info: 'SvelteStdlib.FullURL.pSetAux_id' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteStdlib.FullURL.pSetAux_id

/-- info: 'SvelteStdlib.FullURL.getAll_nil_of' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStdlib.FullURL.getAll_nil_of

/-- info: 'SvelteStdlib.FullURL.getAll_pSetAux_true' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStdlib.FullURL.getAll_pSetAux_true

/-- info: 'SvelteStdlib.FullURL.getAll_pSetAux_false' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStdlib.FullURL.getAll_pSetAux_false

/-- info: 'SvelteStdlib.FullURL.getAll_pSet' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStdlib.FullURL.getAll_pSet

/-- info: 'SvelteStdlib.FullURL.pSet_id' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStdlib.FullURL.pSet_id

/-- info: 'SvelteStdlib.FullURL.pDelete_id' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStdlib.FullURL.pDelete_id

/-- info: 'SvelteStdlib.FullURL.cset_val' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteStdlib.FullURL.cset_val

/-- info: 'SvelteStdlib.FullURL.cset_ver' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteStdlib.FullURL.cset_ver

/-- info: 'SvelteStdlib.FullURL.Le.refl' does not depend on any axioms -/
#guard_msgs in #print axioms SvelteStdlib.FullURL.Le.refl

/-- info: 'SvelteStdlib.FullURL.Le.trans' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteStdlib.FullURL.Le.trans

/-- info: 'SvelteStdlib.FullURL.replaceParams_cs' does not depend on any axioms -/
#guard_msgs in #print axioms SvelteStdlib.FullURL.replaceParams_cs

/-- info: 'SvelteStdlib.FullURL.replaceParams_url' does not depend on any axioms -/
#guard_msgs in #print axioms SvelteStdlib.FullURL.replaceParams_url

/-- info: 'SvelteStdlib.FullURL.replaceParams_flags' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteStdlib.FullURL.replaceParams_flags

/-- info: 'SvelteStdlib.FullURL.replaceParams_updating' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteStdlib.FullURL.replaceParams_updating

/-- info: 'SvelteStdlib.FullURL.syncComps_le' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteStdlib.FullURL.syncComps_le

/-- info: 'SvelteStdlib.FullURL.urlSet_le' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteStdlib.FullURL.urlSet_le

/-- info: 'SvelteStdlib.FullURL.updateURL_pv_list' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteStdlib.FullURL.updateURL_pv_list

/-- info: 'SvelteStdlib.FullURL.updateURL_le' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteStdlib.FullURL.updateURL_le

/-- info: 'SvelteStdlib.FullURL.bump_le' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteStdlib.FullURL.bump_le

/-- info: 'SvelteStdlib.FullURL.pStep_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStdlib.FullURL.pStep_le

/-- info: 'SvelteStdlib.FullURL.step_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStdlib.FullURL.step_le

/-- info: 'SvelteStdlib.FullURL.run_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStdlib.FullURL.run_le

/-- info: 'SvelteStdlib.FullURL.syncComps_val' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteStdlib.FullURL.syncComps_val

/-- info: 'SvelteStdlib.FullURL.syncComps_out' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteStdlib.FullURL.syncComps_out

/-- info: 'SvelteStdlib.FullURL.search_not_affected' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteStdlib.FullURL.search_not_affected

/-- info: 'SvelteStdlib.FullURL.urlSet_sync' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteStdlib.FullURL.urlSet_sync

/-- info: 'SvelteStdlib.FullURL.updateURL_linked' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteStdlib.FullURL.updateURL_linked

/-- info: 'SvelteStdlib.FullURL.updateURL_unlinked' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteStdlib.FullURL.updateURL_unlinked

/-- info: 'SvelteStdlib.FullURL.bump_sync' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteStdlib.FullURL.bump_sync

/-- info: 'SvelteStdlib.FullURL.pStep_sync' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStdlib.FullURL.pStep_sync

/-- info: 'SvelteStdlib.FullURL.sync_run' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStdlib.FullURL.sync_run

/-- info: 'SvelteStdlib.FullURL.create_sync' does not depend on any axioms -/
#guard_msgs in #print axioms SvelteStdlib.FullURL.create_sync

/-- info: 'SvelteStdlib.FullURL.not_notified_ver' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStdlib.FullURL.not_notified_ver

/-- info: 'SvelteStdlib.FullURL.no_lost_change' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStdlib.FullURL.no_lost_change

/-- info: 'SvelteStdlib.FullURL.result_builtin' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteStdlib.FullURL.result_builtin

/-- info: 'SvelteStdlib.FullURL.composite_no_lost_change' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStdlib.FullURL.composite_no_lost_change

/-- info: 'SvelteStdlib.FullURL.component_isolated' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteStdlib.FullURL.component_isolated

/-- info: 'SvelteStdlib.FullURL.component_notified' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteStdlib.FullURL.component_notified

/-- info: 'SvelteStdlib.FullURL.protocol_port' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteStdlib.FullURL.protocol_port

/-- info: 'SvelteStdlib.FullURL.url_to_params' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStdlib.FullURL.url_to_params

/-- info: 'SvelteStdlib.FullURL.bump_cases' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteStdlib.FullURL.bump_cases

/-- info: 'SvelteStdlib.FullURL.pStep_cases' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStdlib.FullURL.pStep_cases

/-- info: 'SvelteStdlib.FullURL.params_to_url' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStdlib.FullURL.params_to_url

/-- info: 'SvelteStdlib.FullURL.params_no_change' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStdlib.FullURL.params_no_change

/-- info: 'SvelteStdlib.FullURL.set_collapse' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStdlib.FullURL.set_collapse

/-- info: 'SvelteStdlib.FullURL.href_stale' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStdlib.FullURL.href_stale

/-- info: 'SvelteStdlib.FullURL.href_stale_sort' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStdlib.FullURL.href_stale_sort

/-- info: 'SvelteStdlib.FullURL.origin_stale' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStdlib.FullURL.origin_stale

/-! ### SvelteStdlib.FullTweenProofs -/

/-- info: 'SvelteStdlib.FullTween.getLast?_app_cons' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteStdlib.FullTween.getLast?_app_cons

/-- info: 'SvelteStdlib.FullTween.mem_tail_app_cons' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteStdlib.FullTween.mem_tail_app_cons

/-- info: 'SvelteStdlib.FullTween.started_kept_nil' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteStdlib.FullTween.started_kept_nil

/-- info: 'SvelteStdlib.FullTween.linv_end' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteStdlib.FullTween.linv_end

/-- info: 'SvelteStdlib.FullTween.linv_cont' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteStdlib.FullTween.linv_cont

/-- info: 'SvelteStdlib.FullTween.runTask_inv' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteStdlib.FullTween.runTask_inv

/-- info: 'SvelteStdlib.FullTween.runTasks_inv' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteStdlib.FullTween.runTasks_inv

/-- info: 'SvelteStdlib.FullTween.inv_iff' does not depend on any axioms -/
#guard_msgs in #print axioms SvelteStdlib.FullTween.inv_iff

/-- info: 'SvelteStdlib.FullTween.frame_inv' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteStdlib.FullTween.frame_inv

/-- info: 'SvelteStdlib.FullTween.set_inv' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteStdlib.FullTween.set_inv

/-- info: 'SvelteStdlib.FullTween.inv_run' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteStdlib.FullTween.inv_run

/-- info: 'SvelteStdlib.FullTween.idle_target' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteStdlib.FullTween.idle_target

/-- info: 'SvelteStdlib.FullTween.runTasks_append' does not depend on any axioms -/
#guard_msgs in #print axioms SvelteStdlib.FullTween.runTasks_append

/-- info: 'SvelteStdlib.FullTween.runTasks_inv_suffix' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteStdlib.FullTween.runTasks_inv_suffix

/-- info: 'SvelteStdlib.FullTween.frame_done' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStdlib.FullTween.frame_done

/-- info: 'SvelteStdlib.FullTween.runTaskT_eq' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteStdlib.FullTween.runTaskT_eq

/-- info: 'SvelteStdlib.FullTween.runTasksT_eq' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteStdlib.FullTween.runTasksT_eq

/-- info: 'SvelteStdlib.FullTween.tweened_eq_tween' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteStdlib.FullTween.tweened_eq_tween

/-- info: 'SvelteStdlib.FullTween.ref_supersede_diverges' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStdlib.FullTween.ref_supersede_diverges

/-! ### SvelteStdlib.FullInterpProofs -/

/-- info: 'SvelteStdlib.FullInterp.seq_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStdlib.FullInterp.seq_eq

/-- info: 'SvelteStdlib.FullInterp.plain_getIdx' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteStdlib.FullInterp.plain_getIdx

/-- info: 'SvelteStdlib.FullInterp.plain_getKey' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStdlib.FullInterp.plain_getKey

/-- info: 'SvelteStdlib.FullInterp.interp_one' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStdlib.FullInterp.interp_one

/-- info: 'SvelteStdlib.FullInterp.interpArr_one' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStdlib.FullInterp.interpArr_one

/-- info: 'SvelteStdlib.FullInterp.interpObj_one' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStdlib.FullInterp.interpObj_one

/-- info: 'SvelteStdlib.FullInterp.interp_same' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStdlib.FullInterp.interp_same

/-- info: 'SvelteStdlib.FullInterp.interp_type_mismatch' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStdlib.FullInterp.interp_type_mismatch

/-- info: 'SvelteStdlib.FullInterp.interp_null' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStdlib.FullInterp.interp_null

/-- info: 'SvelteStdlib.FullInterp.interp_date' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStdlib.FullInterp.interp_date

/-- info: 'SvelteStdlib.FullInterp.interp_date_obj' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStdlib.FullInterp.interp_date_obj

/-- info: 'SvelteStdlib.FullInterp.interp_snap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStdlib.FullInterp.interp_snap

/-- info: 'SvelteStdlib.FullInterp.interp_number' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStdlib.FullInterp.interp_number

/-! ### SvelteStdlib.FullSpring -/

/-- info: 'SvelteStdlib.FullSpring.springD_general' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStdlib.FullSpring.springD_general

/-- info: 'SvelteStdlib.FullSpring.spring_inertial' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStdlib.FullSpring.spring_inertial

/-- info: 'SvelteStdlib.FullSpring.energy_step' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStdlib.FullSpring.energy_step

/-! ### SvelteStdlib.FullSpringProofs -/

/-- info: 'SvelteStdlib.FullSpring.ltle' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStdlib.FullSpring.ltle

/-- info: 'SvelteStdlib.FullSpring.sq_nn' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStdlib.FullSpring.sq_nn

/-- info: 'SvelteStdlib.FullSpring.abs_lt_of_sq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStdlib.FullSpring.abs_lt_of_sq

/-- info: 'SvelteStdlib.FullSpring.gp_nonneg' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStdlib.FullSpring.gp_nonneg

/-- info: 'SvelteStdlib.FullSpring.gp_le_one' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStdlib.FullSpring.gp_le_one

/-- info: 'SvelteStdlib.FullSpring.gp_bernoulli' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStdlib.FullSpring.gp_bernoulli

/-- info: 'SvelteStdlib.FullSpring.energy_gErr' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStdlib.FullSpring.energy_gErr

/-- info: 'SvelteStdlib.FullSpring.d_identity' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStdlib.FullSpring.d_identity

/-- info: 'SvelteStdlib.FullSpring.fabs_diff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStdlib.FullSpring.fabs_diff

/-- info: 'SvelteStdlib.FullSpring.energy_bounds' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStdlib.FullSpring.energy_bounds

/-- info: 'SvelteStdlib.FullSpring.frames_followG' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStdlib.FullSpring.frames_followG

/-- info: 'SvelteStdlib.FullSpring.spring_converges_underdamped' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStdlib.FullSpring.spring_converges_underdamped

/-- info: 'SvelteStdlib.FullSpring.imAfter_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStdlib.FullSpring.imAfter_eq

/-! ### SvelteStdlib.FullEasing -/

/-- info: 'SvelteStdlib.FullEasing.circ_endpoints' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStdlib.FullEasing.circ_endpoints

/-- info: 'SvelteStdlib.FullEasing.sine_out_endpoints' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStdlib.FullEasing.sine_out_endpoints

/-- info: 'SvelteStdlib.FullEasing.elastic_endpoints' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStdlib.FullEasing.elastic_endpoints

/-- info: 'SvelteStdlib.FullEasing.ratMath_circ_hyps' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStdlib.FullEasing.ratMath_circ_hyps

/-- info: 'SvelteStdlib.FullEasing.ratMath_sine_hyps' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStdlib.FullEasing.ratMath_sine_hyps

/-- info: 'SvelteStdlib.FullEasing.ratMath_elastic_hyps' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStdlib.FullEasing.ratMath_elastic_hyps

/-- info: 'SvelteStdlib.FullEasing.ratMath_endpoints' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStdlib.FullEasing.ratMath_endpoints

/-! ### SvelteStdlib.FullStoreProofs -/

/-- info: 'SvelteStdlib.FullStore.invIds_append' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteStdlib.FullStore.invIds_append

/-- info: 'SvelteStdlib.FullStore.InitRun.mono' does not depend on any axioms -/
#guard_msgs in #print axioms SvelteStdlib.FullStore.InitRun.mono

/-- info: 'SvelteStdlib.FullStore.doActs_log' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteStdlib.FullStore.doActs_log

/-- info: 'SvelteStdlib.FullStore.visit_log' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteStdlib.FullStore.visit_log

/-- info: 'SvelteStdlib.FullStore.invalidate_first' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteStdlib.FullStore.invalidate_first

/-- info: 'SvelteStdlib.FullStore.invalidate_example' does not depend on any axioms -/
#guard_msgs in #print axioms SvelteStdlib.FullStore.invalidate_example

/-- info: 'SvelteStdlib.FullStore.countFn_append' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteStdlib.FullStore.countFn_append

/-- info: 'SvelteStdlib.FullStore.countCleanup_append' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteStdlib.FullStore.countCleanup_append

/-- info: 'SvelteStdlib.FullStore.countFn_replicate' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteStdlib.FullStore.countFn_replicate

/-- info: 'SvelteStdlib.FullStore.countCleanup_replicate' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteStdlib.FullStore.countCleanup_replicate

/-- info: 'SvelteStdlib.FullStore.sync_log' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteStdlib.FullStore.sync_log

/-- info: 'SvelteStdlib.FullStore.sync_counts' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteStdlib.FullStore.sync_counts

/-- info: 'SvelteStdlib.FullStore.cinv_step' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteStdlib.FullStore.cinv_step

/-- info: 'SvelteStdlib.FullStore.cleanup_count' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteStdlib.FullStore.cleanup_count

/-- info: 'SvelteStdlib.FullStore.manual_initial' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteStdlib.FullStore.manual_initial

/-- info: 'SvelteStdlib.FullStore.restart_keeps' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteStdlib.FullStore.restart_keeps

/-- info: 'SvelteStdlib.FullStore.tostore_initial' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteStdlib.FullStore.tostore_initial

/-- info: 'SvelteStdlib.FullStore.tostore_update' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteStdlib.FullStore.tostore_update

/-- info: 'SvelteStdlib.FullStore.tostore_stopped' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteStdlib.FullStore.tostore_stopped

/-- info: 'SvelteStdlib.FullStore.tostore_ref_restart' does not depend on any axioms -/
#guard_msgs in #print axioms SvelteStdlib.FullStore.tostore_ref_restart

/-- info: 'SvelteStdlib.FullStore.tostore_server' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteStdlib.FullStore.tostore_server

/-! ### SvelteStdlib.FullMapProofs -/

/-- info: 'SvelteStdlib.SMap.write_data' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteStdlib.SMap.write_data

/-- info: 'SvelteStdlib.SMap.read_data' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteStdlib.SMap.read_data

/-- info: 'SvelteStdlib.SMap.client_server_agree' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStdlib.SMap.client_server_agree

/-- info: 'SvelteStdlib.SMap.getOrInsert_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStdlib.SMap.getOrInsert_spec

/-- info: 'SvelteStdlib.SMap.getOrInsert_no_lost_change' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStdlib.SMap.getOrInsert_no_lost_change

/-- info: 'SvelteStdlib.SMap.getOrInsertComputed_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStdlib.SMap.getOrInsertComputed_spec

/-! ### SvelteStdlib.FullWindowProofs -/

/-- info: 'SvelteStdlib.FullWindow.run_append' does not depend on any axioms -/
#guard_msgs in #print axioms SvelteStdlib.FullWindow.run_append

/-- info: 'SvelteStdlib.FullWindow.Reach.step' does not depend on any axioms -/
#guard_msgs in #print axioms SvelteStdlib.FullWindow.Reach.step

/-- info: 'SvelteStdlib.FullWindow.listening_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStdlib.FullWindow.listening_iff

/-- info: 'SvelteStdlib.FullWindow.wstep_reach' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStdlib.FullWindow.wstep_reach

/-- info: 'SvelteStdlib.FullWindow.wrun_props' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStdlib.FullWindow.wrun_props

/-- info: 'SvelteStdlib.FullWindow.event_notifies' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStdlib.FullWindow.event_notifies

/-- info: 'SvelteStdlib.FullWindow.read_live' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStdlib.FullWindow.read_live

/-- info: 'SvelteStdlib.FullWindow.host_silent' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStdlib.FullWindow.host_silent

/-- info: 'SvelteStdlib.FullWindow.server_no_listener' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStdlib.FullWindow.server_no_listener

/-- info: 'SvelteStdlib.FullWindow.pstep_reach' does not depend on any axioms -/
#guard_msgs in #print axioms SvelteStdlib.FullWindow.pstep_reach

/-- info: 'SvelteStdlib.FullWindow.prun_reach' does not depend on any axioms -/
#guard_msgs in #print axioms SvelteStdlib.FullWindow.prun_reach

/-- info: 'SvelteStdlib.FullWindow.frame_notifies' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStdlib.FullWindow.frame_notifies

/-- info: 'SvelteStdlib.FullWindow.dpr_follows' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteStdlib.FullWindow.dpr_follows

/-! ### SvelteStdlib.FullEventsProofs -/

/-- info: 'SvelteStdlib.FullEvents.on_order_bounded' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteStdlib.FullEvents.on_order_bounded

/-- info: 'SvelteStdlib.FullEvents.on_stop_bounded' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteStdlib.FullEvents.on_stop_bounded

/-- info: 'SvelteStdlib.FullEvents.on_example' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteStdlib.FullEvents.on_example

/-- info: 'SvelteStdlib.FullEvents.keysFrom_ge' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteStdlib.FullEvents.keysFrom_ge

/-- info: 'SvelteStdlib.FullEvents.keys_distinct' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteStdlib.FullEvents.keys_distinct

/-- info: 'SvelteStdlib.FullEvents.aRun_applied' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteStdlib.FullEvents.aRun_applied

/-- info: 'SvelteStdlib.FullEvents.fromAction_counts' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteStdlib.FullEvents.fromAction_counts

/-! ### SvelteStdlib.FullInterpProofs -/

/-- info: 'SvelteStdlib.FullInterp.interp_nullish' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStdlib.FullInterp.interp_nullish

/-- info: 'SvelteStdlib.FullInterp.interpArr_get' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStdlib.FullInterp.interpArr_get

/-- info: 'SvelteStdlib.FullInterp.interpArr_none' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStdlib.FullInterp.interpArr_none

/-- info: 'SvelteStdlib.FullInterp.interp_arr' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStdlib.FullInterp.interp_arr

/-- info: 'SvelteStdlib.FullInterp.interpObj_get' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStdlib.FullInterp.interpObj_get

/-- info: 'SvelteStdlib.FullInterp.interpObj_none' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStdlib.FullInterp.interpObj_none

/-- info: 'SvelteStdlib.FullInterp.interp_obj' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStdlib.FullInterp.interp_obj

/-! ### SvelteStdlib.FullSpringProofs -/

/-- info: 'SvelteStdlib.FullSpring.frame_im' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteStdlib.FullSpring.frame_im

/-- info: 'SvelteStdlib.FullSpring.frame_idle' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteStdlib.FullSpring.frame_idle

/-- info: 'SvelteStdlib.FullSpring.frames_idle' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteStdlib.FullSpring.frames_idle

/-- info: 'SvelteStdlib.FullSpring.momentum_recovers' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStdlib.FullSpring.momentum_recovers

/-- info: 'SvelteStdlib.FullSpring.momentum_persists' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteStdlib.FullSpring.momentum_persists

/-! ### SvelteStdlib.FullMapProofs -/

/-- info: 'SvelteStdlib.SMap.getOrInsertComputed_callable' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteStdlib.SMap.getOrInsertComputed_callable

/-- info: 'SvelteStdlib.SMap.readAll_builtin' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStdlib.SMap.readAll_builtin

/-- info: 'SvelteStdlib.SMap.eagerWrite_one' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStdlib.SMap.eagerWrite_one

/-- info: 'SvelteStdlib.SMap.write_one_change' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStdlib.SMap.write_one_change

/-! ### SvelteStdlib.FullShapeProofs -/

/-- info: 'SvelteStdlib.FullShape.map_ok' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteStdlib.FullShape.map_ok

/-- info: 'SvelteStdlib.FullShape.leaf_settle' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteStdlib.FullShape.leaf_settle

/-- info: 'SvelteStdlib.FullShape.stepV_settle' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStdlib.FullShape.stepV_settle

/-- info: 'SvelteStdlib.FullShape.stepArr_settle' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStdlib.FullShape.stepArr_settle

/-- info: 'SvelteStdlib.FullShape.stepObj_settle' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStdlib.FullShape.stepObj_settle

/-- info: 'SvelteStdlib.FullShape.stepArr_get' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStdlib.FullShape.stepArr_get

/-- info: 'SvelteStdlib.FullShape.stepObj_get' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStdlib.FullShape.stepObj_get

/-- info: 'SvelteStdlib.FullShape.vframe_arr' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStdlib.FullShape.vframe_arr

/-- info: 'SvelteStdlib.FullShape.vframe_obj' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStdlib.FullShape.vframe_obj

/-- info: 'SvelteStdlib.FullShape.vframe_settle' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStdlib.FullShape.vframe_settle

/-- info: 'SvelteStdlib.FullShape.vframe_invalid' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStdlib.FullShape.vframe_invalid

/-- info: 'SvelteStdlib.FullShape.vset_undefined' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteStdlib.FullShape.vset_undefined

/-- info: 'SvelteStdlib.FullShape.embed_step' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStdlib.FullShape.embed_step

/-- info: 'SvelteStdlib.FullShape.tset_nullish' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStdlib.FullShape.tset_nullish

/-- info: 'SvelteStdlib.FullShape.tset_target' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStdlib.FullShape.tset_target

/-- info: 'SvelteStdlib.FullShape.tset_custom' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStdlib.FullShape.tset_custom
