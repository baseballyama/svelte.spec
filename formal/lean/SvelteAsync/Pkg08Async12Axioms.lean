/-
  Annex D.9 (SvelteAsync): axiom audit of work package 08-async-12, in the form of sec-annex-d-lean-checking. Each
  `#guard_msgs` fails the build if a theorem depends on anything beyond Lean's standard axioms (`propext`,
  `Classical.choice`, `Quot.sound`). Every theorem of the package is listed here, in file order.
-/
import SvelteAsync.Pkg08Async12Examples

/-- info: 'SvelteAsync.Pkg08Async12.walk_eq' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteAsync.Pkg08Async12.walk_eq

/-- info: 'SvelteAsync.Pkg08Async12.mem_walk' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteAsync.Pkg08Async12.mem_walk

/-- info: 'SvelteAsync.Pkg08Async12.mem_insE' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteAsync.Pkg08Async12.mem_insE

/-- info: 'SvelteAsync.Pkg08Async12.mem_insL' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteAsync.Pkg08Async12.mem_insL

/-- info: 'SvelteAsync.Pkg08Async12.mem_kids' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteAsync.Pkg08Async12.mem_kids

/-- info: 'SvelteAsync.Pkg08Async12.kids_size' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteAsync.Pkg08Async12.kids_size

/-- info: 'SvelteAsync.Pkg08Async12.heads_ctx' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteAsync.Pkg08Async12.heads_ctx

/-- info: 'SvelteAsync.Pkg08Async12.kids_ctx' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteAsync.Pkg08Async12.kids_ctx

/-- info: 'SvelteAsync.Pkg08Async12.walk_induct' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteAsync.Pkg08Async12.walk_induct

/-- info: 'SvelteAsync.Pkg08Async12.walk_ctx' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteAsync.Pkg08Async12.walk_ctx

/-- info: 'SvelteAsync.Pkg08Async12.step_inj' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteAsync.Pkg08Async12.step_inj

/-- info: 'SvelteAsync.Pkg08Async12.occs_inj' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteAsync.Pkg08Async12.occs_inj

/-- info: 'SvelteAsync.Pkg08Async12.insL_inj' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteAsync.Pkg08Async12.insL_inj

/-- info: 'SvelteAsync.Pkg08Async12.heads_inj' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteAsync.Pkg08Async12.heads_inj

/-- info: 'SvelteAsync.Pkg08Async12.kids_inj' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteAsync.Pkg08Async12.kids_inj

/-- info: 'SvelteAsync.Pkg08Async12.walk_inj' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteAsync.Pkg08Async12.walk_inj

/-- info: 'SvelteAsync.Pkg08Async12.heads_same' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteAsync.Pkg08Async12.heads_same

/-- info: 'SvelteAsync.Pkg08Async12.kids_same' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteAsync.Pkg08Async12.kids_same

/-- info: 'SvelteAsync.Pkg08Async12.walk_same' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteAsync.Pkg08Async12.walk_same

/-- info: 'SvelteAsync.Pkg08Async12.entE_congr' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteAsync.Pkg08Async12.entE_congr

/-- info: 'SvelteAsync.Pkg08Async12.entL_congr' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteAsync.Pkg08Async12.entL_congr

/-- info: 'SvelteAsync.Pkg08Async12.kids_congr' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteAsync.Pkg08Async12.kids_congr

/-- info: 'SvelteAsync.Pkg08Async12.flatMap_congr'' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteAsync.Pkg08Async12.flatMap_congr'

/-- info: 'SvelteAsync.Pkg08Async12.walk_congr' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteAsync.Pkg08Async12.walk_congr

/-- info: 'SvelteAsync.Pkg08Async12.vis_iff' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteAsync.Pkg08Async12.vis_iff

/-- info: 'SvelteAsync.Pkg08Async12.walk_agree' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteAsync.Pkg08Async12.walk_agree

/-- info: 'SvelteAsync.Pkg08Async12.env_some' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteAsync.Pkg08Async12.env_some

/-- info: 'SvelteAsync.Pkg08Async12.evalS_some' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteAsync.Pkg08Async12.evalS_some

/-- info: 'SvelteAsync.Pkg08Async12.go_not_stuck' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteAsync.Pkg08Async12.go_not_stuck

/-- info: 'SvelteAsync.Pkg08Async12.eval_not_stuck' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteAsync.Pkg08Async12.eval_not_stuck

/-- info: 'SvelteAsync.Pkg08Async12.allOk_spec' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteAsync.Pkg08Async12.allOk_spec

/-- info: 'SvelteAsync.Pkg08Async12.kids_full' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteAsync.Pkg08Async12.kids_full

/-- info: 'SvelteAsync.Pkg08Async12.walk_done' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteAsync.Pkg08Async12.walk_done

/-- info: 'SvelteAsync.Pkg08Async12.okD_cons' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteAsync.Pkg08Async12.okD_cons

/-- info: 'SvelteAsync.Pkg08Async12.okD_append' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteAsync.Pkg08Async12.okD_append

/-- info: 'SvelteAsync.Pkg08Async12.go_ok' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteAsync.Pkg08Async12.go_ok

/-- info: 'SvelteAsync.Pkg08Async12.eval_ok' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteAsync.Pkg08Async12.eval_ok

/-- info: 'SvelteAsync.Pkg08Async12.go_self' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteAsync.Pkg08Async12.go_self

/-- info: 'SvelteAsync.Pkg08Async12.eval_self' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteAsync.Pkg08Async12.eval_self

/-- info: 'SvelteAsync.Pkg08Async12.go_wait' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteAsync.Pkg08Async12.go_wait

/-- info: 'SvelteAsync.Pkg08Async12.eval_wait' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteAsync.Pkg08Async12.eval_wait

/-- info: 'SvelteAsync.Pkg08Async12.look_spec' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteAsync.Pkg08Async12.look_spec

/-- info: 'SvelteAsync.Pkg08Async12.look_isSome' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteAsync.Pkg08Async12.look_isSome

/-- info: 'SvelteAsync.Pkg08Async12.coh_mem' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteAsync.Pkg08Async12.coh_mem

/-- info: 'SvelteAsync.Pkg08Async12.coh_run' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteAsync.Pkg08Async12.coh_run

/-- info: 'SvelteAsync.Pkg08Async12.coh_table' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteAsync.Pkg08Async12.coh_table

/-- info: 'SvelteAsync.Pkg08Async12.pick_cases' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteAsync.Pkg08Async12.pick_cases

/-- info: 'SvelteAsync.Pkg08Async12.pick_inst' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteAsync.Pkg08Async12.pick_inst

/-- info: 'SvelteAsync.Pkg08Async12.placed_same' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteAsync.Pkg08Async12.placed_same

/-- info: 'SvelteAsync.Pkg08Async12.take_res' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteAsync.Pkg08Async12.take_res

/-- info: 'SvelteAsync.Pkg08Async12.Led.mono' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteAsync.Pkg08Async12.Led.mono

/-- info: 'SvelteAsync.Pkg08Async12.LedW.mono' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteAsync.Pkg08Async12.LedW.mono

/-- info: 'SvelteAsync.Pkg08Async12.Good.mono' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteAsync.Pkg08Async12.Good.mono

/-- info: 'SvelteAsync.Pkg08Async12.pick_good' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteAsync.Pkg08Async12.pick_good

/-- info: 'SvelteAsync.Pkg08Async12.table_good' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteAsync.Pkg08Async12.table_good

/-- info: 'SvelteAsync.Pkg08Async12.logCalls_spec' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteAsync.Pkg08Async12.logCalls_spec

/-- info: 'SvelteAsync.Pkg08Async12.logCalls_mono' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteAsync.Pkg08Async12.logCalls_mono

/-- info: 'SvelteAsync.Pkg08Async12.logCalls_mem' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteAsync.Pkg08Async12.logCalls_mem

/-- info: 'SvelteAsync.Pkg08Async12.mem_held' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteAsync.Pkg08Async12.mem_held

/-- info: 'SvelteAsync.Pkg08Async12.coh_started' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteAsync.Pkg08Async12.coh_started

/-- info: 'SvelteAsync.Pkg08Async12.key_of_sig' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteAsync.Pkg08Async12.key_of_sig

/-- info: 'SvelteAsync.Pkg08Async12.valL_sigs' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteAsync.Pkg08Async12.valL_sigs

/-- info: 'SvelteAsync.Pkg08Async12.baseOf_mem' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteAsync.Pkg08Async12.baseOf_mem

/-- info: 'SvelteAsync.Pkg08Async12.valL_spec' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteAsync.Pkg08Async12.valL_spec

/-- info: 'SvelteAsync.Pkg08Async12.validate_mid' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteAsync.Pkg08Async12.validate_mid

/-- info: 'SvelteAsync.Pkg08Async12.vis_mono' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteAsync.Pkg08Async12.vis_mono

/-- info: 'SvelteAsync.Pkg08Async12.blocks_mono' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteAsync.Pkg08Async12.blocks_mono

/-- info: 'SvelteAsync.Pkg08Async12.revealL_vis' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteAsync.Pkg08Async12.revealL_vis

/-- info: 'SvelteAsync.Pkg08Async12.reveal_pre' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteAsync.Pkg08Async12.reveal_pre

/-- info: 'SvelteAsync.Pkg08Async12.nearest_none' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteAsync.Pkg08Async12.nearest_none

/-- info: 'SvelteAsync.Pkg08Async12.view_alone' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteAsync.Pkg08Async12.view_alone

/-- info: 'SvelteAsync.Pkg08Async12.id_inj' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteAsync.Pkg08Async12.id_inj

/-- info: 'SvelteAsync.Pkg08Async12.commit_pre' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteAsync.Pkg08Async12.commit_pre

/-- info: 'SvelteAsync.Pkg08Async12.merge_mem' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteAsync.Pkg08Async12.merge_mem

/-- info: 'SvelteAsync.Pkg08Async12.merge_pre' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteAsync.Pkg08Async12.merge_pre

/-- info: 'SvelteAsync.Pkg08Async12.nearest_mem' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteAsync.Pkg08Async12.nearest_mem

/-- info: 'SvelteAsync.Pkg08Async12.advance_mid' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteAsync.Pkg08Async12.advance_mid

/-- info: 'SvelteAsync.Pkg08Async12.advance_none' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteAsync.Pkg08Async12.advance_none

/-- info: 'SvelteAsync.Pkg08Async12.stab_mid' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteAsync.Pkg08Async12.stab_mid

/-- info: 'SvelteAsync.Pkg08Async12.sync_spec' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteAsync.Pkg08Async12.sync_spec

/-- info: 'SvelteAsync.Pkg08Async12.held_started' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteAsync.Pkg08Async12.held_started

/-- info: 'SvelteAsync.Pkg08Async12.finish_rest' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteAsync.Pkg08Async12.finish_rest

/-- info: 'SvelteAsync.Pkg08Async12.settle_rest' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteAsync.Pkg08Async12.settle_rest

/-- info: 'SvelteAsync.Pkg08Async12.addBatch_pre' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteAsync.Pkg08Async12.addBatch_pre

/-- info: 'SvelteAsync.Pkg08Async12.waits_spec' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteAsync.Pkg08Async12.waits_spec

/-- info: 'SvelteAsync.Pkg08Async12.answer_same' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteAsync.Pkg08Async12.answer_same

/-- info: 'SvelteAsync.Pkg08Async12.answer_good' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteAsync.Pkg08Async12.answer_good

/-- info: 'SvelteAsync.Pkg08Async12.record_mem' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteAsync.Pkg08Async12.record_mem

/-- info: 'SvelteAsync.Pkg08Async12.record_fields' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteAsync.Pkg08Async12.record_fields

/-- info: 'SvelteAsync.Pkg08Async12.record_shown' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteAsync.Pkg08Async12.record_shown

/-- info: 'SvelteAsync.Pkg08Async12.valW_shown' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteAsync.Pkg08Async12.valW_shown

/-- info: 'SvelteAsync.Pkg08Async12.record_batches' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteAsync.Pkg08Async12.record_batches

/-- info: 'SvelteAsync.Pkg08Async12.record_pre' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteAsync.Pkg08Async12.record_pre

/-- info: 'SvelteAsync.Pkg08Async12.step_rest' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteAsync.Pkg08Async12.step_rest

/-- info: 'SvelteAsync.Pkg08Async12.init_rest' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteAsync.Pkg08Async12.init_rest

/-- info: 'SvelteAsync.Pkg08Async12.reach_rest' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteAsync.Pkg08Async12.reach_rest

/-- info: 'SvelteAsync.Pkg08Async12.insL_of' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteAsync.Pkg08Async12.insL_of

/-- info: 'SvelteAsync.Pkg08Async12.heads_of' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteAsync.Pkg08Async12.heads_of

/-- info: 'SvelteAsync.Pkg08Async12.exprs_of' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteAsync.Pkg08Async12.exprs_of

/-- info: 'SvelteAsync.Pkg08Async12.mem_walk_sel' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteAsync.Pkg08Async12.mem_walk_sel

/-- info: 'SvelteAsync.Pkg08Async12.Shown.sel' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteAsync.Pkg08Async12.Shown.sel

/-- info: 'SvelteAsync.Pkg08Async12.Shown.vis' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteAsync.Pkg08Async12.Shown.vis

/-- info: 'SvelteAsync.Pkg08Async12.mem_render1' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteAsync.Pkg08Async12.mem_render1

/-- info: 'SvelteAsync.Pkg08Async12.mem_render' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteAsync.Pkg08Async12.mem_render

/-- info: 'SvelteAsync.Pkg08Async12.tokL_mem' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteAsync.Pkg08Async12.tokL_mem

/-- info: 'SvelteAsync.Pkg08Async12.tokL_congr' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteAsync.Pkg08Async12.tokL_congr

/-- info: 'SvelteAsync.Pkg08Async12.render_agree' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteAsync.Pkg08Async12.render_agree

/-- info: 'SvelteAsync.Pkg08Async12.shown_full' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteAsync.Pkg08Async12.shown_full

/-- info: 'SvelteAsync.Pkg08Async12.world_coh' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteAsync.Pkg08Async12.world_coh

/-- info: 'SvelteAsync.Pkg08Async12.position_evaluated' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteAsync.Pkg08Async12.position_evaluated

/-- info: 'SvelteAsync.Pkg08Async12.run_selected' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteAsync.Pkg08Async12.run_selected

/-- info: 'SvelteAsync.Pkg08Async12.calls_selected' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteAsync.Pkg08Async12.calls_selected

/-- info: 'SvelteAsync.Pkg08Async12.rest_done' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteAsync.Pkg08Async12.rest_done

/-- info: 'SvelteAsync.Pkg08Async12.position_shown' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteAsync.Pkg08Async12.position_shown

/-- info: 'SvelteAsync.Pkg08Async12.no_hole' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteAsync.Pkg08Async12.no_hole

/-- info: 'SvelteAsync.Pkg08Async12.coh_done' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteAsync.Pkg08Async12.coh_done

/-- info: 'SvelteAsync.Pkg08Async12.coh_blocks' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteAsync.Pkg08Async12.coh_blocks

/-- info: 'SvelteAsync.Pkg08Async12.wait_pending' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteAsync.Pkg08Async12.wait_pending

/-- info: 'SvelteAsync.Pkg08Async12.update_waits' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteAsync.Pkg08Async12.update_waits

/-- info: 'SvelteAsync.Pkg08Async12.mem_written' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteAsync.Pkg08Async12.mem_written

/-- info: 'SvelteAsync.Pkg08Async12.written_validate' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteAsync.Pkg08Async12.written_validate

/-- info: 'SvelteAsync.Pkg08Async12.written_advance' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteAsync.Pkg08Async12.written_advance

/-- info: 'SvelteAsync.Pkg08Async12.written_stab' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteAsync.Pkg08Async12.written_stab

/-- info: 'SvelteAsync.Pkg08Async12.step_written' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteAsync.Pkg08Async12.step_written

/-- info: 'SvelteAsync.Pkg08Async12.update_written' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteAsync.Pkg08Async12.update_written

/-- info: 'SvelteAsync.Pkg08Async12.Keeps.trans' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteAsync.Pkg08Async12.Keeps.trans

/-- info: 'SvelteAsync.Pkg08Async12.keeps_calls' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteAsync.Pkg08Async12.keeps_calls

/-- info: 'SvelteAsync.Pkg08Async12.keeps_validate' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteAsync.Pkg08Async12.keeps_validate

/-- info: 'SvelteAsync.Pkg08Async12.revealL_append' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteAsync.Pkg08Async12.revealL_append

/-- info: 'SvelteAsync.Pkg08Async12.keeps_reveal' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteAsync.Pkg08Async12.keeps_reveal

/-- info: 'SvelteAsync.Pkg08Async12.keeps_advance' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteAsync.Pkg08Async12.keeps_advance

/-- info: 'SvelteAsync.Pkg08Async12.keeps_stab' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteAsync.Pkg08Async12.keeps_stab

/-- info: 'SvelteAsync.Pkg08Async12.keeps_settle' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteAsync.Pkg08Async12.keeps_settle

/-- info: 'SvelteAsync.Pkg08Async12.keeps_record' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteAsync.Pkg08Async12.keeps_record

/-- info: 'SvelteAsync.Pkg08Async12.dom_waits' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteAsync.Pkg08Async12.dom_waits

/-- info: 'SvelteAsync.Pkg08Async12.obsolete_ignored' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteAsync.Pkg08Async12.obsolete_ignored

/-- info: 'SvelteAsync.Pkg08Async12.latestAt_spec' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteAsync.Pkg08Async12.latestAt_spec

/-- info: 'SvelteAsync.Pkg08Async12.position_await' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteAsync.Pkg08Async12.position_await

/-- info: 'SvelteAsync.Pkg08Async12.await_current' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteAsync.Pkg08Async12.await_current

/-- info: 'SvelteAsync.Pkg08Async12.revealL_mono' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteAsync.Pkg08Async12.revealL_mono

/-- info: 'SvelteAsync.Pkg08Async12.revealL_none' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteAsync.Pkg08Async12.revealL_none

/-- info: 'SvelteAsync.Pkg08Async12.reveal_root' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteAsync.Pkg08Async12.reveal_root

/-- info: 'SvelteAsync.Pkg08Async12.RootOk.rev' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteAsync.Pkg08Async12.RootOk.rev

/-- info: 'SvelteAsync.Pkg08Async12.commit_root' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteAsync.Pkg08Async12.commit_root

/-- info: 'SvelteAsync.Pkg08Async12.advance_root' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteAsync.Pkg08Async12.advance_root

/-- info: 'SvelteAsync.Pkg08Async12.stab_root' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteAsync.Pkg08Async12.stab_root

/-- info: 'SvelteAsync.Pkg08Async12.reach_root' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteAsync.Pkg08Async12.reach_root

/-- info: 'SvelteAsync.Pkg08Async12.nothing_left' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteAsync.Pkg08Async12.nothing_left

/-- info: 'SvelteAsync.Pkg08Async12.Examples.m_reach' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteAsync.Pkg08Async12.Examples.m_reach

/-- info: 'SvelteAsync.Pkg08Async12.Examples.c1_reach' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteAsync.Pkg08Async12.Examples.c1_reach

/-- info: 'SvelteAsync.Pkg08Async12.Examples.s1_reach' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteAsync.Pkg08Async12.Examples.s1_reach

/-- info: 'SvelteAsync.Pkg08Async12.Examples.u1_reach' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteAsync.Pkg08Async12.Examples.u1_reach

/-- info: 'SvelteAsync.Pkg08Async12.Examples.el_seen' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteAsync.Pkg08Async12.Examples.el_seen
