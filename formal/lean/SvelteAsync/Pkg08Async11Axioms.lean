/-
  Annex D.9 (SvelteAsync), work package 08-async-11 (async.derived.equal, async.abort.effect): axiom audit. Each
  `#guard_msgs` fails the build if a theorem of the files `Pkg08Async11*.lean` depends on anything beyond Lean's
  standard axioms (`propext`, `Classical.choice`, `Quot.sound`), for example `sorryAx`. Every theorem of those files is
  listed here: 140 in all (sec-annex-d-lean-checking).
-/
import SvelteAsync.Pkg08Async11Exe
import SvelteAsync.Pkg08Async11Examples

/-- info: 'SvelteAsync.Pkg08Async11.Steps.trans' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in #print axioms SvelteAsync.Pkg08Async11.Steps.trans

/-- info: 'SvelteAsync.Pkg08Async11.steps_foldl' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in #print axioms SvelteAsync.Pkg08Async11.steps_foldl

/-- info: 'SvelteAsync.Pkg08Async11.visit_steps' depends on axioms: [Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteAsync.Pkg08Async11.visit_steps

/-- info: 'SvelteAsync.Pkg08Async11.visitAll_steps' depends on axioms: [Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteAsync.Pkg08Async11.visitAll_steps

/-- info: 'SvelteAsync.Pkg08Async11.nodes_lt' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteAsync.Pkg08Async11.nodes_lt

/-- info: 'SvelteAsync.Pkg08Async11.mem_sigs' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteAsync.Pkg08Async11.mem_sigs

/-- info: 'SvelteAsync.Pkg08Async11.mem_sigsOf' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteAsync.Pkg08Async11.mem_sigsOf

/-- info: 'SvelteAsync.Pkg08Async11.Has.uniq' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in #print axioms SvelteAsync.Pkg08Async11.Has.uniq

/-- info: 'SvelteAsync.Pkg08Async11.G.lt' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in #print axioms SvelteAsync.Pkg08Async11.G.lt

/-- info: 'SvelteAsync.Pkg08Async11.G.rng' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in #print axioms SvelteAsync.Pkg08Async11.G.rng

/-- info: 'SvelteAsync.Pkg08Async11.G.eq' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteAsync.Pkg08Async11.G.eq

/-- info: 'SvelteAsync.Pkg08Async11.G.disj2'' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteAsync.Pkg08Async11.G.disj2'

/-- info: 'SvelteAsync.Pkg08Async11.g_start0' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteAsync.Pkg08Async11.g_start0

/-- info: 'SvelteAsync.Pkg08Async11.mem_incl' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteAsync.Pkg08Async11.mem_incl

/-- info: 'SvelteAsync.Pkg08Async11.cur_some' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteAsync.Pkg08Async11.cur_some

/-- info: 'SvelteAsync.Pkg08Async11.due_old' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteAsync.Pkg08Async11.due_old

/-- info: 'SvelteAsync.Pkg08Async11.mem_start_ab' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteAsync.Pkg08Async11.mem_start_ab

/-- info: 'SvelteAsync.Pkg08Async11.mem_start_mrg' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteAsync.Pkg08Async11.mem_start_mrg

/-- info: 'SvelteAsync.Pkg08Async11.mem_put' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteAsync.Pkg08Async11.mem_put

/-- info: 'SvelteAsync.Pkg08Async11.upd_same' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteAsync.Pkg08Async11.upd_same

/-- info: 'SvelteAsync.Pkg08Async11.upd_ne' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteAsync.Pkg08Async11.upd_ne

/-- info: 'SvelteAsync.Pkg08Async11.put_ids' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteAsync.Pkg08Async11.put_ids

/-- info: 'SvelteAsync.Pkg08Async11.pairwise_ids' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteAsync.Pkg08Async11.pairwise_ids

/-- info: 'SvelteAsync.Pkg08Async11.g_start' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteAsync.Pkg08Async11.g_start

/-- info: 'SvelteAsync.Pkg08Async11.put_acc' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteAsync.Pkg08Async11.put_acc

/-- info: 'SvelteAsync.Pkg08Async11.g_steps' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteAsync.Pkg08Async11.g_steps

/-- info: 'SvelteAsync.Pkg08Async11.g_validate' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteAsync.Pkg08Async11.g_validate

/-- info: 'SvelteAsync.Pkg08Async11.g_map' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteAsync.Pkg08Async11.g_map

/-- info: 'SvelteAsync.Pkg08Async11.g_record' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteAsync.Pkg08Async11.g_record

/-- info: 'SvelteAsync.Pkg08Async11.g_unfork' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteAsync.Pkg08Async11.g_unfork

/-- info: 'SvelteAsync.Pkg08Async11.g_addBatch' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteAsync.Pkg08Async11.g_addBatch

/-- info: 'SvelteAsync.Pkg08Async11.mem_ne' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteAsync.Pkg08Async11.mem_ne

/-- info: 'SvelteAsync.Pkg08Async11.g_discard' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteAsync.Pkg08Async11.g_discard

/-- info: 'SvelteAsync.Pkg08Async11.mem_evalsOf' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteAsync.Pkg08Async11.mem_evalsOf

/-- info: 'SvelteAsync.Pkg08Async11.upd_none' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteAsync.Pkg08Async11.upd_none

/-- info: 'SvelteAsync.Pkg08Async11.g_drop' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteAsync.Pkg08Async11.g_drop

/-- info: 'SvelteAsync.Pkg08Async11.mem_merge' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteAsync.Pkg08Async11.mem_merge

/-- info: 'SvelteAsync.Pkg08Async11.merged_ev' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteAsync.Pkg08Async11.merged_ev

/-- info: 'SvelteAsync.Pkg08Async11.merged_some' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteAsync.Pkg08Async11.merged_some

/-- info: 'SvelteAsync.Pkg08Async11.g_merge' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteAsync.Pkg08Async11.g_merge

/-- info: 'SvelteAsync.Pkg08Async11.over_ev' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteAsync.Pkg08Async11.over_ev

/-- info: 'SvelteAsync.Pkg08Async11.g_commitW' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteAsync.Pkg08Async11.g_commitW

/-- info: 'SvelteAsync.Pkg08Async11.g_startCom' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteAsync.Pkg08Async11.g_startCom

/-- info: 'SvelteAsync.Pkg08Async11.g_effects' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteAsync.Pkg08Async11.g_effects

/-- info: 'SvelteAsync.Pkg08Async11.foldl_inv' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in #print axioms SvelteAsync.Pkg08Async11.foldl_inv

/-- info: 'SvelteAsync.Pkg08Async11.g_commit' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteAsync.Pkg08Async11.g_commit

/-- info: 'SvelteAsync.Pkg08Async11.g_validateAll' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteAsync.Pkg08Async11.g_validateAll

/-- info: 'SvelteAsync.Pkg08Async11.le_foldl_max' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteAsync.Pkg08Async11.le_foldl_max

/-- info: 'SvelteAsync.Pkg08Async11.foldl_max_mem' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteAsync.Pkg08Async11.foldl_max_mem

/-- info: 'SvelteAsync.Pkg08Async11.act_cases' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteAsync.Pkg08Async11.act_cases

/-- info: 'SvelteAsync.Pkg08Async11.g_act' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteAsync.Pkg08Async11.g_act

/-- info: 'SvelteAsync.Pkg08Async11.g_loop' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteAsync.Pkg08Async11.g_loop

/-- info: 'SvelteAsync.Pkg08Async11.g_prune' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteAsync.Pkg08Async11.g_prune

/-- info: 'SvelteAsync.Pkg08Async11.g_run' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteAsync.Pkg08Async11.g_run

/-- info: 'SvelteAsync.Pkg08Async11.g_begin' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteAsync.Pkg08Async11.g_begin

/-- info: 'SvelteAsync.Pkg08Async11.reach_g' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteAsync.Pkg08Async11.reach_g

/-- info: 'SvelteAsync.Pkg08Async11.put_length' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteAsync.Pkg08Async11.put_length

/-- info: 'SvelteAsync.Pkg08Async11.validateAll_length' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteAsync.Pkg08Async11.validateAll_length

/-- info: 'SvelteAsync.Pkg08Async11.filter_length' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteAsync.Pkg08Async11.filter_length

/-- info: 'SvelteAsync.Pkg08Async11.act_length' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteAsync.Pkg08Async11.act_length

/-- info: 'SvelteAsync.Pkg08Async11.act_none' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteAsync.Pkg08Async11.act_none

/-- info: 'SvelteAsync.Pkg08Async11.loop_done' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteAsync.Pkg08Async11.loop_done

/-- info: 'SvelteAsync.Pkg08Async11.run_mrg' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteAsync.Pkg08Async11.run_mrg

/-- info: 'SvelteAsync.Pkg08Async11.reach_mrg' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteAsync.Pkg08Async11.reach_mrg

/-- info: 'SvelteAsync.Pkg08Async11.below_some' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in #print axioms SvelteAsync.Pkg08Async11.below_some

/-- info: 'SvelteAsync.Pkg08Async11.run_deps' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteAsync.Pkg08Async11.run_deps

/-- info: 'SvelteAsync.Pkg08Async11.fresh_of_run' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteAsync.Pkg08Async11.fresh_of_run

/-- info: 'SvelteAsync.Pkg08Async11.run_congr' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteAsync.Pkg08Async11.run_congr

/-- info: 'SvelteAsync.Pkg08Async11.dependsOnly_of_reads' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteAsync.Pkg08Async11.dependsOnly_of_reads

/-- info: 'SvelteAsync.Pkg08Async11.rerun_changed' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteAsync.Pkg08Async11.rerun_changed

/-- info: 'SvelteAsync.Pkg08Async11.view_val' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteAsync.Pkg08Async11.view_val

/-- info: 'SvelteAsync.Pkg08Async11.incl_map' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteAsync.Pkg08Async11.incl_map

/-- info: 'SvelteAsync.Pkg08Async11.mem_record' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteAsync.Pkg08Async11.mem_record

/-- info: 'SvelteAsync.Pkg08Async11.incl_record' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteAsync.Pkg08Async11.incl_record

/-- info: 'SvelteAsync.Pkg08Async11.record_ctx' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteAsync.Pkg08Async11.record_ctx

/-- info: 'SvelteAsync.Pkg08Async11.find_id' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteAsync.Pkg08Async11.find_id

/-- info: 'SvelteAsync.Pkg08Async11.Steps.keep' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteAsync.Pkg08Async11.Steps.keep

/-- info: 'SvelteAsync.Pkg08Async11.validate_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteAsync.Pkg08Async11.validate_eq

/-- info: 'SvelteAsync.Pkg08Async11.steps_log' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in #print axioms SvelteAsync.Pkg08Async11.steps_log

/-- info: 'SvelteAsync.Pkg08Async11.discard_log' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in #print axioms SvelteAsync.Pkg08Async11.discard_log

/-- info: 'SvelteAsync.Pkg08Async11.step_log' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteAsync.Pkg08Async11.step_log

/-- info: 'SvelteAsync.Pkg08Async11.derived_equal' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteAsync.Pkg08Async11.derived_equal

/-- info: 'SvelteAsync.Pkg08Async11.Only.view' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteAsync.Pkg08Async11.Only.view

/-- info: 'SvelteAsync.Pkg08Async11.Only.steps' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteAsync.Pkg08Async11.Only.steps

/-- info: 'SvelteAsync.Pkg08Async11.Only.validate' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteAsync.Pkg08Async11.Only.validate

/-- info: 'SvelteAsync.Pkg08Async11.Only.discard' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteAsync.Pkg08Async11.Only.discard

/-- info: 'SvelteAsync.Pkg08Async11.over_val' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteAsync.Pkg08Async11.over_val

/-- info: 'SvelteAsync.Pkg08Async11.Only.act' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteAsync.Pkg08Async11.Only.act

/-- info: 'SvelteAsync.Pkg08Async11.Only.loop' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteAsync.Pkg08Async11.Only.loop

/-- info: 'SvelteAsync.Pkg08Async11.Only.run' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteAsync.Pkg08Async11.Only.run

/-- info: 'SvelteAsync.Pkg08Async11.derived_equal_input' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteAsync.Pkg08Async11.derived_equal_input

/-- info: 'SvelteAsync.Pkg08Async11.erase_run' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteAsync.Pkg08Async11.erase_run

/-- info: 'SvelteAsync.Pkg08Async11.erase_den' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteAsync.Pkg08Async11.erase_den

/-- info: 'SvelteAsync.Pkg08Async11.signal_values' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteAsync.Pkg08Async11.signal_values

/-- info: 'SvelteAsync.Pkg08Async11.mid_g' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteAsync.Pkg08Async11.mid_g

/-- info: 'SvelteAsync.Pkg08Async11.mid_loop' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in #print axioms SvelteAsync.Pkg08Async11.mid_loop

/-- info: 'SvelteAsync.Pkg08Async11.reach_mid' depends on axioms: [Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteAsync.Pkg08Async11.reach_mid

/-- info: 'SvelteAsync.Pkg08Async11.steps_aborts' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteAsync.Pkg08Async11.steps_aborts

/-- info: 'SvelteAsync.Pkg08Async11.rerun_aborts' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteAsync.Pkg08Async11.rerun_aborts

/-- info: 'SvelteAsync.Pkg08Async11.merge_aborts' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteAsync.Pkg08Async11.merge_aborts

/-- info: 'SvelteAsync.Pkg08Async11.commit_aborts' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteAsync.Pkg08Async11.commit_aborts

/-- info: 'SvelteAsync.Pkg08Async11.discard_aborts' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteAsync.Pkg08Async11.discard_aborts

/-- info: 'SvelteAsync.Pkg08Async11.held_live' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteAsync.Pkg08Async11.held_live

/-- info: 'SvelteAsync.Pkg08Async11.aborted_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteAsync.Pkg08Async11.aborted_iff

/-- info: 'SvelteAsync.Pkg08Async11.current_live' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteAsync.Pkg08Async11.current_live

/-- info: 'SvelteAsync.Pkg08Async11.signal_requested' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteAsync.Pkg08Async11.signal_requested

/-- info: 'SvelteAsync.Pkg08Async11.evalsOf_drop' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteAsync.Pkg08Async11.evalsOf_drop

/-- info: 'SvelteAsync.Pkg08Async11.view_drop' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteAsync.Pkg08Async11.view_drop

/-- info: 'SvelteAsync.Pkg08Async11.lives_drop' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteAsync.Pkg08Async11.lives_drop

/-- info: 'SvelteAsync.Pkg08Async11.gone_iff' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteAsync.Pkg08Async11.gone_iff

/-- info: 'SvelteAsync.Pkg08Async11.prune_kept' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteAsync.Pkg08Async11.prune_kept

/-- info: 'SvelteAsync.Pkg08Async11.reach_kept' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteAsync.Pkg08Async11.reach_kept

/-- info: 'SvelteAsync.Pkg08Async11.unused_aborted' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteAsync.Pkg08Async11.unused_aborted

/-- info: 'SvelteAsync.Pkg08Async11.dead_aborted' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteAsync.Pkg08Async11.dead_aborted

/-- info: 'SvelteAsync.Pkg08Async11.unread_aborted' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteAsync.Pkg08Async11.unread_aborted

/-- info: 'SvelteAsync.Pkg08Async11.cur_start' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteAsync.Pkg08Async11.cur_start

/-- info: 'SvelteAsync.Pkg08Async11.visit_due' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteAsync.Pkg08Async11.visit_due

/-- info: 'SvelteAsync.Pkg08Async11.due_false' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteAsync.Pkg08Async11.due_false

/-- info: 'SvelteAsync.Pkg08Async11.validate_fresh' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteAsync.Pkg08Async11.validate_fresh

/-- info: 'SvelteAsync.Pkg08Async11.Examples.go_reach' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in #print axioms SvelteAsync.Pkg08Async11.Examples.go_reach

/-- info: 'SvelteAsync.Pkg08Async11.Examples.m_reach' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in #print axioms SvelteAsync.Pkg08Async11.Examples.m_reach

/-- info: 'SvelteAsync.Pkg08Async11.Examples.u_reach' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in #print axioms SvelteAsync.Pkg08Async11.Examples.u_reach

/-- info: 'SvelteAsync.Pkg08Async11.Examples.w_reach' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in #print axioms SvelteAsync.Pkg08Async11.Examples.w_reach

/-- info: 'SvelteAsync.Pkg08Async11.Examples.dep1' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteAsync.Pkg08Async11.Examples.dep1

/-- info: 'SvelteAsync.Pkg08Async11.Examples.dep2' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteAsync.Pkg08Async11.Examples.dep2

/-- info: 'SvelteAsync.Pkg08Async11.Examples.equal_example' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in #print axioms SvelteAsync.Pkg08Async11.Examples.equal_example

/-- info: 'SvelteAsync.Pkg08Async11.Examples.unequal_example' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in #print axioms SvelteAsync.Pkg08Async11.Examples.unequal_example

/-- info: 'SvelteAsync.Pkg08Async11.Examples.equal_input_example' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in #print axioms SvelteAsync.Pkg08Async11.Examples.equal_input_example

/-- info: 'SvelteAsync.Pkg08Async11.Examples.rerun_example' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in #print axioms SvelteAsync.Pkg08Async11.Examples.rerun_example

/-- info: 'SvelteAsync.Pkg08Async11.Examples.signal_example' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteAsync.Pkg08Async11.Examples.signal_example

/-- info: 'SvelteAsync.Pkg08Async11.Examples.f_reach' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in #print axioms SvelteAsync.Pkg08Async11.Examples.f_reach

/-- info: 'SvelteAsync.Pkg08Async11.Examples.fork_example' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteAsync.Pkg08Async11.Examples.fork_example

/-- info: 'SvelteAsync.Pkg08Async11.Examples.c8_reach' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in #print axioms SvelteAsync.Pkg08Async11.Examples.c8_reach

/-- info: 'SvelteAsync.Pkg08Async11.Examples.dead_example' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteAsync.Pkg08Async11.Examples.dead_example

/-- info: 'SvelteAsync.Pkg08Async11.Examples.unread_example' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteAsync.Pkg08Async11.Examples.unread_example

/-- info: 'SvelteAsync.Pkg08Async11.visitAll_fresh' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteAsync.Pkg08Async11.visitAll_fresh

/-- info: 'SvelteAsync.Pkg08Async11.beforeEffects_g' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteAsync.Pkg08Async11.beforeEffects_g

/-- info: 'SvelteAsync.Pkg08Async11.effects_aborts' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteAsync.Pkg08Async11.effects_aborts

/-- info: 'SvelteAsync.Pkg08Async11.effects_fresh' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteAsync.Pkg08Async11.effects_fresh

/-- info: 'SvelteAsync.Pkg08Async11.Examples.effects_example' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteAsync.Pkg08Async11.Examples.effects_example
