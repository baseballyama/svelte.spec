/-
  Annex D.6 (SvelteRender), work package 13-transitions-09: the axioms of its theorems.
  See spec/93-annex-d-formal/06-render.md.
-/
import SvelteRender.Pkg13Transitions09Examples

/-- info: 'SvelteRender.Pkg13Transitions09.ind_add' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg13Transitions09.ind_add

/-- info: 'SvelteRender.Pkg13Transitions09.ind_succ' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg13Transitions09.ind_succ

/-- info: 'SvelteRender.Pkg13Transitions09.ids_append' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg13Transitions09.ids_append

/-- info: 'SvelteRender.Pkg13Transitions09.ids_pause' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg13Transitions09.ids_pause

/-- info: 'SvelteRender.Pkg13Transitions09.ids_resume' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg13Transitions09.ids_resume

/-- info: 'SvelteRender.Pkg13Transitions09.count_goneEvs' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg13Transitions09.count_goneEvs

/-- info: 'SvelteRender.Pkg13Transitions09.count_sweep' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg13Transitions09.count_sweep

/-- info: 'SvelteRender.Pkg13Transitions09.fresh_keys' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg13Transitions09.fresh_keys

/-- info: 'SvelteRender.Pkg13Transitions09.fresh_inst' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg13Transitions09.fresh_inst

/-- info: 'SvelteRender.Pkg13Transitions09.from_fill' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg13Transitions09.from_fill

/-- info: 'SvelteRender.Pkg13Transitions09.from_upd' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg13Transitions09.from_upd

/-- info: 'SvelteRender.Pkg13Transitions09.count_settle' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg13Transitions09.count_settle

/-- info: 'SvelteRender.Pkg13Transitions09.Ids.nodup' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg13Transitions09.Ids.nodup

/-- info: 'SvelteRender.Pkg13Transitions09.Ids.lt' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg13Transitions09.Ids.lt

/-- info: 'SvelteRender.Pkg13Transitions09.ids_start' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg13Transitions09.ids_start

/-- info: 'SvelteRender.Pkg13Transitions09.ids_step' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg13Transitions09.ids_step

/-- info: 'SvelteRender.Pkg13Transitions09.step_gone' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg13Transitions09.step_gone

/-- info: 'SvelteRender.Pkg13Transitions09.run_snoc' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg13Transitions09.run_snoc

/-- info: 'SvelteRender.Pkg13Transitions09.run_ind' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg13Transitions09.run_ind

/-- info: 'SvelteRender.Pkg13Transitions09.Reach.step' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg13Transitions09.Reach.step

/-- info: 'SvelteRender.Pkg13Transitions09.Reach.ind' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg13Transitions09.Reach.ind

/-- info: 'SvelteRender.Pkg13Transitions09.Reach.ids' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg13Transitions09.Reach.ids

/-- info: 'SvelteRender.Pkg13Transitions09.tout_outing' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg13Transitions09.tout_outing

/-- info: 'SvelteRender.Pkg13Transitions09.tin_outing' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg13Transitions09.tin_outing

/-- info: 'SvelteRender.Pkg13Transitions09.sel_congr' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg13Transitions09.sel_congr

/-- info: 'SvelteRender.Pkg13Transitions09.any_outing_none' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg13Transitions09.any_outing_none

/-- info: 'SvelteRender.Pkg13Transitions09.ok_pause' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg13Transitions09.ok_pause

/-- info: 'SvelteRender.Pkg13Transitions09.ok_resume_el' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg13Transitions09.ok_resume_el

/-- info: 'SvelteRender.Pkg13Transitions09.chain_resume' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg13Transitions09.chain_resume

/-- info: 'SvelteRender.Pkg13Transitions09.ok_resume' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg13Transitions09.ok_resume

/-- info: 'SvelteRender.Pkg13Transitions09.ok_append' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg13Transitions09.ok_append

/-- info: 'SvelteRender.Pkg13Transitions09.chain_append' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg13Transitions09.chain_append

/-- info: 'SvelteRender.Pkg13Transitions09.ok_sweep' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg13Transitions09.ok_sweep

/-- info: 'SvelteRender.Pkg13Transitions09.chain_sweep' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg13Transitions09.chain_sweep

/-- info: 'SvelteRender.Pkg13Transitions09.ok_keys' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg13Transitions09.ok_keys

/-- info: 'SvelteRender.Pkg13Transitions09.ok_inst' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg13Transitions09.ok_inst

/-- info: 'SvelteRender.Pkg13Transitions09.ok_fill' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg13Transitions09.ok_fill

/-- info: 'SvelteRender.Pkg13Transitions09.chain_upd' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg13Transitions09.chain_upd

/-- info: 'SvelteRender.Pkg13Transitions09.ok_upd' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg13Transitions09.ok_upd

/-- info: 'SvelteRender.Pkg13Transitions09.ok_settle' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg13Transitions09.ok_settle

/-- info: 'SvelteRender.Pkg13Transitions09.Reach.ok' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg13Transitions09.Reach.ok

/-- info: 'SvelteRender.Pkg13Transitions09.mOf_map' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg13Transitions09.mOf_map

/-- info: 'SvelteRender.Pkg13Transitions09.mOf_sel' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg13Transitions09.mOf_sel

/-- info: 'SvelteRender.Pkg13Transitions09.dirsOf_pause' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg13Transitions09.dirsOf_pause

/-- info: 'SvelteRender.Pkg13Transitions09.dirsOf_resume' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg13Transitions09.dirsOf_resume

/-- info: 'SvelteRender.Pkg13Transitions09.tOf_pause' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg13Transitions09.tOf_pause

/-- info: 'SvelteRender.Pkg13Transitions09.tOf_sweep' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg13Transitions09.tOf_sweep

/-- info: 'SvelteRender.Pkg13Transitions09.ready_on' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg13Transitions09.ready_on

/-- info: 'SvelteRender.Pkg13Transitions09.tOf_settle' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg13Transitions09.tOf_settle

/-- info: 'SvelteRender.Pkg13Transitions09.done_settle' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg13Transitions09.done_settle

/-- info: 'SvelteRender.Pkg13Transitions09.mem_tOf' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg13Transitions09.mem_tOf

/-- info: 'SvelteRender.Pkg13Transitions09.mem_tOf_true' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg13Transitions09.mem_tOf_true

/-- info: 'SvelteRender.Pkg13Transitions09.InOn.mem_els' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg13Transitions09.InOn.mem_els

/-- info: 'SvelteRender.Pkg13Transitions09.els_sub_ids' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg13Transitions09.els_sub_ids

/-- info: 'SvelteRender.Pkg13Transitions09.InOn.mem_ids' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg13Transitions09.InOn.mem_ids

/-- info: 'SvelteRender.Pkg13Transitions09.InOn.unique' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg13Transitions09.InOn.unique

/-- info: 'SvelteRender.Pkg13Transitions09.SelS.inS' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg13Transitions09.SelS.inS

/-- info: 'SvelteRender.Pkg13Transitions09.OnS.inS' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg13Transitions09.OnS.inS

/-- info: 'SvelteRender.Pkg13Transitions09.mem_units_els' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg13Transitions09.mem_units_els

/-- info: 'SvelteRender.Pkg13Transitions09.InS.els' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg13Transitions09.InS.els

/-- info: 'SvelteRender.Pkg13Transitions09.inS_ids' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg13Transitions09.inS_ids

/-- info: 'SvelteRender.Pkg13Transitions09.units_ids' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg13Transitions09.units_ids

/-- info: 'SvelteRender.Pkg13Transitions09.units_append' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg13Transitions09.units_append

/-- info: 'SvelteRender.Pkg13Transitions09.units_append_chain' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg13Transitions09.units_append_chain

/-- info: 'SvelteRender.Pkg13Transitions09.units_sweep' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg13Transitions09.units_sweep

/-- info: 'SvelteRender.Pkg13Transitions09.sweep_evs' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg13Transitions09.sweep_evs

/-- info: 'SvelteRender.Pkg13Transitions09.inS_append' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg13Transitions09.inS_append

/-- info: 'SvelteRender.Pkg13Transitions09.onS_append' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg13Transitions09.onS_append

/-- info: 'SvelteRender.Pkg13Transitions09.inS_sweep' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg13Transitions09.inS_sweep

/-- info: 'SvelteRender.Pkg13Transitions09.onS_sweep' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg13Transitions09.onS_sweep

/-- info: 'SvelteRender.Pkg13Transitions09.inS_paused' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg13Transitions09.inS_paused

/-- info: 'SvelteRender.Pkg13Transitions09.flush_slot' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg13Transitions09.flush_slot

/-- info: 'SvelteRender.Pkg13Transitions09.inEv_id' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg13Transitions09.inEv_id

/-- info: 'SvelteRender.Pkg13Transitions09.inEv_outro' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg13Transitions09.inEv_outro

/-- info: 'SvelteRender.Pkg13Transitions09.mOf_fst' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg13Transitions09.mOf_fst

/-- info: 'SvelteRender.Pkg13Transitions09.tOf_els' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg13Transitions09.tOf_els

/-- info: 'SvelteRender.Pkg13Transitions09.els_resume' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg13Transitions09.els_resume

/-- info: 'SvelteRender.Pkg13Transitions09.goneEvs_id' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg13Transitions09.goneEvs_id

/-- info: 'SvelteRender.Pkg13Transitions09.outEvs_id' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg13Transitions09.outEvs_id

/-- info: 'SvelteRender.Pkg13Transitions09.sweep_ev' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg13Transitions09.sweep_ev

/-- info: 'SvelteRender.Pkg13Transitions09.keys_ev' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg13Transitions09.keys_ev

/-- info: 'SvelteRender.Pkg13Transitions09.inst_ev' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg13Transitions09.inst_ev

/-- info: 'SvelteRender.Pkg13Transitions09.fill_ev' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg13Transitions09.fill_ev

/-- info: 'SvelteRender.Pkg13Transitions09.mem_ids_upd' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg13Transitions09.mem_ids_upd

/-- info: 'SvelteRender.Pkg13Transitions09.tOfO_ids' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg13Transitions09.tOfO_ids

/-- info: 'SvelteRender.Pkg13Transitions09.mOfO_fst' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg13Transitions09.mOfO_fst

/-- info: 'SvelteRender.Pkg13Transitions09.upd_ev' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg13Transitions09.upd_ev

/-- info: 'SvelteRender.Pkg13Transitions09.flush_sel' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg13Transitions09.flush_sel

/-- info: 'SvelteRender.Pkg13Transitions09.frame_slot' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg13Transitions09.frame_slot

/-- info: 'SvelteRender.Pkg13Transitions09.units_settle' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg13Transitions09.units_settle

/-- info: 'SvelteRender.Pkg13Transitions09.upd_unit' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg13Transitions09.upd_unit

/-- info: 'SvelteRender.Pkg13Transitions09.upd_unit_inv' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg13Transitions09.upd_unit_inv

/-- info: 'SvelteRender.Pkg13Transitions09.fill_unit' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg13Transitions09.fill_unit

/-- info: 'SvelteRender.Pkg13Transitions09.keys_units' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg13Transitions09.keys_units

/-- info: 'SvelteRender.Pkg13Transitions09.keys_units_mem' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg13Transitions09.keys_units_mem

/-- info: 'SvelteRender.Pkg13Transitions09.mem_units_append' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg13Transitions09.mem_units_append

/-- info: 'SvelteRender.Pkg13Transitions09.fill_unit_inv' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg13Transitions09.fill_unit_inv

/-- info: 'SvelteRender.Pkg13Transitions09.ready_done' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg13Transitions09.ready_done

/-- info: 'SvelteRender.Pkg13Transitions09.ready_group' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg13Transitions09.ready_group

/-- info: 'SvelteRender.Pkg13Transitions09.ready_filter' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg13Transitions09.ready_filter

/-- info: 'SvelteRender.Pkg13Transitions09.stl_append' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg13Transitions09.stl_append

/-- info: 'SvelteRender.Pkg13Transitions09.stl_sweep' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg13Transitions09.stl_sweep

/-- info: 'SvelteRender.Pkg13Transitions09.stl_keys' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg13Transitions09.stl_keys

/-- info: 'SvelteRender.Pkg13Transitions09.stl_inst' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg13Transitions09.stl_inst

/-- info: 'SvelteRender.Pkg13Transitions09.units_resume' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg13Transitions09.units_resume

/-- info: 'SvelteRender.Pkg13Transitions09.units_pause' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg13Transitions09.units_pause

/-- info: 'SvelteRender.Pkg13Transitions09.ready_map' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg13Transitions09.ready_map

/-- info: 'SvelteRender.Pkg13Transitions09.stl_map' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg13Transitions09.stl_map

/-- info: 'SvelteRender.Pkg13Transitions09.stl_resume' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg13Transitions09.stl_resume

/-- info: 'SvelteRender.Pkg13Transitions09.stl_pause' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg13Transitions09.stl_pause

/-- info: 'SvelteRender.Pkg13Transitions09.grp_own' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg13Transitions09.grp_own

/-- info: 'SvelteRender.Pkg13Transitions09.stl_upd' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg13Transitions09.stl_upd

/-- info: 'SvelteRender.Pkg13Transitions09.mem_settleSlot' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg13Transitions09.mem_settleSlot

/-- info: 'SvelteRender.Pkg13Transitions09.stl_settle' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg13Transitions09.stl_settle

/-- info: 'SvelteRender.Pkg13Transitions09.Reach.stl' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg13Transitions09.Reach.stl

/-- info: 'SvelteRender.Pkg13Transitions09.Stl.slot' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg13Transitions09.Stl.slot

/-- info: 'SvelteRender.Pkg13Transitions09.Ok.slot' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg13Transitions09.Ok.slot

/-- info: 'SvelteRender.Pkg13Transitions09.Ok.unit' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg13Transitions09.Ok.unit

/-- info: 'SvelteRender.Pkg13Transitions09.mem_leavs' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg13Transitions09.mem_leavs

/-- info: 'SvelteRender.Pkg13Transitions09.InS.leavs' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg13Transitions09.InS.leavs

/-- info: 'SvelteRender.Pkg13Transitions09.leavs_append' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg13Transitions09.leavs_append

/-- info: 'SvelteRender.Pkg13Transitions09.leavs_sweep' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg13Transitions09.leavs_sweep

/-- info: 'SvelteRender.Pkg13Transitions09.leavs_keys' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg13Transitions09.leavs_keys

/-- info: 'SvelteRender.Pkg13Transitions09.leavs_inst' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg13Transitions09.leavs_inst

/-- info: 'SvelteRender.Pkg13Transitions09.leavs_resume' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg13Transitions09.leavs_resume

/-- info: 'SvelteRender.Pkg13Transitions09.leavs_pause' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg13Transitions09.leavs_pause

/-- info: 'SvelteRender.Pkg13Transitions09.leavs_settle' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg13Transitions09.leavs_settle

/-- info: 'SvelteRender.Pkg13Transitions09.leavs_upd' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg13Transitions09.leavs_upd

/-- info: 'SvelteRender.Pkg13Transitions09.origin' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg13Transitions09.origin

/-- info: 'SvelteRender.Pkg13Transitions09.run_f' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg13Transitions09.run_f

/-- info: 'SvelteRender.Pkg13Transitions09.group_lt' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg13Transitions09.group_lt

/-- info: 'SvelteRender.Pkg13Transitions09.own_sub_els' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg13Transitions09.own_sub_els

/-- info: 'SvelteRender.Pkg13Transitions09.own_resume' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg13Transitions09.own_resume

/-- info: 'SvelteRender.Pkg13Transitions09.own_pause' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg13Transitions09.own_pause

/-- info: 'SvelteRender.Pkg13Transitions09.own_sweep' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg13Transitions09.own_sweep

/-- info: 'SvelteRender.Pkg13Transitions09.own_settle' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg13Transitions09.own_settle

/-- info: 'SvelteRender.Pkg13Transitions09.goneEvs_gone' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg13Transitions09.goneEvs_gone

/-- info: 'SvelteRender.Pkg13Transitions09.els_sweep' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg13Transitions09.els_sweep

/-- info: 'SvelteRender.Pkg13Transitions09.els_settle' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg13Transitions09.els_settle

/-- info: 'SvelteRender.Pkg13Transitions09.settle_unit_evs' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg13Transitions09.settle_unit_evs

/-- info: 'SvelteRender.Pkg13Transitions09.settle_slot_evs' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg13Transitions09.settle_slot_evs

/-- info: 'SvelteRender.Pkg13Transitions09.kept_append' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg13Transitions09.kept_append

/-- info: 'SvelteRender.Pkg13Transitions09.kept_sweep' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg13Transitions09.kept_sweep

/-- info: 'SvelteRender.Pkg13Transitions09.kept_upd' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg13Transitions09.kept_upd

/-- info: 'SvelteRender.Pkg13Transitions09.kept_sub_els' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg13Transitions09.kept_sub_els

/-- info: 'SvelteRender.Pkg13Transitions09.resume_evs' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg13Transitions09.resume_evs

/-- info: 'SvelteRender.Pkg13Transitions09.tOf_append' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg13Transitions09.tOf_append

/-- info: 'SvelteRender.Pkg13Transitions09.resume_mgrs' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg13Transitions09.resume_mgrs

/-- info: 'SvelteRender.Pkg13Transitions09.count_own' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg13Transitions09.count_own

/-- info: 'SvelteRender.Pkg13Transitions09.count_act' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg13Transitions09.count_act

/-- info: 'SvelteRender.Pkg13Transitions09.own_units' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg13Transitions09.own_units

/-- info: 'SvelteRender.Pkg13Transitions09.own_slot' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg13Transitions09.own_slot

/-- info: 'SvelteRender.Pkg13Transitions09.act_units' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg13Transitions09.act_units

/-- info: 'SvelteRender.Pkg13Transitions09.act_slot' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg13Transitions09.act_slot

/-- info: 'SvelteRender.Pkg13Transitions09.InOn.mem_own' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg13Transitions09.InOn.mem_own

/-- info: 'SvelteRender.Pkg13Transitions09.tOf_own' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg13Transitions09.tOf_own

/-- info: 'SvelteRender.Pkg13Transitions09.tOfO_own' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg13Transitions09.tOfO_own

/-- info: 'SvelteRender.Pkg13Transitions09.play_act' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg13Transitions09.play_act

/-- info: 'SvelteRender.Pkg13Transitions09.outro_unit' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg13Transitions09.outro_unit

/-- info: 'SvelteRender.Pkg13Transitions09.ok_elems' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg13Transitions09.ok_elems

/-- info: 'SvelteRender.Pkg13Transitions09.mem_mOf' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg13Transitions09.mem_mOf

/-- info: 'SvelteRender.Pkg13Transitions09.ok_outing' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg13Transitions09.ok_outing

/-- info: 'SvelteRender.Pkg13Transitions09.tOf_elems' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg13Transitions09.tOf_elems

/-- info: 'SvelteRender.Pkg13Transitions09.OnS.elems' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg13Transitions09.OnS.elems

/-- info: 'SvelteRender.Pkg13Transitions09.unit_elems' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg13Transitions09.unit_elems

/-- info: 'SvelteRender.Pkg13Transitions09.goneEvs_td' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg13Transitions09.goneEvs_td

/-- info: 'SvelteRender.Pkg13Transitions09.look_olds' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg13Transitions09.look_olds

/-- info: 'SvelteRender.Pkg13Transitions09.Rd.eval_congr' depends on axioms: [Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg13Transitions09.Rd.eval_congr

/-- info: 'SvelteRender.Pkg13Transitions09.updates_step' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg13Transitions09.updates_step

/-- info: 'SvelteRender.Pkg13Transitions09.slot_nodup' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg13Transitions09.slot_nodup

/-- info: 'SvelteRender.Pkg13Transitions09.kids_nodup' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg13Transitions09.kids_nodup

/-- info: 'SvelteRender.Pkg13Transitions09.removed_fate' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg13Transitions09.removed_fate

/-- info: 'SvelteRender.Pkg13Transitions09.mem_dirsOf' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg13Transitions09.mem_dirsOf

/-- info: 'SvelteRender.Pkg13Transitions09.done_no_out' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg13Transitions09.done_no_out

/-- info: 'SvelteRender.Pkg13Transitions09.outro_in_only' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg13Transitions09.outro_in_only

/-- info: 'SvelteRender.Pkg13Transitions09.outro_immediate' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg13Transitions09.outro_immediate

/-- info: 'SvelteRender.Pkg13Transitions09.outro_plays' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg13Transitions09.outro_plays

/-- info: 'SvelteRender.Pkg13Transitions09.outro_local' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg13Transitions09.outro_local

/-- info: 'SvelteRender.Pkg13Transitions09.outro_global' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg13Transitions09.outro_global

/-- info: 'SvelteRender.Pkg13Transitions09.inGroup_leaving' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg13Transitions09.inGroup_leaving

/-- info: 'SvelteRender.Pkg13Transitions09.frame_gone' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg13Transitions09.frame_gone

/-- info: 'SvelteRender.Pkg13Transitions09.stays_doc' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg13Transitions09.stays_doc

/-- info: 'SvelteRender.Pkg13Transitions09.gone_doc' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg13Transitions09.gone_doc

/-- info: 'SvelteRender.Pkg13Transitions09.outro_wait_start' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg13Transitions09.outro_wait_start

/-- info: 'SvelteRender.Pkg13Transitions09.outro_wait' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg13Transitions09.outro_wait

/-- info: 'SvelteRender.Pkg13Transitions09.outro_wait_end' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg13Transitions09.outro_wait_end

/-- info: 'SvelteRender.Pkg13Transitions09.over_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg13Transitions09.over_iff

/-- info: 'SvelteRender.Pkg13Transitions09.outro_group_start' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg13Transitions09.outro_group_start

/-- info: 'SvelteRender.Pkg13Transitions09.outro_group' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg13Transitions09.outro_group

/-- info: 'SvelteRender.Pkg13Transitions09.outro_resume' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg13Transitions09.outro_resume

/-- info: 'SvelteRender.Pkg13Transitions09.resume_both' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg13Transitions09.resume_both

/-- info: 'SvelteRender.Pkg13Transitions09.resume_out' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg13Transitions09.resume_out

/-- info: 'SvelteRender.Pkg13Transitions09.resume_in' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg13Transitions09.resume_in

/-- info: 'SvelteRender.Pkg13Transitions09.nested_global_resume' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg13Transitions09.nested_global_resume

/-- info: 'SvelteRender.Pkg13Transitions09.inS_trans' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg13Transitions09.inS_trans

/-- info: 'SvelteRender.Pkg13Transitions09.onS_enc' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg13Transitions09.onS_enc

/-- info: 'SvelteRender.Pkg13Transitions09.resume_removed' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg13Transitions09.resume_removed

/-- info: 'SvelteRender.Pkg13Transitions09.outro_inert' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg13Transitions09.outro_inert

/-- info: 'SvelteRender.Pkg13Transitions09.leaving_inert' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg13Transitions09.leaving_inert

/-- info: 'SvelteRender.Pkg13Transitions09.resume_inert' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg13Transitions09.resume_inert

/-- info: 'SvelteRender.Pkg13Transitions09.teardown_view' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg13Transitions09.teardown_view

/-- info: 'SvelteRender.Pkg13Transitions09.teardown_view_flush' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg13Transitions09.teardown_view_flush

/-- info: 'SvelteRender.Pkg13Transitions09.svelte_element_reselect' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg13Transitions09.svelte_element_reselect

/-- info: 'SvelteRender.Pkg13Transitions09.Examples.reach_W₁' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg13Transitions09.Examples.reach_W₁

/-- info: 'SvelteRender.Pkg13Transitions09.Examples.reach_W₂' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg13Transitions09.Examples.reach_W₂

/-- info: 'SvelteRender.Pkg13Transitions09.shown_stays' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg13Transitions09.shown_stays

/-- info: 'SvelteRender.Pkg13Transitions09.goneEvs_teardown' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg13Transitions09.goneEvs_teardown

/-- info: 'SvelteRender.Pkg13Transitions09.sweep_teardown' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg13Transitions09.sweep_teardown

/-- info: 'SvelteRender.Pkg13Transitions09.settle_teardown' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg13Transitions09.settle_teardown

/-- info: 'SvelteRender.Pkg13Transitions09.teardown_view_only' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg13Transitions09.teardown_view_only

/-- info: 'SvelteRender.Pkg13Transitions09.tds_pause' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg13Transitions09.tds_pause

/-- info: 'SvelteRender.Pkg13Transitions09.tds_resume' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg13Transitions09.tds_resume

/-- info: 'SvelteRender.Pkg13Transitions09.unit_tds' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg13Transitions09.unit_tds

/-- info: 'SvelteRender.Pkg13Transitions09.keys_no_teardown' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg13Transitions09.keys_no_teardown

/-- info: 'SvelteRender.Pkg13Transitions09.inst_no_teardown' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg13Transitions09.inst_no_teardown

/-- info: 'SvelteRender.Pkg13Transitions09.inEv_no_teardown' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg13Transitions09.inEv_no_teardown

/-- info: 'SvelteRender.Pkg13Transitions09.outEv_no_teardown' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg13Transitions09.outEv_no_teardown

/-- info: 'SvelteRender.Pkg13Transitions09.upd_teardown' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg13Transitions09.upd_teardown

/-- info: 'SvelteRender.Pkg13Transitions09.teardown_flush_only' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg13Transitions09.teardown_flush_only

/-- info: 'SvelteRender.Pkg13Transitions09.teardown_flush_group' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg13Transitions09.teardown_flush_group

/-- info: 'SvelteRender.Pkg13Transitions09.elems_recsOf' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg13Transitions09.elems_recsOf

/-- info: 'SvelteRender.Pkg13Transitions09.OldOrNew.mono' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg13Transitions09.OldOrNew.mono

/-- info: 'SvelteRender.Pkg13Transitions09.elems_append' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg13Transitions09.elems_append

/-- info: 'SvelteRender.Pkg13Transitions09.elems_sweep' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg13Transitions09.elems_sweep

/-- info: 'SvelteRender.Pkg13Transitions09.recsOf_pause' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg13Transitions09.recsOf_pause

/-- info: 'SvelteRender.Pkg13Transitions09.recsOf_resume' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg13Transitions09.recsOf_resume

/-- info: 'SvelteRender.Pkg13Transitions09.new_keys' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg13Transitions09.new_keys

/-- info: 'SvelteRender.Pkg13Transitions09.new_inst' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg13Transitions09.new_inst

/-- info: 'SvelteRender.Pkg13Transitions09.old_or_new' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg13Transitions09.old_or_new

/-- info: 'SvelteRender.Pkg13Transitions09.recsOf_settle' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg13Transitions09.recsOf_settle

/-- info: 'SvelteRender.Pkg13Transitions09.inert0_created' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg13Transitions09.inert0_created

/-- info: 'SvelteRender.Pkg13Transitions09.inert0_start' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg13Transitions09.inert0_start
