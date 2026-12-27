/-
  Annex D.6 (SvelteRender), work package 13-transitions-10: the axioms of its theorems.
  See spec/93-annex-d-formal/06-render.md.
-/
import SvelteRender.Pkg13Transitions10Examples

/-- info: 'SvelteRender.Pkg13Transitions10.Later.refl' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg13Transitions10.Later.refl

/-- info: 'SvelteRender.Pkg13Transitions10.Later.trans' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg13Transitions10.Later.trans

/-- info: 'SvelteRender.Pkg13Transitions10.Grow.refl' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg13Transitions10.Grow.refl

/-- info: 'SvelteRender.Pkg13Transitions10.Grow.trans' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg13Transitions10.Grow.trans

/-- info: 'SvelteRender.Pkg13Transitions10.LogOK.grow' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg13Transitions10.LogOK.grow

/-- info: 'SvelteRender.Pkg13Transitions10.getElem?_setRun' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg13Transitions10.getElem?_setRun

/-- info: 'SvelteRender.Pkg13Transitions10.grow_setRun' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg13Transitions10.grow_setRun

/-- info: 'SvelteRender.Pkg13Transitions10.grow_push' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg13Transitions10.grow_push

/-- info: 'SvelteRender.Pkg13Transitions10.inv_setRun' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg13Transitions10.inv_setRun

/-- info: 'SvelteRender.Pkg13Transitions10.inv_add' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg13Transitions10.inv_add

/-- info: 'SvelteRender.Pkg13Transitions10.inv_setLatest' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg13Transitions10.inv_setLatest

/-- info: 'SvelteRender.Pkg13Transitions10.inv_push' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg13Transitions10.inv_push

/-- info: 'SvelteRender.Pkg13Transitions10.inv_setAnim_none' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg13Transitions10.inv_setAnim_none

/-- info: 'SvelteRender.Pkg13Transitions10.Base.refl' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg13Transitions10.Base.refl

/-- info: 'SvelteRender.Pkg13Transitions10.Base.trans' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg13Transitions10.Base.trans

/-- info: 'SvelteRender.Pkg13Transitions10.base_setRun' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg13Transitions10.base_setRun

/-- info: 'SvelteRender.Pkg13Transitions10.base_add' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg13Transitions10.base_add

/-- info: 'SvelteRender.Pkg13Transitions10.base_setLatest' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg13Transitions10.base_setLatest

/-- info: 'SvelteRender.Pkg13Transitions10.base_setAnim' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg13Transitions10.base_setAnim

/-- info: 'SvelteRender.Pkg13Transitions10.base_push' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg13Transitions10.base_push

/-- info: 'SvelteRender.Pkg13Transitions10.Same.refl' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg13Transitions10.Same.refl

/-- info: 'SvelteRender.Pkg13Transitions10.Same.trans' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg13Transitions10.Same.trans

/-- info: 'SvelteRender.Pkg13Transitions10.Trans.trans' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg13Transitions10.Trans.trans

/-- info: 'SvelteRender.Pkg13Transitions10.Trans.refl' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg13Transitions10.Trans.refl

/-- info: 'SvelteRender.Pkg13Transitions10.trans_foldl' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg13Transitions10.trans_foldl

/-- info: 'SvelteRender.Pkg13Transitions10.trans_setRun' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg13Transitions10.trans_setRun

/-- info: 'SvelteRender.Pkg13Transitions10.trans_add' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg13Transitions10.trans_add

/-- info: 'SvelteRender.Pkg13Transitions10.trans_setLatest' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg13Transitions10.trans_setLatest

/-- info: 'SvelteRender.Pkg13Transitions10.trans_push' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg13Transitions10.trans_push

/-- info: 'SvelteRender.Pkg13Transitions10.later_abort' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg13Transitions10.later_abort

/-- info: 'SvelteRender.Pkg13Transitions10.RunOK.abort' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg13Transitions10.RunOK.abort

/-- info: 'SvelteRender.Pkg13Transitions10.inv_abortRun' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg13Transitions10.inv_abortRun

/-- info: 'SvelteRender.Pkg13Transitions10.trans_abortRun' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg13Transitions10.trans_abortRun

/-- info: 'SvelteRender.Pkg13Transitions10.trans_abortOpt' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg13Transitions10.trans_abortOpt

/-- info: 'SvelteRender.Pkg13Transitions10.Trans.tr' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg13Transitions10.Trans.tr

/-- info: 'SvelteRender.Pkg13Transitions10.trans_finishRun' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg13Transitions10.trans_finishRun

/-- info: 'SvelteRender.Pkg13Transitions10.trans_startRun' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg13Transitions10.trans_startRun

/-- info: 'SvelteRender.Pkg13Transitions10.trans_request' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg13Transitions10.trans_request

/-- info: 'SvelteRender.Pkg13Transitions10.trans_transitionIn' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg13Transitions10.trans_transitionIn

/-- info: 'SvelteRender.Pkg13Transitions10.trans_transitionOut' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg13Transitions10.trans_transitionOut

/-- info: 'SvelteRender.Pkg13Transitions10.trans_intros' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg13Transitions10.trans_intros

/-- info: 'SvelteRender.Pkg13Transitions10.trans_outros' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg13Transitions10.trans_outros

/-- info: 'SvelteRender.Pkg13Transitions10.dur_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg13Transitions10.dur_eq

/-- info: 'SvelteRender.Pkg13Transitions10.endsAt_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg13Transitions10.endsAt_eq

/-- info: 'SvelteRender.Pkg13Transitions10.Trans.step' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg13Transitions10.Trans.step

/-- info: 'SvelteRender.Pkg13Transitions10.modify_modify' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg13Transitions10.modify_modify

/-- info: 'SvelteRender.Pkg13Transitions10.finishRun_anim' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg13Transitions10.finishRun_anim

/-- info: 'SvelteRender.Pkg13Transitions10.startRun_anim' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg13Transitions10.startRun_anim

/-- info: 'SvelteRender.Pkg13Transitions10.later_finX' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg13Transitions10.later_finX

/-- info: 'SvelteRender.Pkg13Transitions10.runOK_finX' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg13Transitions10.runOK_finX

/-- info: 'SvelteRender.Pkg13Transitions10.step_finA' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg13Transitions10.step_finA

/-- info: 'SvelteRender.Pkg13Transitions10.step_beginRun' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg13Transitions10.step_beginRun

/-- info: 'SvelteRender.Pkg13Transitions10.step_advance' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg13Transitions10.step_advance

/-- info: 'SvelteRender.Pkg13Transitions10.fold_steps' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg13Transitions10.fold_steps

/-- info: 'SvelteRender.Pkg13Transitions10.beginX_el' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg13Transitions10.beginX_el

/-- info: 'SvelteRender.Pkg13Transitions10.advX_el' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg13Transitions10.advX_el

/-- info: 'SvelteRender.Pkg13Transitions10.inv_sweep' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg13Transitions10.inv_sweep

/-- info: 'SvelteRender.Pkg13Transitions10.finish_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg13Transitions10.finish_spec

/-- info: 'SvelteRender.Pkg13Transitions10.beginX_begun' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg13Transitions10.beginX_begun

/-- info: 'SvelteRender.Pkg13Transitions10.tight_endX' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg13Transitions10.tight_endX

/-- info: 'SvelteRender.Pkg13Transitions10.calls_append' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg13Transitions10.calls_append

/-- info: 'SvelteRender.Pkg13Transitions10.calls_none' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg13Transitions10.calls_none

/-- info: 'SvelteRender.Pkg13Transitions10.calls_ext' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg13Transitions10.calls_ext

/-- info: 'SvelteRender.Pkg13Transitions10.dropAnim_inv' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg13Transitions10.dropAnim_inv

/-- info: 'SvelteRender.Pkg13Transitions10.Rest.refl' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg13Transitions10.Rest.refl

/-- info: 'SvelteRender.Pkg13Transitions10.Rest.trans' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg13Transitions10.Rest.trans

/-- info: 'SvelteRender.Pkg13Transitions10.dropAnim_rest' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg13Transitions10.dropAnim_rest

/-- info: 'SvelteRender.Pkg13Transitions10.modify_last' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg13Transitions10.modify_last

/-- info: 'SvelteRender.Pkg13Transitions10.applyAnim_launch' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg13Transitions10.applyAnim_launch

/-- info: 'SvelteRender.Pkg13Transitions10.inv_launch' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg13Transitions10.inv_launch

/-- info: 'SvelteRender.Pkg13Transitions10.foldl_dropAnim_inv' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg13Transitions10.foldl_dropAnim_inv

/-- info: 'SvelteRender.Pkg13Transitions10.foldl_dropAnim_rest' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg13Transitions10.foldl_dropAnim_rest

/-- info: 'SvelteRender.Pkg13Transitions10.filterMap_filter' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg13Transitions10.filterMap_filter

/-- info: 'SvelteRender.Pkg13Transitions10.dropAnim_effects' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg13Transitions10.dropAnim_effects

/-- info: 'SvelteRender.Pkg13Transitions10.measured_effects' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg13Transitions10.measured_effects

/-- info: 'SvelteRender.Pkg13Transitions10.Sim.dom' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg13Transitions10.Sim.dom

/-- info: 'SvelteRender.Pkg13Transitions10.modify_append_lt' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg13Transitions10.modify_append_lt

/-- info: 'SvelteRender.Pkg13Transitions10.Sim.drop' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg13Transitions10.Sim.drop

/-- info: 'SvelteRender.Pkg13Transitions10.applyAnim_same' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg13Transitions10.applyAnim_same

/-- info: 'SvelteRender.Pkg13Transitions10.fold_apply' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg13Transitions10.fold_apply

/-- info: 'SvelteRender.Pkg13Transitions10.inv_applyAnim' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg13Transitions10.inv_applyAnim

/-- info: 'SvelteRender.Pkg13Transitions10.applyAnim_other' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg13Transitions10.applyAnim_other

/-- info: 'SvelteRender.Pkg13Transitions10.fold_other' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg13Transitions10.fold_other

/-- info: 'SvelteRender.Pkg13Transitions10.fold_new' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg13Transitions10.fold_new

/-- info: 'SvelteRender.Pkg13Transitions10.mem_expected' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg13Transitions10.mem_expected

/-- info: 'SvelteRender.Pkg13Transitions10.expected_sublist' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg13Transitions10.expected_sublist

/-- info: 'SvelteRender.Pkg13Transitions10.Inv.congr' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg13Transitions10.Inv.congr

/-- info: 'SvelteRender.Pkg13Transitions10.inj_of_nodup' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg13Transitions10.inj_of_nodup

/-- info: 'SvelteRender.Pkg13Transitions10.nodup_map' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg13Transitions10.nodup_map

/-- info: 'SvelteRender.Pkg13Transitions10.find_key' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg13Transitions10.find_key

/-- info: 'SvelteRender.Pkg13Transitions10.mem_present' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg13Transitions10.mem_present

/-- info: 'SvelteRender.Pkg13Transitions10.present_keys' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg13Transitions10.present_keys

/-- info: 'SvelteRender.Pkg13Transitions10.moving_nodup' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg13Transitions10.moving_nodup

/-- info: 'SvelteRender.Pkg13Transitions10.mem_moving' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg13Transitions10.mem_moving

/-- info: 'SvelteRender.Pkg13Transitions10.resume_fold' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg13Transitions10.resume_fold

/-- info: 'SvelteRender.Pkg13Transitions10.resumeAll_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg13Transitions10.resumeAll_spec

/-- info: 'SvelteRender.Pkg13Transitions10.mem_resumedEls' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg13Transitions10.mem_resumedEls

/-- info: 'SvelteRender.Pkg13Transitions10.place_items' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg13Transitions10.place_items

/-- info: 'SvelteRender.Pkg13Transitions10.mem_news' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg13Transitions10.mem_news

/-- info: 'SvelteRender.Pkg13Transitions10.elAfter_old' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg13Transitions10.elAfter_old

/-- info: 'SvelteRender.Pkg13Transitions10.elAfter_new' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg13Transitions10.elAfter_new

/-- info: 'SvelteRender.Pkg13Transitions10.idxOf_inj' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg13Transitions10.idxOf_inj

/-- info: 'SvelteRender.Pkg13Transitions10.elAfter_inj' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg13Transitions10.elAfter_inj

/-- info: 'SvelteRender.Pkg13Transitions10.place_ok' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg13Transitions10.place_ok

/-- info: 'SvelteRender.Pkg13Transitions10.outros_fold' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg13Transitions10.outros_fold

/-- info: 'SvelteRender.Pkg13Transitions10.lookup_none' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg13Transitions10.lookup_none

/-- info: 'SvelteRender.Pkg13Transitions10.pauseAll_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg13Transitions10.pauseAll_spec

/-- info: 'SvelteRender.Pkg13Transitions10.mem_removed_placed' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg13Transitions10.mem_removed_placed

/-- info: 'SvelteRender.Pkg13Transitions10.Same.congr' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg13Transitions10.Same.congr

/-- info: 'SvelteRender.Pkg13Transitions10.elAfter_congr' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg13Transitions10.elAfter_congr

/-- info: 'SvelteRender.Pkg13Transitions10.placed_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg13Transitions10.placed_spec

/-- info: 'SvelteRender.Pkg13Transitions10.updated_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg13Transitions10.updated_spec

/-- info: 'SvelteRender.Pkg13Transitions10.Updated.shape' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg13Transitions10.Updated.shape

/-- info: 'SvelteRender.Pkg13Transitions10.Items.env' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg13Transitions10.Items.env

/-- info: 'SvelteRender.Pkg13Transitions10.startState_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg13Transitions10.startState_spec

/-- info: 'SvelteRender.Pkg13Transitions10.finished_filter' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg13Transitions10.finished_filter

/-- info: 'SvelteRender.Pkg13Transitions10.finished_items' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg13Transitions10.finished_items

/-- info: 'SvelteRender.Pkg13Transitions10.finished_tight' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg13Transitions10.finished_tight

/-- info: 'SvelteRender.Pkg13Transitions10.endX_aborted' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg13Transitions10.endX_aborted

/-- info: 'SvelteRender.Pkg13Transitions10.endX_tight' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg13Transitions10.endX_tight

/-- info: 'SvelteRender.Pkg13Transitions10.not_gone' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg13Transitions10.not_gone

/-- info: 'SvelteRender.Pkg13Transitions10.flush_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg13Transitions10.flush_spec

/-- info: 'SvelteRender.Pkg13Transitions10.good_mount' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg13Transitions10.good_mount

/-- info: 'SvelteRender.Pkg13Transitions10.runOK_later' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg13Transitions10.runOK_later

/-- info: 'SvelteRender.Pkg13Transitions10.inv_later' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg13Transitions10.inv_later

/-- info: 'SvelteRender.Pkg13Transitions10.frame_eq' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg13Transitions10.frame_eq

/-- info: 'SvelteRender.Pkg13Transitions10.tickRun_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg13Transitions10.tickRun_spec

/-- info: 'SvelteRender.Pkg13Transitions10.ticks_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg13Transitions10.ticks_spec

/-- info: 'SvelteRender.Pkg13Transitions10.frame_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg13Transitions10.frame_spec

/-- info: 'SvelteRender.Pkg13Transitions10.good_step' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg13Transitions10.good_step

/-- info: 'SvelteRender.Pkg13Transitions10.reach_good' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg13Transitions10.reach_good

/-- info: 'SvelteRender.Pkg13Transitions10.takeWhile_split' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg13Transitions10.takeWhile_split

/-- info: 'SvelteRender.Pkg13Transitions10.same_iff' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg13Transitions10.same_iff

/-- info: 'SvelteRender.Pkg13Transitions10.animate_run' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg13Transitions10.animate_run

/-- info: 'SvelteRender.Pkg13Transitions10.animate_document' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg13Transitions10.animate_document

/-- info: 'SvelteRender.Pkg13Transitions10.animate_unchanged' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg13Transitions10.animate_unchanged

/-- info: 'SvelteRender.Pkg13Transitions10.animate_resumed' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg13Transitions10.animate_resumed

/-- info: 'SvelteRender.Pkg13Transitions10.calls_ticks' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg13Transitions10.calls_ticks

/-- info: 'SvelteRender.Pkg13Transitions10.animate_only_flush' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg13Transitions10.animate_only_flush

/-- info: 'SvelteRender.Pkg13Transitions10.animate_params' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg13Transitions10.animate_params

/-- info: 'SvelteRender.Pkg13Transitions10.animate_play_run' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg13Transitions10.animate_play_run

/-- info: 'SvelteRender.Pkg13Transitions10.animate_play' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg13Transitions10.animate_play

/-- info: 'SvelteRender.Pkg13Transitions10.animate_progress' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg13Transitions10.animate_progress

/-- info: 'SvelteRender.Pkg13Transitions10.animate_ticks' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg13Transitions10.animate_ticks

/-- info: 'SvelteRender.Pkg13Transitions10.animate_begins' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg13Transitions10.animate_begins

/-- info: 'SvelteRender.Pkg13Transitions10.mem_ticks' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg13Transitions10.mem_ticks

/-- info: 'SvelteRender.Pkg13Transitions10.animate_play_frame' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg13Transitions10.animate_play_frame

/-- info: 'SvelteRender.Pkg13Transitions10.animate_play_flush' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg13Transitions10.animate_play_flush

/-- info: 'SvelteRender.Pkg13Transitions10.animate_no_events' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg13Transitions10.animate_no_events

/-- info: 'SvelteRender.Pkg13Transitions10.dirs_setRun' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg13Transitions10.dirs_setRun

/-- info: 'SvelteRender.Pkg13Transitions10.dirs_finishRun' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg13Transitions10.dirs_finishRun

/-- info: 'SvelteRender.Pkg13Transitions10.dirs_startRun' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg13Transitions10.dirs_startRun

/-- info: 'SvelteRender.Pkg13Transitions10.dirs_beginRun' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg13Transitions10.dirs_beginRun

/-- info: 'SvelteRender.Pkg13Transitions10.dirs_advance' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg13Transitions10.dirs_advance

/-- info: 'SvelteRender.Pkg13Transitions10.dirs_foldl' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg13Transitions10.dirs_foldl

/-- info: 'SvelteRender.Pkg13Transitions10.dirs_finish' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg13Transitions10.dirs_finish

/-- info: 'SvelteRender.Pkg13Transitions10.onlyAnims_step' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg13Transitions10.onlyAnims_step

/-- info: 'SvelteRender.Pkg13Transitions10.animate_silent' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg13Transitions10.animate_silent

/-- info: 'SvelteRender.Pkg13Transitions10.animate_abort' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg13Transitions10.animate_abort

/-- info: 'SvelteRender.Pkg13Transitions10.mem_fixIds' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg13Transitions10.mem_fixIds

/-- info: 'SvelteRender.Pkg13Transitions10.flush_inline' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg13Transitions10.flush_inline

/-- info: 'SvelteRender.Pkg13Transitions10.animate_fix_document' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg13Transitions10.animate_fix_document

/-- info: 'SvelteRender.Pkg13Transitions10.animate_fix_out' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg13Transitions10.animate_fix_out

/-- info: 'SvelteRender.Pkg13Transitions10.animate_fix' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg13Transitions10.animate_fix

/-- info: 'SvelteRender.Pkg13Transitions10.animate_fix_positioned' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg13Transitions10.animate_fix_positioned

/-- info: 'SvelteRender.Pkg13Transitions10.leaving_step' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg13Transitions10.leaving_step

/-- info: 'SvelteRender.Pkg13Transitions10.animate_unfix' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg13Transitions10.animate_unfix

/-- info: 'SvelteRender.Pkg13Transitions10.animate_styles' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg13Transitions10.animate_styles

/-- info: 'SvelteRender.Pkg13Transitions10.animate_play_delay_only' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg13Transitions10.animate_play_delay_only

/-- info: 'SvelteRender.Pkg13Transitions10.applyAnim_log' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg13Transitions10.applyAnim_log

/-- info: 'SvelteRender.Pkg13Transitions10.fold_log' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg13Transitions10.fold_log

/-- info: 'SvelteRender.Pkg13Transitions10.fold_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg13Transitions10.fold_zero

/-- info: 'SvelteRender.Pkg13Transitions10.animate_play_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg13Transitions10.animate_play_zero

/-- info: 'SvelteRender.Pkg13Transitions10.Quiet.refl' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg13Transitions10.Quiet.refl

/-- info: 'SvelteRender.Pkg13Transitions10.Quiet.trans' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg13Transitions10.Quiet.trans

/-- info: 'SvelteRender.Pkg13Transitions10.quiet_of' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg13Transitions10.quiet_of

/-- info: 'SvelteRender.Pkg13Transitions10.quiet_foldl' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg13Transitions10.quiet_foldl

/-- info: 'SvelteRender.Pkg13Transitions10.quiet_setRun' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg13Transitions10.quiet_setRun

/-- info: 'SvelteRender.Pkg13Transitions10.quiet_add' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg13Transitions10.quiet_add

/-- info: 'SvelteRender.Pkg13Transitions10.quiet_abortRun' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg13Transitions10.quiet_abortRun

/-- info: 'SvelteRender.Pkg13Transitions10.quiet_abortOpt' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg13Transitions10.quiet_abortOpt

/-- info: 'SvelteRender.Pkg13Transitions10.quiet_finishRun' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg13Transitions10.quiet_finishRun

/-- info: 'SvelteRender.Pkg13Transitions10.quiet_startRun' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg13Transitions10.quiet_startRun

/-- info: 'SvelteRender.Pkg13Transitions10.quiet_beginRun' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg13Transitions10.quiet_beginRun

/-- info: 'SvelteRender.Pkg13Transitions10.quiet_advance' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg13Transitions10.quiet_advance

/-- info: 'SvelteRender.Pkg13Transitions10.quiet_tickRun' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg13Transitions10.quiet_tickRun

/-- info: 'SvelteRender.Pkg13Transitions10.quiet_push' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg13Transitions10.quiet_push

/-- info: 'SvelteRender.Pkg13Transitions10.quiet_request' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg13Transitions10.quiet_request

/-- info: 'SvelteRender.Pkg13Transitions10.quiet_transitionIn' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg13Transitions10.quiet_transitionIn

/-- info: 'SvelteRender.Pkg13Transitions10.quiet_transitionOut' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg13Transitions10.quiet_transitionOut

/-- info: 'SvelteRender.Pkg13Transitions10.quiet_intros' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg13Transitions10.quiet_intros

/-- info: 'SvelteRender.Pkg13Transitions10.quiet_outros' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg13Transitions10.quiet_outros

/-- info: 'SvelteRender.Pkg13Transitions10.quiet_pauseAll' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg13Transitions10.quiet_pauseAll

/-- info: 'SvelteRender.Pkg13Transitions10.quiet_place' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg13Transitions10.quiet_place

/-- info: 'SvelteRender.Pkg13Transitions10.quiet_fix' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg13Transitions10.quiet_fix

/-- info: 'SvelteRender.Pkg13Transitions10.quiet_unfix' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg13Transitions10.quiet_unfix

/-- info: 'SvelteRender.Pkg13Transitions10.quiet_resumeAll' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg13Transitions10.quiet_resumeAll

/-- info: 'SvelteRender.Pkg13Transitions10.quiet_env' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg13Transitions10.quiet_env

/-- info: 'SvelteRender.Pkg13Transitions10.quiet_startState' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg13Transitions10.quiet_startState

/-- info: 'SvelteRender.Pkg13Transitions10.quiet_applyAnim' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg13Transitions10.quiet_applyAnim

/-- info: 'SvelteRender.Pkg13Transitions10.quiet_finish' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg13Transitions10.quiet_finish

/-- info: 'SvelteRender.Pkg13Transitions10.animate_aborted' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg13Transitions10.animate_aborted

/-- info: 'SvelteRender.Pkg13Transitions10.animate_unfix_unchanged' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg13Transitions10.animate_unfix_unchanged

/-- info: 'SvelteRender.Pkg13Transitions10.leaving_flush' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg13Transitions10.leaving_flush
