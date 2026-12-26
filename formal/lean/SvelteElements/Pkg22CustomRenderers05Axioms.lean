/-
  Annex D.12 (SvelteElements), package "22-custom-renderers-05": the axioms of the theorems
  (sec-annex-d-lean-checking).
-/
import SvelteElements.Pkg22CustomRenderers05
import SvelteElements.Pkg22CustomRenderers05Call
import SvelteElements.Pkg22CustomRenderers05Trace
import SvelteElements.Pkg22CustomRenderers05Life
import SvelteElements.Pkg22CustomRenderers05Tags
import SvelteElements.Pkg22CustomRenderers05Reqs
import SvelteElements.Pkg22CustomRenderers05Kept
import SvelteElements.Pkg22CustomRenderers05On
import SvelteElements.Pkg22CustomRenderers05Examples

/-- info: 'SvelteElements.Pkg22CustomRenderers05.execP_ret' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteElements.Pkg22CustomRenderers05.execP_ret

/-- info: 'SvelteElements.Pkg22CustomRenderers05.execP_throw' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteElements.Pkg22CustomRenderers05.execP_throw

/-- info: 'SvelteElements.Pkg22CustomRenderers05.execP_fire' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteElements.Pkg22CustomRenderers05.execP_fire

/-- info: 'SvelteElements.Pkg22CustomRenderers05.runP_quiet' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteElements.Pkg22CustomRenderers05.runP_quiet

/-- info: 'SvelteElements.Pkg22CustomRenderers05.execP_quiet' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteElements.Pkg22CustomRenderers05.execP_quiet

/-- info: 'SvelteElements.Pkg22CustomRenderers05.callH_eq' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteElements.Pkg22CustomRenderers05.callH_eq

/-- info: 'SvelteElements.Pkg22CustomRenderers05.listener_context' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteElements.Pkg22CustomRenderers05.listener_context

/-- info: 'SvelteElements.Pkg22CustomRenderers05.listener_call' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteElements.Pkg22CustomRenderers05.listener_call

/-- info: 'SvelteElements.Pkg22CustomRenderers05.handler_observes' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteElements.Pkg22CustomRenderers05.handler_observes

/-- info: 'SvelteElements.Pkg22CustomRenderers05.Evo.append' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteElements.Pkg22CustomRenderers05.Evo.append

/-- info: 'SvelteElements.Pkg22CustomRenderers05.Evo.nodes' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteElements.Pkg22CustomRenderers05.Evo.nodes

/-- info: 'SvelteElements.Pkg22CustomRenderers05.destroy_evo' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteElements.Pkg22CustomRenderers05.destroy_evo

/-- info: 'SvelteElements.Pkg22CustomRenderers05.Evo.one_new' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteElements.Pkg22CustomRenderers05.Evo.one_new

/-- info: 'SvelteElements.Pkg22CustomRenderers05.Evo.one_upd' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteElements.Pkg22CustomRenderers05.Evo.one_upd

/-- info: 'SvelteElements.Pkg22CustomRenderers05.pickE_perm' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteElements.Pkg22CustomRenderers05.pickE_perm

/-- info: 'SvelteElements.Pkg22CustomRenderers05.eltsL_append' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteElements.Pkg22CustomRenderers05.eltsL_append

/-- info: 'SvelteElements.Pkg22CustomRenderers05.eltsL_perm' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteElements.Pkg22CustomRenderers05.eltsL_perm

/-- info: 'SvelteElements.Pkg22CustomRenderers05.ops_nodes' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteElements.Pkg22CustomRenderers05.ops_nodes

/-- info: 'SvelteElements.Pkg22CustomRenderers05.Evo.perm' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteElements.Pkg22CustomRenderers05.Evo.perm

/-- info: 'SvelteElements.Pkg22CustomRenderers05.upT_evo' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteElements.Pkg22CustomRenderers05.upT_evo

/-- info: 'SvelteElements.Pkg22CustomRenderers05.upL_evo' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteElements.Pkg22CustomRenderers05.upL_evo

/-- info: 'SvelteElements.Pkg22CustomRenderers05.onEl_append' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteElements.Pkg22CustomRenderers05.onEl_append

/-- info: 'SvelteElements.Pkg22CustomRenderers05.onEl_one' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteElements.Pkg22CustomRenderers05.onEl_one

/-- info: 'SvelteElements.Pkg22CustomRenderers05.onEl_nil' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteElements.Pkg22CustomRenderers05.onEl_nil

/-- info: 'SvelteElements.Pkg22CustomRenderers05.subj_perm' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteElements.Pkg22CustomRenderers05.subj_perm

/-- info: 'SvelteElements.Pkg22CustomRenderers05.mem_deadOf' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteElements.Pkg22CustomRenderers05.mem_deadOf

/-- info: 'SvelteElements.Pkg22CustomRenderers05.deadOf_ids' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteElements.Pkg22CustomRenderers05.deadOf_ids

/-- info: 'SvelteElements.Pkg22CustomRenderers05.ids_unique' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteElements.Pkg22CustomRenderers05.ids_unique

/-- info: 'SvelteElements.Pkg22CustomRenderers05.step_lives' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteElements.Pkg22CustomRenderers05.step_lives

/-- info: 'SvelteElements.Pkg22CustomRenderers05.run_life' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteElements.Pkg22CustomRenderers05.run_life

/-- info: 'SvelteElements.Pkg22CustomRenderers05.shown_tags' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteElements.Pkg22CustomRenderers05.shown_tags

/-- info: 'SvelteElements.Pkg22CustomRenderers05.offOp_user' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteElements.Pkg22CustomRenderers05.offOp_user

/-- info: 'SvelteElements.Pkg22CustomRenderers05.tearRun_user' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteElements.Pkg22CustomRenderers05.tearRun_user

/-- info: 'SvelteElements.Pkg22CustomRenderers05.runOps_user' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteElements.Pkg22CustomRenderers05.runOps_user

/-- info: 'SvelteElements.Pkg22CustomRenderers05.tearActs_user' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteElements.Pkg22CustomRenderers05.tearActs_user

/-- info: 'SvelteElements.Pkg22CustomRenderers05.stepActs_user' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteElements.Pkg22CustomRenderers05.stepActs_user

/-- info: 'SvelteElements.Pkg22CustomRenderers05.acts_user' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteElements.Pkg22CustomRenderers05.acts_user

/-- info: 'SvelteElements.Pkg22CustomRenderers05.elDel_user' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteElements.Pkg22CustomRenderers05.elDel_user

/-- info: 'SvelteElements.Pkg22CustomRenderers05.elOff_user' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteElements.Pkg22CustomRenderers05.elOff_user

/-- info: 'SvelteElements.Pkg22CustomRenderers05.syncOps_attr' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteElements.Pkg22CustomRenderers05.syncOps_attr

/-- info: 'SvelteElements.Pkg22CustomRenderers05.elUpd_attr' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteElements.Pkg22CustomRenderers05.elUpd_attr

/-- info: 'SvelteElements.Pkg22CustomRenderers05.elDel_attr' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteElements.Pkg22CustomRenderers05.elDel_attr

/-- info: 'SvelteElements.Pkg22CustomRenderers05.elOff_attr' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteElements.Pkg22CustomRenderers05.elOff_attr

/-- info: 'SvelteElements.Pkg22CustomRenderers05.ops_x' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteElements.Pkg22CustomRenderers05.ops_x

/-- info: 'SvelteElements.Pkg22CustomRenderers05.fmap_congr' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in #print axioms SvelteElements.Pkg22CustomRenderers05.fmap_congr

/-- info: 'SvelteElements.Pkg22CustomRenderers05.flat_congr' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteElements.Pkg22CustomRenderers05.flat_congr

/-- info: 'SvelteElements.Pkg22CustomRenderers05.lisOn_step' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteElements.Pkg22CustomRenderers05.lisOn_step

/-- info: 'SvelteElements.Pkg22CustomRenderers05.lisOn_append' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteElements.Pkg22CustomRenderers05.lisOn_append

/-- info: 'SvelteElements.Pkg22CustomRenderers05.lisOn_calls' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteElements.Pkg22CustomRenderers05.lisOn_calls

/-- info: 'SvelteElements.Pkg22CustomRenderers05.life_rd' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteElements.Pkg22CustomRenderers05.life_rd

/-- info: 'SvelteElements.Pkg22CustomRenderers05.opsOf_append' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteElements.Pkg22CustomRenderers05.opsOf_append

/-- info: 'SvelteElements.Pkg22CustomRenderers05.attrOps_append' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteElements.Pkg22CustomRenderers05.attrOps_append

/-- info: 'SvelteElements.Pkg22CustomRenderers05.attrOps_one' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteElements.Pkg22CustomRenderers05.attrOps_one

/-- info: 'SvelteElements.Pkg22CustomRenderers05.wanted_late' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteElements.Pkg22CustomRenderers05.wanted_late

/-- info: 'SvelteElements.Pkg22CustomRenderers05.sync_same' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteElements.Pkg22CustomRenderers05.sync_same

/-- info: 'SvelteElements.Pkg22CustomRenderers05.fresh_nil' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteElements.Pkg22CustomRenderers05.fresh_nil

/-- info: 'SvelteElements.Pkg22CustomRenderers05.late_upd' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteElements.Pkg22CustomRenderers05.late_upd

/-- info: 'SvelteElements.Pkg22CustomRenderers05.late_life' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteElements.Pkg22CustomRenderers05.late_life

/-- info: 'SvelteElements.Pkg22CustomRenderers05.attached_rems' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteElements.Pkg22CustomRenderers05.attached_rems

/-- info: 'SvelteElements.Pkg22CustomRenderers05.attached_adds' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteElements.Pkg22CustomRenderers05.attached_adds

/-- info: 'SvelteElements.Pkg22CustomRenderers05.mem_stay' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteElements.Pkg22CustomRenderers05.mem_stay

/-- info: 'SvelteElements.Pkg22CustomRenderers05.mem_fresh' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteElements.Pkg22CustomRenderers05.mem_fresh

/-- info: 'SvelteElements.Pkg22CustomRenderers05.wanted_nodup' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteElements.Pkg22CustomRenderers05.wanted_nodup

/-- info: 'SvelteElements.Pkg22CustomRenderers05.attOK_upd' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteElements.Pkg22CustomRenderers05.attOK_upd

/-- info: 'SvelteElements.Pkg22CustomRenderers05.Always.left' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteElements.Pkg22CustomRenderers05.Always.left

/-- info: 'SvelteElements.Pkg22CustomRenderers05.attached_life' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteElements.Pkg22CustomRenderers05.attached_life

/-- info: 'SvelteElements.Pkg22CustomRenderers05.find_unique' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteElements.Pkg22CustomRenderers05.find_unique

/-- info: 'SvelteElements.Pkg22CustomRenderers05.att_handler' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteElements.Pkg22CustomRenderers05.att_handler

/-- info: 'SvelteElements.Pkg22CustomRenderers05.mem_wanted' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteElements.Pkg22CustomRenderers05.mem_wanted

/-- info: 'SvelteElements.Pkg22CustomRenderers05.onAdds_append' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteElements.Pkg22CustomRenderers05.onAdds_append

/-- info: 'SvelteElements.Pkg22CustomRenderers05.Matched.append' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteElements.Pkg22CustomRenderers05.Matched.append

/-- info: 'SvelteElements.Pkg22CustomRenderers05.Matched.of_mem' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in #print axioms SvelteElements.Pkg22CustomRenderers05.Matched.of_mem

/-- info: 'SvelteElements.Pkg22CustomRenderers05.Matched.mono' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteElements.Pkg22CustomRenderers05.Matched.mono

/-- info: 'SvelteElements.Pkg22CustomRenderers05.runOps_on' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteElements.Pkg22CustomRenderers05.runOps_on

/-- info: 'SvelteElements.Pkg22CustomRenderers05.OnOK.mem' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteElements.Pkg22CustomRenderers05.OnOK.mem

/-- info: 'SvelteElements.Pkg22CustomRenderers05.OnOK.more' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteElements.Pkg22CustomRenderers05.OnOK.more

/-- info: 'SvelteElements.Pkg22CustomRenderers05.startRun_on' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteElements.Pkg22CustomRenderers05.startRun_on

/-- info: 'SvelteElements.Pkg22CustomRenderers05.stepActs_on' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteElements.Pkg22CustomRenderers05.stepActs_on

/-- info: 'SvelteElements.Pkg22CustomRenderers05.elUpd_on' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteElements.Pkg22CustomRenderers05.elUpd_on

/-- info: 'SvelteElements.Pkg22CustomRenderers05.user_life' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteElements.Pkg22CustomRenderers05.user_life

/-- info: 'SvelteElements.Pkg22CustomRenderers05.on_toList' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteElements.Pkg22CustomRenderers05.on_toList

/-- info: 'SvelteElements.Pkg22CustomRenderers05.target_cases' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteElements.Pkg22CustomRenderers05.target_cases

/-- info: 'SvelteElements.Pkg22CustomRenderers05.lateEvs_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteElements.Pkg22CustomRenderers05.lateEvs_eq

/-- info: 'SvelteElements.Pkg22CustomRenderers05.late_tag' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteElements.Pkg22CustomRenderers05.late_tag

/-- info: 'SvelteElements.Pkg22CustomRenderers05.keyed_mem' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteElements.Pkg22CustomRenderers05.keyed_mem

/-- info: 'SvelteElements.Pkg22CustomRenderers05.merged_tag' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteElements.Pkg22CustomRenderers05.merged_tag

/-- info: 'SvelteElements.Pkg22CustomRenderers05.tagsL_append' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteElements.Pkg22CustomRenderers05.tagsL_append

/-- info: 'SvelteElements.Pkg22CustomRenderers05.AllTags.append' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteElements.Pkg22CustomRenderers05.AllTags.append

/-- info: 'SvelteElements.Pkg22CustomRenderers05.AllTags.nil' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteElements.Pkg22CustomRenderers05.AllTags.nil

/-- info: 'SvelteElements.Pkg22CustomRenderers05.tags_pre' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteElements.Pkg22CustomRenderers05.tags_pre

/-- info: 'SvelteElements.Pkg22CustomRenderers05.AllTags.pre' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteElements.Pkg22CustomRenderers05.AllTags.pre

/-- info: 'SvelteElements.Pkg22CustomRenderers05.allTags_marker' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteElements.Pkg22CustomRenderers05.allTags_marker

/-- info: 'SvelteElements.Pkg22CustomRenderers05.under_elN' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteElements.Pkg22CustomRenderers05.under_elN

/-- info: 'SvelteElements.Pkg22CustomRenderers05.AllTags.elem' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteElements.Pkg22CustomRenderers05.AllTags.elem

/-- info: 'SvelteElements.Pkg22CustomRenderers05.crossedE_tags' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteElements.Pkg22CustomRenderers05.crossedE_tags

/-- info: 'SvelteElements.Pkg22CustomRenderers05.wrapE_tags' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteElements.Pkg22CustomRenderers05.wrapE_tags

/-- info: 'SvelteElements.Pkg22CustomRenderers05.evPartsE_tags' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteElements.Pkg22CustomRenderers05.evPartsE_tags

/-- info: 'SvelteElements.Pkg22CustomRenderers05.tagsAt' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteElements.Pkg22CustomRenderers05.tagsAt

/-- info: 'SvelteElements.Pkg22CustomRenderers05.eval_tags' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteElements.Pkg22CustomRenderers05.eval_tags

/-- info: 'SvelteElements.Pkg22CustomRenderers05.fromTag_nodup' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteElements.Pkg22CustomRenderers05.fromTag_nodup

/-- info: 'SvelteElements.Pkg22CustomRenderers05.shown_ok' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteElements.Pkg22CustomRenderers05.shown_ok

/-- info: 'SvelteElements.Pkg22CustomRenderers05.attrCalls_life' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteElements.Pkg22CustomRenderers05.attrCalls_life

/-- info: 'SvelteElements.Pkg22CustomRenderers05.onCalls_life' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteElements.Pkg22CustomRenderers05.onCalls_life

/-- info: 'SvelteElements.Pkg22CustomRenderers05.callsOf_append' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteElements.Pkg22CustomRenderers05.callsOf_append

/-- info: 'SvelteElements.Pkg22CustomRenderers05.attrCalls_append' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteElements.Pkg22CustomRenderers05.attrCalls_append

/-- info: 'SvelteElements.Pkg22CustomRenderers05.runR_snoc' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteElements.Pkg22CustomRenderers05.runR_snoc

/-- info: 'SvelteElements.Pkg22CustomRenderers05.run_always' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteElements.Pkg22CustomRenderers05.run_always

/-- info: 'SvelteElements.Pkg22CustomRenderers05.el_life' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteElements.Pkg22CustomRenderers05.el_life

/-- info: 'SvelteElements.Pkg22CustomRenderers05.el_always' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteElements.Pkg22CustomRenderers05.el_always

/-- info: 'SvelteElements.Pkg22CustomRenderers05.life_src' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteElements.Pkg22CustomRenderers05.life_src

/-- info: 'SvelteElements.Pkg22CustomRenderers05.mounted_unique' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteElements.Pkg22CustomRenderers05.mounted_unique

/-- info: 'SvelteElements.Pkg22CustomRenderers05.update_el' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteElements.Pkg22CustomRenderers05.update_el

/-- info: 'SvelteElements.Pkg22CustomRenderers05.updSteps_calls' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteElements.Pkg22CustomRenderers05.updSteps_calls

/-- info: 'SvelteElements.Pkg22CustomRenderers05.listener_once' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteElements.Pkg22CustomRenderers05.listener_once

/-- info: 'SvelteElements.Pkg22CustomRenderers05.listener_current' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteElements.Pkg22CustomRenderers05.listener_current

/-- info: 'SvelteElements.Pkg22CustomRenderers05.handler_update' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteElements.Pkg22CustomRenderers05.handler_update

/-- info: 'SvelteElements.Pkg22CustomRenderers05.spread_attached' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteElements.Pkg22CustomRenderers05.spread_attached

/-- info: 'SvelteElements.Pkg22CustomRenderers05.spread_current' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteElements.Pkg22CustomRenderers05.spread_current

/-- info: 'SvelteElements.Pkg22CustomRenderers05.spread_update' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteElements.Pkg22CustomRenderers05.spread_update

/-- info: 'SvelteElements.Pkg22CustomRenderers05.destroy_no_remove' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteElements.Pkg22CustomRenderers05.destroy_no_remove

/-- info: 'SvelteElements.Pkg22CustomRenderers05.remove_only_nullish' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteElements.Pkg22CustomRenderers05.remove_only_nullish

/-- info: 'SvelteElements.Pkg22CustomRenderers05.destroyed_for_good' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteElements.Pkg22CustomRenderers05.destroyed_for_good

/-- info: 'SvelteElements.Pkg22CustomRenderers05.on_run' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteElements.Pkg22CustomRenderers05.on_run

/-- info: 'SvelteElements.Pkg22CustomRenderers05.on_off' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteElements.Pkg22CustomRenderers05.on_off

/-- info: 'SvelteElements.Pkg22CustomRenderers05.event_called' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteElements.Pkg22CustomRenderers05.event_called

/-- info: 'SvelteElements.Pkg22CustomRenderers05.on_called' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteElements.Pkg22CustomRenderers05.on_called

/-- info: 'SvelteElements.Pkg22CustomRenderers05.Examples.tree_ok' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteElements.Pkg22CustomRenderers05.Examples.tree_ok

/-- info: 'SvelteElements.Pkg22CustomRenderers05.Examples.run_shown' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteElements.Pkg22CustomRenderers05.Examples.run_shown

/-- info: 'SvelteElements.Pkg22CustomRenderers05.sameT_compat' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteElements.Pkg22CustomRenderers05.sameT_compat

/-- info: 'SvelteElements.Pkg22CustomRenderers05.keeps_node' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in #print axioms SvelteElements.Pkg22CustomRenderers05.keeps_node

/-- info: 'SvelteElements.Pkg22CustomRenderers05.upT_kept' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteElements.Pkg22CustomRenderers05.upT_kept

/-- info: 'SvelteElements.Pkg22CustomRenderers05.upL_kept' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteElements.Pkg22CustomRenderers05.upL_kept

/-- info: 'SvelteElements.Pkg22CustomRenderers05.same_kept' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteElements.Pkg22CustomRenderers05.same_kept

/-- info: 'SvelteElements.Pkg22CustomRenderers05.runP_mono' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteElements.Pkg22CustomRenderers05.runP_mono

/-- info: 'SvelteElements.Pkg22CustomRenderers05.execP_succ' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteElements.Pkg22CustomRenderers05.execP_succ

/-- info: 'SvelteElements.Pkg22CustomRenderers05.execP_mono' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteElements.Pkg22CustomRenderers05.execP_mono

/-- info: 'SvelteElements.Pkg22CustomRenderers05.execP_plain' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteElements.Pkg22CustomRenderers05.execP_plain

/-- info: 'SvelteElements.Pkg22CustomRenderers05.callL_some' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteElements.Pkg22CustomRenderers05.callL_some

/-- info: 'SvelteElements.Pkg22CustomRenderers05.callL_plain' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteElements.Pkg22CustomRenderers05.callL_plain

/-- info: 'SvelteElements.Pkg22CustomRenderers05.off_same' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteElements.Pkg22CustomRenderers05.off_same

/-- info: 'SvelteElements.Pkg22CustomRenderers05.exec_at' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteElements.Pkg22CustomRenderers05.exec_at

/-- info: 'SvelteElements.Pkg22CustomRenderers05.turn_at' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteElements.Pkg22CustomRenderers05.turn_at

/-- info: 'SvelteElements.Pkg22CustomRenderers05.OnOKs.mem' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteElements.Pkg22CustomRenderers05.OnOKs.mem

/-- info: 'SvelteElements.Pkg22CustomRenderers05.split_snoc' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteElements.Pkg22CustomRenderers05.split_snoc

/-- info: 'SvelteElements.Pkg22CustomRenderers05.OnOKs.on' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteElements.Pkg22CustomRenderers05.OnOKs.on

/-- info: 'SvelteElements.Pkg22CustomRenderers05.OnOKs.off' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteElements.Pkg22CustomRenderers05.OnOKs.off

/-- info: 'SvelteElements.Pkg22CustomRenderers05.OnOKs.exec' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteElements.Pkg22CustomRenderers05.OnOKs.exec

/-- info: 'SvelteElements.Pkg22CustomRenderers05.on_anywhere' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteElements.Pkg22CustomRenderers05.on_anywhere

/-- info: 'SvelteElements.Pkg22CustomRenderers05.off_anywhere' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteElements.Pkg22CustomRenderers05.off_anywhere

/-- info: 'SvelteElements.Pkg22CustomRenderers05.on_anywhere_called' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteElements.Pkg22CustomRenderers05.on_anywhere_called

/-- info: 'SvelteElements.Pkg22CustomRenderers05.runOps_code' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteElements.Pkg22CustomRenderers05.runOps_code
