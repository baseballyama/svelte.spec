/-
  Annex D.6 (SvelteRender), render unification: axiom audit. Each `#guard_msgs` fails the build if
  a theorem of `SvelteRender/Unify*.lean` (sec-annex-d-render-unify) depends on anything beyond
  Lean's standard axioms (`propext`, `Classical.choice`, `Quot.sound`), for example `sorryAx`.
  Every theorem of those files is listed here (sec-annex-d-lean-checking).
-/
import SvelteRender.UnifyLower
import SvelteRender.UnifySpread
import SvelteRender.UnifyCommand
import SvelteRender.UnifyExamples

/-- info: 'SvelteRender.Unify.proj_text' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Unify.proj_text

/-- info: 'SvelteRender.Unify.proj_setText' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Unify.proj_setText

/-- info: 'SvelteRender.Unify.proj_cases' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Unify.proj_cases

/-- info: 'SvelteRender.Unify.step1N_proj' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Unify.step1N_proj

/-- info: 'SvelteRender.Unify.dropWhile_map_proj' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Unify.dropWhile_map_proj

/-- info: 'SvelteRender.Unify.trimLeadN_proj' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Unify.trimLeadN_proj

/-- info: 'SvelteRender.Unify.trimTrail_one' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Unify.trimTrail_one

/-- info: 'SvelteRender.Unify.trimTrailN_proj' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Unify.trimTrailN_proj

/-- info: 'SvelteRender.Unify.step5N_proj' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Unify.step5N_proj

/-- info: 'SvelteRender.Unify.step7N_proj' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Unify.step7N_proj

/-- info: 'SvelteRender.Unify.cleanN_proj' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Unify.cleanN_proj

/-- info: 'SvelteRender.Unify.cleanP_clean' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteRender.Unify.cleanP_clean

/-- info: 'SvelteRender.Unify.cleanN_pre_newline' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Unify.cleanN_pre_newline

/-- info: 'SvelteRender.Unify.cleanN_pre_kept' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Unify.cleanN_pre_kept

/-- info: 'SvelteRender.Unify.isTextN_setText' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteRender.Unify.isTextN_setText

/-- info: 'SvelteRender.Unify.proj_text_isText' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Unify.proj_text_isText

/-- info: 'SvelteRender.Unify.proj_not_text_isText' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Unify.proj_not_text_isText

/-- info: 'SvelteRender.Unify.wsOnly_isText' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Unify.wsOnly_isText

/-- info: 'SvelteRender.Unify.dropWhile_others' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Unify.dropWhile_others

/-- info: 'SvelteRender.Unify.trimLeadN_others' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Unify.trimLeadN_others

/-- info: 'SvelteRender.Unify.trimTrail_last' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Unify.trimTrail_last

/-- info: 'SvelteRender.Unify.trimTrailN_others' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Unify.trimTrailN_others

/-- info: 'SvelteRender.Unify.step5N_others' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Unify.step5N_others

/-- info: 'SvelteRender.Unify.step7N_others' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Unify.step7N_others

/-- info: 'SvelteRender.Unify.cleanN_others' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Unify.cleanN_others

/-- info: 'SvelteRender.Unify.setText_setText' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteRender.Unify.setText_setText

/-- info: 'SvelteRender.Unify.isTextN_self' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Unify.isTextN_self

/-- info: 'SvelteRender.Unify.From_trans' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteRender.Unify.From_trans

/-- info: 'SvelteRender.Unify.From_sub' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Unify.From_sub

/-- info: 'SvelteRender.Unify.From_cons' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteRender.Unify.From_cons

/-- info: 'SvelteRender.Unify.From_append' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteRender.Unify.From_append

/-- info: 'SvelteRender.Unify.From_head' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Unify.From_head

/-- info: 'SvelteRender.Unify.From_text' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteRender.Unify.From_text

/-- info: 'SvelteRender.Unify.trimLeadN_from' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Unify.trimLeadN_from

/-- info: 'SvelteRender.Unify.trimTrailN_from' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Unify.trimTrailN_from

/-- info: 'SvelteRender.Unify.step5N_from' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Unify.step5N_from

/-- info: 'SvelteRender.Unify.step7N_from' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Unify.step7N_from

/-- info: 'SvelteRender.Unify.step1N_from' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Unify.step1N_from

/-- info: 'SvelteRender.Unify.cleanN_from' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Unify.cleanN_from

/-- info: 'SvelteRender.Unify.step7P_sig' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Unify.step7P_sig

/-- info: 'SvelteRender.Unify.cleanN_sig' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Unify.cleanN_sig

/-- info: 'SvelteRender.Unify.cleanN_head' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Unify.cleanN_head

/-- info: 'SvelteRender.Unify.cleanN_removable' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Unify.cleanN_removable

/-- info: 'SvelteRender.Unify.Spread.oget_none_of_not_has' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Unify.Spread.oget_none_of_not_has

/-- info: 'SvelteRender.Unify.Spread.oget_ne_none_of_has' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Unify.Spread.oget_ne_none_of_has

/-- info: 'SvelteRender.Unify.Spread.has_of_oget' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Unify.Spread.has_of_oget

/-- info: 'SvelteRender.Unify.Spread.ohas_oset' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Unify.Spread.ohas_oset

/-- info: 'SvelteRender.Unify.Spread.keyed_oset' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Unify.Spread.keyed_oset

/-- info: 'SvelteRender.Unify.Spread.keyed_merge' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Unify.Spread.keyed_merge

/-- info: 'SvelteRender.Unify.Spread.keyed_withRemoved' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Unify.Spread.keyed_withRemoved

/-- info: 'SvelteRender.Unify.Spread.keyed_step4' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Unify.Spread.keyed_step4

/-- info: 'SvelteRender.Unify.Spread.oget_withRemoved' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Unify.Spread.oget_withRemoved

/-- info: 'SvelteRender.Unify.Spread.oget_step4' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Unify.Spread.oget_step4

/-- info: 'SvelteRender.Unify.Spread.keyed_lookup' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Unify.Spread.keyed_lookup

/-- info: 'SvelteRender.Unify.Spread.perform_attrs' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Unify.Spread.perform_attrs

/-- info: 'SvelteRender.Unify.Spread.performAll_attrs' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Unify.Spread.performAll_attrs

/-- info: 'SvelteRender.Unify.Spread.performAll_trace' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteRender.Unify.Spread.performAll_trace

/-- info: 'SvelteRender.Unify.Spread.stepKM_touch' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Unify.Spread.stepKM_touch

/-- info: 'SvelteRender.Unify.Spread.step6_touch' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Unify.Spread.step6_touch

/-- info: 'SvelteRender.Unify.Spread.seqKeys_cons' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteRender.Unify.Spread.seqKeys_cons

/-- info: 'SvelteRender.Unify.Spread.ohas_of_mem' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Unify.Spread.ohas_of_mem

/-- info: 'SvelteRender.Unify.Spread.ohas_merge' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Unify.Spread.ohas_merge

/-- info: 'SvelteRender.Unify.Spread.ohas_withRemoved' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Unify.Spread.ohas_withRemoved

/-- info: 'SvelteRender.Unify.Spread.ohas_step4' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Unify.Spread.ohas_step4

/-- info: 'SvelteRender.Unify.Spread.ohas_next' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Unify.Spread.ohas_next

/-- info: 'SvelteRender.Unify.Spread.apply_snd' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Unify.Spread.apply_snd

/-- info: 'SvelteRender.Unify.Spread.step6_plain' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Unify.Spread.step6_plain

/-- info: 'SvelteRender.Unify.Spread.doKey_plain' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Unify.Spread.doKey_plain

/-- info: 'SvelteRender.Unify.Spread.fold_plain' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Unify.Spread.fold_plain

/-- info: 'SvelteRender.Unify.Spread.apply_attrOK' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Unify.Spread.apply_attrOK

/-- info: 'SvelteRender.Unify.Spread.spread_attr_reach' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Unify.Spread.spread_attr_reach

/-- info: 'SvelteRender.Unify.Spread.stepKM_good' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Unify.Spread.stepKM_good

/-- info: 'SvelteRender.Unify.Spread.step6_good' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Unify.Spread.step6_good

/-- info: 'SvelteRender.Unify.Spread.performAll_good' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Unify.Spread.performAll_good

/-- info: 'SvelteRender.Unify.Spread.doKey_good' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Unify.Spread.doKey_good

/-- info: 'SvelteRender.Unify.Spread.apply_good' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Unify.Spread.apply_good

/-- info: 'SvelteRender.Unify.Spread.spread_setAttr_reach' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Unify.Spread.spread_setAttr_reach

/-- info: 'SvelteRender.Unify.Spread.doKey_trace' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Unify.Spread.doKey_trace

/-- info: 'SvelteRender.Unify.Spread.fold_trace' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Unify.Spread.fold_trace

/-- info: 'SvelteRender.Unify.Spread.spread_type_first' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Unify.Spread.spread_type_first

/-- info: 'SvelteRender.Unify.Spread.perform_fromTrace' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Unify.Spread.perform_fromTrace

/-- info: 'SvelteRender.Unify.Spread.performAll_fromTrace' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Unify.Spread.performAll_fromTrace

/-- info: 'SvelteRender.Unify.Spread.apply_fromTrace' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Unify.Spread.apply_fromTrace

/-- info: 'SvelteRender.Unify.Spread.apply_trace_keys' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Unify.Spread.apply_trace_keys

/-- info: 'SvelteRender.Unify.Spread.spread_attrs_reach' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Unify.Spread.spread_attrs_reach

/-- info: 'SvelteRender.Unify.Cmd.so_lawful' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Unify.Cmd.so_lawful
