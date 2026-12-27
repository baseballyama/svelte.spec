/-
  Annex D.6 (SvelteRender), work package 02-markup-14: the axioms that each theorem of the package depends on.
  The build fails when one depends on another axiom.
-/
import SvelteRender.Pkg02Markup14Rules
import SvelteRender.Pkg02Markup14Kept
import SvelteRender.Pkg02Markup14Rich
import SvelteRender.Pkg02Markup14Examples

namespace SvelteRender.Pkg02Markup14

/-- info: 'SvelteRender.Pkg02Markup14.get_append' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms get_append

/-- info: 'SvelteRender.Pkg02Markup14.get_mem' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms get_mem

/-- info: 'SvelteRender.Pkg02Markup14.get_none' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms get_none

/-- info: 'SvelteRender.Pkg02Markup14.get_carry' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms get_carry

/-- info: 'SvelteRender.Pkg02Markup14.fix_of_core' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in #print axioms fix_of_core

/-- info: 'SvelteRender.Pkg02Markup14.fix_ov' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms fix_ov

/-- info: 'SvelteRender.Pkg02Markup14.map_of_fix' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms map_of_fix

/-- info: 'SvelteRender.Pkg02Markup14.ov_map_of_fix' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms ov_map_of_fix

/-- info: 'SvelteRender.Pkg02Markup14.fix_map_of_core' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms fix_map_of_core

/-- info: 'SvelteRender.Pkg02Markup14.applyDefault_fix' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms applyDefault_fix

/-- info: 'SvelteRender.Pkg02Markup14.withDflt_fix' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms withDflt_fix

/-- info: 'SvelteRender.Pkg02Markup14.withValue_core' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms withValue_core

/-- info: 'SvelteRender.Pkg02Markup14.render_fix' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms render_fix

/-- info: 'SvelteRender.Pkg02Markup14.listed_core' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms listed_core

/-- info: 'SvelteRender.Pkg02Markup14.listed_fix' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms listed_fix

/-- info: 'SvelteRender.Pkg02Markup14.defaulted_fix' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms defaulted_fix

/-- info: 'SvelteRender.Pkg02Markup14.updateSel_opts_core' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms updateSel_opts_core

/-- info: 'SvelteRender.Pkg02Markup14.observe_fix' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms observe_fix

/-- info: 'SvelteRender.Pkg02Markup14.run_inv' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms run_inv

/-- info: 'SvelteRender.Pkg02Markup14.mountSel_core' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms mountSel_core

/-- info: 'SvelteRender.Pkg02Markup14.options_exact' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms options_exact

/-- info: 'SvelteRender.Pkg02Markup14.run_append' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms run_append

/-- info: 'SvelteRender.Pkg02Markup14.seen_flush' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms seen_flush

/-- info: 'SvelteRender.Pkg02Markup14.seen_tick' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms seen_tick

/-- info: 'SvelteRender.Pkg02Markup14.seen_ov' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms seen_ov

/-- info: 'SvelteRender.Pkg02Markup14.known_some' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms known_some

/-- info: 'SvelteRender.Pkg02Markup14.known_of_get' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms known_of_get

/-- info: 'SvelteRender.Pkg02Markup14.known_none' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms known_none

/-- info: 'SvelteRender.Pkg02Markup14.mount_attrs' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms mount_attrs

/-- info: 'SvelteRender.Pkg02Markup14.get_carry_isSome' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms get_carry_isSome

/-- info: 'SvelteRender.Pkg02Markup14.applies_isSome' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms applies_isSome

/-- info: 'SvelteRender.Pkg02Markup14.not_applies' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms not_applies

/-- info: 'SvelteRender.Pkg02Markup14.update_attrs' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms update_attrs

/-- info: 'SvelteRender.Pkg02Markup14.observe_frame' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms observe_frame

/-- info: 'SvelteRender.Pkg02Markup14.attrs_after' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms attrs_after

/-- info: 'SvelteRender.Pkg02Markup14.attrs_seen' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms attrs_seen

/-- info: 'SvelteRender.Pkg02Markup14.attr_seen' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms attr_seen

/-- info: 'SvelteRender.Pkg02Markup14.withDflt_sel' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms withDflt_sel

/-- info: 'SvelteRender.Pkg02Markup14.defaulted_sel' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms defaulted_sel

/-- info: 'SvelteRender.Pkg02Markup14.render_marks' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms render_marks

/-- info: 'SvelteRender.Pkg02Markup14.render_kept' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms render_kept

/-- info: 'SvelteRender.Pkg02Markup14.moved_of_changed' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms moved_of_changed

/-- info: 'SvelteRender.Pkg02Markup14.defaulted_kept' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms defaulted_kept

/-- info: 'SvelteRender.Pkg02Markup14.defaulted_ov' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms defaulted_ov

/-- info: 'SvelteRender.Pkg02Markup14.update_applies' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms update_applies

/-- info: 'SvelteRender.Pkg02Markup14.update_pend' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms update_pend

/-- info: 'SvelteRender.Pkg02Markup14.update_matched' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms update_matched

/-- info: 'SvelteRender.Pkg02Markup14.observe_matched' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms observe_matched

/-- info: 'SvelteRender.Pkg02Markup14.mount_matched' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms mount_matched

/-- info: 'SvelteRender.Pkg02Markup14.changed_observe' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms changed_observe

/-- info: 'SvelteRender.Pkg02Markup14.tick_matches' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms tick_matches

/-- info: 'SvelteRender.Pkg02Markup14.cur_seen' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms cur_seen

/-- info: 'SvelteRender.Pkg02Markup14.mult_carry' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms mult_carry

/-- info: 'SvelteRender.Pkg02Markup14.value_always' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms value_always

/-- info: 'SvelteRender.Pkg02Markup14.option_at' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms option_at

/-- info: 'SvelteRender.Pkg02Markup14.option_value' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms option_value

/-- info: 'SvelteRender.Pkg02Markup14.option_implicit' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms option_implicit

/-- info: 'SvelteRender.Pkg02Markup14.firstOnly_length' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms firstOnly_length

/-- info: 'SvelteRender.Pkg02Markup14.selects_wanted' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms selects_wanted

/-- info: 'SvelteRender.Pkg02Markup14.Selects.none' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms Selects.none

/-- info: 'SvelteRender.Pkg02Markup14.selects_page' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms selects_page

/-- info: 'SvelteRender.Pkg02Markup14.select_initial' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms select_initial

/-- info: 'SvelteRender.Pkg02Markup14.select_updated' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms select_updated

/-- info: 'SvelteRender.Pkg02Markup14.select_undefined' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms select_undefined

/-- info: 'SvelteRender.Pkg02Markup14.select_options' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms select_options

/-- info: 'SvelteRender.Pkg02Markup14.select_always' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms select_always

/-- info: 'SvelteRender.Pkg02Markup14.render_sel_kept' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms render_sel_kept

/-- info: 'SvelteRender.Pkg02Markup14.defaulted_multiple' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms defaulted_multiple

/-- info: 'SvelteRender.Pkg02Markup14.select_nullish' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms select_nullish

/-- info: 'SvelteRender.Pkg02Markup14.select_invalid' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms select_invalid

/-- info: 'SvelteRender.Pkg02Markup14.mount_multiple' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms mount_multiple

/-- info: 'SvelteRender.Pkg02Markup14.multiple_nullish_initial' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms multiple_nullish_initial

/-- info: 'SvelteRender.Pkg02Markup14.multiple_invalid_initial' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms multiple_invalid_initial

/-- info: 'SvelteRender.Pkg02Markup14.attr_never' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms attr_never

/-- info: 'SvelteRender.Pkg02Markup14.multiple_step' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms multiple_step

/-- info: 'SvelteRender.Pkg02Markup14.multiple_nullish' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms multiple_nullish

/-- info: 'SvelteRender.Pkg02Markup14.multiple_invalid' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms multiple_invalid

/-- info: 'SvelteRender.Pkg02Markup14.known_undef' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms known_undef

/-- info: 'SvelteRender.Pkg02Markup14.noValue_after' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms noValue_after

/-- info: 'SvelteRender.Pkg02Markup14.no_value' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms no_value

/-- info: 'SvelteRender.Pkg02Markup14.multiple_same' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms multiple_same

/-- info: 'SvelteRender.Pkg02Markup14.multiple_initial' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms multiple_initial

/-- info: 'SvelteRender.Pkg02Markup14.selectFirst_only' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms selectFirst_only

/-- info: 'SvelteRender.Pkg02Markup14.multiple_later' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms multiple_later

/-- info: 'SvelteRender.Pkg02Markup14.dom_attrs' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms dom_attrs

/-- info: 'SvelteRender.Pkg02Markup14.dfltMatch_ov' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms dfltMatch_ov

/-- info: 'SvelteRender.Pkg02Markup14.MarksEq.core' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms MarksEq.core

/-- info: 'SvelteRender.Pkg02Markup14.applyDefault_marks' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms applyDefault_marks

/-- info: 'SvelteRender.Pkg02Markup14.setSelAttr_same' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms setSelAttr_same

/-- info: 'SvelteRender.Pkg02Markup14.applyDefault_id' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms applyDefault_id

/-- info: 'SvelteRender.Pkg02Markup14.keepLast_single' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms keepLast_single

/-- info: 'SvelteRender.Pkg02Markup14.applyDefault_new' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms applyDefault_new

/-- info: 'SvelteRender.Pkg02Markup14.applyDefault_new_multiple' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms applyDefault_new_multiple

/-- info: 'SvelteRender.Pkg02Markup14.withDflt_marks' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms withDflt_marks

/-- info: 'SvelteRender.Pkg02Markup14.mount_marks' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms mount_marks

/-- info: 'SvelteRender.Pkg02Markup14.update_marks' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms update_marks

/-- info: 'SvelteRender.Pkg02Markup14.observe_marks' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms observe_marks

/-- info: 'SvelteRender.Pkg02Markup14.marks_after' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms marks_after

/-- info: 'SvelteRender.Pkg02Markup14.tick_seen' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms tick_seen

/-- info: 'SvelteRender.Pkg02Markup14.default_marks' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms default_marks

/-- info: 'SvelteRender.Pkg02Markup14.default_initial' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms default_initial

/-- info: 'SvelteRender.Pkg02Markup14.default_change' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms default_change

/-- info: 'SvelteRender.Pkg02Markup14.reset_sel' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms reset_sel

/-- info: 'SvelteRender.Pkg02Markup14.default_reset' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms default_reset

/-- info: 'SvelteRender.Pkg02Markup14.default_tick' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms default_tick

/-- info: 'SvelteRender.Pkg02Markup14.render_new' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms render_new

/-- info: 'SvelteRender.Pkg02Markup14.default_inserted' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms default_inserted

/-- info: 'SvelteRender.Pkg02Markup14.default_inserted_multiple' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms default_inserted_multiple

/-- info: 'SvelteRender.Pkg02Markup14.default_not_inserted' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms default_not_inserted

/-- info: 'SvelteRender.Pkg02Markup14.area_append' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms area_append

/-- info: 'SvelteRender.Pkg02Markup14.area_inv' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms area_inv

/-- info: 'SvelteRender.Pkg02Markup14.area_val' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms area_val

/-- info: 'SvelteRender.Pkg02Markup14.area_setVal' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms area_setVal

/-- info: 'SvelteRender.Pkg02Markup14.dfltArea_frame' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in #print axioms dfltArea_frame

/-- info: 'SvelteRender.Pkg02Markup14.areaKids_text' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms areaKids_text

/-- info: 'SvelteRender.Pkg02Markup14.area_static' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms area_static

/-- info: 'SvelteRender.Pkg02Markup14.area_type' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms area_type

/-- info: 'SvelteRender.Pkg02Markup14.area_changed' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms area_changed

/-- info: 'SvelteRender.Pkg02Markup14.Shows.val' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Shows.val

/-- info: 'SvelteRender.Pkg02Markup14.area_value' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms area_value

/-- info: 'SvelteRender.Pkg02Markup14.area_nullish' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms area_nullish

/-- info: 'SvelteRender.Pkg02Markup14.area_dynamic' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms area_dynamic

/-- info: 'SvelteRender.Pkg02Markup14.join_cons' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms join_cons

/-- info: 'SvelteRender.Pkg02Markup14.area_dynamic_value' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms area_dynamic_value

/-- info: 'SvelteRender.Pkg02Markup14.area_default' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms area_default

/-- info: 'SvelteRender.Pkg02Markup14.keeps_free' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms keeps_free

/-- info: 'SvelteRender.Pkg02Markup14.okN_free' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms okN_free

/-- info: 'SvelteRender.Pkg02Markup14.okL_free' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms okL_free

/-- info: 'SvelteRender.Pkg02Markup14.okN_classic' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms okN_classic

/-- info: 'SvelteRender.Pkg02Markup14.okL_classic' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms okL_classic

/-- info: 'SvelteRender.Pkg02Markup14.not_rich_ok' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms not_rich_ok

/-- info: 'SvelteRender.Pkg02Markup14.createN_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms createN_eq

/-- info: 'SvelteRender.Pkg02Markup14.createL_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms createL_eq

/-- info: 'SvelteRender.Pkg02Markup14.parseL_append' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms parseL_append

/-- info: 'SvelteRender.Pkg02Markup14.hydN_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms hydN_eq

/-- info: 'SvelteRender.Pkg02Markup14.hydL_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms hydL_eq

/-- info: 'SvelteRender.Pkg02Markup14.rich_created' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms rich_created

/-- info: 'SvelteRender.Pkg02Markup14.rich_hydrated' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms rich_hydrated

/-- info: 'SvelteRender.Pkg02Markup14.option_stripped' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms option_stripped

/-- info: 'SvelteRender.Pkg02Markup14.srun_append' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms srun_append

/-- info: 'SvelteRender.Pkg02Markup14.srun_inv' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms srun_inv

/-- info: 'SvelteRender.Pkg02Markup14.srun_page' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms srun_page

/-- info: 'SvelteRender.Pkg02Markup14.selected_clone' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms selected_clone

/-- info: 'SvelteRender.Pkg02Markup14.selected_plain' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms selected_plain

/-- info: 'SvelteRender.Pkg02Markup14.Cmd.sel_laws' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Cmd.sel_laws

/-- info: 'SvelteRender.Pkg02Markup14.Examples.keyed' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Examples.keyed

/-- info: 'SvelteRender.Pkg02Markup14.Examples.str_text' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Examples.str_text

/-- info: 'SvelteRender.Pkg02Markup14.arrive_map' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms arrive_map

/-- info: 'SvelteRender.Pkg02Markup14.arrive_multiple' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms arrive_multiple

/-- info: 'SvelteRender.Pkg02Markup14.arrive_same' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms arrive_same

/-- info: 'SvelteRender.Pkg02Markup14.render_arrive' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms render_arrive

/-- info: 'SvelteRender.Pkg02Markup14.after_flush' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms after_flush

/-- info: 'SvelteRender.Pkg02Markup14.multiple_flush' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms multiple_flush

/-- info: 'SvelteRender.Pkg02Markup14.multiple_nullish_flush' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms multiple_nullish_flush

/-- info: 'SvelteRender.Pkg02Markup14.multiple_invalid_flush' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms multiple_invalid_flush

/-- info: 'SvelteRender.Pkg02Markup14.askReset_sel' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms askReset_sel

/-- info: 'SvelteRender.Pkg02Markup14.multiple_change' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms multiple_change

/-- info: 'SvelteRender.Pkg02Markup14.cur_stays' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms cur_stays

/-- info: 'SvelteRender.Pkg02Markup14.select_options_undefined' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms select_options_undefined

/-- info: 'SvelteRender.Pkg02Markup14.inserted_selected' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms inserted_selected

/-- info: 'SvelteRender.Pkg02Markup14.default_marks_flush' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms default_marks_flush

/-- info: 'SvelteRender.Pkg02Markup14.default_mounted' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms default_mounted

/-- info: 'SvelteRender.Pkg02Markup14.default_initial_multiple' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms default_initial_multiple

/-- info: 'SvelteRender.Pkg02Markup14.applyDefault_some' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms applyDefault_some

/-- info: 'SvelteRender.Pkg02Markup14.default_initial_single' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms default_initial_single

end SvelteRender.Pkg02Markup14
