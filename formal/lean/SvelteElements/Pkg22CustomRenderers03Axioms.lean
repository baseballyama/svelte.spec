/-
  Annex D.12 (SvelteElements), package "22-custom-renderers-03": the axioms of the theorems
  (sec-annex-d-lean-checking).
-/
import SvelteElements.Pkg22CustomRenderers03Reqs
import SvelteElements.Pkg22CustomRenderers03Exact
import SvelteElements.Pkg22CustomRenderers03Store
import SvelteElements.Pkg22CustomRenderers03Command
import SvelteElements.Pkg22CustomRenderers03Calls
import SvelteElements.Pkg22CustomRenderers03Shows
import SvelteElements.Pkg22CustomRenderers03Examples

/-- info: 'SvelteElements.Pkg22CustomRenderers03.run_append' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteElements.Pkg22CustomRenderers03.run_append

/-- info: 'SvelteElements.Pkg22CustomRenderers03.execRef_toProg' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteElements.Pkg22CustomRenderers03.execRef_toProg

/-- info: 'SvelteElements.Pkg22CustomRenderers03.updL_ref' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteElements.Pkg22CustomRenderers03.updL_ref

/-- info: 'SvelteElements.Pkg22CustomRenderers03.erase_updL' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteElements.Pkg22CustomRenderers03.erase_updL

/-- info: 'SvelteElements.Pkg22CustomRenderers03.attrs_updL' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteElements.Pkg22CustomRenderers03.attrs_updL

/-- info: 'SvelteElements.Pkg22CustomRenderers03.made_updL' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteElements.Pkg22CustomRenderers03.made_updL

/-- info: 'SvelteElements.Pkg22CustomRenderers03.marks_updL' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteElements.Pkg22CustomRenderers03.marks_updL

/-- info: 'SvelteElements.Pkg22CustomRenderers03.only_updL' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteElements.Pkg22CustomRenderers03.only_updL

/-- info: 'SvelteElements.Pkg22CustomRenderers03.ev_shows' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteElements.Pkg22CustomRenderers03.ev_shows

/-- info: 'SvelteElements.Pkg22CustomRenderers03.ev_keyed' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteElements.Pkg22CustomRenderers03.ev_keyed

/-- info: 'SvelteElements.Pkg22CustomRenderers03.ev_sep' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteElements.Pkg22CustomRenderers03.ev_sep

/-- info: 'SvelteElements.Pkg22CustomRenderers03.attr_value_as_is' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteElements.Pkg22CustomRenderers03.attr_value_as_is

/-- info: 'SvelteElements.Pkg22CustomRenderers03.attr_text' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteElements.Pkg22CustomRenderers03.attr_text

/-- info: 'SvelteElements.Pkg22CustomRenderers03.attr_concat' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteElements.Pkg22CustomRenderers03.attr_concat

/-- info: 'SvelteElements.Pkg22CustomRenderers03.attr_bare' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteElements.Pkg22CustomRenderers03.attr_bare

/-- info: 'SvelteElements.Pkg22CustomRenderers03.attr_spread' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteElements.Pkg22CustomRenderers03.attr_spread

/-- info: 'SvelteElements.Pkg22CustomRenderers03.attr_style_static' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteElements.Pkg22CustomRenderers03.attr_style_static

/-- info: 'SvelteElements.Pkg22CustomRenderers03.attr_names' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteElements.Pkg22CustomRenderers03.attr_names

/-- info: 'SvelteElements.Pkg22CustomRenderers03.step_ref' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteElements.Pkg22CustomRenderers03.step_ref

/-- info: 'SvelteElements.Pkg22CustomRenderers03.run_ref' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteElements.Pkg22CustomRenderers03.run_ref

/-- info: 'SvelteElements.Pkg22CustomRenderers03.run_shows' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteElements.Pkg22CustomRenderers03.run_shows

/-- info: 'SvelteElements.Pkg22CustomRenderers03.any_renderer' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteElements.Pkg22CustomRenderers03.any_renderer

/-- info: 'SvelteElements.Pkg22CustomRenderers03.mount_creates' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteElements.Pkg22CustomRenderers03.mount_creates

/-- info: 'SvelteElements.Pkg22CustomRenderers03.update_creates' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteElements.Pkg22CustomRenderers03.update_creates

/-- info: 'SvelteElements.Pkg22CustomRenderers03.created_markup' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteElements.Pkg22CustomRenderers03.created_markup

/-- info: 'SvelteElements.Pkg22CustomRenderers03.shows_elem' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteElements.Pkg22CustomRenderers03.shows_elem

/-- info: 'SvelteElements.Pkg22CustomRenderers03.shows_comment' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteElements.Pkg22CustomRenderers03.shows_comment

/-- info: 'SvelteElements.Pkg22CustomRenderers03.elem_tree' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteElements.Pkg22CustomRenderers03.elem_tree

/-- info: 'SvelteElements.Pkg22CustomRenderers03.calls_of_element' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteElements.Pkg22CustomRenderers03.calls_of_element

/-- info: 'SvelteElements.Pkg22CustomRenderers03.set_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteElements.Pkg22CustomRenderers03.set_iff

/-- info: 'SvelteElements.Pkg22CustomRenderers03.nullish_never_set' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteElements.Pkg22CustomRenderers03.nullish_never_set

/-- info: 'SvelteElements.Pkg22CustomRenderers03.nullish_removed' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteElements.Pkg22CustomRenderers03.nullish_removed

/-- info: 'SvelteElements.Pkg22CustomRenderers03.changed_set' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteElements.Pkg22CustomRenderers03.changed_set

/-- info: 'SvelteElements.Pkg22CustomRenderers03.set_from_markup' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteElements.Pkg22CustomRenderers03.set_from_markup

/-- info: 'SvelteElements.Pkg22CustomRenderers03.ops_once' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteElements.Pkg22CustomRenderers03.ops_once

/-- info: 'SvelteElements.Pkg22CustomRenderers03.dyn_name' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteElements.Pkg22CustomRenderers03.dyn_name

/-- info: 'SvelteElements.Pkg22CustomRenderers03.changed_is_new' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteElements.Pkg22CustomRenderers03.changed_is_new

/-- info: 'SvelteElements.Pkg22CustomRenderers03.old_removed' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteElements.Pkg22CustomRenderers03.old_removed

/-- info: 'SvelteElements.Pkg22CustomRenderers03.same_is_kept' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteElements.Pkg22CustomRenderers03.same_is_kept

/-- info: 'SvelteElements.Pkg22CustomRenderers03.text_of_run' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteElements.Pkg22CustomRenderers03.text_of_run

/-- info: 'SvelteElements.Pkg22CustomRenderers03.Cmd.tiny_same' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteElements.Pkg22CustomRenderers03.Cmd.tiny_same

/-- info: 'SvelteElements.Pkg22CustomRenderers03.Cmd.tiny_key' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteElements.Pkg22CustomRenderers03.Cmd.tiny_key

/-- info: 'SvelteElements.Pkg22CustomRenderers03.Cmd.tiny_nullish' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteElements.Pkg22CustomRenderers03.Cmd.tiny_nullish

/-- info: 'SvelteElements.Pkg22CustomRenderers03.Cmd.tiny_str' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteElements.Pkg22CustomRenderers03.Cmd.tiny_str

/-- info: 'SvelteElements.Pkg22CustomRenderers03.Cmd.scOf_val' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteElements.Pkg22CustomRenderers03.Cmd.scOf_val

/-- info: 'SvelteElements.Pkg22CustomRenderers03.ev_exact' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteElements.Pkg22CustomRenderers03.ev_exact

/-- info: 'SvelteElements.Pkg22CustomRenderers03.rfrag_det' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteElements.Pkg22CustomRenderers03.rfrag_det

/-- info: 'SvelteElements.Pkg22CustomRenderers03.clean_keeps' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteElements.Pkg22CustomRenderers03.clean_keeps

/-- info: 'SvelteElements.Pkg22CustomRenderers03.mount_exact' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteElements.Pkg22CustomRenderers03.mount_exact

/-- info: 'SvelteElements.Pkg22CustomRenderers03.update_exact' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteElements.Pkg22CustomRenderers03.update_exact

/-- info: 'SvelteElements.Pkg22CustomRenderers03.run_exact' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteElements.Pkg22CustomRenderers03.run_exact

/-- info: 'SvelteElements.Pkg22CustomRenderers03.dynTag_expr' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteElements.Pkg22CustomRenderers03.dynTag_expr

/-- info: 'SvelteElements.Pkg22CustomRenderers03.dynTag_text' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteElements.Pkg22CustomRenderers03.dynTag_text

/-- info: 'SvelteElements.Pkg22CustomRenderers03.dyn_replaced' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteElements.Pkg22CustomRenderers03.dyn_replaced

/-- info: 'SvelteElements.Pkg22CustomRenderers03.dyn_kept' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteElements.Pkg22CustomRenderers03.dyn_kept

/-- info: 'SvelteElements.Pkg22CustomRenderers03.dyn_gone' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteElements.Pkg22CustomRenderers03.dyn_gone

/-- info: 'SvelteElements.Pkg22CustomRenderers03.dyn_place' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteElements.Pkg22CustomRenderers03.dyn_place

/-- info: 'SvelteElements.Pkg22CustomRenderers03.dyn_fragment' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteElements.Pkg22CustomRenderers03.dyn_fragment

/-- info: 'SvelteElements.Pkg22CustomRenderers03.attr_auto' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteElements.Pkg22CustomRenderers03.attr_auto

/-- info: 'SvelteElements.Pkg22CustomRenderers03.false_set' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteElements.Pkg22CustomRenderers03.false_set

/-- info: 'SvelteElements.Pkg22CustomRenderers03.Examples.ex_steps' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteElements.Pkg22CustomRenderers03.Examples.ex_steps

/-- info: 'SvelteElements.Pkg22CustomRenderers03.Examples.ex_target' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteElements.Pkg22CustomRenderers03.Examples.ex_target

/-- info: 'SvelteElements.Pkg22CustomRenderers03.Examples.ex_items' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteElements.Pkg22CustomRenderers03.Examples.ex_items

/-- info: 'SvelteElements.Pkg22CustomRenderers03.Examples.ex_later' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteElements.Pkg22CustomRenderers03.Examples.ex_later

/-- info: 'SvelteElements.Pkg22CustomRenderers03.Examples.ex_plain' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteElements.Pkg22CustomRenderers03.Examples.ex_plain

/-- info: 'SvelteElements.Pkg22CustomRenderers03.last_append' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteElements.Pkg22CustomRenderers03.last_append

/-- info: 'SvelteElements.Pkg22CustomRenderers03.last_none' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteElements.Pkg22CustomRenderers03.last_none

/-- info: 'SvelteElements.Pkg22CustomRenderers03.last_mem' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteElements.Pkg22CustomRenderers03.last_mem

/-- info: 'SvelteElements.Pkg22CustomRenderers03.raw_split' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteElements.Pkg22CustomRenderers03.raw_split

/-- info: 'SvelteElements.Pkg22CustomRenderers03.classItem_key' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteElements.Pkg22CustomRenderers03.classItem_key

/-- info: 'SvelteElements.Pkg22CustomRenderers03.styleItem_key' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteElements.Pkg22CustomRenderers03.styleItem_key

/-- info: 'SvelteElements.Pkg22CustomRenderers03.oget_fix' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteElements.Pkg22CustomRenderers03.oget_fix

/-- info: 'SvelteElements.Pkg22CustomRenderers03.elem_parts' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteElements.Pkg22CustomRenderers03.elem_parts

/-- info: 'SvelteElements.Pkg22CustomRenderers03.item_value' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteElements.Pkg22CustomRenderers03.item_value

/-- info: 'SvelteElements.Pkg22CustomRenderers03.plain_value' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteElements.Pkg22CustomRenderers03.plain_value

/-- info: 'SvelteElements.Pkg22CustomRenderers03.dirs_mem' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteElements.Pkg22CustomRenderers03.dirs_mem

/-- info: 'SvelteElements.Pkg22CustomRenderers03.raw_names' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteElements.Pkg22CustomRenderers03.raw_names

/-- info: 'SvelteElements.Pkg22CustomRenderers03.mounted_target' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteElements.Pkg22CustomRenderers03.mounted_target

/-- info: 'SvelteElements.Pkg22CustomRenderers03.entL_erase' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteElements.Pkg22CustomRenderers03.entL_erase

/-- info: 'SvelteElements.Pkg22CustomRenderers03.steps_mem' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteElements.Pkg22CustomRenderers03.steps_mem

/-- info: 'SvelteElements.Pkg22CustomRenderers03.kindsT_ent' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteElements.Pkg22CustomRenderers03.kindsT_ent

/-- info: 'SvelteElements.Pkg22CustomRenderers03.kindsL_ent' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteElements.Pkg22CustomRenderers03.kindsL_ent

/-- info: 'SvelteElements.Pkg22CustomRenderers03.newT_sub' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteElements.Pkg22CustomRenderers03.newT_sub

/-- info: 'SvelteElements.Pkg22CustomRenderers03.newL_sub' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteElements.Pkg22CustomRenderers03.newL_sub

/-- info: 'SvelteElements.Pkg22CustomRenderers03.fragOK_tail' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteElements.Pkg22CustomRenderers03.fragOK_tail

/-- info: 'SvelteElements.Pkg22CustomRenderers03.showsL_elem' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteElements.Pkg22CustomRenderers03.showsL_elem

/-- info: 'SvelteElements.Pkg22CustomRenderers03.showsL_comment' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteElements.Pkg22CustomRenderers03.showsL_comment

/-- info: 'SvelteElements.Pkg22CustomRenderers03.root_ok' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteElements.Pkg22CustomRenderers03.root_ok

/-- info: 'SvelteElements.Pkg22CustomRenderers03.elsT_ent' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteElements.Pkg22CustomRenderers03.elsT_ent

/-- info: 'SvelteElements.Pkg22CustomRenderers03.elsL_ent' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteElements.Pkg22CustomRenderers03.elsL_ent

/-- info: 'SvelteElements.Pkg22CustomRenderers03.mem_attrsOn' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteElements.Pkg22CustomRenderers03.mem_attrsOn

/-- info: 'SvelteElements.Pkg22CustomRenderers03.els_nodup' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteElements.Pkg22CustomRenderers03.els_nodup

/-- info: 'SvelteElements.Pkg22CustomRenderers03.before_mem' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteElements.Pkg22CustomRenderers03.before_mem

/-- info: 'SvelteElements.Pkg22CustomRenderers03.before_new' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteElements.Pkg22CustomRenderers03.before_new

/-- info: 'SvelteElements.Pkg22CustomRenderers03.ofList_ne' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteElements.Pkg22CustomRenderers03.ofList_ne

/-- info: 'SvelteElements.Pkg22CustomRenderers03.step5_texts' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteElements.Pkg22CustomRenderers03.step5_texts

/-- info: 'SvelteElements.Pkg22CustomRenderers03.clean_texts' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteElements.Pkg22CustomRenderers03.clean_texts

/-- info: 'SvelteElements.Pkg22CustomRenderers03.txtL_append' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteElements.Pkg22CustomRenderers03.txtL_append

/-- info: 'SvelteElements.Pkg22CustomRenderers03.txtL_pre' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteElements.Pkg22CustomRenderers03.txtL_pre

/-- info: 'SvelteElements.Pkg22CustomRenderers03.all_child' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in #print axioms SvelteElements.Pkg22CustomRenderers03.all_child

/-- info: 'SvelteElements.Pkg22CustomRenderers03.partBody_all' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteElements.Pkg22CustomRenderers03.partBody_all

/-- info: 'SvelteElements.Pkg22CustomRenderers03.parts_txt' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteElements.Pkg22CustomRenderers03.parts_txt

/-- info: 'SvelteElements.Pkg22CustomRenderers03.take_all' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteElements.Pkg22CustomRenderers03.take_all

/-- info: 'SvelteElements.Pkg22CustomRenderers03.ev_txt' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteElements.Pkg22CustomRenderers03.ev_txt

/-- info: 'SvelteElements.Pkg22CustomRenderers03.kindsT_txt' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteElements.Pkg22CustomRenderers03.kindsT_txt

/-- info: 'SvelteElements.Pkg22CustomRenderers03.kindsL_txt' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteElements.Pkg22CustomRenderers03.kindsL_txt

/-- info: 'SvelteElements.Pkg22CustomRenderers03.kinds_erase' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteElements.Pkg22CustomRenderers03.kinds_erase

/-- info: 'SvelteElements.Pkg22CustomRenderers03.stripL_pre' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteElements.Pkg22CustomRenderers03.stripL_pre

/-- info: 'SvelteElements.Pkg22CustomRenderers03.plan_blk' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteElements.Pkg22CustomRenderers03.plan_blk

/-- info: 'SvelteElements.Pkg22CustomRenderers03.parts_exact' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteElements.Pkg22CustomRenderers03.parts_exact

/-- info: 'SvelteElements.Pkg22CustomRenderers03.exact_all' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteElements.Pkg22CustomRenderers03.exact_all

/-- info: 'SvelteElements.Pkg22CustomRenderers03.blk_form' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteElements.Pkg22CustomRenderers03.blk_form

/-- info: 'SvelteElements.Pkg22CustomRenderers03.rnodes_det' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteElements.Pkg22CustomRenderers03.rnodes_det

/-- info: 'SvelteElements.Pkg22CustomRenderers03.rparts_det' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteElements.Pkg22CustomRenderers03.rparts_det

/-- info: 'SvelteElements.Pkg22CustomRenderers03.trKinds_append' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteElements.Pkg22CustomRenderers03.trKinds_append

/-- info: 'SvelteElements.Pkg22CustomRenderers03.kindsT_strip' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteElements.Pkg22CustomRenderers03.kindsT_strip

/-- info: 'SvelteElements.Pkg22CustomRenderers03.kindsL_strip' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteElements.Pkg22CustomRenderers03.kindsL_strip

/-- info: 'SvelteElements.Pkg22CustomRenderers03.stripT_erase' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteElements.Pkg22CustomRenderers03.stripT_erase

/-- info: 'SvelteElements.Pkg22CustomRenderers03.stripL_erase' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteElements.Pkg22CustomRenderers03.stripL_erase

/-- info: 'SvelteElements.Pkg22CustomRenderers03.erase_runUI' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteElements.Pkg22CustomRenderers03.erase_runUI

/-- info: 'SvelteElements.Pkg22CustomRenderers03.len_updT' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteElements.Pkg22CustomRenderers03.len_updT

/-- info: 'SvelteElements.Pkg22CustomRenderers03.len_updL' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteElements.Pkg22CustomRenderers03.len_updL

/-- info: 'SvelteElements.Pkg22CustomRenderers03.split_upd' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteElements.Pkg22CustomRenderers03.split_upd

/-- info: 'SvelteElements.Pkg22CustomRenderers03.compat_pl' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteElements.Pkg22CustomRenderers03.compat_pl

/-- info: 'SvelteElements.Pkg22CustomRenderers03.pair_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteElements.Pkg22CustomRenderers03.pair_eq

/-- info: 'SvelteElements.Pkg22CustomRenderers03.sep_mem' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteElements.Pkg22CustomRenderers03.sep_mem

/-- info: 'SvelteElements.Pkg22CustomRenderers03.pos_mem' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteElements.Pkg22CustomRenderers03.pos_mem

/-- info: 'SvelteElements.Pkg22CustomRenderers03.els_mem' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteElements.Pkg22CustomRenderers03.els_mem

/-- info: 'SvelteElements.Pkg22CustomRenderers03.level_upd' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteElements.Pkg22CustomRenderers03.level_upd

/-- info: 'SvelteElements.Pkg22CustomRenderers03.keyOf_erase' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in #print axioms SvelteElements.Pkg22CustomRenderers03.keyOf_erase

/-- info: 'SvelteElements.Pkg22CustomRenderers03.sepT_erase' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteElements.Pkg22CustomRenderers03.sepT_erase

/-- info: 'SvelteElements.Pkg22CustomRenderers03.sepL_erase' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteElements.Pkg22CustomRenderers03.sepL_erase

/-- info: 'SvelteElements.Pkg22CustomRenderers03.pair_erase' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteElements.Pkg22CustomRenderers03.pair_erase

/-- info: 'SvelteElements.Pkg22CustomRenderers03.update_level' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteElements.Pkg22CustomRenderers03.update_level

/-- info: 'SvelteElements.Pkg22CustomRenderers03.posIn_pre' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteElements.Pkg22CustomRenderers03.posIn_pre

/-- info: 'SvelteElements.Pkg22CustomRenderers03.place_split' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteElements.Pkg22CustomRenderers03.place_split

/-- info: 'SvelteElements.Pkg22CustomRenderers03.gset' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteElements.Pkg22CustomRenderers03.gset

/-- info: 'SvelteElements.Pkg22CustomRenderers03.grem' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteElements.Pkg22CustomRenderers03.grem

/-- info: 'SvelteElements.Pkg22CustomRenderers03.oget_of_mem' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteElements.Pkg22CustomRenderers03.oget_of_mem

/-- info: 'SvelteElements.Pkg22CustomRenderers03.ohas_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteElements.Pkg22CustomRenderers03.ohas_iff

/-- info: 'SvelteElements.Pkg22CustomRenderers03.oget_none_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteElements.Pkg22CustomRenderers03.oget_none_iff

/-- info: 'SvelteElements.Pkg22CustomRenderers03.doOps_append' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteElements.Pkg22CustomRenderers03.doOps_append

/-- info: 'SvelteElements.Pkg22CustomRenderers03.doOps_other' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteElements.Pkg22CustomRenderers03.doOps_other

/-- info: 'SvelteElements.Pkg22CustomRenderers03.opOf_name' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteElements.Pkg22CustomRenderers03.opOf_name

/-- info: 'SvelteElements.Pkg22CustomRenderers03.opOf_effect' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteElements.Pkg22CustomRenderers03.opOf_effect

/-- info: 'SvelteElements.Pkg22CustomRenderers03.flat_effect' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteElements.Pkg22CustomRenderers03.flat_effect

/-- info: 'SvelteElements.Pkg22CustomRenderers03.attr_ops' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteElements.Pkg22CustomRenderers03.attr_ops

/-- info: 'SvelteElements.Pkg22CustomRenderers03.laysL_append' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteElements.Pkg22CustomRenderers03.laysL_append

/-- info: 'SvelteElements.Pkg22CustomRenderers03.lays_rec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteElements.Pkg22CustomRenderers03.lays_rec

/-- info: 'SvelteElements.Pkg22CustomRenderers03.at_mem' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteElements.Pkg22CustomRenderers03.at_mem

/-- info: 'SvelteElements.Pkg22CustomRenderers03.map_at_sub' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteElements.Pkg22CustomRenderers03.map_at_sub

/-- info: 'SvelteElements.Pkg22CustomRenderers03.pick_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteElements.Pkg22CustomRenderers03.pick_spec

/-- info: 'SvelteElements.Pkg22CustomRenderers03.pick_perm' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteElements.Pkg22CustomRenderers03.pick_perm

/-- info: 'SvelteElements.Pkg22CustomRenderers03.updT_pos' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteElements.Pkg22CustomRenderers03.updT_pos

/-- info: 'SvelteElements.Pkg22CustomRenderers03.updL_pos' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteElements.Pkg22CustomRenderers03.updL_pos

/-- info: 'SvelteElements.Pkg22CustomRenderers03.erase_updT' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteElements.Pkg22CustomRenderers03.erase_updT

/-- info: 'SvelteElements.Pkg22CustomRenderers03.ht_of' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteElements.Pkg22CustomRenderers03.ht_of

/-- info: 'SvelteElements.Pkg22CustomRenderers03.erase_app' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteElements.Pkg22CustomRenderers03.erase_app

/-- info: 'SvelteElements.Pkg22CustomRenderers03.insB_none' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteElements.Pkg22CustomRenderers03.insB_none

/-- info: 'SvelteElements.Pkg22CustomRenderers03.insert_ref' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteElements.Pkg22CustomRenderers03.insert_ref

/-- info: 'SvelteElements.Pkg22CustomRenderers03.ops_ref' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteElements.Pkg22CustomRenderers03.ops_ref

/-- info: 'SvelteElements.Pkg22CustomRenderers03.remove_ref' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteElements.Pkg22CustomRenderers03.remove_ref

/-- info: 'SvelteElements.Pkg22CustomRenderers03.compat_comment' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteElements.Pkg22CustomRenderers03.compat_comment

/-- info: 'SvelteElements.Pkg22CustomRenderers03.Cmd.look_table' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteElements.Pkg22CustomRenderers03.Cmd.look_table

/-- info: 'SvelteElements.Pkg22CustomRenderers03.Cmd.runT_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteElements.Pkg22CustomRenderers03.Cmd.runT_eq

/-- info: 'SvelteElements.Pkg22CustomRenderers03.made_append' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteElements.Pkg22CustomRenderers03.made_append

/-- info: 'SvelteElements.Pkg22CustomRenderers03.marked_append' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteElements.Pkg22CustomRenderers03.marked_append

/-- info: 'SvelteElements.Pkg22CustomRenderers03.made_attr' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteElements.Pkg22CustomRenderers03.made_attr

/-- info: 'SvelteElements.Pkg22CustomRenderers03.marked_attr' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteElements.Pkg22CustomRenderers03.marked_attr

/-- info: 'SvelteElements.Pkg22CustomRenderers03.made_remove' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteElements.Pkg22CustomRenderers03.made_remove

/-- info: 'SvelteElements.Pkg22CustomRenderers03.marked_remove' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteElements.Pkg22CustomRenderers03.marked_remove

/-- info: 'SvelteElements.Pkg22CustomRenderers03.newT_mono' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteElements.Pkg22CustomRenderers03.newT_mono

/-- info: 'SvelteElements.Pkg22CustomRenderers03.newL_mono' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteElements.Pkg22CustomRenderers03.newL_mono

/-- info: 'SvelteElements.Pkg22CustomRenderers03.made_updT' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteElements.Pkg22CustomRenderers03.made_updT

/-- info: 'SvelteElements.Pkg22CustomRenderers03.marks_updT' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteElements.Pkg22CustomRenderers03.marks_updT

/-- info: 'SvelteElements.Pkg22CustomRenderers03.newT_all' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteElements.Pkg22CustomRenderers03.newT_all

/-- info: 'SvelteElements.Pkg22CustomRenderers03.newL_all' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteElements.Pkg22CustomRenderers03.newL_all

/-- info: 'SvelteElements.Pkg22CustomRenderers03.made_mount' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteElements.Pkg22CustomRenderers03.made_mount

/-- info: 'SvelteElements.Pkg22CustomRenderers03.attrsOn_append' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteElements.Pkg22CustomRenderers03.attrsOn_append

/-- info: 'SvelteElements.Pkg22CustomRenderers03.attrsOn_same' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteElements.Pkg22CustomRenderers03.attrsOn_same

/-- info: 'SvelteElements.Pkg22CustomRenderers03.attrsOn_other' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteElements.Pkg22CustomRenderers03.attrsOn_other

/-- info: 'SvelteElements.Pkg22CustomRenderers03.attrsOn_remove' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteElements.Pkg22CustomRenderers03.attrsOn_remove

/-- info: 'SvelteElements.Pkg22CustomRenderers03.elsT_pos' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteElements.Pkg22CustomRenderers03.elsT_pos

/-- info: 'SvelteElements.Pkg22CustomRenderers03.elsL_pos' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteElements.Pkg22CustomRenderers03.elsL_pos

/-- info: 'SvelteElements.Pkg22CustomRenderers03.only_updT' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteElements.Pkg22CustomRenderers03.only_updT

/-- info: 'SvelteElements.Pkg22CustomRenderers03.attrs_updT' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteElements.Pkg22CustomRenderers03.attrs_updT

/-- info: 'SvelteElements.Pkg22CustomRenderers03.mem_opOf' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteElements.Pkg22CustomRenderers03.mem_opOf

/-- info: 'SvelteElements.Pkg22CustomRenderers03.ops_set' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteElements.Pkg22CustomRenderers03.ops_set

/-- info: 'SvelteElements.Pkg22CustomRenderers03.ops_rem' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteElements.Pkg22CustomRenderers03.ops_rem

/-- info: 'SvelteElements.Pkg22CustomRenderers03.ops_rem_only' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteElements.Pkg22CustomRenderers03.ops_rem_only

/-- info: 'SvelteElements.Pkg22CustomRenderers03.kept_pos' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteElements.Pkg22CustomRenderers03.kept_pos

/-- info: 'SvelteElements.Pkg22CustomRenderers03.isBlk_sg' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteElements.Pkg22CustomRenderers03.isBlk_sg

/-- info: 'SvelteElements.Pkg22CustomRenderers03.shows_filter' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteElements.Pkg22CustomRenderers03.shows_filter

/-- info: 'SvelteElements.Pkg22CustomRenderers03.filter_shows' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteElements.Pkg22CustomRenderers03.filter_shows

/-- info: 'SvelteElements.Pkg22CustomRenderers03.sg_text' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteElements.Pkg22CustomRenderers03.sg_text

/-- info: 'SvelteElements.Pkg22CustomRenderers03.clean_filter' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteElements.Pkg22CustomRenderers03.clean_filter

/-- info: 'SvelteElements.Pkg22CustomRenderers03.shows_clean' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteElements.Pkg22CustomRenderers03.shows_clean

/-- info: 'SvelteElements.Pkg22CustomRenderers03.clean_mem' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteElements.Pkg22CustomRenderers03.clean_mem

/-- info: 'SvelteElements.Pkg22CustomRenderers03.scOK_append' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteElements.Pkg22CustomRenderers03.scOK_append

/-- info: 'SvelteElements.Pkg22CustomRenderers03.scOK_vb' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteElements.Pkg22CustomRenderers03.scOK_vb

/-- info: 'SvelteElements.Pkg22CustomRenderers03.scOK_group' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteElements.Pkg22CustomRenderers03.scOK_group

/-- info: 'SvelteElements.Pkg22CustomRenderers03.mem_snipsOf' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteElements.Pkg22CustomRenderers03.mem_snipsOf

/-- info: 'SvelteElements.Pkg22CustomRenderers03.snips_src' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteElements.Pkg22CustomRenderers03.snips_src

/-- info: 'SvelteElements.Pkg22CustomRenderers03.fragOK_nil' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteElements.Pkg22CustomRenderers03.fragOK_nil

/-- info: 'SvelteElements.Pkg22CustomRenderers03.implicit_ok' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteElements.Pkg22CustomRenderers03.implicit_ok

/-- info: 'SvelteElements.Pkg22CustomRenderers03.snipBody_ok' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteElements.Pkg22CustomRenderers03.snipBody_ok

/-- info: 'SvelteElements.Pkg22CustomRenderers03.partBody_ok' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteElements.Pkg22CustomRenderers03.partBody_ok

/-- info: 'SvelteElements.Pkg22CustomRenderers03.constScope_ok' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteElements.Pkg22CustomRenderers03.constScope_ok

/-- info: 'SvelteElements.Pkg22CustomRenderers03.fragSc_ok' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteElements.Pkg22CustomRenderers03.fragSc_ok

/-- info: 'SvelteElements.Pkg22CustomRenderers03.eachScopes_ok' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteElements.Pkg22CustomRenderers03.eachScopes_ok

/-- info: 'SvelteElements.Pkg22CustomRenderers03.selBranch_ok' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in #print axioms SvelteElements.Pkg22CustomRenderers03.selBranch_ok

/-- info: 'SvelteElements.Pkg22CustomRenderers03.propDflt_ok' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteElements.Pkg22CustomRenderers03.propDflt_ok

/-- info: 'SvelteElements.Pkg22CustomRenderers03.propBind_ok' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteElements.Pkg22CustomRenderers03.propBind_ok

/-- info: 'SvelteElements.Pkg22CustomRenderers03.compScope_ok' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteElements.Pkg22CustomRenderers03.compScope_ok

/-- info: 'SvelteElements.Pkg22CustomRenderers03.compSnips_ok' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteElements.Pkg22CustomRenderers03.compSnips_ok

/-- info: 'SvelteElements.Pkg22CustomRenderers03.plan_ok' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteElements.Pkg22CustomRenderers03.plan_ok

/-- info: 'SvelteElements.Pkg22CustomRenderers03.entL_append' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteElements.Pkg22CustomRenderers03.entL_append

/-- info: 'SvelteElements.Pkg22CustomRenderers03.entT_pre' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in #print axioms SvelteElements.Pkg22CustomRenderers03.entT_pre

/-- info: 'SvelteElements.Pkg22CustomRenderers03.entL_pre' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteElements.Pkg22CustomRenderers03.entL_pre

/-- info: 'SvelteElements.Pkg22CustomRenderers03.shows_dropRun' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteElements.Pkg22CustomRenderers03.shows_dropRun

/-- info: 'SvelteElements.Pkg22CustomRenderers03.parts_shows' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteElements.Pkg22CustomRenderers03.parts_shows

/-- info: 'SvelteElements.Pkg22CustomRenderers03.ev_all' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteElements.Pkg22CustomRenderers03.ev_all

/-- info: 'SvelteElements.Pkg22CustomRenderers03.merge_keyed' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteElements.Pkg22CustomRenderers03.merge_keyed

/-- info: 'SvelteElements.Pkg22CustomRenderers03.elemItems_keyed' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteElements.Pkg22CustomRenderers03.elemItems_keyed

/-- info: 'SvelteElements.Pkg22CustomRenderers03.shows_keyed' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteElements.Pkg22CustomRenderers03.shows_keyed

/-- info: 'SvelteElements.Pkg22CustomRenderers03.showsL_keyed' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteElements.Pkg22CustomRenderers03.showsL_keyed

/-- info: 'SvelteElements.Pkg22CustomRenderers03.wfT_iff' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteElements.Pkg22CustomRenderers03.wfT_iff

/-- info: 'SvelteElements.Pkg22CustomRenderers03.wfL_iff' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteElements.Pkg22CustomRenderers03.wfL_iff

/-- info: 'SvelteElements.Pkg22CustomRenderers03.ks_pl' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteElements.Pkg22CustomRenderers03.ks_pl

/-- info: 'SvelteElements.Pkg22CustomRenderers03.key_pl' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteElements.Pkg22CustomRenderers03.key_pl

/-- info: 'SvelteElements.Pkg22CustomRenderers03.ks_symm' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteElements.Pkg22CustomRenderers03.ks_symm

/-- info: 'SvelteElements.Pkg22CustomRenderers03.ks_trans' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteElements.Pkg22CustomRenderers03.ks_trans

/-- info: 'SvelteElements.Pkg22CustomRenderers03.key_symm' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteElements.Pkg22CustomRenderers03.key_symm

/-- info: 'SvelteElements.Pkg22CustomRenderers03.key_trans' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteElements.Pkg22CustomRenderers03.key_trans

/-- info: 'SvelteElements.Pkg22CustomRenderers03.sepL_append' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteElements.Pkg22CustomRenderers03.sepL_append

/-- info: 'SvelteElements.Pkg22CustomRenderers03.sepL_pre' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteElements.Pkg22CustomRenderers03.sepL_pre

/-- info: 'SvelteElements.Pkg22CustomRenderers03.keyOf_pre' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in #print axioms SvelteElements.Pkg22CustomRenderers03.keyOf_pre

/-- info: 'SvelteElements.Pkg22CustomRenderers03.pair_pre' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteElements.Pkg22CustomRenderers03.pair_pre

/-- info: 'SvelteElements.Pkg22CustomRenderers03.starts_pre' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteElements.Pkg22CustomRenderers03.starts_pre

/-- info: 'SvelteElements.Pkg22CustomRenderers03.parts_sep' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteElements.Pkg22CustomRenderers03.parts_sep

/-- info: 'SvelteElements.Pkg22CustomRenderers03.dup_pair' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteElements.Pkg22CustomRenderers03.dup_pair

/-- info: 'SvelteElements.Pkg22CustomRenderers03.zip_pair' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteElements.Pkg22CustomRenderers03.zip_pair

/-- info: 'SvelteElements.Pkg22CustomRenderers03.itemKs_pl' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteElements.Pkg22CustomRenderers03.itemKs_pl

/-- info: 'SvelteElements.Pkg22CustomRenderers03.eachKs_pl' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteElements.Pkg22CustomRenderers03.eachKs_pl

/-- info: 'SvelteElements.Pkg22CustomRenderers03.plan_sep' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteElements.Pkg22CustomRenderers03.plan_sep

/-- info: 'SvelteElements.Pkg22CustomRenderers03.ev_sep_all' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteElements.Pkg22CustomRenderers03.ev_sep_all
