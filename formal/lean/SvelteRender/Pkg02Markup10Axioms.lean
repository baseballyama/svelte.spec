/-
  Annex D (SvelteRender): axiom audit of the package 02-markup-10, in the form of sec-annex-d-lean-checking. Each
  `#guard_msgs` fails the build if a theorem depends on anything beyond Lean's standard axioms (`propext`,
  `Classical.choice`, `Quot.sound`). Every theorem of the modules of the package in this library is listed.
-/
import SvelteRender.Pkg02Markup10
import SvelteRender.Pkg02Markup10Step
import SvelteRender.Pkg02Markup10Reqs
import SvelteRender.Pkg02Markup10Page
import SvelteRender.Pkg02Markup10Html
import SvelteRender.Pkg02Markup10Examples

/-- info: 'SvelteRender.Pkg02Markup10.run_value' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg02Markup10.run_value

/-- info: 'SvelteRender.Pkg02Markup10.akey_value' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg02Markup10.akey_value

/-- info: 'SvelteRender.Pkg02Markup10.akey_selected' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg02Markup10.akey_selected

/-- info: 'SvelteRender.Pkg02Markup10.same_del' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg02Markup10.same_del

/-- info: 'SvelteRender.Pkg02Markup10.same_put' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg02Markup10.same_put

/-- info: 'SvelteRender.Pkg02Markup10.act_frame' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg02Markup10.act_frame

/-- info: 'SvelteRender.Pkg02Markup10.step6_frame' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg02Markup10.step6_frame

/-- info: 'SvelteRender.Pkg02Markup10.act_shows' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg02Markup10.act_shows

/-- info: 'SvelteRender.Pkg02Markup10.step6_shows' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg02Markup10.step6_shows

/-- info: 'SvelteRender.Pkg02Markup10.shows_local' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg02Markup10.shows_local

/-- info: 'SvelteRender.Pkg02Markup10.oget_filter' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg02Markup10.oget_filter

/-- info: 'SvelteRender.Pkg02Markup10.order_oget' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg02Markup10.order_oget

/-- info: 'SvelteRender.Pkg02Markup10.order_keyed' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg02Markup10.order_keyed

/-- info: 'SvelteRender.Pkg02Markup10.next_keyed' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg02Markup10.next_keyed

/-- info: 'SvelteRender.Pkg02Markup10.next_last' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg02Markup10.next_last

/-- info: 'SvelteRender.Pkg02Markup10.next_missing' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg02Markup10.next_missing

/-- info: 'SvelteRender.Pkg02Markup10.apply_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg02Markup10.apply_eq

/-- info: 'SvelteRender.Pkg02Markup10.run_cons' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg02Markup10.run_cons

/-- info: 'SvelteRender.Pkg02Markup10.run_keep' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg02Markup10.run_keep

/-- info: 'SvelteRender.Pkg02Markup10.keep_local' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg02Markup10.keep_local

/-- info: 'SvelteRender.Pkg02Markup10.run_split' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg02Markup10.run_split

/-- info: 'SvelteRender.Pkg02Markup10.mem_order' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg02Markup10.mem_order

/-- info: 'SvelteRender.Pkg02Markup10.apply_split' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg02Markup10.apply_split

/-- info: 'SvelteRender.Pkg02Markup10.apply_absent' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg02Markup10.apply_absent

/-- info: 'SvelteRender.Pkg02Markup10.prev_from' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg02Markup10.prev_from

/-- info: 'SvelteRender.Pkg02Markup10.alone_next' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg02Markup10.alone_next

/-- info: 'SvelteRender.Pkg02Markup10.current' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg02Markup10.current

/-- info: 'SvelteRender.Pkg02Markup10.itemsValue_append' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg02Markup10.itemsValue_append

/-- info: 'SvelteRender.Pkg02Markup10.lastOf_append' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg02Markup10.lastOf_append

/-- info: 'SvelteRender.Pkg02Markup10.lastOf_none' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg02Markup10.lastOf_none

/-- info: 'SvelteRender.Pkg02Markup10.source_last' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg02Markup10.source_last

/-- info: 'SvelteRender.Pkg02Markup10.reach_next' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg02Markup10.reach_next

/-- info: 'SvelteRender.Pkg02Markup10.reach_last' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg02Markup10.reach_last

/-- info: 'SvelteRender.Pkg02Markup10.reach_missing' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg02Markup10.reach_missing

/-- info: 'SvelteRender.Pkg02Markup10.spread_shows' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg02Markup10.spread_shows

/-- info: 'SvelteRender.Pkg02Markup10.spread_string' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg02Markup10.spread_string

/-- info: 'SvelteRender.Pkg02Markup10.akey_class' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg02Markup10.akey_class

/-- info: 'SvelteRender.Pkg02Markup10.akey_style' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg02Markup10.akey_style

/-- info: 'SvelteRender.Pkg02Markup10.on_nullish' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg02Markup10.on_nullish

/-- info: 'SvelteRender.Pkg02Markup10.step6_null' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg02Markup10.step6_null

/-- info: 'SvelteRender.Pkg02Markup10.attr_local' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg02Markup10.attr_local

/-- info: 'SvelteRender.Pkg02Markup10.spread_removed' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg02Markup10.spread_removed

/-- info: 'SvelteRender.Pkg02Markup10.step6_skipped' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg02Markup10.step6_skipped

/-- info: 'SvelteRender.Pkg02Markup10.attr_from_items' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg02Markup10.attr_from_items

/-- info: 'SvelteRender.Pkg02Markup10.silent_value' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg02Markup10.silent_value

/-- info: 'SvelteRender.Pkg02Markup10.spread_value' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg02Markup10.spread_value

/-- info: 'SvelteRender.Pkg02Markup10.value_no_attribute' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg02Markup10.value_no_attribute

/-- info: 'SvelteRender.Pkg02Markup10.default_same' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg02Markup10.default_same

/-- info: 'SvelteRender.Pkg02Markup10.clear_value' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg02Markup10.clear_value

/-- info: 'SvelteRender.Pkg02Markup10.input_clear_value' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg02Markup10.input_clear_value

/-- info: 'SvelteRender.Pkg02Markup10.silent_checked' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg02Markup10.silent_checked

/-- info: 'SvelteRender.Pkg02Markup10.default_checked_key' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg02Markup10.default_checked_key

/-- info: 'SvelteRender.Pkg02Markup10.clear_checked' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg02Markup10.clear_checked

/-- info: 'SvelteRender.Pkg02Markup10.input_clear_checked' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg02Markup10.input_clear_checked

/-- info: 'SvelteRender.Pkg02Markup10.spread_boolean' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg02Markup10.spread_boolean

/-- info: 'SvelteRender.Pkg02Markup10.spread_selected' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg02Markup10.spread_selected

/-- info: 'SvelteRender.Pkg02Markup10.boolean_key' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg02Markup10.boolean_key

/-- info: 'SvelteRender.Pkg02Markup10.spread_boolean_string' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg02Markup10.spread_boolean_string

/-- info: 'SvelteRender.Pkg02Markup10.static_text' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg02Markup10.static_text

/-- info: 'SvelteRender.Pkg02Markup10.spread_class' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg02Markup10.spread_class

/-- info: 'SvelteRender.Pkg02Markup10.class_convert' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg02Markup10.class_convert

/-- info: 'SvelteRender.Pkg02Markup10.itemsRd_eval' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg02Markup10.itemsRd_eval

/-- info: 'SvelteRender.Pkg02Markup10.spread_effect' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg02Markup10.spread_effect

/-- info: 'SvelteRender.Pkg02Markup10.tiny_slaws' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg02Markup10.tiny_slaws

/-- info: 'SvelteRender.Pkg02Markup10.Examples.of_holds' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg02Markup10.Examples.of_holds

/-- info: 'SvelteRender.Pkg02Markup10.Examples.of_isNull' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg02Markup10.Examples.of_isNull

/-- info: 'SvelteRender.Pkg02Markup10.Examples.works' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg02Markup10.Examples.works

/-- info: 'SvelteRender.Pkg02Markup10.Examples.mlaws' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg02Markup10.Examples.mlaws

/-- info: 'SvelteRender.Pkg02Markup10.Examples.acyclic' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg02Markup10.Examples.acyclic

/-- info: 'SvelteRender.Pkg02Markup10.Examples.std' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg02Markup10.Examples.std

/-- info: 'SvelteRender.Pkg02Markup10.clear_value_new' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg02Markup10.clear_value_new

/-- info: 'SvelteRender.Pkg02Markup10.input_create_value' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg02Markup10.input_create_value

/-- info: 'SvelteRender.Pkg02Markup10.input_create_checked' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg02Markup10.input_create_checked

/-- info: 'SvelteRender.Pkg02Markup10.step_fe' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg02Markup10.step_fe

/-- info: 'SvelteRender.Pkg02Markup10.loop_fe' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg02Markup10.loop_fe

/-- info: 'SvelteRender.Pkg02Markup10.flush_keeps' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg02Markup10.flush_keeps

/-- info: 'SvelteRender.Pkg02Markup10.Page.reachable' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg02Markup10.Page.reachable

/-- info: 'SvelteRender.Pkg02Markup10.Reach.mono' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg02Markup10.Reach.mono

/-- info: 'SvelteRender.Pkg02Markup10.Apps.reach' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg02Markup10.Apps.reach

/-- info: 'SvelteRender.Pkg02Markup10.Page.inv' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg02Markup10.Page.inv

/-- info: 'SvelteRender.Pkg02Markup10.page_current' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg02Markup10.page_current

/-- info: 'SvelteRender.Pkg02Markup10.Page.set' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg02Markup10.Page.set

/-- info: 'SvelteRender.Pkg02Markup10.Page.flush_any' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg02Markup10.Page.flush_any

/-- info: 'SvelteRender.Pkg02Markup10.Examples.nx_ok' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg02Markup10.Examples.nx_ok

/-- info: 'SvelteRender.Pkg02Markup10.Examples.of_okM' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg02Markup10.Examples.of_okM

/-- info: 'SvelteRender.Pkg02Markup10.Examples.eval_eq' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg02Markup10.Examples.eval_eq

/-- info: 'SvelteRender.Pkg02Markup10.Examples.page_example' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg02Markup10.Examples.page_example

/-- info: 'SvelteRender.Pkg02Markup10.step6_unchanged' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg02Markup10.step6_unchanged

/-- info: 'SvelteRender.Pkg02Markup10.input_unchanged' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg02Markup10.input_unchanged
