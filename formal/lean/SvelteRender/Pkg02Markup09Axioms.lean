/-
  Annex D (SvelteRender): axiom audit of the package 02-markup-09, in the form of sec-annex-d-lean-checking. Each
  `#guard_msgs` fails the build if a theorem depends on anything beyond Lean's standard axioms (`propext`,
  `Classical.choice`, `Quot.sound`). Every theorem of the modules of the package in this library is listed.
-/
import SvelteRender.Pkg02Markup09
import SvelteRender.Pkg02Markup09Frame
import SvelteRender.Pkg02Markup09Route
import SvelteRender.Pkg02Markup09Thm
import SvelteRender.Pkg02Markup09Form
import SvelteRender.Pkg02Markup09Html
import SvelteRender.Pkg02Markup09Examples

/-- info: 'SvelteRender.Pkg02Markup09.look_append' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg02Markup09.look_append

/-- info: 'SvelteRender.Pkg02Markup09.look_del' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg02Markup09.look_del

/-- info: 'SvelteRender.Pkg02Markup09.look_put' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg02Markup09.look_put

/-- info: 'SvelteRender.Pkg02Markup09.setA_attr' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg02Markup09.setA_attr

/-- info: 'SvelteRender.Pkg02Markup09.delA_attr' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg02Markup09.delA_attr

/-- info: 'SvelteRender.Pkg02Markup09.setA_value' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg02Markup09.setA_value

/-- info: 'SvelteRender.Pkg02Markup09.setA_checked' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg02Markup09.setA_checked

/-- info: 'SvelteRender.Pkg02Markup09.setA_text' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg02Markup09.setA_text

/-- info: 'SvelteRender.Pkg02Markup09.setA_props' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg02Markup09.setA_props

/-- info: 'SvelteRender.Pkg02Markup09.setA_queued' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg02Markup09.setA_queued

/-- info: 'SvelteRender.Pkg02Markup09.delA_value' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg02Markup09.delA_value

/-- info: 'SvelteRender.Pkg02Markup09.delA_checked' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg02Markup09.delA_checked

/-- info: 'SvelteRender.Pkg02Markup09.delA_text' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg02Markup09.delA_text

/-- info: 'SvelteRender.Pkg02Markup09.delA_props' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg02Markup09.delA_props

/-- info: 'SvelteRender.Pkg02Markup09.delA_queued' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg02Markup09.delA_queued

/-- info: 'SvelteRender.Pkg02Markup09.Same.refl' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg02Markup09.Same.refl

/-- info: 'SvelteRender.Pkg02Markup09.Same.trans' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg02Markup09.Same.trans

/-- info: 'SvelteRender.Pkg02Markup09.same_setA' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg02Markup09.same_setA

/-- info: 'SvelteRender.Pkg02Markup09.same_delA' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg02Markup09.same_delA

/-- info: 'SvelteRender.Pkg02Markup09.ok_eq' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg02Markup09.ok_eq

/-- info: 'SvelteRender.Pkg02Markup09.setProp_frame' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg02Markup09.setProp_frame

/-- info: 'SvelteRender.Pkg02Markup09.apply_frame' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg02Markup09.apply_frame

/-- info: 'SvelteRender.Pkg02Markup09.edit_frame' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg02Markup09.edit_frame

/-- info: 'SvelteRender.Pkg02Markup09.steps_cons' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg02Markup09.steps_cons

/-- info: 'SvelteRender.Pkg02Markup09.steps_keep' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg02Markup09.steps_keep

/-- info: 'SvelteRender.Pkg02Markup09.steps_length' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg02Markup09.steps_length

/-- info: 'SvelteRender.Pkg02Markup09.steps_at' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg02Markup09.steps_at

/-- info: 'SvelteRender.Pkg02Markup09.create_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg02Markup09.create_eq

/-- info: 'SvelteRender.Pkg02Markup09.update_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg02Markup09.update_eq

/-- info: 'SvelteRender.Pkg02Markup09.always' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg02Markup09.always

/-- info: 'SvelteRender.Pkg02Markup09.Alone.mono' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg02Markup09.Alone.mono

/-- info: 'SvelteRender.Pkg02Markup09.Reach.mono' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg02Markup09.Reach.mono

/-- info: 'SvelteRender.Pkg02Markup09.current' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg02Markup09.current

/-- info: 'SvelteRender.Pkg02Markup09.toList_inj' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg02Markup09.toList_inj

/-- info: 'SvelteRender.Pkg02Markup09.starts_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg02Markup09.starts_iff

/-- info: 'SvelteRender.Pkg02Markup09.lower_list' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg02Markup09.lower_list

/-- info: 'SvelteRender.Pkg02Markup09.char_lower_toNat' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg02Markup09.char_lower_toNat

/-- info: 'SvelteRender.Pkg02Markup09.char_lower_idem' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg02Markup09.char_lower_idem

/-- info: 'SvelteRender.Pkg02Markup09.lower_idem' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg02Markup09.lower_idem

/-- info: 'SvelteRender.Pkg02Markup09.lower_on' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg02Markup09.lower_on

/-- info: 'SvelteRender.Pkg02Markup09.not_starts' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg02Markup09.not_starts

/-- info: 'SvelteRender.Pkg02Markup09.propNames_plain' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg02Markup09.propNames_plain

/-- info: 'SvelteRender.Pkg02Markup09.lookup_mem' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg02Markup09.lookup_mem

/-- info: 'SvelteRender.Pkg02Markup09.runName_cases' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg02Markup09.runName_cases

/-- info: 'SvelteRender.Pkg02Markup09.routeOf_other' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg02Markup09.routeOf_other

/-- info: 'SvelteRender.Pkg02Markup09.route_name' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg02Markup09.route_name

/-- info: 'SvelteRender.Pkg02Markup09.route_dyn' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg02Markup09.route_dyn

/-- info: 'SvelteRender.Pkg02Markup09.route_plain' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg02Markup09.route_plain

/-- info: 'SvelteRender.Pkg02Markup09.static_name_exact' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg02Markup09.static_name_exact

/-- info: 'SvelteRender.Pkg02Markup09.static_select_default' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg02Markup09.static_select_default

/-- info: 'SvelteRender.Pkg02Markup09.static_exact_route' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg02Markup09.static_exact_route

/-- info: 'SvelteRender.Pkg02Markup09.case_insensitive' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg02Markup09.case_insensitive

/-- info: 'SvelteRender.Pkg02Markup09.not_event' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg02Markup09.not_event

/-- info: 'SvelteRender.Pkg02Markup09.table_facts' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg02Markup09.table_facts

/-- info: 'SvelteRender.Pkg02Markup09.table_event' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg02Markup09.table_event

/-- info: 'SvelteRender.Pkg02Markup09.alias_case' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg02Markup09.alias_case

/-- info: 'SvelteRender.Pkg02Markup09.boolean_apply' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg02Markup09.boolean_apply

/-- info: 'SvelteRender.Pkg02Markup09.event_route' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg02Markup09.event_route

/-- info: 'SvelteRender.Pkg02Markup09.event_uppercase' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg02Markup09.event_uppercase

/-- info: 'SvelteRender.Pkg02Markup09.single_expression' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg02Markup09.single_expression

/-- info: 'SvelteRender.Pkg02Markup09.quotes_same' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg02Markup09.quotes_same

/-- info: 'SvelteRender.Pkg02Markup09.concatenation' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg02Markup09.concatenation

/-- info: 'SvelteRender.Pkg02Markup09.concatenation_nullish' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg02Markup09.concatenation_nullish

/-- info: 'SvelteRender.Pkg02Markup09.template_look' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg02Markup09.template_look

/-- info: 'SvelteRender.Pkg02Markup09.same_always' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg02Markup09.same_always

/-- info: 'SvelteRender.Pkg02Markup09.static_attr' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg02Markup09.static_attr

/-- info: 'SvelteRender.Pkg02Markup09.static_source' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg02Markup09.static_source

/-- info: 'SvelteRender.Pkg02Markup09.attr_from' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg02Markup09.attr_from

/-- info: 'SvelteRender.Pkg02Markup09.setProp_reflects' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg02Markup09.setProp_reflects

/-- info: 'SvelteRender.Pkg02Markup09.reflects_local' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg02Markup09.reflects_local

/-- info: 'SvelteRender.Pkg02Markup09.apply_plain' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg02Markup09.apply_plain

/-- info: 'SvelteRender.Pkg02Markup09.plainShows_local' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg02Markup09.plainShows_local

/-- info: 'SvelteRender.Pkg02Markup09.plain_current' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg02Markup09.plain_current

/-- info: 'SvelteRender.Pkg02Markup09.stringified' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg02Markup09.stringified

/-- info: 'SvelteRender.Pkg02Markup09.property_set' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg02Markup09.property_set

/-- info: 'SvelteRender.Pkg02Markup09.xlink_set' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg02Markup09.xlink_set

/-- info: 'SvelteRender.Pkg02Markup09.steps_val' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg02Markup09.steps_val

/-- info: 'SvelteRender.Pkg02Markup09.boolean_route' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg02Markup09.boolean_route

/-- info: 'SvelteRender.Pkg02Markup09.xlink_spread' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg02Markup09.xlink_spread

/-- info: 'SvelteRender.Pkg02Markup09.value_initial' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg02Markup09.value_initial

/-- info: 'SvelteRender.Pkg02Markup09.value_update' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg02Markup09.value_update

/-- info: 'SvelteRender.Pkg02Markup09.keeps_local' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg02Markup09.keeps_local

/-- info: 'SvelteRender.Pkg02Markup09.dyn_split' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg02Markup09.dyn_split

/-- info: 'SvelteRender.Pkg02Markup09.current_at' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg02Markup09.current_at

/-- info: 'SvelteRender.Pkg02Markup09.same_delX' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg02Markup09.same_delX

/-- info: 'SvelteRender.Pkg02Markup09.delX_attr' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg02Markup09.delX_attr

/-- info: 'SvelteRender.Pkg02Markup09.xlink_static' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg02Markup09.xlink_static

/-- info: 'SvelteRender.Pkg02Markup09.boolean_current' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg02Markup09.boolean_current

/-- info: 'SvelteRender.Pkg02Markup09.boolean_empty' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg02Markup09.boolean_empty

/-- info: 'SvelteRender.Pkg02Markup09.steps_slot' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg02Markup09.steps_slot

/-- info: 'SvelteRender.Pkg02Markup09.steps_same' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg02Markup09.steps_same

/-- info: 'SvelteRender.Pkg02Markup09.update_unchanged' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg02Markup09.update_unchanged

/-- info: 'SvelteRender.Pkg02Markup09.update_changed_only' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg02Markup09.update_changed_only

/-- info: 'SvelteRender.Pkg02Markup09.valueRd_eval' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg02Markup09.valueRd_eval

/-- info: 'SvelteRender.Pkg02Markup09.value_effect' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg02Markup09.value_effect

/-- info: 'SvelteRender.Pkg02Markup09.toStr_empty' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg02Markup09.toStr_empty

/-- info: 'SvelteRender.Pkg02Markup09.toStr_or' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg02Markup09.toStr_or

/-- info: 'SvelteRender.Pkg02Markup09.value_property' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg02Markup09.value_property

/-- info: 'SvelteRender.Pkg02Markup09.value_reflecting' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg02Markup09.value_reflecting

/-- info: 'SvelteRender.Pkg02Markup09.value_checked_slots' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg02Markup09.value_checked_slots

/-- info: 'SvelteRender.Pkg02Markup09.default_kept' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg02Markup09.default_kept

/-- info: 'SvelteRender.Pkg02Markup09.default_checked_kept' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg02Markup09.default_checked_kept

/-- info: 'SvelteRender.Pkg02Markup09.static_value' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg02Markup09.static_value

/-- info: 'SvelteRender.Pkg02Markup09.value_progress' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg02Markup09.value_progress

/-- info: 'SvelteRender.Pkg02Markup09.spread_progress' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg02Markup09.spread_progress

/-- info: 'SvelteRender.Pkg02Markup09.checked_property' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg02Markup09.checked_property

/-- info: 'SvelteRender.Pkg02Markup09.selected_shows' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg02Markup09.selected_shows

/-- info: 'SvelteRender.Pkg02Markup09.keepValue_value' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg02Markup09.keepValue_value

/-- info: 'SvelteRender.Pkg02Markup09.valueOf_congr' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg02Markup09.valueOf_congr

/-- info: 'SvelteRender.Pkg02Markup09.default_value' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg02Markup09.default_value

/-- info: 'SvelteRender.Pkg02Markup09.keepChecked_checked' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg02Markup09.keepChecked_checked

/-- info: 'SvelteRender.Pkg02Markup09.checkedOf_congr' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg02Markup09.checkedOf_congr

/-- info: 'SvelteRender.Pkg02Markup09.default_checked' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg02Markup09.default_checked

/-- info: 'SvelteRender.Pkg02Markup09.default_value_plain' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg02Markup09.default_value_plain

/-- info: 'SvelteRender.Pkg02Markup09.default_edited' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg02Markup09.default_edited

/-- info: 'SvelteRender.Pkg02Markup09.default_checked_plain' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg02Markup09.default_checked_plain

/-- info: 'SvelteRender.Pkg02Markup09.form_routes' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg02Markup09.form_routes

/-- info: 'SvelteRender.Pkg02Markup09.tag_facts' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg02Markup09.tag_facts

/-- info: 'SvelteRender.Pkg02Markup09.template_value' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg02Markup09.template_value

/-- info: 'SvelteRender.Pkg02Markup09.muted_property' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg02Markup09.muted_property

/-- info: 'SvelteRender.Pkg02Markup09.steps_queued' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg02Markup09.steps_queued

/-- info: 'SvelteRender.Pkg02Markup09.autofocus_queued' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg02Markup09.autofocus_queued

/-- info: 'SvelteRender.Pkg02Markup09.autofocus_property' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg02Markup09.autofocus_property

/-- info: 'SvelteRender.Pkg02Markup09.focus_some' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg02Markup09.focus_some

/-- info: 'SvelteRender.Pkg02Markup09.focus_none' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg02Markup09.focus_none

/-- info: 'SvelteRender.Pkg02Markup09.tasks_find' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg02Markup09.tasks_find

/-- info: 'SvelteRender.Pkg02Markup09.autofocus_focus' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg02Markup09.autofocus_focus

/-- info: 'SvelteRender.Pkg02Markup09.event_not_attribute' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg02Markup09.event_not_attribute

/-- info: 'SvelteRender.Pkg02Markup09.noLines_idem' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg02Markup09.noLines_idem

/-- info: 'SvelteRender.Pkg02Markup09.dropWhile_head' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg02Markup09.dropWhile_head

/-- info: 'SvelteRender.Pkg02Markup09.dropWhile_fix' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg02Markup09.dropWhile_fix

/-- info: 'SvelteRender.Pkg02Markup09.dropWhile_twice' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg02Markup09.dropWhile_twice

/-- info: 'SvelteRender.Pkg02Markup09.trimWs_idem' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg02Markup09.trimWs_idem

/-- info: 'SvelteRender.Pkg02Markup09.trimWs_sub' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg02Markup09.trimWs_sub

/-- info: 'SvelteRender.Pkg02Markup09.noLines_trim' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg02Markup09.noLines_trim

/-- info: 'SvelteRender.Pkg02Markup09.htmlIdl_sanitize' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg02Markup09.htmlIdl_sanitize

/-- info: 'SvelteRender.Pkg02Markup09.tiny_laws' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg02Markup09.tiny_laws

/-- info: 'SvelteRender.Pkg02Markup09.Examples.laws' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg02Markup09.Examples.laws

/-- info: 'SvelteRender.Pkg02Markup09.Examples.works' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg02Markup09.Examples.works

/-- info: 'SvelteRender.Pkg02Markup09.Examples.of_holds' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg02Markup09.Examples.of_holds

/-- info: 'SvelteRender.Pkg02Markup09.Examples.sameList_get' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg02Markup09.Examples.sameList_get
