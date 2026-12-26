/-
  The axioms that the theorems of package 10-template-tags-08 (SvelteRender) depend on, checked when the
  library is built (formal/lean/README.md).
-/
import SvelteRender.Pkg10TemplateTags08Command
import SvelteRender.Pkg10TemplateTags08Examples

/-- info: 'SvelteRender.Pkg10TemplateTags08.sub_append' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteRender.Pkg10TemplateTags08.sub_append
/-- info: 'SvelteRender.Pkg10TemplateTags08.ofId_append' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteRender.Pkg10TemplateTags08.ofId_append
/-- info: 'SvelteRender.Pkg10TemplateTags08.ofId_none' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg10TemplateTags08.ofId_none
/-- info: 'SvelteRender.Pkg10TemplateTags08.sub_ids' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg10TemplateTags08.sub_ids
/-- info: 'SvelteRender.Pkg10TemplateTags08.stopsL_append' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteRender.Pkg10TemplateTags08.stopsL_append
/-- info: 'SvelteRender.Pkg10TemplateTags08.stops_mem' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg10TemplateTags08.stops_mem
/-- info: 'SvelteRender.Pkg10TemplateTags08.sub_stops' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg10TemplateTags08.sub_stops
/-- info: 'SvelteRender.Pkg10TemplateTags08.stops_atts' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteRender.Pkg10TemplateTags08.stops_atts
/-- info: 'SvelteRender.Pkg10TemplateTags08.stopsL_atts' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteRender.Pkg10TemplateTags08.stopsL_atts
/-- info: 'SvelteRender.Pkg10TemplateTags08.atts_sub' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteRender.Pkg10TemplateTags08.atts_sub
/-- info: 'SvelteRender.Pkg10TemplateTags08.attsL_sub' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteRender.Pkg10TemplateTags08.attsL_sub
/-- info: 'SvelteRender.Pkg10TemplateTags08.one_stop' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg10TemplateTags08.one_stop
/-- info: 'SvelteRender.Pkg10TemplateTags08.Gone.after' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg10TemplateTags08.Gone.after
/-- info: 'SvelteRender.Pkg10TemplateTags08.Gone.before' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg10TemplateTags08.Gone.before
/-- info: 'SvelteRender.Pkg10TemplateTags08.pick_ids' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg10TemplateTags08.pick_ids
/-- info: 'SvelteRender.Pkg10TemplateTags08.pick_stops' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg10TemplateTags08.pick_stops
/-- info: 'SvelteRender.Pkg10TemplateTags08.rel_cons' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg10TemplateTags08.rel_cons
/-- info: 'SvelteRender.Pkg10TemplateTags08.gone_all' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg10TemplateTags08.gone_all
/-- info: 'SvelteRender.Pkg10TemplateTags08.rel_slot_fresh' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg10TemplateTags08.rel_slot_fresh
/-- info: 'SvelteRender.Pkg10TemplateTags08.update_places' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg10TemplateTags08.update_places
/-- info: 'SvelteRender.Pkg10TemplateTags08.flush_places' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg10TemplateTags08.flush_places
/-- info: 'SvelteRender.Pkg10TemplateTags08.run_bind' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg10TemplateTags08.run_bind
/-- info: 'SvelteRender.Pkg10TemplateTags08.eval_bind' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg10TemplateTags08.eval_bind
/-- info: 'SvelteRender.Pkg10TemplateTags08.eval_bind_error' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg10TemplateTags08.eval_bind_error
/-- info: 'SvelteRender.Pkg10TemplateTags08.eval_bind_ok' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg10TemplateTags08.eval_bind_ok
/-- info: 'SvelteRender.Pkg10TemplateTags08.eval_lift' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteRender.Pkg10TemplateTags08.eval_lift
/-- info: 'SvelteRender.Pkg10TemplateTags08.eval_ret' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteRender.Pkg10TemplateTags08.eval_ret
/-- info: 'SvelteRender.Pkg10TemplateTags08.eval_var' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg10TemplateTags08.eval_var
/-- info: 'SvelteRender.Pkg10TemplateTags08.evalL_one' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg10TemplateTags08.evalL_one
/-- info: 'SvelteRender.Pkg10TemplateTags08.typeof_snippet' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg10TemplateTags08.typeof_snippet
/-- info: 'SvelteRender.Pkg10TemplateTags08.typeOf_function' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg10TemplateTags08.typeOf_function
/-- info: 'SvelteRender.Pkg10TemplateTags08.typeof_function' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg10TemplateTags08.typeof_function
/-- info: 'SvelteRender.Pkg10TemplateTags08.accepts_iff' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg10TemplateTags08.accepts_iff
/-- info: 'SvelteRender.Pkg10TemplateTags08.tagArgs_accepted' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg10TemplateTags08.tagArgs_accepted
/-- info: 'SvelteRender.Pkg10TemplateTags08.evalS_call' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg10TemplateTags08.evalS_call
/-- info: 'SvelteRender.Pkg10TemplateTags08.direct_call' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg10TemplateTags08.direct_call
/-- info: 'SvelteRender.Pkg10TemplateTags08.direct_call_cases' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteRender.Pkg10TemplateTags08.direct_call_cases
/-- info: 'SvelteRender.Pkg10TemplateTags08.str_snippet' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg10TemplateTags08.str_snippet
/-- info: 'SvelteRender.Pkg10TemplateTags08.join_snippet' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg10TemplateTags08.join_snippet
/-- info: 'SvelteRender.Pkg10TemplateTags08.stringify' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg10TemplateTags08.stringify
/-- info: 'SvelteRender.Pkg10TemplateTags08.stringify_array' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg10TemplateTags08.stringify_array
/-- info: 'SvelteRender.Pkg10TemplateTags08.snippet_equal' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg10TemplateTags08.snippet_equal
/-- info: 'SvelteRender.Pkg10TemplateTags08.tmpl_later' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteRender.Pkg10TemplateTags08.tmpl_later
/-- info: 'SvelteRender.Pkg10TemplateTags08.place_shows' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg10TemplateTags08.place_shows
/-- info: 'SvelteRender.Pkg10TemplateTags08.shown_open' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteRender.Pkg10TemplateTags08.shown_open
/-- info: 'SvelteRender.Pkg10TemplateTags08.slot_shows' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteRender.Pkg10TemplateTags08.slot_shows
/-- info: 'SvelteRender.Pkg10TemplateTags08.sub_tag' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteRender.Pkg10TemplateTags08.sub_tag
/-- info: 'SvelteRender.Pkg10TemplateTags08.sub_tag_none' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteRender.Pkg10TemplateTags08.sub_tag_none
/-- info: 'SvelteRender.Pkg10TemplateTags08.viewL_at' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteRender.Pkg10TemplateTags08.viewL_at
/-- info: 'SvelteRender.Pkg10TemplateTags08.reach_later' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg10TemplateTags08.reach_later
/-- info: 'SvelteRender.Pkg10TemplateTags08.TagFlush.shown' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg10TemplateTags08.TagFlush.shown
/-- info: 'SvelteRender.Pkg10TemplateTags08.callee_change' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg10TemplateTags08.callee_change
/-- info: 'SvelteRender.Pkg10TemplateTags08.optional_change' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg10TemplateTags08.optional_change
/-- info: 'SvelteRender.Pkg10TemplateTags08.optional_initial' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteRender.Pkg10TemplateTags08.optional_initial
/-- info: 'SvelteRender.Pkg10TemplateTags08.After.reach' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteRender.Pkg10TemplateTags08.After.reach
/-- info: 'SvelteRender.Pkg10TemplateTags08.gone_forever' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg10TemplateTags08.gone_forever
/-- info: 'SvelteRender.Pkg10TemplateTags08.tag_removed' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg10TemplateTags08.tag_removed
/-- info: 'SvelteRender.Pkg10TemplateTags08.unmounted' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg10TemplateTags08.unmounted
/-- info: 'SvelteRender.Pkg10TemplateTags08.if_hidden' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteRender.Pkg10TemplateTags08.if_hidden
/-- info: 'SvelteRender.Pkg10TemplateTags08.item_removed' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteRender.Pkg10TemplateTags08.item_removed
/-- info: 'SvelteRender.Pkg10TemplateTags08.Lives.after' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteRender.Pkg10TemplateTags08.Lives.after
/-- info: 'SvelteRender.Pkg10TemplateTags08.same_instance' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg10TemplateTags08.same_instance
/-- info: 'SvelteRender.Pkg10TemplateTags08.snippet_identity' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg10TemplateTags08.snippet_identity
/-- info: 'SvelteRender.Pkg10TemplateTags08.callee_snippet' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg10TemplateTags08.callee_snippet
/-- info: 'SvelteRender.Pkg10TemplateTags08.target_error' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg10TemplateTags08.target_error
/-- info: 'SvelteRender.Pkg10TemplateTags08.tag_fails' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg10TemplateTags08.tag_fails
/-- info: 'SvelteRender.Pkg10TemplateTags08.fnOf_nullish' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteRender.Pkg10TemplateTags08.fnOf_nullish
/-- info: 'SvelteRender.Pkg10TemplateTags08.nullish_callee' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg10TemplateTags08.nullish_callee
/-- info: 'SvelteRender.Pkg10TemplateTags08.nullish_throws' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg10TemplateTags08.nullish_throws
/-- info: 'SvelteRender.Pkg10TemplateTags08.nullish_never' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg10TemplateTags08.nullish_never
/-- info: 'SvelteRender.Pkg10TemplateTags08.optional_callee' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg10TemplateTags08.optional_callee
/-- info: 'SvelteRender.Pkg10TemplateTags08.invalid_default' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg10TemplateTags08.invalid_default
/-- info: 'SvelteRender.Pkg10TemplateTags08.Static.nonReactive_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg10TemplateTags08.Static.nonReactive_iff
/-- info: 'SvelteRender.Pkg10TemplateTags08.Static.nonReactiveCallee_iff' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg10TemplateTags08.Static.nonReactiveCallee_iff
/-- info: 'SvelteRender.Pkg10TemplateTags08.Static.answer_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg10TemplateTags08.Static.answer_iff
/-- info: 'SvelteRender.Pkg10TemplateTags08.Static.reactive_callees' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg10TemplateTags08.Static.reactive_callees
/-- info: 'SvelteRender.Pkg10TemplateTags08.Static.instance_export_accepted' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg10TemplateTags08.Static.instance_export_accepted
/-- info: 'SvelteRender.Pkg10TemplateTags08.find_children' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg10TemplateTags08.find_children
/-- info: 'SvelteRender.Pkg10TemplateTags08.snippet_identity_once' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg10TemplateTags08.snippet_identity_once
/-- info: 'SvelteRender.Pkg10TemplateTags08.outer_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg10TemplateTags08.outer_iff
/-- info: 'SvelteRender.Pkg10TemplateTags08.optional_tag' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg10TemplateTags08.optional_tag
/-- info: 'SvelteRender.Pkg10TemplateTags08.eval_isNullish' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg10TemplateTags08.eval_isNullish
/-- info: 'SvelteRender.Pkg10TemplateTags08.short_circuit' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg10TemplateTags08.short_circuit
/-- info: 'SvelteRender.Pkg10TemplateTags08.no_short_circuit' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg10TemplateTags08.no_short_circuit
/-- info: 'SvelteRender.Pkg10TemplateTags08.optional_link' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg10TemplateTags08.optional_link
/-- info: 'SvelteRender.Pkg10TemplateTags08.let_children' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg10TemplateTags08.let_children
/-- info: 'SvelteRender.Pkg10TemplateTags08.let_children_read' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg10TemplateTags08.let_children_read
/-- info: 'SvelteRender.Pkg10TemplateTags08.no_let_children' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg10TemplateTags08.no_let_children
/-- info: 'SvelteRender.Pkg10TemplateTags08.lookup_map' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg10TemplateTags08.lookup_map
/-- info: 'SvelteRender.Pkg10TemplateTags08.export_property' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg10TemplateTags08.export_property
/-- info: 'SvelteRender.Pkg10TemplateTags08.export_value' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg10TemplateTags08.export_value
/-- info: 'SvelteRender.Pkg10TemplateTags08.export_rendered' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg10TemplateTags08.export_rendered
/-- info: 'SvelteRender.Pkg10TemplateTags08.settle_reach' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg10TemplateTags08.settle_reach
/-- info: 'SvelteRender.Pkg10TemplateTags08.settled_this' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg10TemplateTags08.settled_this
/-- info: 'SvelteRender.Pkg10TemplateTags08.bind_ok' does not depend on any axioms -/
#guard_msgs in #print axioms SvelteRender.Pkg10TemplateTags08.bind_ok
/-- info: 'SvelteRender.Pkg10TemplateTags08.body_nodes' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg10TemplateTags08.body_nodes
/-- info: 'SvelteRender.Pkg10TemplateTags08.baseEnv_cells' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteRender.Pkg10TemplateTags08.baseEnv_cells
/-- info: 'SvelteRender.Pkg10TemplateTags08.mapM_ok' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg10TemplateTags08.mapM_ok
/-- info: 'SvelteRender.Pkg10TemplateTags08.initial_ok' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg10TemplateTags08.initial_ok
