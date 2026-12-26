/-
  Annex D.7, work package 12-events-06: the axioms that the theorems of the package depend on. The
  build fails if a theorem depends on anything other than `propext`, `Classical.choice` and
  `Quot.sound`.
-/
import SvelteRender.Pkg12Events06Examples

/-- info: 'SvelteRender.Pkg12Events06.lookup_filter' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg12Events06.lookup_filter
/-- info: 'SvelteRender.Pkg12Events06.read_agree' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg12Events06.read_agree
/-- info: 'SvelteRender.Pkg12Events06.acts_agree' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg12Events06.acts_agree
/-- info: 'SvelteRender.Pkg12Events06.src_agree' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg12Events06.src_agree
/-- info: 'SvelteRender.Pkg12Events06.rest_agree' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg12Events06.rest_agree
/-- info: 'SvelteRender.Pkg12Events06.handlers_agree' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg12Events06.handlers_agree
/-- info: 'SvelteRender.Pkg12Events06.agree_setProp' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg12Events06.agree_setProp
/-- info: 'SvelteRender.Pkg12Events06.outNode_pass' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg12Events06.outNode_pass
/-- info: 'SvelteRender.Pkg12Events06.outNodes_pass' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg12Events06.outNodes_pass
/-- info: 'SvelteRender.Pkg12Events06.lookup_pass' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg12Events06.lookup_pass
/-- info: 'SvelteRender.Pkg12Events06.renderComp_pass' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg12Events06.renderComp_pass
/-- info: 'SvelteRender.Pkg12Events06.unused_prop' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg12Events06.unused_prop
/-- info: 'SvelteRender.Pkg12Events06.read_in' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg12Events06.read_in
/-- info: 'SvelteRender.Pkg12Events06.src_in' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg12Events06.src_in
/-- info: 'SvelteRender.Pkg12Events06.handlers_in' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg12Events06.handlers_in
/-- info: 'SvelteRender.Pkg12Events06.outsIn_append' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteRender.Pkg12Events06.outsIn_append
/-- info: 'SvelteRender.Pkg12Events06.outNode_in' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg12Events06.outNode_in
/-- info: 'SvelteRender.Pkg12Events06.outNodes_in' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg12Events06.outNodes_in
/-- info: 'SvelteRender.Pkg12Events06.pathNode_in' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg12Events06.pathNode_in
/-- info: 'SvelteRender.Pkg12Events06.pathNodes_in' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg12Events06.pathNodes_in
/-- info: 'SvelteRender.Pkg12Events06.dispatch_in' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg12Events06.dispatch_in
/-- info: 'SvelteRender.Pkg12Events06.renderComp_in' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg12Events06.renderComp_in
/-- info: 'SvelteRender.Pkg12Events06.log_in_program' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg12Events06.log_in_program
/-- info: 'SvelteRender.Pkg12Events06.never_called' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg12Events06.never_called
/-- info: 'SvelteRender.Pkg12Events06.unreached_never_called' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg12Events06.unreached_never_called
/-- info: 'SvelteRender.Pkg12Events06.component_is_body' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg12Events06.component_is_body
/-- info: 'SvelteRender.Pkg12Events06.prop_value' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg12Events06.prop_value
/-- info: 'SvelteRender.Pkg12Events06.aval_unquote' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteRender.Pkg12Events06.aval_unquote
/-- info: 'SvelteRender.Pkg12Events06.unquote_lower' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg12Events06.unquote_lower
/-- info: 'SvelteRender.Pkg12Events06.item_cases' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg12Events06.item_cases
/-- info: 'SvelteRender.Pkg12Events06.lowerAttrs_map' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg12Events06.lowerAttrs_map
/-- info: 'SvelteRender.Pkg12Events06.lowerTargetAttrs_map' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg12Events06.lowerTargetAttrs_map
/-- info: 'SvelteRender.Pkg12Events06.staticType_map' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg12Events06.staticType_map
/-- info: 'SvelteRender.Pkg12Events06.checkBindings_map' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg12Events06.checkBindings_map
/-- info: 'SvelteRender.Pkg12Events06.rendersInPlace_map' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg12Events06.rendersInPlace_map
/-- info: 'SvelteRender.Pkg12Events06.cleanWs_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg12Events06.cleanWs_eq
/-- info: 'SvelteRender.Pkg12Events06.dropWs_map' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg12Events06.dropWs_map
/-- info: 'SvelteRender.Pkg12Events06.trimHead_map' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg12Events06.trimHead_map
/-- info: 'SvelteRender.Pkg12Events06.trimmed_map' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg12Events06.trimmed_map
/-- info: 'SvelteRender.Pkg12Events06.isExprTag_map' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg12Events06.isExprTag_map
/-- info: 'SvelteRender.Pkg12Events06.cleanWs_map' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg12Events06.cleanWs_map
/-- info: 'SvelteRender.Pkg12Events06.snippets_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg12Events06.snippets_eq
/-- info: 'SvelteRender.Pkg12Events06.filterMap_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg12Events06.filterMap_eq
/-- info: 'SvelteRender.Pkg12Events06.takeWhile_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg12Events06.takeWhile_eq
/-- info: 'SvelteRender.Pkg12Events06.filter_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg12Events06.filter_eq
/-- info: 'SvelteRender.Pkg12Events06.filterMapM_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg12Events06.filterMapM_eq
/-- info: 'SvelteRender.Pkg12Events06.filterItems_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg12Events06.filterItems_eq
/-- info: 'SvelteRender.Pkg12Events06.isEmpty_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg12Events06.isEmpty_eq
/-- info: 'SvelteRender.Pkg12Events06.inPlace_map' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg12Events06.inPlace_map
/-- info: 'SvelteRender.Pkg12Events06.takeWhile_eq'' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg12Events06.takeWhile_eq'
/-- info: 'SvelteRender.Pkg12Events06.drop_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg12Events06.drop_eq
/-- info: 'SvelteRender.Pkg12Events06.runs_node' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg12Events06.runs_node
/-- info: 'SvelteRender.Pkg12Events06.same' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg12Events06.same
/-- info: 'SvelteRender.Pkg12Events06.lowerComponent_unquoted' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg12Events06.lowerComponent_unquoted
/-- info: 'SvelteRender.Pkg12Events06.other_case_lower' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg12Events06.other_case_lower
/-- info: 'SvelteRender.Pkg12Events06.Examples.ignoring_unused' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg12Events06.Examples.ignoring_unused
/-- info: 'SvelteRender.Pkg12Events06.src_makes' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg12Events06.src_makes
/-- info: 'SvelteRender.Pkg12Events06.lastWins_sub' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg12Events06.lastWins_sub
/-- info: 'SvelteRender.Pkg12Events06.handler_makes' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg12Events06.handler_makes
/-- info: 'SvelteRender.Pkg12Events06.allOuts_append' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg12Events06.allOuts_append
/-- info: 'SvelteRender.Pkg12Events06.outNode_from' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg12Events06.outNode_from
/-- info: 'SvelteRender.Pkg12Events06.outNodes_from' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg12Events06.outNodes_from
/-- info: 'SvelteRender.Pkg12Events06.renderComp_from' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg12Events06.renderComp_from
/-- info: 'SvelteRender.Pkg12Events06.pathNode_all' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg12Events06.pathNode_all
/-- info: 'SvelteRender.Pkg12Events06.pathNodes_all' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg12Events06.pathNodes_all
/-- info: 'SvelteRender.Pkg12Events06.call_has_use' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg12Events06.call_has_use
/-- info: 'SvelteRender.Pkg12Events06.other_type_never_called' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg12Events06.other_type_never_called
/-- info: 'SvelteRender.Pkg12Events06.Examples.pinging_elements' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg12Events06.Examples.pinging_elements
/-- info: 'SvelteRender.Pkg12Events06.event_lower' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg12Events06.event_lower
/-- info: 'SvelteRender.Pkg12Events06.longhand_lower' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg12Events06.longhand_lower
/-- info: 'SvelteRender.Pkg12Events06.lowerComponent_longhand' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg12Events06.lowerComponent_longhand
