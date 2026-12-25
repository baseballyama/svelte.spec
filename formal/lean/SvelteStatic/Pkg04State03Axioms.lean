/-
  Annex D.5 (SvelteStatic): axiom audit of the package 04-state-03, in the form of
  sec-annex-d-lean-checking. Each `#guard_msgs` fails the build if a theorem depends on anything
  beyond Lean's standard axioms (`propext`, `Classical.choice`, `Quot.sound`). Every theorem of the
  modules `Pkg04State03*.lean` of the library is listed here, in file order.
-/
import SvelteStatic.Pkg04State03Examples

/-- info: 'SvelteStatic.Pkg04State03.occsL_append' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteStatic.Pkg04State03.occsL_append

/-- info: 'SvelteStatic.Pkg04State03.mem_occsL' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg04State03.mem_occsL

/-- info: 'SvelteStatic.Pkg04State03.occs_eq' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteStatic.Pkg04State03.occs_eq

/-- info: 'SvelteStatic.Pkg04State03.lt_of_child' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg04State03.lt_of_child

/-- info: 'SvelteStatic.Pkg04State03.mem_occs' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg04State03.mem_occs

/-- info: 'SvelteStatic.Pkg04State03.kidsD_mem' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg04State03.kidsD_mem

/-- info: 'SvelteStatic.Pkg04State03.depthAt_of_under' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg04State03.depthAt_of_under

/-- info: 'SvelteStatic.Pkg04State03.found_iff' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteStatic.Pkg04State03.found_iff

/-- info: 'SvelteStatic.Pkg04State03.ex_map' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg04State03.ex_map

/-- info: 'SvelteStatic.Pkg04State03.ex_append' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg04State03.ex_append

/-- info: 'SvelteStatic.Pkg04State03.pf_append' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg04State03.pf_append

/-- info: 'SvelteStatic.Pkg04State03.pf_nil' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg04State03.pf_nil

/-- info: 'SvelteStatic.Pkg04State03.pf_plain' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg04State03.pf_plain

/-- info: 'SvelteStatic.Pkg04State03.pf_newClass' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg04State03.pf_newClass

/-- info: 'SvelteStatic.Pkg04State03.limit_eq' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteStatic.Pkg04State03.limit_eq

/-- info: 'SvelteStatic.Pkg04State03.pf_classNode' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg04State03.pf_classNode

/-- info: 'SvelteStatic.Pkg04State03.walkList_perf' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg04State03.walkList_perf

/-- info: 'SvelteStatic.Pkg04State03.perfDepth_enter' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteStatic.Pkg04State03.perfDepth_enter

/-- info: 'SvelteStatic.Pkg04State03.perfDepth_push' does not depend on any axioms -/
#guard_msgs in #print axioms SvelteStatic.Pkg04State03.perfDepth_push

/-- info: 'SvelteStatic.Pkg04State03.perfDepth_pushIf' does not depend on any axioms -/
#guard_msgs in #print axioms SvelteStatic.Pkg04State03.perfDepth_pushIf

/-- info: 'SvelteStatic.Pkg04State03.perfDepth_enterFn' does not depend on any axioms -/
#guard_msgs in #print axioms SvelteStatic.Pkg04State03.perfDepth_enterFn

/-- info: 'SvelteStatic.Pkg04State03.perfDepth_tracked' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg04State03.perfDepth_tracked

/-- info: 'SvelteStatic.Pkg04State03.perfDepth_label' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteStatic.Pkg04State03.perfDepth_label

/-- info: 'SvelteStatic.Pkg04State03.walkDecls_perf' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg04State03.walkDecls_perf

/-- info: 'SvelteStatic.Pkg04State03.pf_await' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg04State03.pf_await

/-- info: 'SvelteStatic.Pkg04State03.walk_perf' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg04State03.walk_perf

/-- info: 'SvelteStatic.Pkg04State03.visitOpt_eq' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteStatic.Pkg04State03.visitOpt_eq

/-- info: 'SvelteStatic.Pkg04State03.visitClause_eq' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteStatic.Pkg04State03.visitClause_eq

/-- info: 'SvelteStatic.Pkg04State03.visitPlaces_append' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteStatic.Pkg04State03.visitPlaces_append

/-- info: 'SvelteStatic.Pkg04State03.visitBranches_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg04State03.visitBranches_eq

/-- info: 'SvelteStatic.Pkg04State03.visitN_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg04State03.visitN_eq

/-- info: 'SvelteStatic.Pkg04State03.mem_visits_of' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteStatic.Pkg04State03.mem_visits_of

/-- info: 'SvelteStatic.Pkg04State03.visits_complete' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg04State03.visits_complete

/-- info: 'SvelteStatic.Pkg04State03.visitN_sound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg04State03.visitN_sound

/-- info: 'SvelteStatic.Pkg04State03.visits_sound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg04State03.visits_sound

/-- info: 'SvelteStatic.Pkg04State03.branches_sound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg04State03.branches_sound

/-- info: 'SvelteStatic.Pkg04State03.mem_visits' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg04State03.mem_visits

/-- info: 'SvelteStatic.Pkg04State03.mem_template' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg04State03.mem_template

/-- info: 'SvelteStatic.Pkg04State03.bindThis_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg04State03.bindThis_iff

/-- info: 'SvelteStatic.Pkg04State03.bind_mem' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg04State03.bind_mem

/-- info: 'SvelteStatic.Pkg04State03.event_mem' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg04State03.event_mem

/-- info: 'SvelteStatic.Pkg04State03.stateInit_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg04State03.stateInit_iff

/-- info: 'SvelteStatic.Pkg04State03.denotes_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg04State03.denotes_iff

/-- info: 'SvelteStatic.Pkg04State03.reassigned_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg04State03.reassigned_iff

/-- info: 'SvelteStatic.Pkg04State03.shape_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg04State03.shape_iff

/-- info: 'SvelteStatic.Pkg04State03.nonProxyable_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg04State03.nonProxyable_iff

/-- info: 'SvelteStatic.Pkg04State03.nonProxyable_variable' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg04State03.nonProxyable_variable

/-- info: 'SvelteStatic.Pkg04State03.referenceable_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg04State03.referenceable_iff

/-- info: 'SvelteStatic.Pkg04State03.ok_of_check' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg04State03.ok_of_check

/-- info: 'SvelteStatic.Pkg04State03.Source.ok.prog' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg04State03.Source.ok.prog

/-- info: 'SvelteStatic.Pkg04State03.mem_localDiags' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg04State03.mem_localDiags

/-- info: 'SvelteStatic.Pkg04State03.mem_nonReactive' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg04State03.mem_nonReactive

/-- info: 'SvelteStatic.Pkg04State03.mem_perf' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg04State03.mem_perf

/-- info: 'SvelteStatic.Pkg04State03.perf_code' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg04State03.perf_code

/-- info: 'SvelteStatic.Pkg04State03.mem_diags_local' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg04State03.mem_diags_local

/-- info: 'SvelteStatic.Pkg04State03.referenced_locally_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg04State03.referenced_locally_iff

/-- info: 'SvelteStatic.Pkg04State03.referenced_locally_once' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg04State03.referenced_locally_once

/-- info: 'SvelteStatic.Pkg04State03.referenced_only_state' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg04State03.referenced_only_state

/-- info: 'SvelteStatic.Pkg04State03.declaration_no_warning' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg04State03.declaration_no_warning

/-- info: 'SvelteStatic.Pkg04State03.specifier_no_warning' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg04State03.specifier_no_warning

/-- info: 'SvelteStatic.Pkg04State03.closure_no_warning' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg04State03.closure_no_warning

/-- info: 'SvelteStatic.Pkg04State03.template_no_warning' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg04State03.template_no_warning

/-- info: 'SvelteStatic.Pkg04State03.object_no_warning' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg04State03.object_no_warning

/-- info: 'SvelteStatic.Pkg04State03.props_fallback_no_warning' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg04State03.props_fallback_no_warning

/-- info: 'SvelteStatic.Pkg04State03.inspect_no_warning' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg04State03.inspect_no_warning

/-- info: 'SvelteStatic.Pkg04State03.specifier_referenced' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg04State03.specifier_referenced

/-- info: 'SvelteStatic.Pkg04State03.not_nonProxyable' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg04State03.not_nonProxyable

/-- info: 'SvelteStatic.Pkg04State03.topAwait_iff' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg04State03.topAwait_iff

/-- info: 'SvelteStatic.Pkg04State03.runes_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg04State03.runes_iff

/-- info: 'SvelteStatic.Pkg04State03.mem_outside' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg04State03.mem_outside

/-- info: 'SvelteStatic.Pkg04State03.inTemplate_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg04State03.inTemplate_iff

/-- info: 'SvelteStatic.Pkg04State03.propsInit_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg04State03.propsInit_iff

/-- info: 'SvelteStatic.Pkg04State03.plain_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg04State03.plain_iff

/-- info: 'SvelteStatic.Pkg04State03.walkDecls_bound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg04State03.walkDecls_bound

/-- info: 'SvelteStatic.Pkg04State03.TopVar.decl' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg04State03.TopVar.decl

/-- info: 'SvelteStatic.Pkg04State03.non_reactive_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg04State03.non_reactive_iff

/-- info: 'SvelteStatic.Pkg04State03.non_reactive_variable' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg04State03.non_reactive_variable

/-- info: 'SvelteStatic.Pkg04State03.filterMap_nodup' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg04State03.filterMap_nodup

/-- info: 'SvelteStatic.Pkg04State03.non_reactive_once' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg04State03.non_reactive_once

/-- info: 'SvelteStatic.Pkg04State03.handler_no_warning' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg04State03.handler_no_warning

/-- info: 'SvelteStatic.Pkg04State03.specifier_non_reactive' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg04State03.specifier_non_reactive

/-- info: 'SvelteStatic.Pkg04State03.component_topVar' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg04State03.component_topVar

/-- info: 'SvelteStatic.Pkg04State03.isThisItem_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg04State03.isThisItem_iff

/-- info: 'SvelteStatic.Pkg04State03.counts_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg04State03.counts_iff

/-- info: 'SvelteStatic.Pkg04State03.template_read_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg04State03.template_read_iff

/-- info: 'SvelteStatic.Pkg04State03.bind_this_no_warning' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg04State03.bind_this_no_warning

/-- info: 'SvelteStatic.Pkg04State03.bind_this_block' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg04State03.bind_this_block

/-- info: 'SvelteStatic.Pkg04State03.bind_this_marked' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg04State03.bind_this_marked

/-- info: 'SvelteStatic.Pkg04State03.perf_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg04State03.perf_iff

/-- info: 'SvelteStatic.Pkg04State03.inline_class_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg04State03.inline_class_iff

/-- info: 'SvelteStatic.Pkg04State03.nested_class_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg04State03.nested_class_iff

/-- info: 'SvelteStatic.Pkg04State03.inline_class_component' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg04State03.inline_class_component

/-- info: 'SvelteStatic.Pkg04State03.exemptAt_iff' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteStatic.Pkg04State03.exemptAt_iff

/-- info: 'SvelteStatic.Pkg04State03.mem_assignsOf' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg04State03.mem_assignsOf

/-- info: 'SvelteStatic.Pkg04State03.mem_written' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg04State03.mem_written

/-- info: 'SvelteStatic.Pkg04State03.bindFrags_role' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg04State03.bindFrags_role

/-- info: 'SvelteStatic.Pkg04State03.mem_bindWrites' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg04State03.mem_bindWrites

/-- info: 'SvelteStatic.Pkg04State03.find_assign' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg04State03.find_assign

/-- info: 'SvelteStatic.Pkg04State03.exempt_never_warns' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg04State03.exempt_never_warns

/-- info: 'SvelteStatic.Pkg04State03.binding_never_warns' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg04State03.binding_never_warns

/-- info: 'SvelteStatic.Pkg04State03.stale_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg04State03.stale_iff

/-- info: 'SvelteStatic.Pkg04State03.stale_when' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg04State03.stale_when

/-- info: 'SvelteStatic.Pkg04State03.event_attribute_exempt' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg04State03.event_attribute_exempt

/-- info: 'SvelteStatic.Pkg04State03.bind_exempt' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg04State03.bind_exempt

/-- info: 'SvelteStatic.Pkg04State03.ex_local' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg04State03.ex_local

/-- info: 'SvelteStatic.Pkg04State03.ex_object' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg04State03.ex_object

/-- info: 'SvelteStatic.Pkg04State03.ex_specifier' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg04State03.ex_specifier

/-- info: 'SvelteStatic.Pkg04State03.ex_name' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg04State03.ex_name

/-- info: 'SvelteStatic.Pkg04State03.ex_inspect' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg04State03.ex_inspect

/-- info: 'SvelteStatic.Pkg04State03.ex_fallback' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg04State03.ex_fallback

/-- info: 'SvelteStatic.Pkg04State03.ex_update' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg04State03.ex_update

/-- info: 'SvelteStatic.Pkg04State03.ex_handler' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg04State03.ex_handler

/-- info: 'SvelteStatic.Pkg04State03.ex_this' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg04State03.ex_this

/-- info: 'SvelteStatic.Pkg04State03.ex_perf' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg04State03.ex_perf

/-- info: 'SvelteStatic.Pkg04State03.ex_stale_ok' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg04State03.ex_stale_ok

/-- info: 'SvelteStatic.Pkg04State03.ex_stale' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg04State03.ex_stale

/-- info: 'SvelteStatic.Pkg04State03.ex_bind_ok' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg04State03.ex_bind_ok

/-- info: 'SvelteStatic.Pkg04State03.ex_bind' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg04State03.ex_bind

/-- info: 'SvelteStatic.Pkg04State03.perfPlace_reactive' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg04State03.perfPlace_reactive

/-- info: 'SvelteStatic.Pkg04State03.perfPlace_other' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg04State03.perfPlace_other

/-- info: 'SvelteStatic.Pkg04State03.functionDepth_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg04State03.functionDepth_iff

/-- info: 'SvelteStatic.Pkg04State03.nested_class_reactive' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg04State03.nested_class_reactive
