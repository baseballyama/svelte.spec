/-
  Annex D.5 (SvelteStatic), package 03-scoping-03: the axioms on which every theorem of the package
  depends (sec-annex-d-core-checks). No theorem uses `sorry` or an axiom of the library.
-/
import SvelteStatic.Pkg03Scoping03Examples
import SvelteStatic.Pkg03Scoping03Places


/-- info: 'SvelteStatic.Pkg03Scoping03.nodesScoped_sub' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg03Scoping03.nodesScoped_sub
/-- info: 'SvelteStatic.Pkg03Scoping03.branchesScoped_sub' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg03Scoping03.branchesScoped_sub
/-- info: 'SvelteStatic.Pkg03Scoping03.own_sub_node' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg03Scoping03.own_sub_node
/-- info: 'SvelteStatic.Pkg03Scoping03.nodesScoped_mem' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg03Scoping03.nodesScoped_mem
/-- info: 'SvelteStatic.Pkg03Scoping03.node_frags' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg03Scoping03.node_frags
/-- info: 'SvelteStatic.Pkg03Scoping03.script_frag' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg03Scoping03.script_frag
/-- info: 'SvelteStatic.Pkg03Scoping03.bind_frag' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg03Scoping03.bind_frag
/-- info: 'SvelteStatic.Pkg03Scoping03.assigned_of_mem' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg03Scoping03.assigned_of_mem
/-- info: 'SvelteStatic.Pkg03Scoping03.assignedL_of_mem' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg03Scoping03.assignedL_of_mem
/-- info: 'SvelteStatic.Pkg03Scoping03.checked_of_mem' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg03Scoping03.checked_of_mem
/-- info: 'SvelteStatic.Pkg03Scoping03.checkedL_of_mem' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg03Scoping03.checkedL_of_mem
/-- info: 'SvelteStatic.Pkg03Scoping03.mem_assignedNamesL' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg03Scoping03.mem_assignedNamesL
/-- info: 'SvelteStatic.Pkg03Scoping03.mem_checkedNamesL' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg03Scoping03.mem_checkedNamesL
/-- info: 'SvelteStatic.Pkg03Scoping03.mem_assignedNames_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg03Scoping03.mem_assignedNames_iff
/-- info: 'SvelteStatic.Pkg03Scoping03.mem_checkedNames_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg03Scoping03.mem_checkedNames_iff
/-- info: 'SvelteStatic.Pkg03Scoping03.checked_assigned' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg03Scoping03.checked_assigned
/-- info: 'SvelteStatic.Pkg03Scoping03.assignedNames_erase' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg03Scoping03.assignedNames_erase
/-- info: 'SvelteStatic.Pkg03Scoping03.assignedNamesL_erase' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg03Scoping03.assignedNamesL_erase
/-- info: 'SvelteStatic.Pkg03Scoping03.checkedNames_erase' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg03Scoping03.checkedNames_erase
/-- info: 'SvelteStatic.Pkg03Scoping03.checkedNamesL_erase' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg03Scoping03.checkedNamesL_erase
/-- info: 'SvelteStatic.Pkg03Scoping03.boundIds_erase' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg03Scoping03.boundIds_erase
/-- info: 'SvelteStatic.Pkg03Scoping03.boundIdsL_erase' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg03Scoping03.boundIdsL_erase
/-- info: 'SvelteStatic.Pkg03Scoping03.sw_assigned' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg03Scoping03.sw_assigned
/-- info: 'SvelteStatic.Pkg03Scoping03.swList_assigned' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg03Scoping03.swList_assigned
/-- info: 'SvelteStatic.Pkg03Scoping03.mem_assignments' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg03Scoping03.mem_assignments
/-- info: 'SvelteStatic.Pkg03Scoping03.Assigns.erase' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg03Scoping03.Assigns.erase
/-- info: 'SvelteStatic.Pkg03Scoping03.assigned_sites' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg03Scoping03.assigned_sites
/-- info: 'SvelteStatic.Pkg03Scoping03.isPropsIdInit_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg03Scoping03.isPropsIdInit_iff
/-- info: 'SvelteStatic.Pkg03Scoping03.form_beq' does not depend on any axioms -/
#guard_msgs in #print axioms SvelteStatic.Pkg03Scoping03.form_beq
/-- info: 'SvelteStatic.Pkg03Scoping03.ok_parts' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg03Scoping03.ok_parts
/-- info: 'SvelteStatic.Pkg03Scoping03.mem_patternIds' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg03Scoping03.mem_patternIds
/-- info: 'SvelteStatic.Pkg03Scoping03.mem_treeIds' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg03Scoping03.mem_treeIds
/-- info: 'SvelteStatic.Pkg03Scoping03.walk_reach' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg03Scoping03.walk_reach
/-- info: 'SvelteStatic.Pkg03Scoping03.mem_decls' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg03Scoping03.mem_decls
/-- info: 'SvelteStatic.Pkg03Scoping03.pattern_decl' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg03Scoping03.pattern_decl
/-- info: 'SvelteStatic.Pkg03Scoping03.DeclAt.decl' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg03Scoping03.DeclAt.decl
/-- info: 'SvelteStatic.Pkg03Scoping03.diag_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg03Scoping03.diag_iff
/-- info: 'SvelteStatic.Pkg03Scoping03.diag_unresolved' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg03Scoping03.diag_unresolved
/-- info: 'SvelteStatic.Pkg03Scoping03.diag_at' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg03Scoping03.diag_at
/-- info: 'SvelteStatic.Pkg03Scoping03.allowed_diags' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg03Scoping03.allowed_diags
/-- info: 'SvelteStatic.Pkg03Scoping03.ok_of_checkAssign' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg03Scoping03.ok_of_checkAssign
/-- info: 'SvelteStatic.Pkg03Scoping03.mem_check' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg03Scoping03.mem_check
/-- info: 'SvelteStatic.Pkg03Scoping03.source_diag_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg03Scoping03.source_diag_iff
/-- info: 'SvelteStatic.Pkg03Scoping03.reported' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg03Scoping03.reported
/-- info: 'SvelteStatic.Pkg03Scoping03.assign_constant' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg03Scoping03.assign_constant
/-- info: 'SvelteStatic.Pkg03Scoping03.bind_constant' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg03Scoping03.bind_constant
/-- info: 'SvelteStatic.Pkg03Scoping03.assign_eachItem' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg03Scoping03.assign_eachItem
/-- info: 'SvelteStatic.Pkg03Scoping03.assign_eachItem_legacy' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg03Scoping03.assign_eachItem_legacy
/-- info: 'SvelteStatic.Pkg03Scoping03.assign_snippetParam' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg03Scoping03.assign_snippetParam
/-- info: 'SvelteStatic.Pkg03Scoping03.assign_propsId' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg03Scoping03.assign_propsId
/-- info: 'SvelteStatic.Pkg03Scoping03.bind_const_propsId' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg03Scoping03.bind_const_propsId
/-- info: 'SvelteStatic.Pkg03Scoping03.assign_allowed' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg03Scoping03.assign_allowed
/-- info: 'SvelteStatic.Pkg03Scoping03.assign_member' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg03Scoping03.assign_member
/-- info: 'SvelteStatic.Pkg03Scoping03.all_allowed' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg03Scoping03.all_allowed
/-- info: 'SvelteStatic.Pkg03Scoping03.constant_exempt' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg03Scoping03.constant_exempt
/-- info: 'SvelteStatic.Pkg03Scoping03.names_resolved' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg03Scoping03.names_resolved
/-- info: 'SvelteStatic.Pkg03Scoping03.own_frag' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg03Scoping03.own_frag
/-- info: 'SvelteStatic.Pkg03Scoping03.mem_jsFrags' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg03Scoping03.mem_jsFrags
/-- info: 'SvelteStatic.Pkg03Scoping03.template_frag' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg03Scoping03.template_frag
/-- info: 'SvelteStatic.Pkg03Scoping03.TemplateDecl.declAt' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg03Scoping03.TemplateDecl.declAt
/-- info: 'SvelteStatic.Pkg03Scoping03.declared_erase' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg03Scoping03.declared_erase
/-- info: 'SvelteStatic.Pkg03Scoping03.Constant.declAt' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg03Scoping03.Constant.declAt
/-- info: 'SvelteStatic.Pkg03Scoping03.Constant.declTag' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg03Scoping03.Constant.declTag
/-- info: 'SvelteStatic.Pkg03Scoping03.Constant.script' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg03Scoping03.Constant.script
/-- info: 'SvelteStatic.Pkg03Scoping03.bind_assigns' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg03Scoping03.bind_assigns
/-- info: 'SvelteStatic.Pkg03Scoping03.component_constant' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg03Scoping03.component_constant
/-- info: 'SvelteStatic.Pkg03Scoping03.component_bind_constant' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg03Scoping03.component_bind_constant
/-- info: 'SvelteStatic.Pkg03Scoping03.component_eachItem' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg03Scoping03.component_eachItem
/-- info: 'SvelteStatic.Pkg03Scoping03.component_eachItem_legacy' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg03Scoping03.component_eachItem_legacy
/-- info: 'SvelteStatic.Pkg03Scoping03.component_snippetParam' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg03Scoping03.component_snippetParam
/-- info: 'SvelteStatic.Pkg03Scoping03.component_propsId' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg03Scoping03.component_propsId
/-- info: 'SvelteStatic.Pkg03Scoping03.component_sound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg03Scoping03.component_sound
/-- info: 'SvelteStatic.Pkg03Scoping03.module_constant' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg03Scoping03.module_constant
/-- info: 'SvelteStatic.Pkg03Scoping03.denotes_of' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg03Scoping03.denotes_of
/-- info: 'SvelteStatic.Pkg03Scoping03.not_denotes_of' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg03Scoping03.not_denotes_of
/-- info: 'SvelteStatic.Pkg03Scoping03.ex_module' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg03Scoping03.ex_module
/-- info: 'SvelteStatic.Pkg03Scoping03.ex_assigns_pattern' does not depend on any axioms -/
#guard_msgs in #print axioms SvelteStatic.Pkg03Scoping03.ex_assigns_pattern
/-- info: 'SvelteStatic.Pkg03Scoping03.ex_assigns_wrapped' does not depend on any axioms -/
#guard_msgs in #print axioms SvelteStatic.Pkg03Scoping03.ex_assigns_wrapped
/-- info: 'SvelteStatic.Pkg03Scoping03.ex_assigns_free' does not depend on any axioms -/
#guard_msgs in #print axioms SvelteStatic.Pkg03Scoping03.ex_assigns_free
/-- info: 'SvelteStatic.Pkg03Scoping03.ex_assigns_member' does not depend on any axioms -/
#guard_msgs in #print axioms SvelteStatic.Pkg03Scoping03.ex_assigns_member
/-- info: 'SvelteStatic.Pkg03Scoping03.ex_assigns_for' does not depend on any axioms -/
#guard_msgs in #print axioms SvelteStatic.Pkg03Scoping03.ex_assigns_for
/-- info: 'SvelteStatic.Pkg03Scoping03.ex_name_element' does not depend on any axioms -/
#guard_msgs in #print axioms SvelteStatic.Pkg03Scoping03.ex_name_element
/-- info: 'SvelteStatic.Pkg03Scoping03.ex_name_rest' does not depend on any axioms -/
#guard_msgs in #print axioms SvelteStatic.Pkg03Scoping03.ex_name_rest
/-- info: 'SvelteStatic.Pkg03Scoping03.ex_name_wrapped' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg03Scoping03.ex_name_wrapped
/-- info: 'SvelteStatic.Pkg03Scoping03.ex_decl_const' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg03Scoping03.ex_decl_const
/-- info: 'SvelteStatic.Pkg03Scoping03.ex_decl_import' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg03Scoping03.ex_decl_import
/-- info: 'SvelteStatic.Pkg03Scoping03.ex_decl_let' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg03Scoping03.ex_decl_let
/-- info: 'SvelteStatic.Pkg03Scoping03.ex_allowed' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg03Scoping03.ex_allowed
/-- info: 'SvelteStatic.Pkg03Scoping03.ex_mode' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg03Scoping03.ex_mode
/-- info: 'SvelteStatic.Pkg03Scoping03.ex_component' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg03Scoping03.ex_component
/-- info: 'SvelteStatic.Pkg03Scoping03.ex_component_legacy' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg03Scoping03.ex_component_legacy
/-- info: 'SvelteStatic.Pkg03Scoping03.ex_decls' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteStatic.Pkg03Scoping03.ex_decls
/-- info: 'SvelteStatic.Pkg03Scoping03.ex_tag_assigns' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg03Scoping03.ex_tag_assigns
/-- info: 'SvelteStatic.Pkg03Scoping03.ex_each_assigns' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg03Scoping03.ex_each_assigns
/-- info: 'SvelteStatic.Pkg03Scoping03.AssignsIn.assigns' does not depend on any axioms -/
#guard_msgs in #print axioms SvelteStatic.Pkg03Scoping03.AssignsIn.assigns
/-- info: 'SvelteStatic.Pkg03Scoping03.mem_js' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg03Scoping03.mem_js
/-- info: 'SvelteStatic.Pkg03Scoping03.mem_value' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg03Scoping03.mem_value
/-- info: 'SvelteStatic.Pkg03Scoping03.TagJs.own' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg03Scoping03.TagJs.own
/-- info: 'SvelteStatic.Pkg03Scoping03.template_assigns' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg03Scoping03.template_assigns
/-- info: 'SvelteStatic.Pkg03Scoping03.script_assigns' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg03Scoping03.script_assigns
/-- info: 'SvelteStatic.Pkg03Scoping03.module_assigns' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg03Scoping03.module_assigns
/-- info: 'SvelteStatic.Pkg03Scoping03.denotes_innermost' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg03Scoping03.denotes_innermost
/-- info: 'SvelteStatic.Pkg03Scoping03.resolveIn_of_innermost' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg03Scoping03.resolveIn_of_innermost
/-- info: 'SvelteStatic.Pkg03Scoping03.denotes_of_innermost' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg03Scoping03.denotes_of_innermost
/-- info: 'SvelteStatic.Pkg03Scoping03.form_not_reported' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg03Scoping03.form_not_reported
/-- info: 'SvelteStatic.Pkg03Scoping03.free_not_reported' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg03Scoping03.free_not_reported
/-- info: 'SvelteStatic.Pkg03Scoping03.unresolved_not_reported' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg03Scoping03.unresolved_not_reported
/-- info: 'SvelteStatic.Pkg03Scoping03.eachItem_legacy_not_reported' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg03Scoping03.eachItem_legacy_not_reported
/-- info: 'SvelteStatic.Pkg03Scoping03.snippetName_not_reported' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg03Scoping03.snippetName_not_reported
