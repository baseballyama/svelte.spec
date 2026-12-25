/-
  Annex D.12 (SvelteElements), package "22-custom-renderers-01": the axioms of every theorem of the
  package (sec-annex-d-lean-checking).
-/
import SvelteElements.Pkg22CustomRenderers01Examples

/-- info: 'SvelteElements.Pkg22CustomRenderers01.get_experimental' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteElements.Pkg22CustomRenderers01.get_experimental
/-- info: 'SvelteElements.Pkg22CustomRenderers01.get_customRenderer' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteElements.Pkg22CustomRenderers01.get_customRenderer
/-- info: 'SvelteElements.Pkg22CustomRenderers01.get_async' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteElements.Pkg22CustomRenderers01.get_async
/-- info: 'SvelteElements.Pkg22CustomRenderers01.get_other' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteElements.Pkg22CustomRenderers01.get_other
/-- info: 'SvelteElements.Pkg22CustomRenderers01.ofCompile_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteElements.Pkg22CustomRenderers01.ofCompile_eq
/-- info: 'SvelteElements.Pkg22CustomRenderers01.ctxOf_optionsAttr' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteElements.Pkg22CustomRenderers01.ctxOf_optionsAttr
/-- info: 'SvelteElements.Pkg22CustomRenderers01.foldlM_ok' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteElements.Pkg22CustomRenderers01.foldlM_ok
/-- info: 'SvelteElements.Pkg22CustomRenderers01.validate_accepts' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteElements.Pkg22CustomRenderers01.validate_accepts
/-- info: 'SvelteElements.Pkg22CustomRenderers01.validateFlat_experimental' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteElements.Pkg22CustomRenderers01.validateFlat_experimental
/-- info: 'SvelteElements.Pkg22CustomRenderers01.validate_object_congr' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteElements.Pkg22CustomRenderers01.validate_object_congr
/-- info: 'SvelteElements.Pkg22CustomRenderers01.validate_congr' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteElements.Pkg22CustomRenderers01.validate_congr
/-- info: 'SvelteElements.Pkg22CustomRenderers01.checkCompileOptions_congr' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteElements.Pkg22CustomRenderers01.checkCompileOptions_congr
/-- info: 'SvelteElements.Pkg22CustomRenderers01.stripParens_co' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteElements.Pkg22CustomRenderers01.stripParens_co
/-- info: 'SvelteElements.Pkg22CustomRenderers01.renderDiags_co' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteElements.Pkg22CustomRenderers01.renderDiags_co
/-- info: 'SvelteElements.Pkg22CustomRenderers01.debugDiags_co' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteElements.Pkg22CustomRenderers01.debugDiags_co
/-- info: 'SvelteElements.Pkg22CustomRenderers01.checkAll_congr' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteElements.Pkg22CustomRenderers01.checkAll_congr
/-- info: 'SvelteElements.Pkg22CustomRenderers01.accepted_of_ok' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteElements.Pkg22CustomRenderers01.accepted_of_ok
/-- info: 'SvelteElements.Pkg22CustomRenderers01.accepted_cases' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteElements.Pkg22CustomRenderers01.accepted_cases
/-- info: 'SvelteElements.Pkg22CustomRenderers01.attrModule_static' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteElements.Pkg22CustomRenderers01.attrModule_static
/-- info: 'SvelteElements.Pkg22CustomRenderers01.isCustomRenderer_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteElements.Pkg22CustomRenderers01.isCustomRenderer_eq
/-- info: 'SvelteElements.Pkg22CustomRenderers01.findSome_attr' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteElements.Pkg22CustomRenderers01.findSome_attr
/-- info: 'SvelteElements.Pkg22CustomRenderers01.a11y_rendererModule_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteElements.Pkg22CustomRenderers01.a11y_rendererModule_eq
/-- info: 'SvelteElements.Pkg22CustomRenderers01.full_componentRendererModule_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteElements.Pkg22CustomRenderers01.full_componentRendererModule_eq
/-- info: 'SvelteElements.Pkg22CustomRenderers01.resultDiags_ok' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteElements.Pkg22CustomRenderers01.resultDiags_ok
/-- info: 'SvelteElements.Pkg22CustomRenderers01.checkAll_same_module' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteElements.Pkg22CustomRenderers01.checkAll_same_module
/-- info: 'SvelteElements.Pkg22CustomRenderers01.select_true' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteElements.Pkg22CustomRenderers01.select_true
/-- info: 'SvelteElements.Pkg22CustomRenderers01.checkAll_true' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteElements.Pkg22CustomRenderers01.checkAll_true
/-- info: 'SvelteElements.Pkg22CustomRenderers01.select_string' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteElements.Pkg22CustomRenderers01.select_string
/-- info: 'SvelteElements.Pkg22CustomRenderers01.select_function' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteElements.Pkg22CustomRenderers01.select_function
/-- info: 'SvelteElements.Pkg22CustomRenderers01.select_attribute' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteElements.Pkg22CustomRenderers01.select_attribute
/-- info: 'SvelteElements.Pkg22CustomRenderers01.checkAll_attribute' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteElements.Pkg22CustomRenderers01.checkAll_attribute
/-- info: 'SvelteElements.Pkg22CustomRenderers01.mem_checkAll_of_rules' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteElements.Pkg22CustomRenderers01.mem_checkAll_of_rules
/-- info: 'SvelteElements.Pkg22CustomRenderers01.mem_checkAll_of_check' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteElements.Pkg22CustomRenderers01.mem_checkAll_of_check
/-- info: 'SvelteElements.Pkg22CustomRenderers01.mem_rules_of_compileOptions' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteElements.Pkg22CustomRenderers01.mem_rules_of_compileOptions
/-- info: 'SvelteElements.Pkg22CustomRenderers01.mem_rules_of_optionsAttributes' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteElements.Pkg22CustomRenderers01.mem_rules_of_optionsAttributes
/-- info: 'SvelteElements.Pkg22CustomRenderers01.validate_error' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteElements.Pkg22CustomRenderers01.validate_error
/-- info: 'SvelteElements.Pkg22CustomRenderers01.optAttr_mem' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteElements.Pkg22CustomRenderers01.optAttr_mem
/-- info: 'SvelteElements.Pkg22CustomRenderers01.invalid_customRenderer' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteElements.Pkg22CustomRenderers01.invalid_customRenderer
/-- info: 'SvelteElements.Pkg22CustomRenderers01.rendererModule_of_no_errors' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteElements.Pkg22CustomRenderers01.rendererModule_of_no_errors
/-- info: 'SvelteElements.Pkg22CustomRenderers01.checkAll_function_invalid' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteElements.Pkg22CustomRenderers01.checkAll_function_invalid
/-- info: 'SvelteElements.Pkg22CustomRenderers01.compileClient_ok' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteElements.Pkg22CustomRenderers01.compileClient_ok
/-- info: 'SvelteElements.Pkg22CustomRenderers01.compileClient_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteElements.Pkg22CustomRenderers01.compileClient_iff
/-- info: 'SvelteElements.Pkg22CustomRenderers01.compile_function_invalid' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteElements.Pkg22CustomRenderers01.compile_function_invalid
/-- info: 'SvelteElements.Pkg22CustomRenderers01.client_imports' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteElements.Pkg22CustomRenderers01.client_imports
/-- info: 'SvelteElements.Pkg22CustomRenderers01.link_renderer' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteElements.Pkg22CustomRenderers01.link_renderer
/-- info: 'SvelteElements.Pkg22CustomRenderers01.bindingOf_client' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteElements.Pkg22CustomRenderers01.bindingOf_client
/-- info: 'SvelteElements.Pkg22CustomRenderers01.renderer_like_import' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteElements.Pkg22CustomRenderers01.renderer_like_import
/-- info: 'SvelteElements.Pkg22CustomRenderers01.walkSegs_prefix' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteElements.Pkg22CustomRenderers01.walkSegs_prefix
/-- info: 'SvelteElements.Pkg22CustomRenderers01.resolve_moved' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteElements.Pkg22CustomRenderers01.resolve_moved
/-- info: 'SvelteElements.Pkg22CustomRenderers01.resolve_relative_file' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteElements.Pkg22CustomRenderers01.resolve_relative_file
/-- info: 'SvelteElements.Pkg22CustomRenderers01.resolve_bare' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteElements.Pkg22CustomRenderers01.resolve_bare
/-- info: 'SvelteElements.Pkg22CustomRenderers01.mountComp_ok' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteElements.Pkg22CustomRenderers01.mountComp_ok
/-- info: 'SvelteElements.Pkg22CustomRenderers01.mount_custom' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteElements.Pkg22CustomRenderers01.mount_custom
/-- info: 'SvelteElements.Pkg22CustomRenderers01.mount_no_default' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteElements.Pkg22CustomRenderers01.mount_no_default
/-- info: 'SvelteElements.Pkg22CustomRenderers01.mount_dom' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteElements.Pkg22CustomRenderers01.mount_dom
/-- info: 'SvelteElements.Pkg22CustomRenderers01.mount_true' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteElements.Pkg22CustomRenderers01.mount_true
/-- info: 'SvelteElements.Pkg22CustomRenderers01.mount_string' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteElements.Pkg22CustomRenderers01.mount_string
/-- info: 'SvelteElements.Pkg22CustomRenderers01.mount_function' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteElements.Pkg22CustomRenderers01.mount_function
/-- info: 'SvelteElements.Pkg22CustomRenderers01.mount_function_null' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteElements.Pkg22CustomRenderers01.mount_function_null
/-- info: 'SvelteElements.Pkg22CustomRenderers01.rendererModule_attribute' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteElements.Pkg22CustomRenderers01.rendererModule_attribute
/-- info: 'SvelteElements.Pkg22CustomRenderers01.mount_attribute' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteElements.Pkg22CustomRenderers01.mount_attribute
/-- info: 'SvelteElements.Pkg22CustomRenderers01.mount_attribute_null' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteElements.Pkg22CustomRenderers01.mount_attribute_null
/-- info: 'SvelteElements.Pkg22CustomRenderers01.bind_ok' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in #print axioms SvelteElements.Pkg22CustomRenderers01.bind_ok
/-- info: 'SvelteElements.Pkg22CustomRenderers01.madeByL_append' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteElements.Pkg22CustomRenderers01.madeByL_append
/-- info: 'SvelteElements.Pkg22CustomRenderers01.enter_makers' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteElements.Pkg22CustomRenderers01.enter_makers
/-- info: 'SvelteElements.Pkg22CustomRenderers01.mountWith_makers' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteElements.Pkg22CustomRenderers01.mountWith_makers
/-- info: 'SvelteElements.Pkg22CustomRenderers01.mount_makers' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteElements.Pkg22CustomRenderers01.mount_makers
/-- info: 'SvelteElements.Pkg22CustomRenderers01.mountComp_makers' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteElements.Pkg22CustomRenderers01.mountComp_makers
/-- info: 'SvelteElements.Pkg22CustomRenderers01.compile_true' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteElements.Pkg22CustomRenderers01.compile_true
/-- info: 'SvelteElements.Pkg22CustomRenderers01.mountWith_true' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteElements.Pkg22CustomRenderers01.mountWith_true
/-- info: 'SvelteElements.Pkg22CustomRenderers01.mountNodes_true' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteElements.Pkg22CustomRenderers01.mountNodes_true
/-- info: 'SvelteElements.Pkg22CustomRenderers01.project_true' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteElements.Pkg22CustomRenderers01.project_true
/-- info: 'SvelteElements.Pkg22CustomRenderers01.selectEntry_renderer' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteElements.Pkg22CustomRenderers01.selectEntry_renderer
/-- info: 'SvelteElements.Pkg22CustomRenderers01.createRenderer_client' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteElements.Pkg22CustomRenderers01.createRenderer_client
/-- info: 'SvelteElements.Pkg22CustomRenderers01.createRenderer_server' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteElements.Pkg22CustomRenderers01.createRenderer_server
/-- info: 'SvelteElements.Pkg22CustomRenderers01.exportValue_created' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteElements.Pkg22CustomRenderers01.exportValue_created
/-- info: 'SvelteElements.Pkg22CustomRenderers01.Srv.bind_snd' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in #print axioms SvelteElements.Pkg22CustomRenderers01.Srv.bind_snd
/-- info: 'SvelteElements.Pkg22CustomRenderers01.Srv.bind_lift_ok' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteElements.Pkg22CustomRenderers01.Srv.bind_lift_ok
/-- info: 'SvelteElements.Pkg22CustomRenderers01.Srv.bind_lift_error' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteElements.Pkg22CustomRenderers01.Srv.bind_lift_error
/-- info: 'SvelteElements.Pkg22CustomRenderers01.Srv.bind_assoc' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteElements.Pkg22CustomRenderers01.Srv.bind_assoc
/-- info: 'SvelteElements.Pkg22CustomRenderers01.Srv.bind_ok_right' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteElements.Pkg22CustomRenderers01.Srv.bind_ok_right
/-- info: 'SvelteElements.Pkg22CustomRenderers01.Srv.lookup_map' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in #print axioms SvelteElements.Pkg22CustomRenderers01.Srv.lookup_map
/-- info: 'SvelteElements.Pkg22CustomRenderers01.Srv.toProg_comp' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteElements.Pkg22CustomRenderers01.Srv.toProg_comp
/-- info: 'SvelteElements.Pkg22CustomRenderers01.Srv.addCss_snd' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in #print axioms SvelteElements.Pkg22CustomRenderers01.Srv.addCss_snd
/-- info: 'SvelteElements.Pkg22CustomRenderers01.Srv.mapW_snd' depends on axioms: [Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteElements.Pkg22CustomRenderers01.Srv.mapW_snd
/-- info: 'SvelteElements.Pkg22CustomRenderers01.Srv.runComp_snd' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteElements.Pkg22CustomRenderers01.Srv.runComp_snd
/-- info: 'SvelteElements.Pkg22CustomRenderers01.Srv.lList_snd' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteElements.Pkg22CustomRenderers01.Srv.lList_snd
/-- info: 'SvelteElements.Pkg22CustomRenderers01.Srv.lNode_snd' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteElements.Pkg22CustomRenderers01.Srv.lNode_snd
/-- info: 'SvelteElements.Pkg22CustomRenderers01.Srv.lRender_sRender' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteElements.Pkg22CustomRenderers01.Srv.lRender_sRender
/-- info: 'SvelteElements.Pkg22CustomRenderers01.Srv.customNames_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteElements.Pkg22CustomRenderers01.Srv.customNames_iff
/-- info: 'SvelteElements.Pkg22CustomRenderers01.Srv.compile_comp' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteElements.Pkg22CustomRenderers01.Srv.compile_comp
/-- info: 'SvelteElements.Pkg22CustomRenderers01.Srv.compile_irrelevant' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteElements.Pkg22CustomRenderers01.Srv.compile_irrelevant
/-- info: 'SvelteElements.Pkg22CustomRenderers01.Srv.runComp_empty' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteElements.Pkg22CustomRenderers01.Srv.runComp_empty
/-- info: 'SvelteElements.Pkg22CustomRenderers01.Srv.lRender_nil' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteElements.Pkg22CustomRenderers01.Srv.lRender_nil
/-- info: 'SvelteElements.Pkg22CustomRenderers01.Srv.custom_node' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteElements.Pkg22CustomRenderers01.Srv.custom_node
/-- info: 'SvelteElements.Pkg22CustomRenderers01.Srv.evs_lift' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteElements.Pkg22CustomRenderers01.Srv.evs_lift
/-- info: 'SvelteElements.Pkg22CustomRenderers01.Srv.evs_bind' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteElements.Pkg22CustomRenderers01.Srv.evs_bind
/-- info: 'SvelteElements.Pkg22CustomRenderers01.Srv.evs_mapW' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteElements.Pkg22CustomRenderers01.Srv.evs_mapW
/-- info: 'SvelteElements.Pkg22CustomRenderers01.Srv.evs_script' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteElements.Pkg22CustomRenderers01.Srv.evs_script
/-- info: 'SvelteElements.Pkg22CustomRenderers01.Srv.evs_comp' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteElements.Pkg22CustomRenderers01.Srv.evs_comp
/-- info: 'SvelteElements.Pkg22CustomRenderers01.Srv.evs_list' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteElements.Pkg22CustomRenderers01.Srv.evs_list
/-- info: 'SvelteElements.Pkg22CustomRenderers01.Srv.evs_node' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteElements.Pkg22CustomRenderers01.Srv.evs_node
/-- info: 'SvelteElements.Pkg22CustomRenderers01.Srv.evs_render' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteElements.Pkg22CustomRenderers01.Srv.evs_render
/-- info: 'SvelteElements.Pkg22CustomRenderers01.Srv.events_not_custom' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteElements.Pkg22CustomRenderers01.Srv.events_not_custom
/-- info: 'SvelteElements.Pkg22CustomRenderers01.Srv.rel_ok' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in #print axioms SvelteElements.Pkg22CustomRenderers01.Srv.rel_ok
/-- info: 'SvelteElements.Pkg22CustomRenderers01.Srv.rel_err' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in #print axioms SvelteElements.Pkg22CustomRenderers01.Srv.rel_err
/-- info: 'SvelteElements.Pkg22CustomRenderers01.Srv.rel_same' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in #print axioms SvelteElements.Pkg22CustomRenderers01.Srv.rel_same
/-- info: 'SvelteElements.Pkg22CustomRenderers01.Srv.rel_bind' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteElements.Pkg22CustomRenderers01.Srv.rel_bind
/-- info: 'SvelteElements.Pkg22CustomRenderers01.Srv.rel_bind_same' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteElements.Pkg22CustomRenderers01.Srv.rel_bind_same
/-- info: 'SvelteElements.Pkg22CustomRenderers01.Srv.same_blk1' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteElements.Pkg22CustomRenderers01.Srv.same_blk1
/-- info: 'SvelteElements.Pkg22CustomRenderers01.Srv.rel_mapW' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteElements.Pkg22CustomRenderers01.Srv.rel_mapW
/-- info: 'SvelteElements.Pkg22CustomRenderers01.Srv.constBinds_prune' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteElements.Pkg22CustomRenderers01.Srv.constBinds_prune
/-- info: 'SvelteElements.Pkg22CustomRenderers01.Srv.snippetBinds_prune' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteElements.Pkg22CustomRenderers01.Srv.snippetBinds_prune
/-- info: 'SvelteElements.Pkg22CustomRenderers01.Srv.fragScope_prune' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteElements.Pkg22CustomRenderers01.Srv.fragScope_prune
/-- info: 'SvelteElements.Pkg22CustomRenderers01.Srv.rel_bind_id' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in #print axioms SvelteElements.Pkg22CustomRenderers01.Srv.rel_bind_id
/-- info: 'SvelteElements.Pkg22CustomRenderers01.Srv.rel_text_html' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteElements.Pkg22CustomRenderers01.Srv.rel_text_html
/-- info: 'SvelteElements.Pkg22CustomRenderers01.Srv.prune_comp' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteElements.Pkg22CustomRenderers01.Srv.prune_comp
/-- info: 'SvelteElements.Pkg22CustomRenderers01.Srv.prune_snip' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteElements.Pkg22CustomRenderers01.Srv.prune_snip
/-- info: 'SvelteElements.Pkg22CustomRenderers01.Srv.lList_append' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteElements.Pkg22CustomRenderers01.Srv.lList_append
/-- info: 'SvelteElements.Pkg22CustomRenderers01.Srv.lList_single' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteElements.Pkg22CustomRenderers01.Srv.lList_single
/-- info: 'SvelteElements.Pkg22CustomRenderers01.Srv.prune_list' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteElements.Pkg22CustomRenderers01.Srv.prune_list
/-- info: 'SvelteElements.Pkg22CustomRenderers01.Srv.prune_frag' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteElements.Pkg22CustomRenderers01.Srv.prune_frag
/-- info: 'SvelteElements.Pkg22CustomRenderers01.Srv.prune_node' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteElements.Pkg22CustomRenderers01.Srv.prune_node
/-- info: 'SvelteElements.Pkg22CustomRenderers01.Srv.lRender_prune' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteElements.Pkg22CustomRenderers01.Srv.lRender_prune
/-- info: 'SvelteElements.Pkg22CustomRenderers01.Srv.dStrip_norm' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteElements.Pkg22CustomRenderers01.Srv.dStrip_norm
/-- info: 'SvelteElements.Pkg22CustomRenderers01.Srv.dStripL_norm' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteElements.Pkg22CustomRenderers01.Srv.dStripL_norm
/-- info: 'SvelteElements.Pkg22CustomRenderers01.Srv.dSpecials_norm' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteElements.Pkg22CustomRenderers01.Srv.dSpecials_norm
/-- info: 'SvelteElements.Pkg22CustomRenderers01.Srv.dSpecialsL_norm' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteElements.Pkg22CustomRenderers01.Srv.dSpecialsL_norm
/-- info: 'SvelteElements.Pkg22CustomRenderers01.Srv.dHeadL_norm' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteElements.Pkg22CustomRenderers01.Srv.dHeadL_norm
/-- info: 'SvelteElements.Pkg22CustomRenderers01.Srv.render_prune' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteElements.Pkg22CustomRenderers01.Srv.render_prune
/-- info: 'SvelteElements.Pkg22CustomRenderers01.Srv.prune_scripts' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteElements.Pkg22CustomRenderers01.Srv.prune_scripts
/-- info: 'SvelteElements.Pkg22CustomRenderers01.Srv.render_prune_ssr' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteElements.Pkg22CustomRenderers01.Srv.render_prune_ssr
/-- info: 'SvelteElements.Pkg22CustomRenderers01.Srv.propVals_static' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteElements.Pkg22CustomRenderers01.Srv.propVals_static
/-- info: 'SvelteElements.Pkg22CustomRenderers01.Srv.propsW_snd' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteElements.Pkg22CustomRenderers01.Srv.propsW_snd
/-- info: 'SvelteElements.Pkg22CustomRenderers01.Srv.rel_eq' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in #print axioms SvelteElements.Pkg22CustomRenderers01.Srv.rel_eq
/-- info: 'SvelteElements.Pkg22CustomRenderers01.checkAll_function_sub' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteElements.Pkg22CustomRenderers01.checkAll_function_sub
/-- info: 'SvelteElements.Pkg22CustomRenderers01.compile_function_invalid_only' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteElements.Pkg22CustomRenderers01.compile_function_invalid_only
/-- info: 'SvelteElements.Pkg22CustomRenderers01.rules_parts' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteElements.Pkg22CustomRenderers01.rules_parts
/-- info: 'SvelteElements.Pkg22CustomRenderers01.validate_of_no_errors' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteElements.Pkg22CustomRenderers01.validate_of_no_errors
