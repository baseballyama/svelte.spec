/-
  Annex D.5 (SvelteStatic): axiom audit of the package 06-props-03, in the form of
  sec-annex-d-lean-checking. Each `#guard_msgs` fails the build if a theorem depends on anything
  beyond Lean's standard axioms (`propext`, `Classical.choice`, `Quot.sound`). Every theorem of the
  modules `Pkg06Props03*.lean` is listed here, in file order.
-/
import SvelteStatic.Pkg06Props03Examples

/-- info: 'SvelteStatic.Pkg06Props03.filterMap_nodesL' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteStatic.Pkg06Props03.filterMap_nodesL

/-- info: 'SvelteStatic.Pkg06Props03.idents_eq' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteStatic.Pkg06Props03.idents_eq

/-- info: 'SvelteStatic.Pkg06Props03.mem_idents' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg06Props03.mem_idents

/-- info: 'SvelteStatic.Pkg06Props03.flatMap_eq' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg06Props03.flatMap_eq

/-- info: 'SvelteStatic.Pkg06Props03.children_nodup' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg06Props03.children_nodup

/-- info: 'SvelteStatic.Pkg06Props03.nodup_of_mem_flatMap' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg06Props03.nodup_of_mem_flatMap

/-- info: 'SvelteStatic.Pkg06Props03.Under.path' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteStatic.Pkg06Props03.Under.path

/-- info: 'SvelteStatic.Pkg06Props03.path_unique_aux' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg06Props03.path_unique_aux

/-- info: 'SvelteStatic.Pkg06Props03.path_unique' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg06Props03.path_unique

/-- info: 'SvelteStatic.Pkg06Props03.occ_of_path' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg06Props03.occ_of_path

/-- info: 'SvelteStatic.Pkg06Props03.stepIn_occ' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg06Props03.stepIn_occ

/-- info: 'SvelteStatic.Pkg06Props03.inArgument_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg06Props03.inArgument_iff

/-- info: 'SvelteStatic.Pkg06Props03.mem_scriptDeclarators' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg06Props03.mem_scriptDeclarators

/-- info: 'SvelteStatic.Pkg06Props03.runeInit_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg06Props03.runeInit_iff

/-- info: 'SvelteStatic.Pkg06Props03.mem_propsTargets' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg06Props03.mem_propsTargets

/-- info: 'SvelteStatic.Pkg06Props03.ok_of_check' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg06Props03.ok_of_check

/-- info: 'SvelteStatic.Pkg06Props03.ok_prog' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg06Props03.ok_prog

/-- info: 'SvelteStatic.Pkg06Props03.ok_idents' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg06Props03.ok_idents

/-- info: 'SvelteStatic.Pkg06Props03.ok_binds' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg06Props03.ok_binds

/-- info: 'SvelteStatic.Pkg06Props03.reserved_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg06Props03.reserved_iff

/-- info: 'SvelteStatic.Pkg06Props03.isIdent_iff' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg06Props03.isIdent_iff

/-- info: 'SvelteStatic.Pkg06Props03.element_iff' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg06Props03.element_iff

/-- info: 'SvelteStatic.Pkg06Props03.mem_targetDiags' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg06Props03.mem_targetDiags

/-- info: 'SvelteStatic.Pkg06Props03.mem_targetBinds' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg06Props03.mem_targetBinds

/-- info: 'SvelteStatic.Pkg06Props03.mem_propsBinds' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg06Props03.mem_propsBinds

/-- info: 'SvelteStatic.Pkg06Props03.isObjectBind_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg06Props03.isObjectBind_iff

/-- info: 'SvelteStatic.Pkg06Props03.lookup_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg06Props03.lookup_iff

/-- info: 'SvelteStatic.Pkg06Props03.mem_memberDiags' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg06Props03.mem_memberDiags

/-- info: 'SvelteStatic.Pkg06Props03.mem_customElementDiags' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg06Props03.mem_customElementDiags

/-- info: 'SvelteStatic.Pkg06Props03.propsIdInit_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg06Props03.propsIdInit_iff

/-- info: 'SvelteStatic.Pkg06Props03.mem_assignedNames' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg06Props03.mem_assignedNames

/-- info: 'SvelteStatic.Pkg06Props03.mem_idDiags' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg06Props03.mem_idDiags

/-- info: 'SvelteStatic.Pkg06Props03.mem_localDiags' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg06Props03.mem_localDiags

/-- info: 'SvelteStatic.Pkg06Props03.mem_diags' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg06Props03.mem_diags

/-- info: 'SvelteStatic.Pkg06Props03.invalid_identifier_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg06Props03.invalid_identifier_iff

/-- info: 'SvelteStatic.Pkg06Props03.invalid_pattern_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg06Props03.invalid_pattern_iff

/-- info: 'SvelteStatic.Pkg06Props03.computed_key' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg06Props03.computed_key

/-- info: 'SvelteStatic.Pkg06Props03.nested_pattern' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg06Props03.nested_pattern

/-- info: 'SvelteStatic.Pkg06Props03.illegal_name_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg06Props03.illegal_name_iff

/-- info: 'SvelteStatic.Pkg06Props03.key_exists' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg06Props03.key_exists

/-- info: 'SvelteStatic.Pkg06Props03.number_key_legal' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg06Props03.number_key_legal

/-- info: 'SvelteStatic.Pkg06Props03.props_id_constant_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg06Props03.props_id_constant_iff

/-- info: 'SvelteStatic.Pkg06Props03.hasPropsOption_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg06Props03.hasPropsOption_iff

/-- info: 'SvelteStatic.Pkg06Props03.readsObject_iff' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg06Props03.readsObject_iff

/-- info: 'SvelteStatic.Pkg06Props03.custom_element_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg06Props03.custom_element_iff

/-- info: 'SvelteStatic.Pkg06Props03.boundIdsL_mem' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteStatic.Pkg06Props03.boundIdsL_mem

/-- info: 'SvelteStatic.Pkg06Props03.BindsAs.bound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg06Props03.BindsAs.bound

/-- info: 'SvelteStatic.Pkg06Props03.ScriptDecl.declared' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteStatic.Pkg06Props03.ScriptDecl.declared

/-- info: 'SvelteStatic.Pkg06Props03.mem_writtenIds' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg06Props03.mem_writtenIds

/-- info: 'SvelteStatic.Pkg06Props03.isReassigned_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg06Props03.isReassigned_iff

/-- info: 'SvelteStatic.Pkg06Props03.mem_stateBinds' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg06Props03.mem_stateBinds

/-- info: 'SvelteStatic.Pkg06Props03.isLocal_props' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg06Props03.isLocal_props

/-- info: 'SvelteStatic.Pkg06Props03.isLocal_state' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg06Props03.isLocal_state

/-- info: 'SvelteStatic.Pkg06Props03.warn_mem' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg06Props03.warn_mem

/-- info: 'SvelteStatic.Pkg06Props03.warn_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg06Props03.warn_iff

/-- info: 'SvelteStatic.Pkg06Props03.props_referenced_locally_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg06Props03.props_referenced_locally_iff

/-- info: 'SvelteStatic.Pkg06Props03.state_referenced_locally_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg06Props03.state_referenced_locally_iff

/-- info: 'SvelteStatic.Pkg06Props03.inspect_argument' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg06Props03.inspect_argument

/-- info: 'SvelteStatic.Pkg06Props03.inspect_with_argument' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg06Props03.inspect_with_argument

/-- info: 'SvelteStatic.Pkg06Props03.with_callback_not_exempt' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg06Props03.with_callback_not_exempt

/-- info: 'SvelteStatic.Pkg06Props03.fallbacks_sub' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteStatic.Pkg06Props03.fallbacks_sub

/-- info: 'SvelteStatic.Pkg06Props03.fallbacksL_sub' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteStatic.Pkg06Props03.fallbacksL_sub

/-- info: 'SvelteStatic.Pkg06Props03.sub_trans' does not depend on any axioms -/
#guard_msgs in #print axioms SvelteStatic.Pkg06Props03.sub_trans

/-- info: 'SvelteStatic.Pkg06Props03.plain_read' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg06Props03.plain_read

/-- info: 'SvelteStatic.Pkg06Props03.with_callback_warns' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg06Props03.with_callback_warns

/-- info: 'SvelteStatic.Pkg06Props03.component_props_decl' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg06Props03.component_props_decl

/-- info: 'SvelteStatic.Pkg06Props03.check_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg06Props03.check_eq

/-- info: 'SvelteStatic.Pkg06Props03.denotes_of' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg06Props03.denotes_of

/-- info: 'SvelteStatic.Pkg06Props03.ex_errors' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg06Props03.ex_errors

/-- info: 'SvelteStatic.Pkg06Props03.ex_custom_element' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg06Props03.ex_custom_element

/-- info: 'SvelteStatic.Pkg06Props03.ex_propsInit' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg06Props03.ex_propsInit

/-- info: 'SvelteStatic.Pkg06Props03.ex_decl' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg06Props03.ex_decl

/-- info: 'SvelteStatic.Pkg06Props03.ex_array' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg06Props03.ex_array

/-- info: 'SvelteStatic.Pkg06Props03.ex_id_let' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg06Props03.ex_id_let

/-- info: 'SvelteStatic.Pkg06Props03.ex_id_const' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg06Props03.ex_id_const

/-- info: 'SvelteStatic.Pkg06Props03.ex_reads' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg06Props03.ex_reads

/-- info: 'SvelteStatic.Pkg06Props03.ex_reads_decl' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg06Props03.ex_reads_decl

/-- info: 'SvelteStatic.Pkg06Props03.ex_binds' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg06Props03.ex_binds

/-- info: 'SvelteStatic.Pkg06Props03.InScopes.push' does not depend on any axioms -/
#guard_msgs in #print axioms SvelteStatic.Pkg06Props03.InScopes.push

/-- info: 'SvelteStatic.Pkg06Props03.jsFrags_scopes' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg06Props03.jsFrags_scopes

/-- info: 'SvelteStatic.Pkg06Props03.optFrags_scopes' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg06Props03.optFrags_scopes

/-- info: 'SvelteStatic.Pkg06Props03.valueFrags_scopes' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg06Props03.valueFrags_scopes

/-- info: 'SvelteStatic.Pkg06Props03.bindFrags_scopes' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg06Props03.bindFrags_scopes

/-- info: 'SvelteStatic.Pkg06Props03.itemFrags_scopes' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg06Props03.itemFrags_scopes

/-- info: 'SvelteStatic.Pkg06Props03.letFrags_scopes' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg06Props03.letFrags_scopes

/-- info: 'SvelteStatic.Pkg06Props03.ownFrags_scopes' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg06Props03.ownFrags_scopes

/-- info: 'SvelteStatic.Pkg06Props03.nodeFrags_scopes' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg06Props03.nodeFrags_scopes

/-- info: 'SvelteStatic.Pkg06Props03.nodesFrags_scopes' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg06Props03.nodesFrags_scopes

/-- info: 'SvelteStatic.Pkg06Props03.elementFrags_scopes' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg06Props03.elementFrags_scopes

/-- info: 'SvelteStatic.Pkg06Props03.ifFrags_scopes' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg06Props03.ifFrags_scopes

/-- info: 'SvelteStatic.Pkg06Props03.branchesFrags_scopes' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg06Props03.branchesFrags_scopes

/-- info: 'SvelteStatic.Pkg06Props03.branchFrags_scopes' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg06Props03.branchFrags_scopes

/-- info: 'SvelteStatic.Pkg06Props03.optNodesFrags_scopes' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg06Props03.optNodesFrags_scopes

/-- info: 'SvelteStatic.Pkg06Props03.eachFrags_scopes' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg06Props03.eachFrags_scopes

/-- info: 'SvelteStatic.Pkg06Props03.clauseFrags_scopes' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg06Props03.clauseFrags_scopes

/-- info: 'SvelteStatic.Pkg06Props03.awaitFrags_scopes' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg06Props03.awaitFrags_scopes

/-- info: 'SvelteStatic.Pkg06Props03.keyFrags_scopes' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg06Props03.keyFrags_scopes

/-- info: 'SvelteStatic.Pkg06Props03.snippetFrags_scopes' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg06Props03.snippetFrags_scopes

/-- info: 'SvelteStatic.Pkg06Props03.frag_instance_scope' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg06Props03.frag_instance_scope

/-- info: 'SvelteStatic.Pkg06Props03.resolveIn_sole' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg06Props03.resolveIn_sole

/-- info: 'SvelteStatic.Pkg06Props03.denotes_sole' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg06Props03.denotes_sole

/-- info: 'SvelteStatic.Pkg06Props03.component_denotes' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg06Props03.component_denotes

/-- info: 'SvelteStatic.Pkg06Props03.kids_sub_node' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg06Props03.kids_sub_node

/-- info: 'SvelteStatic.Pkg06Props03.site_sub' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg06Props03.site_sub

/-- info: 'SvelteStatic.Pkg06Props03.site_ident' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg06Props03.site_ident

/-- info: 'SvelteStatic.Pkg06Props03.export_specifier_silent' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg06Props03.export_specifier_silent

/-- info: 'SvelteStatic.Pkg06Props03.ex_export' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg06Props03.ex_export
