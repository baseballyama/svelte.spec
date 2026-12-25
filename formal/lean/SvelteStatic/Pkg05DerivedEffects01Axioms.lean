/-
  Annex D.5 (SvelteStatic): axiom audit of the package 05-derived-effects-01, in the form of
  sec-annex-d-lean-checking. Each `#guard_msgs` fails the build if a theorem depends on anything
  beyond Lean's standard axioms (`propext`, `Classical.choice`, `Quot.sound`). Every theorem of the
  modules `Pkg05DerivedEffects01*.lean` of the library is listed here, in file order.
-/
import SvelteStatic.Pkg05DerivedEffects01Examples

/-- info: 'SvelteStatic.Pkg05DerivedEffects01.spanIn_iff' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg05DerivedEffects01.spanIn_iff

/-- info: 'SvelteStatic.Pkg05DerivedEffects01.Under.trans' does not depend on any axioms -/
#guard_msgs in #print axioms SvelteStatic.Pkg05DerivedEffects01.Under.trans

/-- info: 'SvelteStatic.Pkg05DerivedEffects01.children_eq' does not depend on any axioms -/
#guard_msgs in #print axioms SvelteStatic.Pkg05DerivedEffects01.children_eq

/-- info: 'SvelteStatic.Pkg05DerivedEffects01.Under.sub' does not depend on any axioms -/
#guard_msgs in #print axioms SvelteStatic.Pkg05DerivedEffects01.Under.sub

/-- info: 'SvelteStatic.Pkg05DerivedEffects01.under_of_sub' does not depend on any axioms -/
#guard_msgs in #print axioms SvelteStatic.Pkg05DerivedEffects01.under_of_sub

/-- info: 'SvelteStatic.Pkg05DerivedEffects01.mem_nodes_iff' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg05DerivedEffects01.mem_nodes_iff

/-- info: 'SvelteStatic.Pkg05DerivedEffects01.Inert.ctorStmt' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg05DerivedEffects01.Inert.ctorStmt

/-- info: 'SvelteStatic.Pkg05DerivedEffects01.mark_plain' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg05DerivedEffects01.mark_plain

/-- info: 'SvelteStatic.Pkg05DerivedEffects01.inert_other' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg05DerivedEffects01.inert_other

/-- info: 'SvelteStatic.Pkg05DerivedEffects01.inert_argument' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg05DerivedEffects01.inert_argument

/-- info: 'SvelteStatic.Pkg05DerivedEffects01.inert_default' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg05DerivedEffects01.inert_default

/-- info: 'SvelteStatic.Pkg05DerivedEffects01.inert_stmt' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg05DerivedEffects01.inert_stmt

/-- info: 'SvelteStatic.Pkg05DerivedEffects01.mark_steps' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg05DerivedEffects01.mark_steps

/-- info: 'SvelteStatic.Pkg05DerivedEffects01.mem_wfL' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteStatic.Pkg05DerivedEffects01.mem_wfL

/-- info: 'SvelteStatic.Pkg05DerivedEffects01.sub_swList' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg05DerivedEffects01.sub_swList

/-- info: 'SvelteStatic.Pkg05DerivedEffects01.sub_swStmts' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg05DerivedEffects01.sub_swStmts

/-- info: 'SvelteStatic.Pkg05DerivedEffects01.sub_swDecls' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg05DerivedEffects01.sub_swDecls

/-- info: 'SvelteStatic.Pkg05DerivedEffects01.encl_pushIf' does not depend on any axioms -/
#guard_msgs in #print axioms SvelteStatic.Pkg05DerivedEffects01.encl_pushIf

/-- info: 'SvelteStatic.Pkg05DerivedEffects01.mark_init' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg05DerivedEffects01.mark_init

/-- info: 'SvelteStatic.Pkg05DerivedEffects01.mark_field' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg05DerivedEffects01.mark_field

/-- info: 'SvelteStatic.Pkg05DerivedEffects01.mark_fieldKey' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg05DerivedEffects01.mark_fieldKey

/-- info: 'SvelteStatic.Pkg05DerivedEffects01.target_spec' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg05DerivedEffects01.target_spec

/-- info: 'SvelteStatic.Pkg05DerivedEffects01.mark_assign' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg05DerivedEffects01.mark_assign

/-- info: 'SvelteStatic.Pkg05DerivedEffects01.mark_node' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg05DerivedEffects01.mark_node

/-- info: 'SvelteStatic.Pkg05DerivedEffects01.mark_body' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg05DerivedEffects01.mark_body

/-- info: 'SvelteStatic.Pkg05DerivedEffects01.mark_exprBody' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg05DerivedEffects01.mark_exprBody

/-- info: 'SvelteStatic.Pkg05DerivedEffects01.mark_method' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg05DerivedEffects01.mark_method

/-- info: 'SvelteStatic.Pkg05DerivedEffects01.mark_methodKey' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg05DerivedEffects01.mark_methodKey

/-- info: 'SvelteStatic.Pkg05DerivedEffects01.inv_expr' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg05DerivedEffects01.inv_expr

/-- info: 'SvelteStatic.Pkg05DerivedEffects01.inv_decl' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg05DerivedEffects01.inv_decl

/-- info: 'SvelteStatic.Pkg05DerivedEffects01.funcSpans_cons' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteStatic.Pkg05DerivedEffects01.funcSpans_cons

/-- info: 'SvelteStatic.Pkg05DerivedEffects01.funcSpans_func' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteStatic.Pkg05DerivedEffects01.funcSpans_func

/-- info: 'SvelteStatic.Pkg05DerivedEffects01.step' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg05DerivedEffects01.step

/-- info: 'SvelteStatic.Pkg05DerivedEffects01.reach_aux' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg05DerivedEffects01.reach_aux

/-- info: 'SvelteStatic.Pkg05DerivedEffects01.root_inv' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg05DerivedEffects01.root_inv

/-- info: 'SvelteStatic.Pkg05DerivedEffects01.reach' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg05DerivedEffects01.reach

/-- info: 'SvelteStatic.Pkg05DerivedEffects01.RuneCallee.five' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteStatic.Pkg05DerivedEffects01.RuneCallee.five

/-- info: 'SvelteStatic.Pkg05DerivedEffects01.ofName_five' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg05DerivedEffects01.ofName_five

/-- info: 'SvelteStatic.Pkg05DerivedEffects01.preds_five' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteStatic.Pkg05DerivedEffects01.preds_five

/-- info: 'SvelteStatic.Pkg05DerivedEffects01.codes_five' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg05DerivedEffects01.codes_five

/-- info: 'SvelteStatic.Pkg05DerivedEffects01.mem_sites' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg05DerivedEffects01.mem_sites

/-- info: 'SvelteStatic.Pkg05DerivedEffects01.ok_of_check' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg05DerivedEffects01.ok_of_check

/-- info: 'SvelteStatic.Pkg05DerivedEffects01.eq_of_nodup_map' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg05DerivedEffects01.eq_of_nodup_map

/-- info: 'SvelteStatic.Pkg05DerivedEffects01.site_unique' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg05DerivedEffects01.site_unique

/-- info: 'SvelteStatic.Pkg05DerivedEffects01.decl_unique' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg05DerivedEffects01.decl_unique

/-- info: 'SvelteStatic.Pkg05DerivedEffects01.runeAt_site' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg05DerivedEffects01.runeAt_site

/-- info: 'SvelteStatic.Pkg05DerivedEffects01.lookup_site' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg05DerivedEffects01.lookup_site

/-- info: 'SvelteStatic.Pkg05DerivedEffects01.RuneCall.site' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg05DerivedEffects01.RuneCall.site

/-- info: 'SvelteStatic.Pkg05DerivedEffects01.here_eq' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteStatic.Pkg05DerivedEffects01.here_eq

/-- info: 'SvelteStatic.Pkg05DerivedEffects01.mem_runeDiags' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg05DerivedEffects01.mem_runeDiags

/-- info: 'SvelteStatic.Pkg05DerivedEffects01.other_diags_rune' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg05DerivedEffects01.other_diags_rune

/-- info: 'SvelteStatic.Pkg05DerivedEffects01.RuneCall.diags' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg05DerivedEffects01.RuneCall.diags

/-- info: 'SvelteStatic.Pkg05DerivedEffects01.arguments_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg05DerivedEffects01.arguments_iff

/-- info: 'SvelteStatic.Pkg05DerivedEffects01.derived_placement_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg05DerivedEffects01.derived_placement_iff

/-- info: 'SvelteStatic.Pkg05DerivedEffects01.derived_placement_valid' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg05DerivedEffects01.derived_placement_valid

/-- info: 'SvelteStatic.Pkg05DerivedEffects01.effect_placement_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg05DerivedEffects01.effect_placement_iff

/-- info: 'SvelteStatic.Pkg05DerivedEffects01.effect_placement_valid' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg05DerivedEffects01.effect_placement_valid

/-- info: 'SvelteStatic.Pkg05DerivedEffects01.resolveIn_free' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg05DerivedEffects01.resolveIn_free

/-- info: 'SvelteStatic.Pkg05DerivedEffects01.runeAt_of_free' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg05DerivedEffects01.runeAt_of_free

/-- info: 'SvelteStatic.Pkg05DerivedEffects01.isSub_of_free' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg05DerivedEffects01.isSub_of_free

/-- info: 'SvelteStatic.Pkg05DerivedEffects01.runeCall_of_free' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg05DerivedEffects01.runeCall_of_free

/-- info: 'SvelteStatic.Pkg05DerivedEffects01.sub_walkList' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg05DerivedEffects01.sub_walkList

/-- info: 'SvelteStatic.Pkg05DerivedEffects01.sub_walkDecls' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg05DerivedEffects01.sub_walkDecls

/-- info: 'SvelteStatic.Pkg05DerivedEffects01.isDecl_patMode' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteStatic.Pkg05DerivedEffects01.isDecl_patMode

/-- info: 'SvelteStatic.Pkg05DerivedEffects01.isDecl_base' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteStatic.Pkg05DerivedEffects01.isDecl_base

/-- info: 'SvelteStatic.Pkg05DerivedEffects01.isDecl_objMode' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteStatic.Pkg05DerivedEffects01.isDecl_objMode

/-- info: 'SvelteStatic.Pkg05DerivedEffects01.wstep' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg05DerivedEffects01.wstep

/-- info: 'SvelteStatic.Pkg05DerivedEffects01.wreach_aux' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg05DerivedEffects01.wreach_aux

/-- info: 'SvelteStatic.Pkg05DerivedEffects01.walk_bound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg05DerivedEffects01.walk_bound

/-- info: 'SvelteStatic.Pkg05DerivedEffects01.walkList_bound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg05DerivedEffects01.walkList_bound

/-- info: 'SvelteStatic.Pkg05DerivedEffects01.isDerivedInit_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg05DerivedEffects01.isDerivedInit_iff

/-- info: 'SvelteStatic.Pkg05DerivedEffects01.DeclaredVar.decl' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg05DerivedEffects01.DeclaredVar.decl

/-- info: 'SvelteStatic.Pkg05DerivedEffects01.resolveIn_mem' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg05DerivedEffects01.resolveIn_mem

/-- info: 'SvelteStatic.Pkg05DerivedEffects01.Denotes.decl' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg05DerivedEffects01.Denotes.decl

/-- info: 'SvelteStatic.Pkg05DerivedEffects01.isConst_var' does not depend on any axioms -/
#guard_msgs in #print axioms SvelteStatic.Pkg05DerivedEffects01.isConst_var

/-- info: 'SvelteStatic.Pkg05DerivedEffects01.mem_assigned' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg05DerivedEffects01.mem_assigned

/-- info: 'SvelteStatic.Pkg05DerivedEffects01.not_mem_runeDiags_of_code' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg05DerivedEffects01.not_mem_runeDiags_of_code

/-- info: 'SvelteStatic.Pkg05DerivedEffects01.not_rune_of_denotes' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg05DerivedEffects01.not_rune_of_denotes

/-- info: 'SvelteStatic.Pkg05DerivedEffects01.mem_constDiags' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg05DerivedEffects01.mem_constDiags

/-- info: 'SvelteStatic.Pkg05DerivedEffects01.mem_bindDiags' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg05DerivedEffects01.mem_bindDiags

/-- info: 'SvelteStatic.Pkg05DerivedEffects01.mem_exportDiags' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg05DerivedEffects01.mem_exportDiags

/-- info: 'SvelteStatic.Pkg05DerivedEffects01.mem_warnDiags' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg05DerivedEffects01.mem_warnDiags

/-- info: 'SvelteStatic.Pkg05DerivedEffects01.mem_diags' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg05DerivedEffects01.mem_diags

/-- info: 'SvelteStatic.Pkg05DerivedEffects01.override_const_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg05DerivedEffects01.override_const_iff

/-- info: 'SvelteStatic.Pkg05DerivedEffects01.const_binding_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg05DerivedEffects01.const_binding_iff

/-- info: 'SvelteStatic.Pkg05DerivedEffects01.export_unique' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg05DerivedEffects01.export_unique

/-- info: 'SvelteStatic.Pkg05DerivedEffects01.export_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg05DerivedEffects01.export_iff

/-- info: 'SvelteStatic.Pkg05DerivedEffects01.export_declaration_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg05DerivedEffects01.export_declaration_iff

/-- info: 'SvelteStatic.Pkg05DerivedEffects01.export_reference_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg05DerivedEffects01.export_reference_iff

/-- info: 'SvelteStatic.Pkg05DerivedEffects01.export_specifier_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg05DerivedEffects01.export_specifier_iff

/-- info: 'SvelteStatic.Pkg05DerivedEffects01.export_default_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg05DerivedEffects01.export_default_iff

/-- info: 'SvelteStatic.Pkg05DerivedEffects01.illegal_default' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg05DerivedEffects01.illegal_default

/-- info: 'SvelteStatic.Pkg05DerivedEffects01.instance_specifier_accepted' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg05DerivedEffects01.instance_specifier_accepted

/-- info: 'SvelteStatic.Pkg05DerivedEffects01.mem_identSpans' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg05DerivedEffects01.mem_identSpans

/-- info: 'SvelteStatic.Pkg05DerivedEffects01.written_iff' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg05DerivedEffects01.written_iff

/-- info: 'SvelteStatic.Pkg05DerivedEffects01.inTrackedArg_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg05DerivedEffects01.inTrackedArg_iff

/-- info: 'SvelteStatic.Pkg05DerivedEffects01.inPropsFallback_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg05DerivedEffects01.inPropsFallback_iff

/-- info: 'SvelteStatic.Pkg05DerivedEffects01.Under.anc_sub' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteStatic.Pkg05DerivedEffects01.Under.anc_sub

/-- info: 'SvelteStatic.Pkg05DerivedEffects01.Occ.func_mem' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg05DerivedEffects01.Occ.func_mem

/-- info: 'SvelteStatic.Pkg05DerivedEffects01.same_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg05DerivedEffects01.same_iff

/-- info: 'SvelteStatic.Pkg05DerivedEffects01.flatMap_unique' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg05DerivedEffects01.flatMap_unique

/-- info: 'SvelteStatic.Pkg05DerivedEffects01.frag_unique' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg05DerivedEffects01.frag_unique

/-- info: 'SvelteStatic.Pkg05DerivedEffects01.referenced_locally_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg05DerivedEffects01.referenced_locally_iff

/-- info: 'SvelteStatic.Pkg05DerivedEffects01.let_binding_accepted' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg05DerivedEffects01.let_binding_accepted

/-- info: 'SvelteStatic.Pkg05DerivedEffects01.eraseL_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg05DerivedEffects01.eraseL_eq

/-- info: 'SvelteStatic.Pkg05DerivedEffects01.isWrapper_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg05DerivedEffects01.isWrapper_spec

/-- info: 'SvelteStatic.Pkg05DerivedEffects01.children_erase' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg05DerivedEffects01.children_erase

/-- info: 'SvelteStatic.Pkg05DerivedEffects01.under_erase' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg05DerivedEffects01.under_erase

/-- info: 'SvelteStatic.Pkg05DerivedEffects01.Occ.erase' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg05DerivedEffects01.Occ.erase

/-- info: 'SvelteStatic.Pkg05DerivedEffects01.inExprStmt_erase' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg05DerivedEffects01.inExprStmt_erase

/-- info: 'SvelteStatic.Pkg05DerivedEffects01.RuneCallTs.erase' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg05DerivedEffects01.RuneCallTs.erase

/-- info: 'SvelteStatic.Pkg05DerivedEffects01.effect_placement_ts_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg05DerivedEffects01.effect_placement_ts_iff

/-- info: 'SvelteStatic.Pkg05DerivedEffects01.effect_placement_ts_valid' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg05DerivedEffects01.effect_placement_ts_valid

/-- info: 'SvelteStatic.Pkg05DerivedEffects01.nodesFrags_sub' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteStatic.Pkg05DerivedEffects01.nodesFrags_sub

/-- info: 'SvelteStatic.Pkg05DerivedEffects01.branchesFrags_sub' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteStatic.Pkg05DerivedEffects01.branchesFrags_sub

/-- info: 'SvelteStatic.Pkg05DerivedEffects01.own_sub_node' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteStatic.Pkg05DerivedEffects01.own_sub_node

/-- info: 'SvelteStatic.Pkg05DerivedEffects01.nodesFrags_mem' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteStatic.Pkg05DerivedEffects01.nodesFrags_mem

/-- info: 'SvelteStatic.Pkg05DerivedEffects01.node_frags' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg05DerivedEffects01.node_frags

/-- info: 'SvelteStatic.Pkg05DerivedEffects01.script_frag' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg05DerivedEffects01.script_frag

/-- info: 'SvelteStatic.Pkg05DerivedEffects01.bind_frag' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg05DerivedEffects01.bind_frag

/-- info: 'SvelteStatic.Pkg05DerivedEffects01.erase_frag' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg05DerivedEffects01.erase_frag

/-- info: 'SvelteStatic.Pkg05DerivedEffects01.const_tag_invalid' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg05DerivedEffects01.const_tag_invalid

/-- info: 'SvelteStatic.Pkg05DerivedEffects01.component_const_binding_iff' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg05DerivedEffects01.component_const_binding_iff

/-- info: 'SvelteStatic.Pkg05DerivedEffects01.component_let_binding_accepted' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg05DerivedEffects01.component_let_binding_accepted

/-- info: 'SvelteStatic.Pkg05DerivedEffects01.component_default_export' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg05DerivedEffects01.component_default_export

/-- info: 'SvelteStatic.Pkg05DerivedEffects01.ex_const' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg05DerivedEffects01.ex_const

/-- info: 'SvelteStatic.Pkg05DerivedEffects01.ex_let' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg05DerivedEffects01.ex_let

/-- info: 'SvelteStatic.Pkg05DerivedEffects01.ex_calls' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg05DerivedEffects01.ex_calls

/-- info: 'SvelteStatic.Pkg05DerivedEffects01.ex_ctor' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg05DerivedEffects01.ex_ctor

/-- info: 'SvelteStatic.Pkg05DerivedEffects01.ex_ts' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg05DerivedEffects01.ex_ts

/-- info: 'SvelteStatic.Pkg05DerivedEffects01.ex_export_module' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg05DerivedEffects01.ex_export_module

/-- info: 'SvelteStatic.Pkg05DerivedEffects01.ex_export_instance' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg05DerivedEffects01.ex_export_instance

/-- info: 'SvelteStatic.Pkg05DerivedEffects01.ex_bind_const' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg05DerivedEffects01.ex_bind_const

/-- info: 'SvelteStatic.Pkg05DerivedEffects01.ex_bind_let' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg05DerivedEffects01.ex_bind_let

/-- info: 'SvelteStatic.Pkg05DerivedEffects01.encl_tracked' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg05DerivedEffects01.encl_tracked
