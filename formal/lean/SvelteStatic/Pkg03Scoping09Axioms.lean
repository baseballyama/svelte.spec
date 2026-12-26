/-
  Annex D.5 (SvelteStatic): axiom audit of the package 03-scoping-09 (`Pkg03Scoping09*.lean`), in the
  form of sec-annex-d-lean-checking. Each `#guard_msgs` fails the build if a theorem depends on
  anything beyond Lean's standard axioms (`propext`, `Classical.choice`, `Quot.sound`). Every theorem
  of the modules is listed, in file order.
-/
import SvelteStatic.Pkg03Scoping09Clean
import SvelteStatic.Pkg03Scoping09Examples

/-- info: 'SvelteStatic.Pkg03Scoping09.constructsL_append' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg03Scoping09.constructsL_append

/-- info: 'SvelteStatic.Pkg03Scoping09.constructs_eq' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg03Scoping09.constructs_eq

/-- info: 'SvelteStatic.Pkg03Scoping09.sizeOf_kid' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg03Scoping09.sizeOf_kid

/-- info: 'SvelteStatic.Pkg03Scoping09.Ts.kidsInduction' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg03Scoping09.Ts.kidsInduction

/-- info: 'SvelteStatic.Pkg03Scoping09.removed_erase' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg03Scoping09.removed_erase

/-- info: 'SvelteStatic.Pkg03Scoping09.eraseL_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg03Scoping09.eraseL_eq

/-- info: 'SvelteStatic.Pkg03Scoping09.isThis_removed' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg03Scoping09.isThis_removed

/-- info: 'SvelteStatic.Pkg03Scoping09.eraseParams_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg03Scoping09.eraseParams_eq

/-- info: 'SvelteStatic.Pkg03Scoping09.typesOnlyL_iff' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg03Scoping09.typesOnlyL_iff

/-- info: 'SvelteStatic.Pkg03Scoping09.typesOnly_iff' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg03Scoping09.typesOnly_iff

/-- info: 'SvelteStatic.Pkg03Scoping09.mem_propSpan' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg03Scoping09.mem_propSpan

/-- info: 'SvelteStatic.Pkg03Scoping09.mem_constructsL' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg03Scoping09.mem_constructsL

/-- info: 'SvelteStatic.Pkg03Scoping09.own_ambient' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg03Scoping09.own_ambient

/-- info: 'SvelteStatic.Pkg03Scoping09.constructs_ambient' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg03Scoping09.constructs_ambient

/-- info: 'SvelteStatic.Pkg03Scoping09.nsTypesOnly_members' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg03Scoping09.nsTypesOnly_members

/-- info: 'SvelteStatic.Pkg03Scoping09.own_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg03Scoping09.own_iff

/-- info: 'SvelteStatic.Pkg03Scoping09.constructs_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg03Scoping09.constructs_iff

/-- info: 'SvelteStatic.Pkg03Scoping09.dropsAll_iff' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg03Scoping09.dropsAll_iff

/-- info: 'SvelteStatic.Pkg03Scoping09.removed_iff' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg03Scoping09.removed_iff

/-- info: 'SvelteStatic.Pkg03Scoping09.mem_kept' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg03Scoping09.mem_kept

/-- info: 'SvelteStatic.Pkg03Scoping09.mem_dropThis' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg03Scoping09.mem_dropThis

/-- info: 'SvelteStatic.Pkg03Scoping09.mem_keptParams' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg03Scoping09.mem_keptParams

/-- info: 'SvelteStatic.Pkg03Scoping09.valueKids_kids' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg03Scoping09.valueKids_kids

/-- info: 'SvelteStatic.Pkg03Scoping09.inner_kids' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg03Scoping09.inner_kids

/-- info: 'SvelteStatic.Pkg03Scoping09.sizeOf_valueKid' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg03Scoping09.sizeOf_valueKid

/-- info: 'SvelteStatic.Pkg03Scoping09.sizeOf_inner' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg03Scoping09.sizeOf_inner

/-- info: 'SvelteStatic.Pkg03Scoping09.eraseL_kept' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg03Scoping09.eraseL_kept

/-- info: 'SvelteStatic.Pkg03Scoping09.eraseParams_kept' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg03Scoping09.eraseParams_kept

/-- info: 'SvelteStatic.Pkg03Scoping09.frame_erase' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg03Scoping09.frame_erase

/-- info: 'SvelteStatic.Pkg03Scoping09.children_erase' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg03Scoping09.children_erase

/-- info: 'SvelteStatic.Pkg03Scoping09.frame_ext' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg03Scoping09.frame_ext

/-- info: 'SvelteStatic.Pkg03Scoping09.nodes_erase' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg03Scoping09.nodes_erase

/-- info: 'SvelteStatic.Pkg03Scoping09.editL_eq' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg03Scoping09.editL_eq

/-- info: 'SvelteStatic.Pkg03Scoping09.kids_edit' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg03Scoping09.kids_edit

/-- info: 'SvelteStatic.Pkg03Scoping09.typesOnly_edit' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg03Scoping09.typesOnly_edit

/-- info: 'SvelteStatic.Pkg03Scoping09.typesOnlyL_edit' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg03Scoping09.typesOnlyL_edit

/-- info: 'SvelteStatic.Pkg03Scoping09.isSignature_edit' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg03Scoping09.isSignature_edit

/-- info: 'SvelteStatic.Pkg03Scoping09.removed_edit' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg03Scoping09.removed_edit

/-- info: 'SvelteStatic.Pkg03Scoping09.isThis_edit' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg03Scoping09.isThis_edit

/-- info: 'SvelteStatic.Pkg03Scoping09.dropThis_edit' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg03Scoping09.dropThis_edit

/-- info: 'SvelteStatic.Pkg03Scoping09.erase_edit' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg03Scoping09.erase_edit

/-- info: 'SvelteStatic.Pkg03Scoping09.propSpan_edit' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg03Scoping09.propSpan_edit

/-- info: 'SvelteStatic.Pkg03Scoping09.paramsOf_edit' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg03Scoping09.paramsOf_edit

/-- info: 'SvelteStatic.Pkg03Scoping09.span_edit' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg03Scoping09.span_edit

/-- info: 'SvelteStatic.Pkg03Scoping09.own_edit' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg03Scoping09.own_edit

/-- info: 'SvelteStatic.Pkg03Scoping09.constructs_edit' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg03Scoping09.constructs_edit

/-- info: 'SvelteStatic.Pkg03Scoping09.filterMap_congr_mem' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg03Scoping09.filterMap_congr_mem

/-- info: 'SvelteStatic.Pkg03Scoping09.ex_map' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg03Scoping09.ex_map

/-- info: 'SvelteStatic.Pkg03Scoping09.exL_map' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg03Scoping09.exL_map

/-- info: 'SvelteStatic.Pkg03Scoping09.exO_map' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg03Scoping09.exO_map

/-- info: 'SvelteStatic.Pkg03Scoping09.stmts_map' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg03Scoping09.stmts_map

/-- info: 'SvelteStatic.Pkg03Scoping09.declare_map' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg03Scoping09.declare_map

/-- info: 'SvelteStatic.Pkg03Scoping09.params_map' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg03Scoping09.params_map

/-- info: 'SvelteStatic.Pkg03Scoping09.defineFields_map' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg03Scoping09.defineFields_map

/-- info: 'SvelteStatic.Pkg03Scoping09.findFn_map' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg03Scoping09.findFn_map

/-- info: 'SvelteStatic.Pkg03Scoping09.findCls_map' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg03Scoping09.findCls_map

/-- info: 'SvelteStatic.Pkg03Scoping09.apply_map' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg03Scoping09.apply_map

/-- info: 'SvelteStatic.Pkg03Scoping09.construct_map' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg03Scoping09.construct_map

/-- info: 'SvelteStatic.Pkg03Scoping09.store_map' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg03Scoping09.store_map

/-- info: 'SvelteStatic.Pkg03Scoping09.step_map' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg03Scoping09.step_map

/-- info: 'SvelteStatic.Pkg03Scoping09.evalW_map' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg03Scoping09.evalW_map

/-- info: 'SvelteStatic.Pkg03Scoping09.runW_map' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg03Scoping09.runW_map

/-- info: 'SvelteStatic.Pkg03Scoping09.nodeShape_map' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg03Scoping09.nodeShape_map

/-- info: 'SvelteStatic.Pkg03Scoping09.esName_erase' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg03Scoping09.esName_erase

/-- info: 'SvelteStatic.Pkg03Scoping09.esDecl_erase' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg03Scoping09.esDecl_erase

/-- info: 'SvelteStatic.Pkg03Scoping09.esField_erase' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg03Scoping09.esField_erase

/-- info: 'SvelteStatic.Pkg03Scoping09.esView_erase' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg03Scoping09.esView_erase

/-- info: 'SvelteStatic.Pkg03Scoping09.eval_erase' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg03Scoping09.eval_erase

/-- info: 'SvelteStatic.Pkg03Scoping09.wrap_eval' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg03Scoping09.wrap_eval

/-- info: 'SvelteStatic.Pkg03Scoping09.run_erase' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg03Scoping09.run_erase

/-- info: 'SvelteStatic.Pkg03Scoping09.mem_setKv' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg03Scoping09.mem_setKv

/-- info: 'SvelteStatic.Pkg03Scoping09.defineFields_keys' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg03Scoping09.defineFields_keys

/-- info: 'SvelteStatic.Pkg03Scoping09.construct_keys' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg03Scoping09.construct_keys

/-- info: 'SvelteStatic.Pkg03Scoping09.tsField_iff' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg03Scoping09.tsField_iff

/-- info: 'SvelteStatic.Pkg03Scoping09.fields_erase' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg03Scoping09.fields_erase

/-- info: 'SvelteStatic.Pkg03Scoping09.new_erase' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg03Scoping09.new_erase

/-- info: 'SvelteStatic.Pkg03Scoping09.remains_iff' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg03Scoping09.remains_iff

/-- info: 'SvelteStatic.Pkg03Scoping09.loadOf_iff' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg03Scoping09.loadOf_iff

/-- info: 'SvelteStatic.Pkg03Scoping09.dropsAll_remains' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg03Scoping09.dropsAll_remains

/-- info: 'SvelteStatic.Pkg03Scoping09.requestOf_erase' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg03Scoping09.requestOf_erase

/-- info: 'SvelteStatic.Pkg03Scoping09.requests_erase' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg03Scoping09.requests_erase

/-- info: 'SvelteStatic.Pkg03Scoping09.requests_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg03Scoping09.requests_iff

/-- info: 'SvelteStatic.Pkg03Scoping09.import_bindings' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg03Scoping09.import_bindings

/-- info: 'SvelteStatic.Pkg03Scoping09.export_references' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg03Scoping09.export_references

/-- info: 'SvelteStatic.Pkg03Scoping09.X.nil' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg03Scoping09.X.nil

/-- info: 'SvelteStatic.Pkg03Scoping09.X.cons' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg03Scoping09.X.cons

/-- info: 'SvelteStatic.Pkg03Scoping09.X.append' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg03Scoping09.X.append

/-- info: 'SvelteStatic.Pkg03Scoping09.X.flatMap' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg03Scoping09.X.flatMap

/-- info: 'SvelteStatic.Pkg03Scoping09.X.map' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg03Scoping09.X.map

/-- info: 'SvelteStatic.Pkg03Scoping09.X.filterMap' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg03Scoping09.X.filterMap

/-- info: 'SvelteStatic.Pkg03Scoping09.X.warn' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg03Scoping09.X.warn

/-- info: 'SvelteStatic.Pkg03Scoping09.X.noneO' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg03Scoping09.X.noneO

/-- info: 'SvelteStatic.Pkg03Scoping09.X.someO' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg03Scoping09.X.someO

/-- info: 'SvelteStatic.Pkg03Scoping09.X.noneC' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg03Scoping09.X.noneC

/-- info: 'SvelteStatic.Pkg03Scoping09.X.someC' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg03Scoping09.X.someC

/-- info: 'SvelteStatic.Pkg03Scoping09.X.mapO' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg03Scoping09.X.mapO

/-- info: 'SvelteStatic.Pkg03Scoping09.X.toListMap' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg03Scoping09.X.toListMap

/-- info: 'SvelteStatic.Pkg03Scoping09.X.validateFlat_clean' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg03Scoping09.X.validateFlat_clean

/-- info: 'SvelteStatic.Pkg03Scoping09.X.checkValue_clean' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg03Scoping09.X.checkValue_clean

/-- info: 'SvelteStatic.Pkg03Scoping09.X.foldlM_clean' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg03Scoping09.X.foldlM_clean

/-- info: 'SvelteStatic.Pkg03Scoping09.X.validate_clean' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg03Scoping09.X.validate_clean

/-- info: 'SvelteStatic.Pkg03Scoping09.X.checkCompileOptions_clean' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg03Scoping09.X.checkCompileOptions_clean

/-- info: 'SvelteStatic.Pkg03Scoping09.X.validateTagName_clean' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg03Scoping09.X.validateTagName_clean

/-- info: 'SvelteStatic.Pkg03Scoping09.X.ite_error' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg03Scoping09.X.ite_error

/-- info: 'SvelteStatic.Pkg03Scoping09.X.readCustomElement_clean' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg03Scoping09.X.readCustomElement_clean

/-- info: 'SvelteStatic.Pkg03Scoping09.X.checkOptionsAttributes_clean' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg03Scoping09.X.checkOptionsAttributes_clean

/-- info: 'SvelteStatic.Pkg03Scoping09.X.checkCustomElementProps_clean' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg03Scoping09.X.checkCustomElementProps_clean

/-- info: 'SvelteStatic.Pkg03Scoping09.X.checkStructure_clean' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg03Scoping09.X.checkStructure_clean

/-- info: 'SvelteStatic.Pkg03Scoping09.X.checkPlacement_clean' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg03Scoping09.X.checkPlacement_clean

/-- info: 'SvelteStatic.Pkg03Scoping09.X.checkAutoClosed_clean' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg03Scoping09.X.checkAutoClosed_clean

/-- info: 'SvelteStatic.Pkg03Scoping09.X.checkElements_clean' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg03Scoping09.X.checkElements_clean

/-- info: 'SvelteStatic.Pkg03Scoping09.X.validateBindTarget_clean' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg03Scoping09.X.validateBindTarget_clean

/-- info: 'SvelteStatic.Pkg03Scoping09.X.checkBindings_clean' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg03Scoping09.X.checkBindings_clean

/-- info: 'SvelteStatic.Pkg03Scoping09.X.renderDiags_clean' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg03Scoping09.X.renderDiags_clean

/-- info: 'SvelteStatic.Pkg03Scoping09.X.debugDiags_clean' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg03Scoping09.X.debugDiags_clean

/-- info: 'SvelteStatic.Pkg03Scoping09.X.checkTags_clean' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg03Scoping09.X.checkTags_clean

/-- info: 'SvelteStatic.Pkg03Scoping09.X.checkRuneUsage_clean' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg03Scoping09.X.checkRuneUsage_clean

/-- info: 'SvelteStatic.Pkg03Scoping09.X.checkCustomRenderer_clean' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg03Scoping09.X.checkCustomRenderer_clean

/-- info: 'SvelteStatic.Pkg03Scoping09.X.checkBidi_clean' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg03Scoping09.X.checkBidi_clean

/-- info: 'SvelteStatic.Pkg03Scoping09.X.ignoreWordCode_clean' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg03Scoping09.X.ignoreWordCode_clean

/-- info: 'SvelteStatic.Pkg03Scoping09.X.wordDiags_clean' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg03Scoping09.X.wordDiags_clean

/-- info: 'SvelteStatic.Pkg03Scoping09.X.checkIgnoreWords_clean' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg03Scoping09.X.checkIgnoreWords_clean

/-- info: 'SvelteStatic.Pkg03Scoping09.X.complexDiags_clean' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg03Scoping09.X.complexDiags_clean

/-- info: 'SvelteStatic.Pkg03Scoping09.X.ruleDiags_clean' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg03Scoping09.X.ruleDiags_clean

/-- info: 'SvelteStatic.Pkg03Scoping09.X.nodesDiags_clean' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg03Scoping09.X.nodesDiags_clean

/-- info: 'SvelteStatic.Pkg03Scoping09.X.nodeDiags_clean' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg03Scoping09.X.nodeDiags_clean

/-- info: 'SvelteStatic.Pkg03Scoping09.sheets_clean' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg03Scoping09.sheets_clean

/-- info: 'SvelteStatic.Pkg03Scoping09.mem_rules' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg03Scoping09.mem_rules

/-- info: 'SvelteStatic.Pkg03Scoping09.unified_ts_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg03Scoping09.unified_ts_iff

/-- info: 'SvelteStatic.Pkg03Scoping09.unified_base_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg03Scoping09.unified_base_iff

/-- info: 'SvelteStatic.Pkg03Scoping09.ts_invalid_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg03Scoping09.ts_invalid_iff

/-- info: 'SvelteStatic.Pkg03Scoping09.ts_invalid_at' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg03Scoping09.ts_invalid_at

/-- info: 'SvelteStatic.Pkg03Scoping09.ts_valid_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg03Scoping09.ts_valid_iff

/-- info: 'SvelteStatic.Pkg03Scoping09.enum_rejected' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg03Scoping09.enum_rejected

/-- info: 'SvelteStatic.Pkg03Scoping09.At.declared' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg03Scoping09.At.declared

/-- info: 'SvelteStatic.Pkg03Scoping09.At.exported' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg03Scoping09.At.exported

/-- info: 'SvelteStatic.Pkg03Scoping09.At.trans' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg03Scoping09.At.trans

/-- info: 'SvelteStatic.Pkg03Scoping09.Occurs.sub' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg03Scoping09.Occurs.sub

/-- info: 'SvelteStatic.Pkg03Scoping09.declare_enum_rejected' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg03Scoping09.declare_enum_rejected

/-- info: 'SvelteStatic.Pkg03Scoping09.decorator_rejected' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg03Scoping09.decorator_rejected

/-- info: 'SvelteStatic.Pkg03Scoping09.accessor_rejected' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg03Scoping09.accessor_rejected

/-- info: 'SvelteStatic.Pkg03Scoping09.parameter_property_rejected' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg03Scoping09.parameter_property_rejected

/-- info: 'SvelteStatic.Pkg03Scoping09.namespace_invalid_iff' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg03Scoping09.namespace_invalid_iff

/-- info: 'SvelteStatic.Pkg03Scoping09.ambient_accepted' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg03Scoping09.ambient_accepted

/-- info: 'SvelteStatic.Pkg03Scoping09.eraseL_map_edit' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg03Scoping09.eraseL_map_edit

/-- info: 'SvelteStatic.Pkg03Scoping09.constructsL_map_edit' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg03Scoping09.constructsL_map_edit

/-- info: 'SvelteStatic.Pkg03Scoping09.erased_edit' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg03Scoping09.erased_edit

/-- info: 'SvelteStatic.Pkg03Scoping09.check_edit' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg03Scoping09.check_edit

/-- info: 'SvelteStatic.Pkg03Scoping09.run_edit' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg03Scoping09.run_edit

/-- info: 'SvelteStatic.Pkg03Scoping09.this_parameter' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg03Scoping09.this_parameter

/-- info: 'SvelteStatic.Pkg03Scoping09.inner_valueNodes' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg03Scoping09.inner_valueNodes

/-- info: 'SvelteStatic.Pkg03Scoping09.ident_value' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg03Scoping09.ident_value

/-- info: 'SvelteStatic.Pkg03Scoping09.class_value' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg03Scoping09.class_value

/-- info: 'SvelteStatic.Pkg03Scoping09.occ_node' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg03Scoping09.occ_node

/-- info: 'SvelteStatic.Pkg03Scoping09.recorded_value' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg03Scoping09.recorded_value

/-- info: 'SvelteStatic.Pkg03Scoping09.group_value' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg03Scoping09.group_value

/-- info: 'SvelteStatic.Pkg03Scoping09.reference_value' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg03Scoping09.reference_value

/-- info: 'SvelteStatic.Pkg03Scoping09.class_reference_value' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg03Scoping09.class_reference_value

/-- info: 'SvelteStatic.Pkg03Scoping09.slotRefs_sound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg03Scoping09.slotRefs_sound

/-- info: 'SvelteStatic.Pkg03Scoping09.store_value' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg03Scoping09.store_value

/-- info: 'SvelteStatic.Pkg03Scoping09.arguments_value' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg03Scoping09.arguments_value

/-- info: 'SvelteStatic.Pkg03Scoping09.late_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg03Scoping09.late_iff

/-- info: 'SvelteStatic.Pkg03Scoping09.global_value' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg03Scoping09.global_value

/-- info: 'SvelteStatic.Pkg03Scoping09.apart_value' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg03Scoping09.apart_value

/-- info: 'SvelteStatic.Pkg03Scoping09.type_position' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg03Scoping09.type_position

/-- info: 'SvelteStatic.Pkg03Scoping09.assignedNamesL_append' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg03Scoping09.assignedNamesL_append

/-- info: 'SvelteStatic.Pkg03Scoping09.target_removed' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg03Scoping09.target_removed

/-- info: 'SvelteStatic.Pkg03Scoping09.assigned_erase' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg03Scoping09.assigned_erase

/-- info: 'SvelteStatic.Pkg03Scoping09.erase_operand' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg03Scoping09.erase_operand

/-- info: 'SvelteStatic.Pkg03Scoping09.assign_operand' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg03Scoping09.assign_operand

/-- info: 'SvelteStatic.Pkg03Scoping09.ts_invalid_tree_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg03Scoping09.ts_invalid_tree_iff

/-- info: 'SvelteStatic.Pkg03Scoping09.codes_stripParens' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg03Scoping09.codes_stripParens

/-- info: 'SvelteStatic.Pkg03Scoping09.codes_checkTags' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg03Scoping09.codes_checkTags

/-- info: 'SvelteStatic.Pkg03Scoping09.mem_rules_codes' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg03Scoping09.mem_rules_codes

/-- info: 'SvelteStatic.Pkg03Scoping09.mem_checkAll_codes' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg03Scoping09.mem_checkAll_codes

/-- info: 'SvelteStatic.Pkg03Scoping09.ofX_ts' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg03Scoping09.ofX_ts

/-- info: 'SvelteStatic.Pkg03Scoping09.mem_unifiedLate_codes' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg03Scoping09.mem_unifiedLate_codes

/-- info: 'SvelteStatic.Pkg03Scoping09.check_es' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg03Scoping09.check_es

/-- info: 'SvelteStatic.Pkg03Scoping09.es_no_ts' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg03Scoping09.es_no_ts

/-- info: 'SvelteStatic.Pkg03Scoping09.bareTargetsL_eq' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg03Scoping09.bareTargetsL_eq

/-- info: 'SvelteStatic.Pkg03Scoping09.operand_eq' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg03Scoping09.operand_eq

/-- info: 'SvelteStatic.Pkg03Scoping09.removed_target' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg03Scoping09.removed_target

/-- info: 'SvelteStatic.Pkg03Scoping09.erase_target' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg03Scoping09.erase_target

/-- info: 'SvelteStatic.Pkg03Scoping09.constructs_operand' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg03Scoping09.constructs_operand

/-- info: 'SvelteStatic.Pkg03Scoping09.constructs_target' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg03Scoping09.constructs_target

/-- info: 'SvelteStatic.Pkg03Scoping09.span_bareTargets' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg03Scoping09.span_bareTargets

/-- info: 'SvelteStatic.Pkg03Scoping09.typesOnly_bareTargets' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg03Scoping09.typesOnly_bareTargets

/-- info: 'SvelteStatic.Pkg03Scoping09.removed_bareTargets' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg03Scoping09.removed_bareTargets

/-- info: 'SvelteStatic.Pkg03Scoping09.isThis_bareTargets' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg03Scoping09.isThis_bareTargets

/-- info: 'SvelteStatic.Pkg03Scoping09.propSpan_bareTargets' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg03Scoping09.propSpan_bareTargets

/-- info: 'SvelteStatic.Pkg03Scoping09.erase_bareTargets' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg03Scoping09.erase_bareTargets

/-- info: 'SvelteStatic.Pkg03Scoping09.constructs_bareTargets' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg03Scoping09.constructs_bareTargets

/-- info: 'SvelteStatic.Pkg03Scoping09.check_targets' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg03Scoping09.check_targets

/-- info: 'SvelteStatic.Pkg03Scoping09.coveredB_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg03Scoping09.coveredB_iff

/-- info: 'SvelteStatic.Pkg03Scoping09.Examples.covered' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg03Scoping09.Examples.covered

/-- info: 'SvelteStatic.Pkg03Scoping09.Examples.enum_occurs' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg03Scoping09.Examples.enum_occurs

/-- info: 'SvelteStatic.Pkg03Scoping09.Examples.modules_statements' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg03Scoping09.Examples.modules_statements

/-- info: 'SvelteStatic.Pkg03Scoping09.declared_accepted' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg03Scoping09.declared_accepted

/-- info: 'SvelteStatic.Pkg03Scoping09.ambient_iff' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg03Scoping09.ambient_iff

/-- info: 'SvelteStatic.Pkg03Scoping09.ambientBody_edit' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg03Scoping09.ambientBody_edit

/-- info: 'SvelteStatic.Pkg03Scoping09.ambientBody_bareTargets' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg03Scoping09.ambientBody_bareTargets
