/-
  Annex D.3 (SvelteStatic): axiom audit of the package 01-source-text-04, in the form of
  sec-annex-d-lean-checking. Each `#guard_msgs` fails the build if a theorem depends on anything
  beyond Lean's standard axioms (`propext`, `Classical.choice`, `Quot.sound`). Every theorem of
  the modules `Pkg01SourceText04*.lean` is listed here, module by module, in file order.
-/

import SvelteStatic.Pkg01SourceText04Command
import SvelteStatic.Pkg01SourceText04Examples

/-- info: 'SvelteStatic.Pkg01SourceText04.kept_append' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg01SourceText04.kept_append

/-- info: 'SvelteStatic.Pkg01SourceText04.kept_nil' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg01SourceText04.kept_nil

/-- info: 'SvelteStatic.Pkg01SourceText04.awaitItems_rest' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg01SourceText04.awaitItems_rest

/-- info: 'SvelteStatic.Pkg01SourceText04.walk_strips' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg01SourceText04.walk_strips

/-- info: 'SvelteStatic.Pkg01SourceText04.walkList_strips' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg01SourceText04.walkList_strips

/-- info: 'SvelteStatic.Pkg01SourceText04.walkDecls_strips' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg01SourceText04.walkDecls_strips

/-- info: 'SvelteStatic.Pkg01SourceText04.analyze_strips' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg01SourceText04.analyze_strips

/-- info: 'SvelteStatic.Pkg01SourceText04.filterMap_strips' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg01SourceText04.filterMap_strips

/-- info: 'SvelteStatic.Pkg01SourceText04.refs_strips' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg01SourceText04.refs_strips

/-- info: 'SvelteStatic.Pkg01SourceText04.decls_strips' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg01SourceText04.decls_strips

/-- info: 'SvelteStatic.Pkg01SourceText04.resolveIn_strips' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg01SourceText04.resolveIn_strips

/-- info: 'SvelteStatic.Pkg01SourceText04.resolved_strips' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg01SourceText04.resolved_strips

/-- info: 'SvelteStatic.Pkg01SourceText04.stripL_nil' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg01SourceText04.stripL_nil

/-- info: 'SvelteStatic.Pkg01SourceText04.isEmpty_strips' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg01SourceText04.isEmpty_strips

/-- info: 'SvelteStatic.Pkg01SourceText04.calleeRune_strips' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg01SourceText04.calleeRune_strips

/-- info: 'SvelteStatic.Pkg01SourceText04.calleeName_strips' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg01SourceText04.calleeName_strips

/-- info: 'SvelteStatic.Pkg01SourceText04.runeCall_strips' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg01SourceText04.runeCall_strips

/-- info: 'SvelteStatic.Pkg01SourceText04.initRune_strips' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg01SourceText04.initRune_strips

/-- info: 'SvelteStatic.Pkg01SourceText04.declRune_strips' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg01SourceText04.declRune_strips

/-- info: 'SvelteStatic.Pkg01SourceText04.shape_strips' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg01SourceText04.shape_strips

/-- info: 'SvelteStatic.Pkg01SourceText04.nonProxyable_ident' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg01SourceText04.nonProxyable_ident

/-- info: 'SvelteStatic.Pkg01SourceText04.nonProxyable_strips' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg01SourceText04.nonProxyable_strips

/-- info: 'SvelteStatic.Pkg01SourceText04.referenceable_strips' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg01SourceText04.referenceable_strips

/-- info: 'SvelteStatic.Pkg01SourceText04.inRuneArg_strips' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg01SourceText04.inRuneArg_strips

/-- info: 'SvelteStatic.Pkg01SourceText04.refWarns_strips' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg01SourceText04.refWarns_strips

/-- info: 'SvelteStatic.Pkg01SourceText04.isThis_strips' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg01SourceText04.isThis_strips

/-- info: 'SvelteStatic.Pkg01SourceText04.thisMemberName_strips' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg01SourceText04.thisMemberName_strips

/-- info: 'SvelteStatic.Pkg01SourceText04.stateCall_strips' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg01SourceText04.stateCall_strips

/-- info: 'SvelteStatic.Pkg01SourceText04.thisTargets_strips' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg01SourceText04.thisTargets_strips

/-- info: 'SvelteStatic.Pkg01SourceText04.thisTargetsL_strips' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg01SourceText04.thisTargetsL_strips

/-- info: 'SvelteStatic.Pkg01SourceText04.bodyStateFields_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg01SourceText04.bodyStateFields_eq

/-- info: 'SvelteStatic.Pkg01SourceText04.fieldOf_strips' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg01SourceText04.fieldOf_strips

/-- info: 'SvelteStatic.Pkg01SourceText04.bodyStateFields_strips' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg01SourceText04.bodyStateFields_strips

/-- info: 'SvelteStatic.Pkg01SourceText04.constructorBody_eq' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg01SourceText04.constructorBody_eq

/-- info: 'SvelteStatic.Pkg01SourceText04.ctorOf_strips' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg01SourceText04.ctorOf_strips

/-- info: 'SvelteStatic.Pkg01SourceText04.constructorParams_strips' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg01SourceText04.constructorParams_strips

/-- info: 'SvelteStatic.Pkg01SourceText04.constructorBody_strips' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg01SourceText04.constructorBody_strips

/-- info: 'SvelteStatic.Pkg01SourceText04.ctorStateField_strips' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg01SourceText04.ctorStateField_strips

/-- info: 'SvelteStatic.Pkg01SourceText04.ctorStateFields_strips' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg01SourceText04.ctorStateFields_strips

/-- info: 'SvelteStatic.Pkg01SourceText04.scanMembers_strips' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg01SourceText04.scanMembers_strips

/-- info: 'SvelteStatic.Pkg01SourceText04.literalField_strips' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg01SourceText04.literalField_strips

/-- info: 'SvelteStatic.Pkg01SourceText04.any_congr' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg01SourceText04.any_congr

/-- info: 'SvelteStatic.Pkg01SourceText04.invalidAssignment_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg01SourceText04.invalidAssignment_eq

/-- info: 'SvelteStatic.Pkg01SourceText04.stateFields_strips' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg01SourceText04.stateFields_strips

/-- info: 'SvelteStatic.Pkg01SourceText04.classDiags_strips' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg01SourceText04.classDiags_strips

/-- info: 'SvelteStatic.Pkg01SourceText04.here_strips' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg01SourceText04.here_strips

/-- info: 'SvelteStatic.Pkg01SourceText04.nodeParent_strips' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg01SourceText04.nodeParent_strips

/-- info: 'SvelteStatic.Pkg01SourceText04.stmtParent_strips' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg01SourceText04.stmtParent_strips

/-- info: 'SvelteStatic.Pkg01SourceText04.ctorStmt_strips' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg01SourceText04.ctorStmt_strips

/-- info: 'SvelteStatic.Pkg01SourceText04.isCtorFn_strips' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg01SourceText04.isCtorFn_strips

/-- info: 'SvelteStatic.Pkg01SourceText04.propsOf_strips' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg01SourceText04.propsOf_strips

/-- info: 'SvelteStatic.Pkg01SourceText04.valueOf_strips' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg01SourceText04.valueOf_strips

/-- info: 'SvelteStatic.Pkg01SourceText04.defaultInit_strips' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg01SourceText04.defaultInit_strips

/-- info: 'SvelteStatic.Pkg01SourceText04.thisMember_eq' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg01SourceText04.thisMember_eq

/-- info: 'SvelteStatic.Pkg01SourceText04.thisMember_strips' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg01SourceText04.thisMember_strips

/-- info: 'SvelteStatic.Pkg01SourceText04.validKey_strips' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg01SourceText04.validKey_strips

/-- info: 'SvelteStatic.Pkg01SourceText04.targetOf_strips' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg01SourceText04.targetOf_strips

/-- info: 'SvelteStatic.Pkg01SourceText04.spread_strips' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg01SourceText04.spread_strips

/-- info: 'SvelteStatic.Pkg01SourceText04.sw_strips' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg01SourceText04.sw_strips

/-- info: 'SvelteStatic.Pkg01SourceText04.swList_strips' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg01SourceText04.swList_strips

/-- info: 'SvelteStatic.Pkg01SourceText04.swStmts_strips' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg01SourceText04.swStmts_strips

/-- info: 'SvelteStatic.Pkg01SourceText04.swDecls_strips' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg01SourceText04.swDecls_strips

/-- info: 'SvelteStatic.Pkg01SourceText04.siteRefs_strips' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg01SourceText04.siteRefs_strips

/-- info: 'SvelteStatic.Pkg01SourceText04.propsCall_ident' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg01SourceText04.propsCall_ident

/-- info: 'SvelteStatic.Pkg01SourceText04.propsCall_strips' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg01SourceText04.propsCall_strips

/-- info: 'SvelteStatic.Pkg01SourceText04.placement_strips' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg01SourceText04.placement_strips

/-- info: 'SvelteStatic.Pkg01SourceText04.callCodes_strips' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg01SourceText04.callCodes_strips

/-- info: 'SvelteStatic.Pkg01SourceText04.keypath_strips' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg01SourceText04.keypath_strips

/-- info: 'SvelteStatic.Pkg01SourceText04.runeDiags_strip' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg01SourceText04.runeDiags_strip

/-- info: 'SvelteStatic.Pkg01SourceText04.children_strips' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg01SourceText04.children_strips

/-- info: 'SvelteStatic.Pkg01SourceText04.nodes_strips' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg01SourceText04.nodes_strips

/-- info: 'SvelteStatic.Pkg01SourceText04.nodesL_strips' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg01SourceText04.nodesL_strips

/-- info: 'SvelteStatic.Pkg01SourceText04.traceCall_strips' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg01SourceText04.traceCall_strips

/-- info: 'SvelteStatic.Pkg01SourceText04.traceGen_strip' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg01SourceText04.traceGen_strip

/-- info: 'SvelteStatic.Pkg01SourceText04.targetKey_strips' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg01SourceText04.targetKey_strips

/-- info: 'SvelteStatic.Pkg01SourceText04.newStmt_strips' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg01SourceText04.newStmt_strips

/-- info: 'SvelteStatic.Pkg01SourceText04.importSource_strips' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg01SourceText04.importSource_strips

/-- info: 'SvelteStatic.Pkg01SourceText04.importDiags_strips' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg01SourceText04.importDiags_strips

/-- info: 'SvelteStatic.Pkg01SourceText04.creation_strip' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg01SourceText04.creation_strip

/-- info: 'SvelteStatic.Pkg01SourceText04.targetIdents_strips' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg01SourceText04.targetIdents_strips

/-- info: 'SvelteStatic.Pkg01SourceText04.targetIdentsL_strips' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg01SourceText04.targetIdentsL_strips

/-- info: 'SvelteStatic.Pkg01SourceText04.const_strip' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg01SourceText04.const_strip

/-- info: 'SvelteStatic.Pkg01SourceText04.map_any' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg01SourceText04.map_any

/-- info: 'SvelteStatic.Pkg01SourceText04.flatMap_strips' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg01SourceText04.flatMap_strips

/-- info: 'SvelteStatic.Pkg01SourceText04.moduleDiags_strip' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg01SourceText04.moduleDiags_strip

/-- info: 'SvelteStatic.Pkg01SourceText04.laterDups_strips' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg01SourceText04.laterDups_strips

/-- info: 'SvelteStatic.Pkg01SourceText04.scopeDiags_strip' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg01SourceText04.scopeDiags_strip

/-- info: 'SvelteStatic.Pkg01SourceText04.isFunc_strips' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg01SourceText04.isFunc_strips

/-- info: 'SvelteStatic.Pkg01SourceText04.awaitIn_strips' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg01SourceText04.awaitIn_strips

/-- info: 'SvelteStatic.Pkg01SourceText04.derivedFree_strips' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg01SourceText04.derivedFree_strips

/-- info: 'SvelteStatic.Pkg01SourceText04.derivedAwait_strip' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg01SourceText04.derivedAwait_strip

/-- info: 'SvelteStatic.Pkg01SourceText04.checkModuleFull_strip' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg01SourceText04.checkModuleFull_strip

/-- info: 'SvelteStatic.Pkg01SourceText04.exportsDeclared_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg01SourceText04.exportsDeclared_iff

/-- info: 'SvelteStatic.Pkg01SourceText04.early_checked' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg01SourceText04.early_checked

/-- info: 'SvelteStatic.Pkg01SourceText04.parse_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg01SourceText04.parse_iff

/-- info: 'SvelteStatic.Pkg01SourceText04.undeclared_export' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg01SourceText04.undeclared_export

/-- info: 'SvelteStatic.Pkg01SourceText04.ts_never' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg01SourceText04.ts_never

/-- info: 'SvelteStatic.Pkg01SourceText04.validate_congr' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg01SourceText04.validate_congr

/-- info: 'SvelteStatic.Pkg01SourceText04.early_congr' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg01SourceText04.early_congr

/-- info: 'SvelteStatic.Pkg01SourceText04.runes_option' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg01SourceText04.runes_option

/-- info: 'SvelteStatic.Pkg01SourceText04.component_options' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg01SourceText04.component_options

/-- info: 'SvelteStatic.Pkg01SourceText04.reported_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg01SourceText04.reported_iff

/-- info: 'SvelteStatic.Pkg01SourceText04.reported_ofE' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg01SourceText04.reported_ofE

/-- info: 'SvelteStatic.Pkg01SourceText04.mem_ite' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg01SourceText04.mem_ite

/-- info: 'SvelteStatic.Pkg01SourceText04.callCodes_error' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg01SourceText04.callCodes_error

/-- info: 'SvelteStatic.Pkg01SourceText04.keypath_error' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg01SourceText04.keypath_error

/-- info: 'SvelteStatic.Pkg01SourceText04.rune_names' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg01SourceText04.rune_names

/-- info: 'SvelteStatic.Pkg01SourceText04.global_reference_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg01SourceText04.global_reference_iff

/-- info: 'SvelteStatic.Pkg01SourceText04.not_rune_ref' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg01SourceText04.not_rune_ref

/-- info: 'SvelteStatic.Pkg01SourceText04.store_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg01SourceText04.store_iff

/-- info: 'SvelteStatic.Pkg01SourceText04.dollar_global' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg01SourceText04.dollar_global

/-- info: 'SvelteStatic.Pkg01SourceText04.relabel_import' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg01SourceText04.relabel_import

/-- info: 'SvelteStatic.Pkg01SourceText04.mem_roots' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg01SourceText04.mem_roots

/-- info: 'SvelteStatic.Pkg01SourceText04.internal_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg01SourceText04.internal_iff

/-- info: 'SvelteStatic.Pkg01SourceText04.hooks_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg01SourceText04.hooks_iff

/-- info: 'SvelteStatic.Pkg01SourceText04.mem_exports' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg01SourceText04.mem_exports

/-- info: 'SvelteStatic.Pkg01SourceText04.calleeRune_cases' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg01SourceText04.calleeRune_cases

/-- info: 'SvelteStatic.Pkg01SourceText04.initRune_some' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg01SourceText04.initRune_some

/-- info: 'SvelteStatic.Pkg01SourceText04.derivedCall_iff' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg01SourceText04.derivedCall_iff

/-- info: 'SvelteStatic.Pkg01SourceText04.stateCall_iff' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg01SourceText04.stateCall_iff

/-- info: 'SvelteStatic.Pkg01SourceText04.outer_scope' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg01SourceText04.outer_scope

/-- info: 'SvelteStatic.Pkg01SourceText04.find_top' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg01SourceText04.find_top

/-- info: 'SvelteStatic.Pkg01SourceText04.assigned_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg01SourceText04.assigned_iff

/-- info: 'SvelteStatic.Pkg01SourceText04.exportDiag_derived' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg01SourceText04.exportDiag_derived

/-- info: 'SvelteStatic.Pkg01SourceText04.exportDiag_state' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg01SourceText04.exportDiag_state

/-- info: 'SvelteStatic.Pkg01SourceText04.not_nameError' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg01SourceText04.not_nameError

/-- info: 'SvelteStatic.Pkg01SourceText04.export_not_importDiags' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg01SourceText04.export_not_importDiags

/-- info: 'SvelteStatic.Pkg01SourceText04.export_not_dollar' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg01SourceText04.export_not_dollar

/-- info: 'SvelteStatic.Pkg01SourceText04.export_not_perf' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg01SourceText04.export_not_perf

/-- info: 'SvelteStatic.Pkg01SourceText04.export_not_class' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg01SourceText04.export_not_class

/-- info: 'SvelteStatic.Pkg01SourceText04.mem_moduleDiags_export' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg01SourceText04.mem_moduleDiags_export

/-- info: 'SvelteStatic.Pkg01SourceText04.mem_input_exports' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg01SourceText04.mem_input_exports

/-- info: 'SvelteStatic.Pkg01SourceText04.derived_export_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg01SourceText04.derived_export_iff

/-- info: 'SvelteStatic.Pkg01SourceText04.resolved_mem' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg01SourceText04.resolved_mem

/-- info: 'SvelteStatic.Pkg01SourceText04.reassigned_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg01SourceText04.reassigned_iff

/-- info: 'SvelteStatic.Pkg01SourceText04.topBinding_mem' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg01SourceText04.topBinding_mem

/-- info: 'SvelteStatic.Pkg01SourceText04.state_export_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg01SourceText04.state_export_iff

/-- info: 'SvelteStatic.Pkg01SourceText04.exportDiag_none' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg01SourceText04.exportDiag_none

/-- info: 'SvelteStatic.Pkg01SourceText04.moduleDiags_exports' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg01SourceText04.moduleDiags_exports

/-- info: 'SvelteStatic.Pkg01SourceText04.check_exports' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg01SourceText04.check_exports

/-- info: 'SvelteStatic.Pkg01SourceText04.within_roots' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg01SourceText04.within_roots

/-- info: 'SvelteStatic.Pkg01SourceText04.export_neutral' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg01SourceText04.export_neutral

/-- info: 'SvelteStatic.Pkg01SourceText04.state_export_ok' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg01SourceText04.state_export_ok

/-- info: 'SvelteStatic.Pkg01SourceText04.property_not_reassigned' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg01SourceText04.property_not_reassigned

/-- info: 'SvelteStatic.Pkg01SourceText04.default_export_neutral' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg01SourceText04.default_export_neutral

/-- info: 'SvelteStatic.Pkg01SourceText04.relabel_strip' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg01SourceText04.relabel_strip

/-- info: 'SvelteStatic.Pkg01SourceText04.relabelL_strip' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg01SourceText04.relabelL_strip

/-- info: 'SvelteStatic.Pkg01SourceText04.boundIds_strip' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg01SourceText04.boundIds_strip

/-- info: 'SvelteStatic.Pkg01SourceText04.boundIdsL_strip' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg01SourceText04.boundIdsL_strip

/-- info: 'SvelteStatic.Pkg01SourceText04.strip_exports' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg01SourceText04.strip_exports

/-- info: 'SvelteStatic.Pkg01SourceText04.strip_tree' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg01SourceText04.strip_tree

/-- info: 'SvelteStatic.Pkg01SourceText04.strip_roots' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg01SourceText04.strip_roots

/-- info: 'SvelteStatic.Pkg01SourceText04.await_accepted' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg01SourceText04.await_accepted

/-- info: 'SvelteStatic.Pkg01SourceText04.await_error_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg01SourceText04.await_error_iff

/-- info: 'SvelteStatic.Pkg01SourceText04.relabel_idem' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg01SourceText04.relabel_idem

/-- info: 'SvelteStatic.Pkg01SourceText04.relabelL_idem' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg01SourceText04.relabelL_idem

/-- info: 'SvelteStatic.Pkg01SourceText04.boundIds_relabel' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg01SourceText04.boundIds_relabel

/-- info: 'SvelteStatic.Pkg01SourceText04.boundIdsL_relabel' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg01SourceText04.boundIdsL_relabel

/-- info: 'SvelteStatic.Pkg01SourceText04.unlabel_exports' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg01SourceText04.unlabel_exports

/-- info: 'SvelteStatic.Pkg01SourceText04.label_ordinary' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg01SourceText04.label_ordinary

/-- info: 'SvelteStatic.Pkg01SourceText04.refsApart_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg01SourceText04.refsApart_iff

/-- info: 'SvelteStatic.Pkg01SourceText04.badExport_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg01SourceText04.badExport_iff

/-- info: 'SvelteStatic.Pkg01SourceText04.Examples.options' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg01SourceText04.Examples.options

/-- info: 'SvelteStatic.Pkg01SourceText04.Examples.undeclared' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg01SourceText04.Examples.undeclared

/-- info: 'SvelteStatic.Pkg01SourceText04.Examples.wellFormed' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg01SourceText04.Examples.wellFormed

/-- info: 'SvelteStatic.Pkg01SourceText04.Examples.refs_apart' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg01SourceText04.Examples.refs_apart

/-- info: 'SvelteStatic.Pkg01SourceText04.Examples.decls_apart' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg01SourceText04.Examples.decls_apart

/-- info: 'SvelteStatic.Pkg01SourceText04.Examples.has_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg01SourceText04.Examples.has_iff

/-- info: 'SvelteStatic.Pkg01SourceText04.Examples.value_ok' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg01SourceText04.Examples.value_ok
