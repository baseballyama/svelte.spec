/-
  Annex D.3 (SvelteStatic): axiom audit of the package 01-source-text-01, in the form of
  sec-annex-d-lean-checking. Each `#guard_msgs` fails the build if a theorem depends on anything
  beyond Lean's standard axioms (`propext`, `Classical.choice`, `Quot.sound`). Every theorem of
  the modules `Pkg01SourceText01*.lean` is listed here, module by module, in file order.
-/

import SvelteStatic.Pkg01SourceText01Examples

/-- info: 'SvelteStatic.Pkg01SourceText01.declKids_lt' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg01SourceText01.declKids_lt

/-- info: 'SvelteStatic.Pkg01SourceText01.kids_lt' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg01SourceText01.kids_lt

/-- info: 'SvelteStatic.Pkg01SourceText01.legal_node' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg01SourceText01.legal_node

/-- info: 'SvelteStatic.Pkg01SourceText01.legal_kid' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg01SourceText01.legal_kid

/-- info: 'SvelteStatic.Pkg01SourceText01.mem_walkList' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg01SourceText01.mem_walkList

/-- info: 'SvelteStatic.Pkg01SourceText01.mem_walkDecls' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg01SourceText01.mem_walkDecls

/-- info: 'SvelteStatic.Pkg01SourceText01.items_nil' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg01SourceText01.items_nil

/-- info: 'SvelteStatic.Pkg01SourceText01.items_cons' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg01SourceText01.items_cons

/-- info: 'SvelteStatic.Pkg01SourceText01.items_append' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg01SourceText01.items_append

/-- info: 'SvelteStatic.Pkg01SourceText01.visits_append' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteStatic.Pkg01SourceText01.visits_append

/-- info: 'SvelteStatic.Pkg01SourceText01.visits_cons' does not depend on any axioms -/
#guard_msgs in #print axioms SvelteStatic.Pkg01SourceText01.visits_cons

/-- info: 'SvelteStatic.Pkg01SourceText01.visits_nil' does not depend on any axioms -/
#guard_msgs in #print axioms SvelteStatic.Pkg01SourceText01.visits_nil

/-- info: 'SvelteStatic.Pkg01SourceText01.walk_split' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg01SourceText01.walk_split

/-- info: 'SvelteStatic.Pkg01SourceText01.into_plain' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg01SourceText01.into_plain

/-- info: 'SvelteStatic.Pkg01SourceText01.into_push' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg01SourceText01.into_push

/-- info: 'SvelteStatic.Pkg01SourceText01.fnParams_chain' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg01SourceText01.fnParams_chain

/-- info: 'SvelteStatic.Pkg01SourceText01.into_params' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg01SourceText01.into_params

/-- info: 'SvelteStatic.Pkg01SourceText01.into_body' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg01SourceText01.into_body

/-- info: 'SvelteStatic.Pkg01SourceText01.match_nil' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg01SourceText01.match_nil

/-- info: 'SvelteStatic.Pkg01SourceText01.match_append' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg01SourceText01.match_append

/-- info: 'SvelteStatic.Pkg01SourceText01.match_cons' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg01SourceText01.match_cons

/-- info: 'SvelteStatic.Pkg01SourceText01.match_visits' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg01SourceText01.match_visits

/-- info: 'SvelteStatic.Pkg01SourceText01.match_flat' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg01SourceText01.match_flat

/-- info: 'SvelteStatic.Pkg01SourceText01.match_evals' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg01SourceText01.match_evals

/-- info: 'SvelteStatic.Pkg01SourceText01.match_binds' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg01SourceText01.match_binds

/-- info: 'SvelteStatic.Pkg01SourceText01.steps_match' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg01SourceText01.steps_match

/-- info: 'SvelteStatic.Pkg01SourceText01.awaitItems_mem' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteStatic.Pkg01SourceText01.awaitItems_mem

/-- info: 'SvelteStatic.Pkg01SourceText01.fnNameItems_decl' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg01SourceText01.fnNameItems_decl

/-- info: 'SvelteStatic.Pkg01SourceText01.own_occ' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg01SourceText01.own_occ

/-- info: 'SvelteStatic.Pkg01SourceText01.occ_recorded' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg01SourceText01.occ_recorded

/-- info: 'SvelteStatic.Pkg01SourceText01.recorded_occ' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg01SourceText01.recorded_occ

/-- info: 'SvelteStatic.Pkg01SourceText01.within_iff' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteStatic.Pkg01SourceText01.within_iff

/-- info: 'SvelteStatic.Pkg01SourceText01.within_trans' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg01SourceText01.within_trans

/-- info: 'SvelteStatic.Pkg01SourceText01.within_self' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg01SourceText01.within_self

/-- info: 'SvelteStatic.Pkg01SourceText01.spot_of_occ' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteStatic.Pkg01SourceText01.spot_of_occ

/-- info: 'SvelteStatic.Pkg01SourceText01.own_await' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg01SourceText01.own_await

/-- info: 'SvelteStatic.Pkg01SourceText01.own_spot' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg01SourceText01.own_spot

/-- info: 'SvelteStatic.Pkg01SourceText01.spot_in' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg01SourceText01.spot_in

/-- info: 'SvelteStatic.Pkg01SourceText01.no_await' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg01SourceText01.no_await

/-- info: 'SvelteStatic.Pkg01SourceText01.mem_evals' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg01SourceText01.mem_evals

/-- info: 'SvelteStatic.Pkg01SourceText01.mem_binds' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg01SourceText01.mem_binds

/-- info: 'SvelteStatic.Pkg01SourceText01.child_kid' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg01SourceText01.child_kid

/-- info: 'SvelteStatic.Pkg01SourceText01.kid_child' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg01SourceText01.kid_child

/-- info: 'SvelteStatic.Pkg01SourceText01.recorded_await' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg01SourceText01.recorded_await

/-- info: 'SvelteStatic.Pkg01SourceText01.await_recorded' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg01SourceText01.await_recorded

/-- info: 'SvelteStatic.Pkg01SourceText01.awaitK_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg01SourceText01.awaitK_iff

/-- info: 'SvelteStatic.Pkg01SourceText01.stripL_eq' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteStatic.Pkg01SourceText01.stripL_eq

/-- info: 'SvelteStatic.Pkg01SourceText01.kept_append' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteStatic.Pkg01SourceText01.kept_append

/-- info: 'SvelteStatic.Pkg01SourceText01.sigs_append' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteStatic.Pkg01SourceText01.sigs_append

/-- info: 'SvelteStatic.Pkg01SourceText01.kept_nil' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteStatic.Pkg01SourceText01.kept_nil

/-- info: 'SvelteStatic.Pkg01SourceText01.sigs_nil' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteStatic.Pkg01SourceText01.sigs_nil

/-- info: 'SvelteStatic.Pkg01SourceText01.inv_fns' does not depend on any axioms -/
#guard_msgs in #print axioms SvelteStatic.Pkg01SourceText01.inv_fns

/-- info: 'SvelteStatic.Pkg01SourceText01.inv_enter' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteStatic.Pkg01SourceText01.inv_enter

/-- info: 'SvelteStatic.Pkg01SourceText01.tracked_strip' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg01SourceText01.tracked_strip

/-- info: 'SvelteStatic.Pkg01SourceText01.classExpr_strip' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteStatic.Pkg01SourceText01.classExpr_strip

/-- info: 'SvelteStatic.Pkg01SourceText01.bindable_ident' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg01SourceText01.bindable_ident

/-- info: 'SvelteStatic.Pkg01SourceText01.bindable_strip' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg01SourceText01.bindable_strip

/-- info: 'SvelteStatic.Pkg01SourceText01.propsInit_ident' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg01SourceText01.propsInit_ident

/-- info: 'SvelteStatic.Pkg01SourceText01.propsInit_strip' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg01SourceText01.propsInit_strip

/-- info: 'SvelteStatic.Pkg01SourceText01.awaitItems_kept' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg01SourceText01.awaitItems_kept

/-- info: 'SvelteStatic.Pkg01SourceText01.fnName_kept' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteStatic.Pkg01SourceText01.fnName_kept

/-- info: 'SvelteStatic.Pkg01SourceText01.import_kept' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteStatic.Pkg01SourceText01.import_kept

/-- info: 'SvelteStatic.Pkg01SourceText01.walkDecls_other' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg01SourceText01.walkDecls_other

/-- info: 'SvelteStatic.Pkg01SourceText01.kept_enter' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg01SourceText01.kept_enter

/-- info: 'SvelteStatic.Pkg01SourceText01.walk_strip' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg01SourceText01.walk_strip

/-- info: 'SvelteStatic.Pkg01SourceText01.walkList_strip' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg01SourceText01.walkList_strip

/-- info: 'SvelteStatic.Pkg01SourceText01.walkDecls_strip' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg01SourceText01.walkDecls_strip

/-- info: 'SvelteStatic.Pkg01SourceText01.filterMap_kept' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg01SourceText01.filterMap_kept

/-- info: 'SvelteStatic.Pkg01SourceText01.refs_sigs' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg01SourceText01.refs_sigs

/-- info: 'SvelteStatic.Pkg01SourceText01.decls_sigs' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg01SourceText01.decls_sigs

/-- info: 'SvelteStatic.Pkg01SourceText01.resolveIn_key' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg01SourceText01.resolveIn_key

/-- info: 'SvelteStatic.Pkg01SourceText01.SameNames.resolve' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg01SourceText01.SameNames.resolve

/-- info: 'SvelteStatic.Pkg01SourceText01.SameNames.references' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg01SourceText01.SameNames.references

/-- info: 'SvelteStatic.Pkg01SourceText01.SameNames.classNames' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg01SourceText01.SameNames.classNames

/-- info: 'SvelteStatic.Pkg01SourceText01.strip_same' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg01SourceText01.strip_same

/-- info: 'SvelteStatic.Pkg01SourceText01.fragAwait_sigs' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg01SourceText01.fragAwait_sigs

/-- info: 'SvelteStatic.Pkg01SourceText01.strip_forAwait' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg01SourceText01.strip_forAwait

/-- info: 'SvelteStatic.Pkg01SourceText01.strip_inFn' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg01SourceText01.strip_inFn

/-- info: 'SvelteStatic.Pkg01SourceText01.fragDecls_congr' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg01SourceText01.fragDecls_congr

/-- info: 'SvelteStatic.Pkg01SourceText01.letBindings_congr' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteStatic.Pkg01SourceText01.letBindings_congr

/-- info: 'SvelteStatic.Pkg01SourceText01.plainFrame_congr' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg01SourceText01.plainFrame_congr

/-- info: 'SvelteStatic.Pkg01SourceText01.eachFrame_congr' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg01SourceText01.eachFrame_congr

/-- info: 'SvelteStatic.Pkg01SourceText01.snippetFrame_congr' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg01SourceText01.snippetFrame_congr

/-- info: 'SvelteStatic.Pkg01SourceText01.awaitFrame_congr' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg01SourceText01.awaitFrame_congr

/-- info: 'SvelteStatic.Pkg01SourceText01.instanceFrame_congr' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg01SourceText01.instanceFrame_congr

/-- info: 'SvelteStatic.Pkg01SourceText01.visitNode_congr' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg01SourceText01.visitNode_congr

/-- info: 'SvelteStatic.Pkg01SourceText01.visitNodes_congr' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg01SourceText01.visitNodes_congr

/-- info: 'SvelteStatic.Pkg01SourceText01.visitElement_congr' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg01SourceText01.visitElement_congr

/-- info: 'SvelteStatic.Pkg01SourceText01.visitIf_congr' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg01SourceText01.visitIf_congr

/-- info: 'SvelteStatic.Pkg01SourceText01.visitBranches_congr' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg01SourceText01.visitBranches_congr

/-- info: 'SvelteStatic.Pkg01SourceText01.visitBranch_congr' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg01SourceText01.visitBranch_congr

/-- info: 'SvelteStatic.Pkg01SourceText01.visitElse_congr' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg01SourceText01.visitElse_congr

/-- info: 'SvelteStatic.Pkg01SourceText01.visitEach_congr' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg01SourceText01.visitEach_congr

/-- info: 'SvelteStatic.Pkg01SourceText01.visitEachElse_congr' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg01SourceText01.visitEachElse_congr

/-- info: 'SvelteStatic.Pkg01SourceText01.visitAwait_congr' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg01SourceText01.visitAwait_congr

/-- info: 'SvelteStatic.Pkg01SourceText01.visitPending_congr' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg01SourceText01.visitPending_congr

/-- info: 'SvelteStatic.Pkg01SourceText01.visitClause_congr' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg01SourceText01.visitClause_congr

/-- info: 'SvelteStatic.Pkg01SourceText01.visitKey_congr' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg01SourceText01.visitKey_congr

/-- info: 'SvelteStatic.Pkg01SourceText01.visitSnippet_congr' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg01SourceText01.visitSnippet_congr

/-- info: 'SvelteStatic.Pkg01SourceText01.fragVisits_congr' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg01SourceText01.fragVisits_congr

/-- info: 'SvelteStatic.Pkg01SourceText01.nodeFrags_congr' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg01SourceText01.nodeFrags_congr

/-- info: 'SvelteStatic.Pkg01SourceText01.fragOccs_congr' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg01SourceText01.fragOccs_congr

/-- info: 'SvelteStatic.Pkg01SourceText01.effectiveRunes_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg01SourceText01.effectiveRunes_eq

/-- info: 'SvelteStatic.Pkg01SourceText01.runesAttribute_some' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg01SourceText01.runesAttribute_some

/-- info: 'SvelteStatic.Pkg01SourceText01.runesAttribute_none' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg01SourceText01.runesAttribute_none

/-- info: 'SvelteStatic.Pkg01SourceText01.runesAttribute_value' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg01SourceText01.runesAttribute_value

/-- info: 'SvelteStatic.Pkg01SourceText01.componentMode_option' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg01SourceText01.componentMode_option

/-- info: 'SvelteStatic.Pkg01SourceText01.element_wins' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg01SourceText01.element_wins

/-- info: 'SvelteStatic.Pkg01SourceText01.function_not_called' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg01SourceText01.function_not_called

/-- info: 'SvelteStatic.Pkg01SourceText01.function_called' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg01SourceText01.function_called

/-- info: 'SvelteStatic.Pkg01SourceText01.value_decides' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg01SourceText01.value_decides

/-- info: 'SvelteStatic.Pkg01SourceText01.Ready.legal' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg01SourceText01.Ready.legal

/-- info: 'SvelteStatic.Pkg01SourceText01.Ready.frag' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg01SourceText01.Ready.frag

/-- info: 'SvelteStatic.Pkg01SourceText01.Ready.script' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg01SourceText01.Ready.script

/-- info: 'SvelteStatic.Pkg01SourceText01.groupFor_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg01SourceText01.groupFor_eq

/-- info: 'SvelteStatic.Pkg01SourceText01.derived_fragment?' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg01SourceText01.derived_fragment?

/-- info: 'SvelteStatic.Pkg01SourceText01.uSyn_references' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg01SourceText01.uSyn_references

/-- info: 'SvelteStatic.Pkg01SourceText01.uSyn_topLevelAwait' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg01SourceText01.uSyn_topLevelAwait

/-- info: 'SvelteStatic.Pkg01SourceText01.uSyn_shape' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg01SourceText01.uSyn_shape

/-- info: 'SvelteStatic.Pkg01SourceText01.uSt_classNames' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg01SourceText01.uSt_classNames

/-- info: 'SvelteStatic.Pkg01SourceText01.classNames_covered' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg01SourceText01.classNames_covered

/-- info: 'SvelteStatic.Pkg01SourceText01.mem_analyze' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg01SourceText01.mem_analyze

/-- info: 'SvelteStatic.Pkg01SourceText01.root_in' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg01SourceText01.root_in

/-- info: 'SvelteStatic.Pkg01SourceText01.free_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg01SourceText01.free_iff

/-- info: 'SvelteStatic.Pkg01SourceText01.isFreeIn_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg01SourceText01.isFreeIn_eq

/-- info: 'SvelteStatic.Pkg01SourceText01.ctx_in' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg01SourceText01.ctx_in

/-- info: 'SvelteStatic.Pkg01SourceText01.readOk_covered' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg01SourceText01.readOk_covered

/-- info: 'SvelteStatic.Pkg01SourceText01.readOk_empty' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg01SourceText01.readOk_empty

/-- info: 'SvelteStatic.Pkg01SourceText01.groupAt_mem' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteStatic.Pkg01SourceText01.groupAt_mem

/-- info: 'SvelteStatic.Pkg01SourceText01.topLevelAwait_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg01SourceText01.topLevelAwait_iff

/-- info: 'SvelteStatic.Pkg01SourceText01.references_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg01SourceText01.references_iff

/-- info: 'SvelteStatic.Pkg01SourceText01.classNames_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg01SourceText01.classNames_iff

/-- info: 'SvelteStatic.Pkg01SourceText01.isStoreCandidate_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg01SourceText01.isStoreCandidate_iff

/-- info: 'SvelteStatic.Pkg01SourceText01.isFreeRune_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg01SourceText01.isFreeRune_iff

/-- info: 'SvelteStatic.Pkg01SourceText01.nameRefs_env' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg01SourceText01.nameRefs_env

/-- info: 'SvelteStatic.Pkg01SourceText01.baseNames_dollar' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg01SourceText01.baseNames_dollar

/-- info: 'SvelteStatic.Pkg01SourceText01.baseNames_single' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg01SourceText01.baseNames_single

/-- info: 'SvelteStatic.Pkg01SourceText01.mem_refOccs' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg01SourceText01.mem_refOccs

/-- info: 'SvelteStatic.Pkg01SourceText01.mem_classRefOccs' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg01SourceText01.mem_classRefOccs

/-- info: 'SvelteStatic.Pkg01SourceText01.freeRune_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg01SourceText01.freeRune_iff

/-- info: 'SvelteStatic.Pkg01SourceText01.hasTopLevelAwait_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg01SourceText01.hasTopLevelAwait_iff

/-- info: 'SvelteStatic.Pkg01SourceText01.undecided_absent' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg01SourceText01.undecided_absent

/-- info: 'SvelteStatic.Pkg01SourceText01.undecided_function' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg01SourceText01.undecided_function

/-- info: 'SvelteStatic.Pkg01SourceText01.compileMode_undecided' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg01SourceText01.compileMode_undecided

/-- info: 'SvelteStatic.Pkg01SourceText01.mode_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg01SourceText01.mode_iff

/-- info: 'SvelteStatic.Pkg01SourceText01.default_legacy' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg01SourceText01.default_legacy

/-- info: 'SvelteStatic.Pkg01SourceText01.await_instance' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg01SourceText01.await_instance

/-- info: 'SvelteStatic.Pkg01SourceText01.await_template' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg01SourceText01.await_template

/-- info: 'SvelteStatic.Pkg01SourceText01.freeIn_of_occ' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg01SourceText01.freeIn_of_occ

/-- info: 'SvelteStatic.Pkg01SourceText01.rune_reference' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg01SourceText01.rune_reference

/-- info: 'SvelteStatic.Pkg01SourceText01.derived_store_import' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg01SourceText01.derived_store_import

/-- info: 'SvelteStatic.Pkg01SourceText01.modeFrom_filter' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg01SourceText01.modeFrom_filter

/-- info: 'SvelteStatic.Pkg01SourceText01.shadowed_kept' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg01SourceText01.shadowed_kept

/-- info: 'SvelteStatic.Pkg01SourceText01.store_candidate_kept' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg01SourceText01.store_candidate_kept

/-- info: 'SvelteStatic.Pkg01SourceText01.other_names_kept' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg01SourceText01.other_names_kept

/-- info: 'SvelteStatic.Pkg01SourceText01.param_shadows' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg01SourceText01.param_shadows

/-- info: 'SvelteStatic.Pkg01SourceText01.names_legacy' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg01SourceText01.names_legacy

/-- info: 'SvelteStatic.Pkg01SourceText01.candidate_of_binding' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg01SourceText01.candidate_of_binding

/-- info: 'SvelteStatic.Pkg01SourceText01.eraseTs_congr' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg01SourceText01.eraseTs_congr

/-- info: 'SvelteStatic.Pkg01SourceText01.calleePath_congr' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg01SourceText01.calleePath_congr

/-- info: 'SvelteStatic.Pkg01SourceText01.bindingRune_congr' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg01SourceText01.bindingRune_congr

/-- info: 'SvelteStatic.Pkg01SourceText01.componentMode_congr' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg01SourceText01.componentMode_congr

/-- info: 'SvelteStatic.Pkg01SourceText01.groupAt_strip' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg01SourceText01.groupAt_strip

/-- info: 'SvelteStatic.Pkg01SourceText01.strip_names' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg01SourceText01.strip_names

/-- info: 'SvelteStatic.Pkg01SourceText01.strip_await' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg01SourceText01.strip_await

/-- info: 'SvelteStatic.Pkg01SourceText01.compileMode_congr' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg01SourceText01.compileMode_congr

/-- info: 'SvelteStatic.Pkg01SourceText01.for_await_kept' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg01SourceText01.for_await_kept

/-- info: 'SvelteStatic.Pkg01SourceText01.awaitIn_forInOf' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteStatic.Pkg01SourceText01.awaitIn_forInOf

/-- info: 'SvelteStatic.Pkg01SourceText01.function_await_kept' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg01SourceText01.function_await_kept

/-- info: 'SvelteStatic.Pkg01SourceText01.moduleApart_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg01SourceText01.moduleApart_iff

/-- info: 'SvelteStatic.Pkg01SourceText01.module_await_kept' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg01SourceText01.module_await_kept

/-- info: 'SvelteStatic.Pkg01SourceText01.componentMode_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg01SourceText01.componentMode_eq

/-- info: 'SvelteStatic.Pkg01SourceText01.mode_differs_rejected' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg01SourceText01.mode_differs_rejected

/-- info: 'SvelteStatic.Pkg01SourceText01.option_false_no_runes' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg01SourceText01.option_false_no_runes

/-- info: 'SvelteStatic.Pkg01SourceText01.option_true_checks' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg01SourceText01.option_true_checks

/-- info: 'SvelteStatic.Pkg01SourceText01.find?_map_script' does not depend on any axioms -/
#guard_msgs in #print axioms SvelteStatic.Pkg01SourceText01.find?_map_script

/-- info: 'SvelteStatic.Pkg01SourceText01.instanceScript_scope' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg01SourceText01.instanceScript_scope

/-- info: 'SvelteStatic.Pkg01SourceText01.moduleScript_scope' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg01SourceText01.moduleScript_scope

/-- info: 'SvelteStatic.Pkg01SourceText01.hasRunesAttribute_scope' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg01SourceText01.hasRunesAttribute_scope

/-- info: 'SvelteStatic.Pkg01SourceText01.elementRunes_scope' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg01SourceText01.elementRunes_scope

/-- info: 'SvelteStatic.Pkg01SourceText01.component_mode_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg01SourceText01.component_mode_iff

/-- info: 'SvelteStatic.Pkg01SourceText01.eraseItem_noType' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg01SourceText01.eraseItem_noType

/-- info: 'SvelteStatic.Pkg01SourceText01.scopeScript_noType' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg01SourceText01.scopeScript_noType

/-- info: 'SvelteStatic.Pkg01SourceText01.resolves_mem' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg01SourceText01.resolves_mem

/-- info: 'SvelteStatic.Pkg01SourceText01.implicit_form' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg01SourceText01.implicit_form

/-- info: 'SvelteStatic.Pkg01SourceText01.type_import_erased' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg01SourceText01.type_import_erased

/-- info: 'SvelteStatic.Pkg01SourceText01.scopeScript_declares' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg01SourceText01.scopeScript_declares

/-- info: 'SvelteStatic.Pkg01SourceText01.lookup_isSome' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg01SourceText01.lookup_isSome

/-- info: 'SvelteStatic.Pkg01SourceText01.nested_var_instance' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg01SourceText01.nested_var_instance

/-- info: 'SvelteStatic.Pkg01SourceText01.nested_var_module' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg01SourceText01.nested_var_module

/-- info: 'SvelteStatic.Pkg01SourceText01.nested_var_candidate' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg01SourceText01.nested_var_candidate

/-- info: 'SvelteStatic.Pkg01SourceText01.no_candidate' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg01SourceText01.no_candidate

/-- info: 'SvelteStatic.Pkg01SourceText01.determineMode_legacy' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg01SourceText01.determineMode_legacy

/-- info: 'SvelteStatic.Pkg01SourceText01.check_forAwait_legacy' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg01SourceText01.check_forAwait_legacy

/-- info: 'SvelteStatic.Pkg01SourceText01.for_await_rejected' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg01SourceText01.for_await_rejected

/-- info: 'SvelteStatic.Pkg01SourceText01.Examples.no_options' does not depend on any axioms -/
#guard_msgs in #print axioms SvelteStatic.Pkg01SourceText01.Examples.no_options

/-- info: 'SvelteStatic.Pkg01SourceText01.Examples.expr_frag' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg01SourceText01.Examples.expr_frag

/-- info: 'SvelteStatic.Pkg01SourceText01.Examples.expr_tree' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg01SourceText01.Examples.expr_tree

/-- info: 'SvelteStatic.Pkg01SourceText01.Examples.absent_mode' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg01SourceText01.Examples.absent_mode

/-- info: 'SvelteStatic.Pkg01SourceText01.varItem_bindings' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg01SourceText01.varItem_bindings

/-- info: 'SvelteStatic.Pkg01SourceText01.mem_outerVars' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg01SourceText01.mem_outerVars

/-- info: 'SvelteStatic.Pkg01SourceText01.last_var_resolves' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg01SourceText01.last_var_resolves

/-- info: 'SvelteStatic.Pkg01SourceText01.contentFrame_congr' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg01SourceText01.contentFrame_congr

/-- info: 'SvelteStatic.Pkg01SourceText01.snippetHead_congr' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg01SourceText01.snippetHead_congr

/-- info: 'SvelteStatic.Pkg01SourceText01.awaitHead_congr' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg01SourceText01.awaitHead_congr

/-- info: 'SvelteStatic.Pkg01SourceText01.trackedCtx_strip' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg01SourceText01.trackedCtx_strip

/-- info: 'SvelteStatic.Pkg01SourceText01.into_label' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg01SourceText01.into_label
