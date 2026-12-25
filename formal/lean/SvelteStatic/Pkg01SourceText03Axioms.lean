/-
  Annex D.3 (SvelteStatic): axiom audit of the package 01-source-text-03, in the form of
  sec-annex-d-lean-checking. Each `#guard_msgs` fails the build if a theorem depends on anything
  beyond Lean's standard axioms (`propext`, `Classical.choice`, `Quot.sound`). Every theorem of
  the modules `Pkg01SourceText03*.lean` is listed here, module by module, in file order.
-/

import SvelteStatic.Pkg01SourceText03Command
import SvelteStatic.Pkg01SourceText03Examples

/-- info: 'SvelteStatic.Pkg01SourceText03.unexport_id' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg01SourceText03.unexport_id

/-- info: 'SvelteStatic.Pkg01SourceText03.mapFrame_id' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg01SourceText03.mapFrame_id

/-- info: 'SvelteStatic.Pkg01SourceText03.app2' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg01SourceText03.app2

/-- info: 'SvelteStatic.Pkg01SourceText03.lookup_map' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg01SourceText03.lookup_map

/-- info: 'SvelteStatic.Pkg01SourceText03.resolve_map' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg01SourceText03.resolve_map

/-- info: 'SvelteStatic.Pkg01SourceText03.strip_bindings' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg01SourceText03.strip_bindings

/-- info: 'SvelteStatic.Pkg01SourceText03.strip_bind' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg01SourceText03.strip_bind

/-- info: 'SvelteStatic.Pkg01SourceText03.strip_code' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg01SourceText03.strip_code

/-- info: 'SvelteStatic.Pkg01SourceText03.find?_strip' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg01SourceText03.find?_strip

/-- info: 'SvelteStatic.Pkg01SourceText03.strip_instance' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg01SourceText03.strip_instance

/-- info: 'SvelteStatic.Pkg01SourceText03.strip_module' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg01SourceText03.strip_module

/-- info: 'SvelteStatic.Pkg01SourceText03.strip_itemsOf' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg01SourceText03.strip_itemsOf

/-- info: 'SvelteStatic.Pkg01SourceText03.strip_moduleFrame' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg01SourceText03.strip_moduleFrame

/-- info: 'SvelteStatic.Pkg01SourceText03.strip_declared' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg01SourceText03.strip_declared

/-- info: 'SvelteStatic.Pkg01SourceText03.implicit_go' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg01SourceText03.implicit_go

/-- info: 'SvelteStatic.Pkg01SourceText03.implicit_go_exported' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg01SourceText03.implicit_go_exported

/-- info: 'SvelteStatic.Pkg01SourceText03.flatMap_strip' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg01SourceText03.flatMap_strip

/-- info: 'SvelteStatic.Pkg01SourceText03.filterMap_strip' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg01SourceText03.filterMap_strip

/-- info: 'SvelteStatic.Pkg01SourceText03.any_strip' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg01SourceText03.any_strip

/-- info: 'SvelteStatic.Pkg01SourceText03.strip_named' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg01SourceText03.strip_named

/-- info: 'SvelteStatic.Pkg01SourceText03.strip_all' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg01SourceText03.strip_all

/-- info: 'SvelteStatic.Pkg01SourceText03.strip_implicit' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg01SourceText03.strip_implicit

/-- info: 'SvelteStatic.Pkg01SourceText03.strip_instanceFrame' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg01SourceText03.strip_instanceFrame

/-- info: 'SvelteStatic.Pkg01SourceText03.ident_exported' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg01SourceText03.ident_exported

/-- info: 'SvelteStatic.Pkg01SourceText03.nodeDecls_exported' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg01SourceText03.nodeDecls_exported

/-- info: 'SvelteStatic.Pkg01SourceText03.fragDecls_exported' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg01SourceText03.fragDecls_exported

/-- info: 'SvelteStatic.Pkg01SourceText03.letBindings_exported' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg01SourceText03.letBindings_exported

/-- info: 'SvelteStatic.Pkg01SourceText03.elim_exported' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg01SourceText03.elim_exported

/-- info: 'SvelteStatic.Pkg01SourceText03.append_exported' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg01SourceText03.append_exported

/-- info: 'SvelteStatic.Pkg01SourceText03.content_id' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg01SourceText03.content_id

/-- info: 'SvelteStatic.Pkg01SourceText03.plain_id' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg01SourceText03.plain_id

/-- info: 'SvelteStatic.Pkg01SourceText03.each_id' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg01SourceText03.each_id

/-- info: 'SvelteStatic.Pkg01SourceText03.snippet_id' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg01SourceText03.snippet_id

/-- info: 'SvelteStatic.Pkg01SourceText03.snippetHead_id' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg01SourceText03.snippetHead_id

/-- info: 'SvelteStatic.Pkg01SourceText03.awaitHead_id' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg01SourceText03.awaitHead_id

/-- info: 'SvelteStatic.Pkg01SourceText03.await_id' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg01SourceText03.await_id

/-- info: 'SvelteStatic.Pkg01SourceText03.topSnippet_id' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg01SourceText03.topSnippet_id

/-- info: 'SvelteStatic.Pkg01SourceText03.mapEnv_cons' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg01SourceText03.mapEnv_cons

/-- info: 'SvelteStatic.Pkg01SourceText03.visitNode_env' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg01SourceText03.visitNode_env

/-- info: 'SvelteStatic.Pkg01SourceText03.visitNodes_env' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg01SourceText03.visitNodes_env

/-- info: 'SvelteStatic.Pkg01SourceText03.visitElement_env' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg01SourceText03.visitElement_env

/-- info: 'SvelteStatic.Pkg01SourceText03.visitIf_env' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg01SourceText03.visitIf_env

/-- info: 'SvelteStatic.Pkg01SourceText03.visitBranches_env' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg01SourceText03.visitBranches_env

/-- info: 'SvelteStatic.Pkg01SourceText03.visitBranch_env' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg01SourceText03.visitBranch_env

/-- info: 'SvelteStatic.Pkg01SourceText03.visitElse_env' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg01SourceText03.visitElse_env

/-- info: 'SvelteStatic.Pkg01SourceText03.visitEach_env' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg01SourceText03.visitEach_env

/-- info: 'SvelteStatic.Pkg01SourceText03.visitEachElse_env' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg01SourceText03.visitEachElse_env

/-- info: 'SvelteStatic.Pkg01SourceText03.visitAwait_env' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg01SourceText03.visitAwait_env

/-- info: 'SvelteStatic.Pkg01SourceText03.visitPending_env' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg01SourceText03.visitPending_env

/-- info: 'SvelteStatic.Pkg01SourceText03.visitClause_env' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg01SourceText03.visitClause_env

/-- info: 'SvelteStatic.Pkg01SourceText03.visitKey_env' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg01SourceText03.visitKey_env

/-- info: 'SvelteStatic.Pkg01SourceText03.visitSnippet_env' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg01SourceText03.visitSnippet_env

/-- info: 'SvelteStatic.Pkg01SourceText03.strip_rootEnv' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg01SourceText03.strip_rootEnv

/-- info: 'SvelteStatic.Pkg01SourceText03.strip_visits' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg01SourceText03.strip_visits

/-- info: 'SvelteStatic.Pkg01SourceText03.strip_moduleEnv' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg01SourceText03.strip_moduleEnv

/-- info: 'SvelteStatic.Pkg01SourceText03.strip_scopeEnv' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg01SourceText03.strip_scopeEnv

/-- info: 'SvelteStatic.Pkg01SourceText03.strip_instanceEnv' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg01SourceText03.strip_instanceEnv

/-- info: 'SvelteStatic.Pkg01SourceText03.attrFrags_env' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg01SourceText03.attrFrags_env

/-- info: 'SvelteStatic.Pkg01SourceText03.elim_map' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg01SourceText03.elim_map

/-- info: 'SvelteStatic.Pkg01SourceText03.nodeFrags_env' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg01SourceText03.nodeFrags_env

/-- info: 'SvelteStatic.Pkg01SourceText03.strip_frags' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg01SourceText03.strip_frags

/-- info: 'SvelteStatic.Pkg01SourceText03.nameRefs_env'' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg01SourceText03.nameRefs_env'

/-- info: 'SvelteStatic.Pkg01SourceText03.refsOf_env' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg01SourceText03.refsOf_env

/-- info: 'SvelteStatic.Pkg01SourceText03.strip_templateRefs' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg01SourceText03.strip_templateRefs

/-- info: 'SvelteStatic.Pkg01SourceText03.ref_binding' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg01SourceText03.ref_binding

/-- info: 'SvelteStatic.Pkg01SourceText03.exportable_env' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg01SourceText03.exportable_env

/-- info: 'SvelteStatic.Pkg01SourceText03.strip_exportable' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg01SourceText03.strip_exportable

/-- info: 'SvelteStatic.Pkg01SourceText03.strip_snippets' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg01SourceText03.strip_snippets

/-- info: 'SvelteStatic.Pkg01SourceText03.snippets_id' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg01SourceText03.snippets_id

/-- info: 'SvelteStatic.Pkg01SourceText03.frag_module' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg01SourceText03.frag_module

/-- info: 'SvelteStatic.Pkg01SourceText03.strip_refs' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg01SourceText03.strip_refs

/-- info: 'SvelteStatic.Pkg01SourceText03.strip_classRefs' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg01SourceText03.strip_classRefs

/-- info: 'SvelteStatic.Pkg01SourceText03.rune_env' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg01SourceText03.rune_env

/-- info: 'SvelteStatic.Pkg01SourceText03.strip_rune' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg01SourceText03.strip_rune

/-- info: 'SvelteStatic.Pkg01SourceText03.strip_candidate' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg01SourceText03.strip_candidate

/-- info: 'SvelteStatic.Pkg01SourceText03.strip_free' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg01SourceText03.strip_free

/-- info: 'SvelteStatic.Pkg01SourceText03.strip_await' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg01SourceText03.strip_await

/-- info: 'SvelteStatic.Pkg01SourceText03.strip_mode' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg01SourceText03.strip_mode

/-- info: 'SvelteStatic.Pkg01SourceText03.strip_storeSubscription' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg01SourceText03.strip_storeSubscription

/-- info: 'SvelteStatic.Pkg01SourceText03.strip_dollar' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg01SourceText03.strip_dollar

/-- info: 'SvelteStatic.Pkg01SourceText03.strip_storeSub' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg01SourceText03.strip_storeSub

/-- info: 'SvelteStatic.Pkg01SourceText03.strip_isRune' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg01SourceText03.strip_isRune

/-- info: 'SvelteStatic.Pkg01SourceText03.strip_inst' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg01SourceText03.strip_inst

/-- info: 'SvelteStatic.Pkg01SourceText03.strip_mod' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg01SourceText03.strip_mod

/-- info: 'SvelteStatic.Pkg01SourceText03.any_unexport' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg01SourceText03.any_unexport

/-- info: 'SvelteStatic.Pkg01SourceText03.any_unexportL' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg01SourceText03.any_unexportL

/-- info: 'SvelteStatic.Pkg01SourceText03.same_right' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg01SourceText03.same_right

/-- info: 'SvelteStatic.Pkg01SourceText03.same_left' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg01SourceText03.same_left

/-- info: 'SvelteStatic.Pkg01SourceText03.binds_env' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg01SourceText03.binds_env

/-- info: 'SvelteStatic.Pkg01SourceText03.strip_memberRoot' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg01SourceText03.strip_memberRoot

/-- info: 'SvelteStatic.Pkg01SourceText03.strip_bindTarget' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg01SourceText03.strip_bindTarget

/-- info: 'SvelteStatic.Pkg01SourceText03.strip_reassigned' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg01SourceText03.strip_reassigned

/-- info: 'SvelteStatic.Pkg01SourceText03.strip_assignCode' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg01SourceText03.strip_assignCode

/-- info: 'SvelteStatic.Pkg01SourceText03.frameDuplicates_env' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg01SourceText03.frameDuplicates_env

/-- info: 'SvelteStatic.Pkg01SourceText03.s1' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg01SourceText03.s1

/-- info: 'SvelteStatic.Pkg01SourceText03.s2' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg01SourceText03.s2

/-- info: 'SvelteStatic.Pkg01SourceText03.s3' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg01SourceText03.s3

/-- info: 'SvelteStatic.Pkg01SourceText03.s4' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg01SourceText03.s4

/-- info: 'SvelteStatic.Pkg01SourceText03.strip_effective' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg01SourceText03.strip_effective

/-- info: 'SvelteStatic.Pkg01SourceText03.strip_storeDiags' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg01SourceText03.strip_storeDiags

/-- info: 'SvelteStatic.Pkg01SourceText03.strip_storeNames' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg01SourceText03.strip_storeNames

/-- info: 'SvelteStatic.Pkg01SourceText03.s5' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg01SourceText03.s5

/-- info: 'SvelteStatic.Pkg01SourceText03.s6' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg01SourceText03.s6

/-- info: 'SvelteStatic.Pkg01SourceText03.filter_strip' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg01SourceText03.filter_strip

/-- info: 'SvelteStatic.Pkg01SourceText03.s7' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg01SourceText03.s7

/-- info: 'SvelteStatic.Pkg01SourceText03.strip_unmarked' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg01SourceText03.strip_unmarked

/-- info: 'SvelteStatic.Pkg01SourceText03.s8' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg01SourceText03.s8

/-- info: 'SvelteStatic.Pkg01SourceText03.s9' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg01SourceText03.s9

/-- info: 'SvelteStatic.Pkg01SourceText03.s10' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg01SourceText03.s10

/-- info: 'SvelteStatic.Pkg01SourceText03.strip_placement' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg01SourceText03.strip_placement

/-- info: 'SvelteStatic.Pkg01SourceText03.strip_callDiags' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg01SourceText03.strip_callDiags

/-- info: 'SvelteStatic.Pkg01SourceText03.strip_runeWalk' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg01SourceText03.strip_runeWalk

/-- info: 'SvelteStatic.Pkg01SourceText03.strip_runeDiags' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg01SourceText03.strip_runeDiags

/-- info: 'SvelteStatic.Pkg01SourceText03.s11' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg01SourceText03.s11

/-- info: 'SvelteStatic.Pkg01SourceText03.s12' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg01SourceText03.s12

/-- info: 'SvelteStatic.Pkg01SourceText03.s13' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg01SourceText03.s13

/-- info: 'SvelteStatic.Pkg01SourceText03.s14' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg01SourceText03.s14

/-- info: 'SvelteStatic.Pkg01SourceText03.scripts_flat' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg01SourceText03.scripts_flat

/-- info: 'SvelteStatic.Pkg01SourceText03.s15' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg01SourceText03.s15

/-- info: 'SvelteStatic.Pkg01SourceText03.s16' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg01SourceText03.s16

/-- info: 'SvelteStatic.Pkg01SourceText03.s17' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg01SourceText03.s17

/-- info: 'SvelteStatic.Pkg01SourceText03.s18' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg01SourceText03.s18

/-- info: 'SvelteStatic.Pkg01SourceText03.s19' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg01SourceText03.s19

/-- info: 'SvelteStatic.Pkg01SourceText03.strip_base' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg01SourceText03.strip_base

/-- info: 'SvelteStatic.Pkg01SourceText03.strip_ignores' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg01SourceText03.strip_ignores

/-- info: 'SvelteStatic.Pkg01SourceText03.strip_modeWith' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg01SourceText03.strip_modeWith

/-- info: 'SvelteStatic.Pkg01SourceText03.strip_withRef' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg01SourceText03.strip_withRef

/-- info: 'SvelteStatic.Pkg01SourceText03.strip_mkCtx' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg01SourceText03.strip_mkCtx

/-- info: 'SvelteStatic.Pkg01SourceText03.withRef_memberRoot' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg01SourceText03.withRef_memberRoot

/-- info: 'SvelteStatic.Pkg01SourceText03.withRef_reassigned' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg01SourceText03.withRef_reassigned

/-- info: 'SvelteStatic.Pkg01SourceText03.classRefs_read' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg01SourceText03.classRefs_read

/-- info: 'SvelteStatic.Pkg01SourceText03.varOk_withRef' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg01SourceText03.varOk_withRef

/-- info: 'SvelteStatic.Pkg01SourceText03.check_strip' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg01SourceText03.check_strip

/-- info: 'SvelteStatic.Pkg01SourceText03.e1' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg01SourceText03.e1

/-- info: 'SvelteStatic.Pkg01SourceText03.e2' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg01SourceText03.e2

/-- info: 'SvelteStatic.Pkg01SourceText03.e3' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg01SourceText03.e3

/-- info: 'SvelteStatic.Pkg01SourceText03.e4' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg01SourceText03.e4

/-- info: 'SvelteStatic.Pkg01SourceText03.e5' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg01SourceText03.e5

/-- info: 'SvelteStatic.Pkg01SourceText03.e6' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg01SourceText03.e6

/-- info: 'SvelteStatic.Pkg01SourceText03.e7' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg01SourceText03.e7

/-- info: 'SvelteStatic.Pkg01SourceText03.e8' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg01SourceText03.e8

/-- info: 'SvelteStatic.Pkg01SourceText03.strip_parens' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg01SourceText03.strip_parens

/-- info: 'SvelteStatic.Pkg01SourceText03.e9' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg01SourceText03.e9

/-- info: 'SvelteStatic.Pkg01SourceText03.e10' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg01SourceText03.e10

/-- info: 'SvelteStatic.Pkg01SourceText03.e11' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg01SourceText03.e11

/-- info: 'SvelteStatic.Pkg01SourceText03.e12' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg01SourceText03.e12

/-- info: 'SvelteStatic.Pkg01SourceText03.e13' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg01SourceText03.e13

/-- info: 'SvelteStatic.Pkg01SourceText03.e14' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg01SourceText03.e14

/-- info: 'SvelteStatic.Pkg01SourceText03.strip_rules' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg01SourceText03.strip_rules

/-- info: 'SvelteStatic.Pkg01SourceText03.checkAll_strip' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg01SourceText03.checkAll_strip

/-- info: 'SvelteStatic.Pkg01SourceText03.any_forms' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg01SourceText03.any_forms

/-- info: 'SvelteStatic.Pkg01SourceText03.strip_reassignedIn' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg01SourceText03.strip_reassignedIn

/-- info: 'SvelteStatic.Pkg01SourceText03.strip_declTag' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg01SourceText03.strip_declTag

/-- info: 'SvelteStatic.Pkg01SourceText03.strip_componentDiags' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg01SourceText03.strip_componentDiags

/-- info: 'SvelteStatic.Pkg01SourceText03.strip_creation' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg01SourceText03.strip_creation

/-- info: 'SvelteStatic.Pkg01SourceText03.contentDecls_form' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg01SourceText03.contentDecls_form

/-- info: 'SvelteStatic.Pkg01SourceText03.contains_unexport' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg01SourceText03.contains_unexport

/-- info: 'SvelteStatic.Pkg01SourceText03.strip_constRef' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg01SourceText03.strip_constRef

/-- info: 'SvelteStatic.Pkg01SourceText03.full_strip' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg01SourceText03.full_strip

/-- info: 'SvelteStatic.Pkg01SourceText03.clean_nil' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg01SourceText03.clean_nil

/-- info: 'SvelteStatic.Pkg01SourceText03.clean_cons' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg01SourceText03.clean_cons

/-- info: 'SvelteStatic.Pkg01SourceText03.clean_append' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg01SourceText03.clean_append

/-- info: 'SvelteStatic.Pkg01SourceText03.clean_flatMap' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg01SourceText03.clean_flatMap

/-- info: 'SvelteStatic.Pkg01SourceText03.clean_map' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg01SourceText03.clean_map

/-- info: 'SvelteStatic.Pkg01SourceText03.clean_filterMap' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg01SourceText03.clean_filterMap

/-- info: 'SvelteStatic.Pkg01SourceText03.clean_warn' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg01SourceText03.clean_warn

/-- info: 'SvelteStatic.Pkg01SourceText03.cleanO_none' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg01SourceText03.cleanO_none

/-- info: 'SvelteStatic.Pkg01SourceText03.cleanO_some' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg01SourceText03.cleanO_some

/-- info: 'SvelteStatic.Pkg01SourceText03.cleanO_map' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg01SourceText03.cleanO_map

/-- info: 'SvelteStatic.Pkg01SourceText03.clean_toList_map' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg01SourceText03.clean_toList_map

/-- info: 'SvelteStatic.Pkg01SourceText03.cleanC_none' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg01SourceText03.cleanC_none

/-- info: 'SvelteStatic.Pkg01SourceText03.cleanC_some' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg01SourceText03.cleanC_some

/-- info: 'SvelteStatic.Pkg01SourceText03.cleanO_bind' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg01SourceText03.cleanO_bind

/-- info: 'SvelteStatic.Pkg01SourceText03.clean_checkDuplicates' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg01SourceText03.clean_checkDuplicates

/-- info: 'SvelteStatic.Pkg01SourceText03.cleanC_checkDeclaredName' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg01SourceText03.cleanC_checkDeclaredName

/-- info: 'SvelteStatic.Pkg01SourceText03.clean_checkDollarNames' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg01SourceText03.clean_checkDollarNames

/-- info: 'SvelteStatic.Pkg01SourceText03.clean_checkGlobalRefs' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg01SourceText03.clean_checkGlobalRefs

/-- info: 'SvelteStatic.Pkg01SourceText03.clean_checkArguments' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg01SourceText03.clean_checkArguments

/-- info: 'SvelteStatic.Pkg01SourceText03.clean_storeDiags' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg01SourceText03.clean_storeDiags

/-- info: 'SvelteStatic.Pkg01SourceText03.clean_checkStores' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg01SourceText03.clean_checkStores

/-- info: 'SvelteStatic.Pkg01SourceText03.clean_checkDollarSnippets' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg01SourceText03.clean_checkDollarSnippets

/-- info: 'SvelteStatic.Pkg01SourceText03.cleanC_assignCode' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg01SourceText03.cleanC_assignCode

/-- info: 'SvelteStatic.Pkg01SourceText03.clean_checkBinds' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg01SourceText03.clean_checkBinds

/-- info: 'SvelteStatic.Pkg01SourceText03.clean_checkAwait' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg01SourceText03.clean_checkAwait

/-- info: 'SvelteStatic.Pkg01SourceText03.cleanC_placementCode' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg01SourceText03.cleanC_placementCode

/-- info: 'SvelteStatic.Pkg01SourceText03.clean_callDiags' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg01SourceText03.clean_callDiags

/-- info: 'SvelteStatic.Pkg01SourceText03.clean_walk' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg01SourceText03.clean_walk

/-- info: 'SvelteStatic.Pkg01SourceText03.clean_checkRunes' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg01SourceText03.clean_checkRunes

/-- info: 'SvelteStatic.Pkg01SourceText03.clean_checkProps' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg01SourceText03.clean_checkProps

/-- info: 'SvelteStatic.Pkg01SourceText03.clean_checkAssignments' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg01SourceText03.clean_checkAssignments

/-- info: 'SvelteStatic.Pkg01SourceText03.clean_checkScriptWarnings' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg01SourceText03.clean_checkScriptWarnings

/-- info: 'SvelteStatic.Pkg01SourceText03.clean_checkNonReactive' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg01SourceText03.clean_checkNonReactive

/-- info: 'SvelteStatic.Pkg01SourceText03.clean_checkLegacy' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg01SourceText03.clean_checkLegacy

/-- info: 'SvelteStatic.Pkg01SourceText03.clean_checkAttributeDuplicates' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg01SourceText03.clean_checkAttributeDuplicates

/-- info: 'SvelteStatic.Pkg01SourceText03.clean_checkOptionsElement' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg01SourceText03.clean_checkOptionsElement

/-- info: 'SvelteStatic.Pkg01SourceText03.clean_checkComponentWide' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg01SourceText03.clean_checkComponentWide

/-- info: 'SvelteStatic.Pkg01SourceText03.clean_directiveDiags' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg01SourceText03.clean_directiveDiags

/-- info: 'SvelteStatic.Pkg01SourceText03.clean_dups' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg01SourceText03.clean_dups

/-- info: 'SvelteStatic.Pkg01SourceText03.clean_legacyElementDiags' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg01SourceText03.clean_legacyElementDiags

/-- info: 'SvelteStatic.Pkg01SourceText03.clean_elementDiags' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg01SourceText03.clean_elementDiags

/-- info: 'SvelteStatic.Pkg01SourceText03.clean_fragmentDiags' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg01SourceText03.clean_fragmentDiags

/-- info: 'SvelteStatic.Pkg01SourceText03.clean_checkTemplate' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg01SourceText03.clean_checkTemplate

/-- info: 'SvelteStatic.Pkg01SourceText03.cleanX_nil' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg01SourceText03.cleanX_nil

/-- info: 'SvelteStatic.Pkg01SourceText03.cleanXO_none' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg01SourceText03.cleanXO_none

/-- info: 'SvelteStatic.Pkg01SourceText03.cleanX_cons' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg01SourceText03.cleanX_cons

/-- info: 'SvelteStatic.Pkg01SourceText03.cleanXO_some' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg01SourceText03.cleanXO_some

/-- info: 'SvelteStatic.Pkg01SourceText03.cleanX_append' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg01SourceText03.cleanX_append

/-- info: 'SvelteStatic.Pkg01SourceText03.cleanX_flatMap' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg01SourceText03.cleanX_flatMap

/-- info: 'SvelteStatic.Pkg01SourceText03.cleanX_map' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg01SourceText03.cleanX_map

/-- info: 'SvelteStatic.Pkg01SourceText03.cleanX_filterMap' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg01SourceText03.cleanX_filterMap

/-- info: 'SvelteStatic.Pkg01SourceText03.cleanX_warn' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg01SourceText03.cleanX_warn

/-- info: 'SvelteStatic.Pkg01SourceText03.cleanX_take' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg01SourceText03.cleanX_take

/-- info: 'SvelteStatic.Pkg01SourceText03.cleanXO_map' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg01SourceText03.cleanXO_map

/-- info: 'SvelteStatic.Pkg01SourceText03.cleanXO_bind' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg01SourceText03.cleanXO_bind

/-- info: 'SvelteStatic.Pkg01SourceText03.cx1' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg01SourceText03.cx1

/-- info: 'SvelteStatic.Pkg01SourceText03.cx2' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg01SourceText03.cx2

/-- info: 'SvelteStatic.Pkg01SourceText03.cx3' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg01SourceText03.cx3

/-- info: 'SvelteStatic.Pkg01SourceText03.cx_placementDiag' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg01SourceText03.cx_placementDiag

/-- info: 'SvelteStatic.Pkg01SourceText03.cx_elementPlacement' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg01SourceText03.cx_elementPlacement

/-- info: 'SvelteStatic.Pkg01SourceText03.cx_textPlacement' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg01SourceText03.cx_textPlacement

/-- info: 'SvelteStatic.Pkg01SourceText03.cx_elementDiags' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg01SourceText03.cx_elementDiags

/-- info: 'SvelteStatic.Pkg01SourceText03.cx_renderDiags' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg01SourceText03.cx_renderDiags

/-- info: 'SvelteStatic.Pkg01SourceText03.cx_debugDiags' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg01SourceText03.cx_debugDiags

/-- info: 'SvelteStatic.Pkg01SourceText03.cx_wordDiags' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg01SourceText03.cx_wordDiags

/-- info: 'SvelteStatic.Pkg01SourceText03.cx_htmlIgnoreDiags' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg01SourceText03.cx_htmlIgnoreDiags

/-- info: 'SvelteStatic.Pkg01SourceText03.cx4' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg01SourceText03.cx4

/-- info: 'SvelteStatic.Pkg01SourceText03.cx5' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg01SourceText03.cx5

/-- info: 'SvelteStatic.Pkg01SourceText03.cx6' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg01SourceText03.cx6

/-- info: 'SvelteStatic.Pkg01SourceText03.cx7' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg01SourceText03.cx7

/-- info: 'SvelteStatic.Pkg01SourceText03.cx8' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg01SourceText03.cx8

/-- info: 'SvelteStatic.Pkg01SourceText03.cx9' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg01SourceText03.cx9

/-- info: 'SvelteStatic.Pkg01SourceText03.cx10' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg01SourceText03.cx10

/-- info: 'SvelteStatic.Pkg01SourceText03.cx11' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg01SourceText03.cx11

/-- info: 'SvelteStatic.Pkg01SourceText03.cx12' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg01SourceText03.cx12

/-- info: 'SvelteStatic.Pkg01SourceText03.cx13' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg01SourceText03.cx13

/-- info: 'SvelteStatic.Pkg01SourceText03.validateFlat_ok' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg01SourceText03.validateFlat_ok

/-- info: 'SvelteStatic.Pkg01SourceText03.checkValue_ok' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg01SourceText03.checkValue_ok

/-- info: 'SvelteStatic.Pkg01SourceText03.foldlM_nil' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg01SourceText03.foldlM_nil

/-- info: 'SvelteStatic.Pkg01SourceText03.cleanA_validate' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg01SourceText03.cleanA_validate

/-- info: 'SvelteStatic.Pkg01SourceText03.cx14' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg01SourceText03.cx14

/-- info: 'SvelteStatic.Pkg01SourceText03.cx_complexDiags' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg01SourceText03.cx_complexDiags

/-- info: 'SvelteStatic.Pkg01SourceText03.cx_ruleDiags' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg01SourceText03.cx_ruleDiags

/-- info: 'SvelteStatic.Pkg01SourceText03.cx_nodesDiags' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg01SourceText03.cx_nodesDiags

/-- info: 'SvelteStatic.Pkg01SourceText03.cx_nodeDiags' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg01SourceText03.cx_nodeDiags

/-- info: 'SvelteStatic.Pkg01SourceText03.cleanX_rules' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg01SourceText03.cleanX_rules

/-- info: 'SvelteStatic.Pkg01SourceText03.severity_of_watched' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg01SourceText03.severity_of_watched

/-- info: 'SvelteStatic.Pkg01SourceText03.mem_base_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg01SourceText03.mem_base_iff

/-- info: 'SvelteStatic.Pkg01SourceText03.mem_checkClassNames_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg01SourceText03.mem_checkClassNames_iff

/-- info: 'SvelteStatic.Pkg01SourceText03.mem_check_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg01SourceText03.mem_check_iff

/-- info: 'SvelteStatic.Pkg01SourceText03.mem_unified_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg01SourceText03.mem_unified_iff

/-- info: 'SvelteStatic.Pkg01SourceText03.prefix_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg01SourceText03.prefix_iff

/-- info: 'SvelteStatic.Pkg01SourceText03.mem_exportedDecls' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg01SourceText03.mem_exportedDecls

/-- info: 'SvelteStatic.Pkg01SourceText03.rune_beq' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg01SourceText03.rune_beq

/-- info: 'SvelteStatic.Pkg01SourceText03.derived_rune' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg01SourceText03.derived_rune

/-- info: 'SvelteStatic.Pkg01SourceText03.state_rune' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg01SourceText03.state_rune

/-- info: 'SvelteStatic.Pkg01SourceText03.importsHook_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg01SourceText03.importsHook_iff

/-- info: 'SvelteStatic.Pkg01SourceText03.moduleSnippet_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg01SourceText03.moduleSnippet_iff

/-- info: 'SvelteStatic.Pkg01SourceText03.templateSnippet_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg01SourceText03.templateSnippet_iff

/-- info: 'SvelteStatic.Pkg01SourceText03.mem_defaults' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg01SourceText03.mem_defaults

/-- info: 'SvelteStatic.Pkg01SourceText03.mem_checkImportsExports' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg01SourceText03.mem_checkImportsExports

/-- info: 'SvelteStatic.Pkg01SourceText03.violation_mono' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg01SourceText03.violation_mono

/-- info: 'SvelteStatic.Pkg01SourceText03.mem_checkMode' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg01SourceText03.mem_checkMode

/-- info: 'SvelteStatic.Pkg01SourceText03.reportedAt_mem' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg01SourceText03.reportedAt_mem

/-- info: 'SvelteStatic.Pkg01SourceText03.withRef_same' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg01SourceText03.withRef_same

/-- info: 'SvelteStatic.Pkg01SourceText03.reportedAt_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg01SourceText03.reportedAt_iff

/-- info: 'SvelteStatic.Pkg01SourceText03.default_export_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg01SourceText03.default_export_iff

/-- info: 'SvelteStatic.Pkg01SourceText03.default_declaration' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg01SourceText03.default_declaration

/-- info: 'SvelteStatic.Pkg01SourceText03.default_specifier' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg01SourceText03.default_specifier

/-- info: 'SvelteStatic.Pkg01SourceText03.star_as_default' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg01SourceText03.star_as_default

/-- info: 'SvelteStatic.Pkg01SourceText03.derived_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg01SourceText03.derived_iff

/-- info: 'SvelteStatic.Pkg01SourceText03.state_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg01SourceText03.state_iff

/-- info: 'SvelteStatic.Pkg01SourceText03.created_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg01SourceText03.created_iff

/-- info: 'SvelteStatic.Pkg01SourceText03.reassigned_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg01SourceText03.reassigned_iff

/-- info: 'SvelteStatic.Pkg01SourceText03.state_not_reassigned' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg01SourceText03.state_not_reassigned

/-- info: 'SvelteStatic.Pkg01SourceText03.undefined_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg01SourceText03.undefined_iff

/-- info: 'SvelteStatic.Pkg01SourceText03.let_runes_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg01SourceText03.let_runes_iff

/-- info: 'SvelteStatic.Pkg01SourceText03.internal_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg01SourceText03.internal_iff

/-- info: 'SvelteStatic.Pkg01SourceText03.hooks_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg01SourceText03.hooks_iff

/-- info: 'SvelteStatic.Pkg01SourceText03.string_import_allowed' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg01SourceText03.string_import_allowed

/-- info: 'SvelteStatic.Pkg01SourceText03.legacy_not_reported' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg01SourceText03.legacy_not_reported

/-- info: 'SvelteStatic.Pkg01SourceText03.internal_legacy' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg01SourceText03.internal_legacy

/-- info: 'SvelteStatic.Pkg01SourceText03.checkModuleFull_ofE' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg01SourceText03.checkModuleFull_ofE

/-- info: 'SvelteStatic.Pkg01SourceText03.no_classRules' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg01SourceText03.no_classRules

/-- info: 'SvelteStatic.Pkg01SourceText03.no_perfDiags' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg01SourceText03.no_perfDiags

/-- info: 'SvelteStatic.Pkg01SourceText03.mem_moduleDiags_import' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg01SourceText03.mem_moduleDiags_import

/-- info: 'SvelteStatic.Pkg01SourceText03.module_internal_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg01SourceText03.module_internal_iff

/-- info: 'SvelteStatic.Pkg01SourceText03.module_hooks_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg01SourceText03.module_hooks_iff

/-- info: 'SvelteStatic.Pkg01SourceText03.walkList_append' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg01SourceText03.walkList_append

/-- info: 'SvelteStatic.Pkg01SourceText03.analyze_leaf' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg01SourceText03.analyze_leaf

/-- info: 'SvelteStatic.Pkg01SourceText03.siteRefs_leaf' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg01SourceText03.siteRefs_leaf

/-- info: 'SvelteStatic.Pkg01SourceText03.nodes_leaf' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg01SourceText03.nodes_leaf

/-- info: 'SvelteStatic.Pkg01SourceText03.module_reexport' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg01SourceText03.module_reexport

/-- info: 'SvelteStatic.Pkg01SourceText03.uses_find' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg01SourceText03.uses_find

/-- info: 'SvelteStatic.Pkg01SourceText03.path_mem' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg01SourceText03.path_mem

/-- info: 'SvelteStatic.Pkg01SourceText03.path_suffix' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg01SourceText03.path_suffix

/-- info: 'SvelteStatic.Pkg01SourceText03.reaches_simple' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg01SourceText03.reaches_simple

/-- info: 'SvelteStatic.Pkg01SourceText03.form_beq' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg01SourceText03.form_beq

/-- info: 'SvelteStatic.Pkg01SourceText03.scope_beq' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg01SourceText03.scope_beq

/-- info: 'SvelteStatic.Pkg01SourceText03.exportable_succ' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg01SourceText03.exportable_succ

/-- info: 'SvelteStatic.Pkg01SourceText03.find_isSome' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg01SourceText03.find_isSome

/-- info: 'SvelteStatic.Pkg01SourceText03.exportable_path' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg01SourceText03.exportable_path

/-- info: 'SvelteStatic.Pkg01SourceText03.exportable_complete' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg01SourceText03.exportable_complete

/-- info: 'SvelteStatic.Pkg01SourceText03.isExportable_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg01SourceText03.isExportable_iff

/-- info: 'SvelteStatic.Pkg01SourceText03.snippetExportable_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg01SourceText03.snippetExportable_iff

/-- info: 'SvelteStatic.Pkg01SourceText03.mem_rootSnippets' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg01SourceText03.mem_rootSnippets

/-- info: 'SvelteStatic.Pkg01SourceText03.moduleSnippet_names' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg01SourceText03.moduleSnippet_names

/-- info: 'SvelteStatic.Pkg01SourceText03.snippet_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg01SourceText03.snippet_iff

/-- info: 'SvelteStatic.Pkg01SourceText03.snippet_named_export' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg01SourceText03.snippet_named_export

/-- info: 'SvelteStatic.Pkg01SourceText03.reexport_accepted' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg01SourceText03.reexport_accepted

/-- info: 'SvelteStatic.Pkg01SourceText03.reexport_not_local' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg01SourceText03.reexport_not_local

/-- info: 'SvelteStatic.Pkg01SourceText03.export_var_accepted' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg01SourceText03.export_var_accepted

/-- info: 'SvelteStatic.Pkg01SourceText03.module_script_scope' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg01SourceText03.module_script_scope

/-- info: 'SvelteStatic.Pkg01SourceText03.Examples.runes' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg01SourceText03.Examples.runes

/-- info: 'SvelteStatic.Pkg01SourceText03.Examples.runes'' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg01SourceText03.Examples.runes'

/-- info: 'SvelteStatic.Pkg01SourceText03.Examples.legacy' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg01SourceText03.Examples.legacy

/-- info: 'SvelteStatic.Pkg01SourceText03.Examples.module_items' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg01SourceText03.Examples.module_items

/-- info: 'SvelteStatic.Pkg01SourceText03.Examples.instance_items' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg01SourceText03.Examples.instance_items

/-- info: 'SvelteStatic.Pkg01SourceText03.Examples.specifiers' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg01SourceText03.Examples.specifiers

/-- info: 'SvelteStatic.Pkg01SourceText03.Examples.exported' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg01SourceText03.Examples.exported

/-- info: 'SvelteStatic.Pkg01SourceText03.Examples.spec_s' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg01SourceText03.Examples.spec_s

/-- info: 'SvelteStatic.Pkg01SourceText03.Examples.spec_a' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg01SourceText03.Examples.spec_a

/-- info: 'SvelteStatic.Pkg01SourceText03.Examples.spec_nope' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg01SourceText03.Examples.spec_nope

/-- info: 'SvelteStatic.Pkg01SourceText03.Examples.a_ok' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg01SourceText03.Examples.a_ok

/-- info: 'SvelteStatic.Pkg01SourceText03.Examples.valid' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg01SourceText03.Examples.valid

/-- info: 'SvelteStatic.Pkg01SourceText03.member_no_target' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg01SourceText03.member_no_target

/-- info: 'SvelteStatic.Pkg01SourceText03.member_no_element' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg01SourceText03.member_no_element

/-- info: 'SvelteStatic.Pkg01SourceText03.mem_boundIdsL' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg01SourceText03.mem_boundIdsL

/-- info: 'SvelteStatic.Pkg01SourceText03.written_iff' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg01SourceText03.written_iff

/-- info: 'SvelteStatic.Pkg01SourceText03.calls_assigning' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg01SourceText03.calls_assigning

/-- info: 'SvelteStatic.Pkg01SourceText03.step_targets' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg01SourceText03.step_targets

/-- info: 'SvelteStatic.Pkg01SourceText03.writes_step' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg01SourceText03.writes_step

/-- info: 'SvelteStatic.Pkg01SourceText03.writes_member' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg01SourceText03.writes_member

/-- info: 'SvelteStatic.Pkg01SourceText03.writes_ident' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg01SourceText03.writes_ident

/-- info: 'SvelteStatic.Pkg01SourceText03.walk_written' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg01SourceText03.walk_written

/-- info: 'SvelteStatic.Pkg01SourceText03.analyze_written' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg01SourceText03.analyze_written

/-- info: 'SvelteStatic.Pkg01SourceText03.treesOk_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg01SourceText03.treesOk_iff

/-- info: 'SvelteStatic.Pkg01SourceText03.nodup_map_inj' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg01SourceText03.nodup_map_inj

/-- info: 'SvelteStatic.Pkg01SourceText03.nameRefs_read' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg01SourceText03.nameRefs_read

/-- info: 'SvelteStatic.Pkg01SourceText03.reassigned_trees' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg01SourceText03.reassigned_trees

/-- info: 'SvelteStatic.Pkg01SourceText03.state_trees_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg01SourceText03.state_trees_iff

/-- info: 'SvelteStatic.Pkg01SourceText03.mutated_accepted' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg01SourceText03.mutated_accepted

/-- info: 'SvelteStatic.Pkg01SourceText03.Examples.trees_ok' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg01SourceText03.Examples.trees_ok
