/-
  Annex D.3 (SvelteStatic): axiom audit of the work package 03-scoping-08 (`Pkg03Scoping08*.lean`), in the form of
  sec-annex-d-lean-checking. Each `#guard_msgs` fails the build if a theorem depends on anything
  beyond Lean's standard axioms (`propext`, `Classical.choice`, `Quot.sound`). Every theorem of the
  modules is listed, in file order.
-/
import SvelteStatic.Pkg03Scoping08Generics
import SvelteStatic.Pkg03Scoping08Examples

/-- info: 'SvelteStatic.Pkg03Scoping08.gen_flat' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg03Scoping08.gen_flat

/-- info: 'SvelteStatic.Pkg03Scoping08.gen_filterMap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg03Scoping08.gen_filterMap

/-- info: 'SvelteStatic.Pkg03Scoping08.gen_module' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg03Scoping08.gen_module

/-- info: 'SvelteStatic.Pkg03Scoping08.find_gen' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg03Scoping08.find_gen

/-- info: 'SvelteStatic.Pkg03Scoping08.filter_gen' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg03Scoping08.filter_gen

/-- info: 'SvelteStatic.Pkg03Scoping08.r_instance' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg03Scoping08.r_instance

/-- info: 'SvelteStatic.Pkg03Scoping08.r_module' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg03Scoping08.r_module

/-- info: 'SvelteStatic.Pkg03Scoping08.r_inst' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg03Scoping08.r_inst

/-- info: 'SvelteStatic.Pkg03Scoping08.r_mod' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg03Scoping08.r_mod

/-- info: 'SvelteStatic.Pkg03Scoping08.r_moduleFrame' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg03Scoping08.r_moduleFrame

/-- info: 'SvelteStatic.Pkg03Scoping08.r_declared' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg03Scoping08.r_declared

/-- info: 'SvelteStatic.Pkg03Scoping08.r_implicit' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg03Scoping08.r_implicit

/-- info: 'SvelteStatic.Pkg03Scoping08.r_instanceFrame' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg03Scoping08.r_instanceFrame

/-- info: 'SvelteStatic.Pkg03Scoping08.r_moduleEnv' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg03Scoping08.r_moduleEnv

/-- info: 'SvelteStatic.Pkg03Scoping08.r_scopeEnv' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg03Scoping08.r_scopeEnv

/-- info: 'SvelteStatic.Pkg03Scoping08.r_declaredEnv' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg03Scoping08.r_declaredEnv

/-- info: 'SvelteStatic.Pkg03Scoping08.r_instanceEnv' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg03Scoping08.r_instanceEnv

/-- info: 'SvelteStatic.Pkg03Scoping08.r_rootEnv' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg03Scoping08.r_rootEnv

/-- info: 'SvelteStatic.Pkg03Scoping08.r_visits' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg03Scoping08.r_visits

/-- info: 'SvelteStatic.Pkg03Scoping08.r_frags' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg03Scoping08.r_frags

/-- info: 'SvelteStatic.Pkg03Scoping08.r_templateRefs' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg03Scoping08.r_templateRefs

/-- info: 'SvelteStatic.Pkg03Scoping08.r_exportable' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg03Scoping08.r_exportable

/-- info: 'SvelteStatic.Pkg03Scoping08.r_snippets' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg03Scoping08.r_snippets

/-- info: 'SvelteStatic.Pkg03Scoping08.r_refs' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg03Scoping08.r_refs

/-- info: 'SvelteStatic.Pkg03Scoping08.r_classRefs' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg03Scoping08.r_classRefs

/-- info: 'SvelteStatic.Pkg03Scoping08.r_rune' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg03Scoping08.r_rune

/-- info: 'SvelteStatic.Pkg03Scoping08.r_candidate' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg03Scoping08.r_candidate

/-- info: 'SvelteStatic.Pkg03Scoping08.r_free' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg03Scoping08.r_free

/-- info: 'SvelteStatic.Pkg03Scoping08.r_await' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg03Scoping08.r_await

/-- info: 'SvelteStatic.Pkg03Scoping08.r_effective' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg03Scoping08.r_effective

/-- info: 'SvelteStatic.Pkg03Scoping08.r_mode' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg03Scoping08.r_mode

/-- info: 'SvelteStatic.Pkg03Scoping08.r_store' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg03Scoping08.r_store

/-- info: 'SvelteStatic.Pkg03Scoping08.r_storeSub' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg03Scoping08.r_storeSub

/-- info: 'SvelteStatic.Pkg03Scoping08.r_isRune' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg03Scoping08.r_isRune

/-- info: 'SvelteStatic.Pkg03Scoping08.r_mkCtx' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg03Scoping08.r_mkCtx

/-- info: 'SvelteStatic.Pkg03Scoping08.c_inst' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg03Scoping08.c_inst

/-- info: 'SvelteStatic.Pkg03Scoping08.c_mod' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg03Scoping08.c_mod

/-- info: 'SvelteStatic.Pkg03Scoping08.c_memberRoot' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg03Scoping08.c_memberRoot

/-- info: 'SvelteStatic.Pkg03Scoping08.c_bindTarget' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg03Scoping08.c_bindTarget

/-- info: 'SvelteStatic.Pkg03Scoping08.c_reassigned' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg03Scoping08.c_reassigned

/-- info: 'SvelteStatic.Pkg03Scoping08.c_assignCode' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg03Scoping08.c_assignCode

/-- info: 'SvelteStatic.Pkg03Scoping08.t1' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg03Scoping08.t1

/-- info: 'SvelteStatic.Pkg03Scoping08.t2' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg03Scoping08.t2

/-- info: 'SvelteStatic.Pkg03Scoping08.t3' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg03Scoping08.t3

/-- info: 'SvelteStatic.Pkg03Scoping08.t4' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg03Scoping08.t4

/-- info: 'SvelteStatic.Pkg03Scoping08.c_storeDiags' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg03Scoping08.c_storeDiags

/-- info: 'SvelteStatic.Pkg03Scoping08.c_storeNames' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg03Scoping08.c_storeNames

/-- info: 'SvelteStatic.Pkg03Scoping08.t5' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg03Scoping08.t5

/-- info: 'SvelteStatic.Pkg03Scoping08.t6' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg03Scoping08.t6

/-- info: 'SvelteStatic.Pkg03Scoping08.t7' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg03Scoping08.t7

/-- info: 'SvelteStatic.Pkg03Scoping08.c_unmarked' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg03Scoping08.c_unmarked

/-- info: 'SvelteStatic.Pkg03Scoping08.t8' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg03Scoping08.t8

/-- info: 'SvelteStatic.Pkg03Scoping08.t9' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg03Scoping08.t9

/-- info: 'SvelteStatic.Pkg03Scoping08.t10' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg03Scoping08.t10

/-- info: 'SvelteStatic.Pkg03Scoping08.c_runeWalk' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg03Scoping08.c_runeWalk

/-- info: 'SvelteStatic.Pkg03Scoping08.t11' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg03Scoping08.t11

/-- info: 'SvelteStatic.Pkg03Scoping08.t12' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg03Scoping08.t12

/-- info: 'SvelteStatic.Pkg03Scoping08.t13' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg03Scoping08.t13

/-- info: 'SvelteStatic.Pkg03Scoping08.t14' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg03Scoping08.t14

/-- info: 'SvelteStatic.Pkg03Scoping08.t15' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg03Scoping08.t15

/-- info: 'SvelteStatic.Pkg03Scoping08.t16' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg03Scoping08.t16

/-- info: 'SvelteStatic.Pkg03Scoping08.t17' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg03Scoping08.t17

/-- info: 'SvelteStatic.Pkg03Scoping08.t19' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg03Scoping08.t19

/-- info: 'SvelteStatic.Pkg03Scoping08.t18' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg03Scoping08.t18

/-- info: 'SvelteStatic.Pkg03Scoping08.c_base' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg03Scoping08.c_base

/-- info: 'SvelteStatic.Pkg03Scoping08.c_ignores' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg03Scoping08.c_ignores

/-- info: 'SvelteStatic.Pkg03Scoping08.c_withRef' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg03Scoping08.c_withRef

/-- info: 'SvelteStatic.Pkg03Scoping08.c_classNames' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg03Scoping08.c_classNames

/-- info: 'SvelteStatic.Pkg03Scoping08.c_suppressed' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg03Scoping08.c_suppressed

/-- info: 'SvelteStatic.Pkg03Scoping08.c_check' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg03Scoping08.c_check

/-- info: 'SvelteStatic.Pkg03Scoping08.x3' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg03Scoping08.x3

/-- info: 'SvelteStatic.Pkg03Scoping08.x4' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg03Scoping08.x4

/-- info: 'SvelteStatic.Pkg03Scoping08.x_parens' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg03Scoping08.x_parens

/-- info: 'SvelteStatic.Pkg03Scoping08.x8' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg03Scoping08.x8

/-- info: 'SvelteStatic.Pkg03Scoping08.x9' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg03Scoping08.x9

/-- info: 'SvelteStatic.Pkg03Scoping08.x11' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg03Scoping08.x11

/-- info: 'SvelteStatic.Pkg03Scoping08.x13' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg03Scoping08.x13

/-- info: 'SvelteStatic.Pkg03Scoping08.x14' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg03Scoping08.x14

/-- info: 'SvelteStatic.Pkg03Scoping08.x_rules' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg03Scoping08.x_rules

/-- info: 'SvelteStatic.Pkg03Scoping08.c_checkAll' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg03Scoping08.c_checkAll

/-- info: 'SvelteStatic.Pkg03Scoping08.c_componentDiags' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg03Scoping08.c_componentDiags

/-- info: 'SvelteStatic.Pkg03Scoping08.c_creation' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg03Scoping08.c_creation

/-- info: 'SvelteStatic.Pkg03Scoping08.c_full' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg03Scoping08.c_full

/-- info: 'SvelteStatic.Pkg03Scoping08.c_late' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg03Scoping08.c_late

/-- info: 'SvelteStatic.Pkg03Scoping08.c_scriptB' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg03Scoping08.c_scriptB

/-- info: 'SvelteStatic.Pkg03Scoping08.c_nodeB' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg03Scoping08.c_nodeB

/-- info: 'SvelteStatic.Pkg03Scoping08.c_textB' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg03Scoping08.c_textB

/-- info: 'SvelteStatic.Pkg03Scoping08.checkIgnores_drop0' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg03Scoping08.checkIgnores_drop0

/-- info: 'SvelteStatic.Pkg03Scoping08.later_filter' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg03Scoping08.later_filter

/-- info: 'SvelteStatic.Pkg03Scoping08.generics_ignored' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg03Scoping08.generics_ignored
