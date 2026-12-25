/-
  Annex D.5 (SvelteStatic), package 03-scoping-04: the axioms used by every theorem about the
  classification of dollar references (`Pkg03Scoping04*.lean`). `#guard_msgs` makes the build fail
  if a proof depends on another axiom: only `propext`, `Quot.sound` and `Classical.choice` of the
  Lean core library are allowed.
-/
import SvelteStatic.Pkg03Scoping04Examples
import SvelteStatic.Pkg03Scoping04Command

/-! ## `Pkg03Scoping04Clean.lean` -/

/-- info: 'SvelteStatic.Pkg03Scoping04.Clean.clean_nil' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg03Scoping04.Clean.clean_nil

/-- info: 'SvelteStatic.Pkg03Scoping04.Clean.clean_cons' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg03Scoping04.Clean.clean_cons

/-- info: 'SvelteStatic.Pkg03Scoping04.Clean.clean_append' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg03Scoping04.Clean.clean_append

/-- info: 'SvelteStatic.Pkg03Scoping04.Clean.clean_flatMap' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg03Scoping04.Clean.clean_flatMap

/-- info: 'SvelteStatic.Pkg03Scoping04.Clean.clean_map' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg03Scoping04.Clean.clean_map

/-- info: 'SvelteStatic.Pkg03Scoping04.Clean.clean_filterMap' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg03Scoping04.Clean.clean_filterMap

/-- info: 'SvelteStatic.Pkg03Scoping04.Clean.clean_warn' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg03Scoping04.Clean.clean_warn

/-- info: 'SvelteStatic.Pkg03Scoping04.Clean.cleanO_none' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg03Scoping04.Clean.cleanO_none

/-- info: 'SvelteStatic.Pkg03Scoping04.Clean.cleanO_some' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg03Scoping04.Clean.cleanO_some

/-- info: 'SvelteStatic.Pkg03Scoping04.Clean.cleanO_map' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg03Scoping04.Clean.cleanO_map

/-- info: 'SvelteStatic.Pkg03Scoping04.Clean.clean_toList_map' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg03Scoping04.Clean.clean_toList_map

/-- info: 'SvelteStatic.Pkg03Scoping04.Clean.cleanC_none' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg03Scoping04.Clean.cleanC_none

/-- info: 'SvelteStatic.Pkg03Scoping04.Clean.cleanC_some' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg03Scoping04.Clean.cleanC_some

/-- info: 'SvelteStatic.Pkg03Scoping04.Clean.cleanO_bind' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg03Scoping04.Clean.cleanO_bind

/-- info: 'SvelteStatic.Pkg03Scoping04.Clean.cleanC_checkDeclaredName' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg03Scoping04.Clean.cleanC_checkDeclaredName

/-- info: 'SvelteStatic.Pkg03Scoping04.Clean.clean_checkDollarNames' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg03Scoping04.Clean.clean_checkDollarNames

/-- info: 'SvelteStatic.Pkg03Scoping04.Clean.clean_checkDuplicates' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg03Scoping04.Clean.clean_checkDuplicates

/-- info: 'SvelteStatic.Pkg03Scoping04.Clean.clean_checkDollarSnippets' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg03Scoping04.Clean.clean_checkDollarSnippets

/-- info: 'SvelteStatic.Pkg03Scoping04.Clean.clean_checkArguments' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg03Scoping04.Clean.clean_checkArguments

/-- info: 'SvelteStatic.Pkg03Scoping04.Clean.clean_checkImportsExports' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg03Scoping04.Clean.clean_checkImportsExports

/-- info: 'SvelteStatic.Pkg03Scoping04.Clean.clean_checkMode' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg03Scoping04.Clean.clean_checkMode

/-- info: 'SvelteStatic.Pkg03Scoping04.Clean.cleanC_assignCode' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg03Scoping04.Clean.cleanC_assignCode

/-- info: 'SvelteStatic.Pkg03Scoping04.Clean.clean_checkBinds' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg03Scoping04.Clean.clean_checkBinds

/-- info: 'SvelteStatic.Pkg03Scoping04.Clean.clean_checkAwait' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg03Scoping04.Clean.clean_checkAwait

/-- info: 'SvelteStatic.Pkg03Scoping04.Clean.cleanC_placementCode' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg03Scoping04.Clean.cleanC_placementCode

/-- info: 'SvelteStatic.Pkg03Scoping04.Clean.clean_callDiags' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg03Scoping04.Clean.clean_callDiags

/-- info: 'SvelteStatic.Pkg03Scoping04.Clean.clean_walk' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg03Scoping04.Clean.clean_walk

/-- info: 'SvelteStatic.Pkg03Scoping04.Clean.clean_checkRunes' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg03Scoping04.Clean.clean_checkRunes

/-- info: 'SvelteStatic.Pkg03Scoping04.Clean.clean_checkProps' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg03Scoping04.Clean.clean_checkProps

/-- info: 'SvelteStatic.Pkg03Scoping04.Clean.clean_checkAssignments' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg03Scoping04.Clean.clean_checkAssignments

/-- info: 'SvelteStatic.Pkg03Scoping04.Clean.clean_checkScriptWarnings' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg03Scoping04.Clean.clean_checkScriptWarnings

/-- info: 'SvelteStatic.Pkg03Scoping04.Clean.clean_checkNonReactive' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg03Scoping04.Clean.clean_checkNonReactive

/-- info: 'SvelteStatic.Pkg03Scoping04.Clean.clean_checkLegacy' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg03Scoping04.Clean.clean_checkLegacy

/-- info: 'SvelteStatic.Pkg03Scoping04.Clean.clean_checkAttributeDuplicates' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg03Scoping04.Clean.clean_checkAttributeDuplicates

/-- info: 'SvelteStatic.Pkg03Scoping04.Clean.clean_checkOptionsElement' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg03Scoping04.Clean.clean_checkOptionsElement

/-- info: 'SvelteStatic.Pkg03Scoping04.Clean.clean_checkComponentWide' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg03Scoping04.Clean.clean_checkComponentWide

/-- info: 'SvelteStatic.Pkg03Scoping04.Clean.clean_directiveDiags' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg03Scoping04.Clean.clean_directiveDiags

/-- info: 'SvelteStatic.Pkg03Scoping04.Clean.clean_dups' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg03Scoping04.Clean.clean_dups

/-- info: 'SvelteStatic.Pkg03Scoping04.Clean.clean_legacyElementDiags' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg03Scoping04.Clean.clean_legacyElementDiags

/-- info: 'SvelteStatic.Pkg03Scoping04.Clean.clean_elementDiags' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg03Scoping04.Clean.clean_elementDiags

/-- info: 'SvelteStatic.Pkg03Scoping04.Clean.clean_fragmentDiags' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg03Scoping04.Clean.clean_fragmentDiags

/-- info: 'SvelteStatic.Pkg03Scoping04.Clean.mem_base_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg03Scoping04.Clean.mem_base_iff

/-! ## `Pkg03Scoping04Class.lean` -/

/-- info: 'SvelteStatic.Pkg03Scoping04.isStoreSubscription_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg03Scoping04.isStoreSubscription_iff

/-- info: 'SvelteStatic.Pkg03Scoping04.isDollar_binding' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg03Scoping04.isDollar_binding

/-- info: 'SvelteStatic.Pkg03Scoping04.isDollar_of_rune' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg03Scoping04.isDollar_of_rune

/-- info: 'SvelteStatic.Pkg03Scoping04.isStoreSub_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg03Scoping04.isStoreSub_iff

/-- info: 'SvelteStatic.Pkg03Scoping04.isRune_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg03Scoping04.isRune_iff

/-- info: 'SvelteStatic.Pkg03Scoping04.dollar_cases' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg03Scoping04.dollar_cases

/-- info: 'SvelteStatic.Pkg03Scoping04.meaning_store_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg03Scoping04.meaning_store_iff

/-- info: 'SvelteStatic.Pkg03Scoping04.meaning_rune_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg03Scoping04.meaning_rune_iff

/-- info: 'SvelteStatic.Pkg03Scoping04.declared_store' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg03Scoping04.declared_store

/-- info: 'SvelteStatic.Pkg03Scoping04.declared_store_plain' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg03Scoping04.declared_store_plain

/-- info: 'SvelteStatic.Pkg03Scoping04.undeclared_rune_name' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg03Scoping04.undeclared_rune_name

/-- info: 'SvelteStatic.Pkg03Scoping04.declared_rune_name' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg03Scoping04.declared_rune_name

/-- info: 'SvelteStatic.Pkg03Scoping04.declared_rune_name_prop' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg03Scoping04.declared_rune_name_prop

/-- info: 'SvelteStatic.Pkg03Scoping04.rune_declared_by_rune' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg03Scoping04.rune_declared_by_rune

/-- info: 'SvelteStatic.Pkg03Scoping04.derived_import' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg03Scoping04.derived_import

/-- info: 'SvelteStatic.Pkg03Scoping04.runes_false' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg03Scoping04.runes_false

/-- info: 'SvelteStatic.Pkg03Scoping04.global_store' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg03Scoping04.global_store

/-- info: 'SvelteStatic.Pkg03Scoping04.lookup_unique' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg03Scoping04.lookup_unique

/-- info: 'SvelteStatic.Pkg03Scoping04.top_instance' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg03Scoping04.top_instance

/-- info: 'SvelteStatic.Pkg03Scoping04.top_module' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg03Scoping04.top_module

/-- info: 'SvelteStatic.Pkg03Scoping04.no_initializer' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg03Scoping04.no_initializer

/-- info: 'SvelteStatic.Pkg03Scoping04.declared_rune_name_forms' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg03Scoping04.declared_rune_name_forms

/-- info: 'SvelteStatic.Pkg03Scoping04.declared_rune_name_import' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg03Scoping04.declared_rune_name_import

/-! ## `Pkg03Scoping04Diags.lean` -/

/-- info: 'SvelteStatic.Pkg03Scoping04.First.sub' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg03Scoping04.First.sub

/-- info: 'SvelteStatic.Pkg03Scoping04.first_exists' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg03Scoping04.first_exists

/-- info: 'SvelteStatic.Pkg03Scoping04.storeDiags_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg03Scoping04.storeDiags_eq

/-- info: 'SvelteStatic.Pkg03Scoping04.mem_named' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg03Scoping04.mem_named

/-- info: 'SvelteStatic.Pkg03Scoping04.mem_stepE' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg03Scoping04.mem_stepE

/-- info: 'SvelteStatic.Pkg03Scoping04.take_head' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg03Scoping04.take_head

/-- info: 'SvelteStatic.Pkg03Scoping04.mem_stepF' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg03Scoping04.mem_stepF

/-- info: 'SvelteStatic.Pkg03Scoping04.runesNotOff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg03Scoping04.runesNotOff

/-- info: 'SvelteStatic.Pkg03Scoping04.mem_stepGi' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg03Scoping04.mem_stepGi

/-- info: 'SvelteStatic.Pkg03Scoping04.mem_stepGii' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg03Scoping04.mem_stepGii

/-- info: 'SvelteStatic.Pkg03Scoping04.mem_stepH' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg03Scoping04.mem_stepH

/-- info: 'SvelteStatic.Pkg03Scoping04.isEmpty_false' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg03Scoping04.isEmpty_false

/-- info: 'SvelteStatic.Pkg03Scoping04.passes_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg03Scoping04.passes_iff

/-- info: 'SvelteStatic.Pkg03Scoping04.mem_storeDiags' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg03Scoping04.mem_storeDiags

/-- info: 'SvelteStatic.Pkg03Scoping04.storeDiags_scoped' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg03Scoping04.storeDiags_scoped

/-- info: 'SvelteStatic.Pkg03Scoping04.storeDiags_global' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg03Scoping04.storeDiags_global

/-- info: 'SvelteStatic.Pkg03Scoping04.storeDiags_conflict' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg03Scoping04.storeDiags_conflict

/-- info: 'SvelteStatic.Pkg03Scoping04.storeDiags_module' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg03Scoping04.storeDiags_module

/-- info: 'SvelteStatic.Pkg03Scoping04.storeDiags_named' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg03Scoping04.storeDiags_named

/-- info: 'SvelteStatic.Pkg03Scoping04.mem_checkStores' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg03Scoping04.mem_checkStores

/-- info: 'SvelteStatic.Pkg03Scoping04.Views.same' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg03Scoping04.Views.same

/-- info: 'SvelteStatic.Pkg03Scoping04.check_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg03Scoping04.check_eq

/-- info: 'SvelteStatic.Pkg03Scoping04.mem_checkCtx' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg03Scoping04.mem_checkCtx

/-- info: 'SvelteStatic.Pkg03Scoping04.mem_check_error' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg03Scoping04.mem_check_error

/-- info: 'SvelteStatic.Pkg03Scoping04.not_global' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg03Scoping04.not_global

/-- info: 'SvelteStatic.Pkg03Scoping04.check_scoped_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg03Scoping04.check_scoped_iff

/-- info: 'SvelteStatic.Pkg03Scoping04.check_global_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg03Scoping04.check_global_iff

/-- info: 'SvelteStatic.Pkg03Scoping04.check_module_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg03Scoping04.check_module_iff

/-- info: 'SvelteStatic.Pkg03Scoping04.check_conflict_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg03Scoping04.check_conflict_iff

/-- info: 'SvelteStatic.Pkg03Scoping04.rune_named' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg03Scoping04.rune_named

/-- info: 'SvelteStatic.Pkg03Scoping04.scoped_error' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg03Scoping04.scoped_error

/-- info: 'SvelteStatic.Pkg03Scoping04.scoped_by_frame' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg03Scoping04.scoped_by_frame

/-- info: 'SvelteStatic.Pkg03Scoping04.global_error' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg03Scoping04.global_error

/-- info: 'SvelteStatic.Pkg03Scoping04.module_error' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg03Scoping04.module_error

/-- info: 'SvelteStatic.Pkg03Scoping04.conflict_warning' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg03Scoping04.conflict_warning

/-- info: 'SvelteStatic.Pkg03Scoping04.refsApart_alone' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg03Scoping04.refsApart_alone

/-- info: 'SvelteStatic.Pkg03Scoping04.store_reference_accepted' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg03Scoping04.store_reference_accepted

/-- info: 'SvelteStatic.Pkg03Scoping04.declared_store_accepted' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg03Scoping04.declared_store_accepted

/-- info: 'SvelteStatic.Pkg03Scoping04.global_store_accepted' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg03Scoping04.global_store_accepted

/-! ## `Pkg03Scoping04Trees.lean` -/

/-- info: 'SvelteStatic.Pkg03Scoping04.mem_localSpans' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg03Scoping04.mem_localSpans

/-- info: 'SvelteStatic.Pkg03Scoping04.mem_calleeSpans' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg03Scoping04.mem_calleeSpans

/-- info: 'SvelteStatic.Pkg03Scoping04.mem_argumentSpans' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg03Scoping04.mem_argumentSpans

/-- info: 'SvelteStatic.Pkg03Scoping04.scoped_tree_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg03Scoping04.scoped_tree_iff

/-- info: 'SvelteStatic.Pkg03Scoping04.isCallee_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg03Scoping04.isCallee_iff

/-- info: 'SvelteStatic.Pkg03Scoping04.parentIsCall_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg03Scoping04.parentIsCall_iff

/-- info: 'SvelteStatic.Pkg03Scoping04.scoped_tree_error' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg03Scoping04.scoped_tree_error

/-- info: 'SvelteStatic.Pkg03Scoping04.conflict_tree_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg03Scoping04.conflict_tree_iff

/-- info: 'SvelteStatic.Pkg03Scoping04.module_script_tree_error' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg03Scoping04.module_script_tree_error

/-- info: 'SvelteStatic.Pkg03Scoping04.mem_slotRefs_script' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg03Scoping04.mem_slotRefs_script

/-- info: 'SvelteStatic.Pkg03Scoping04.flatMap_eq' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg03Scoping04.flatMap_eq

/-- info: 'SvelteStatic.Pkg03Scoping04.nodeFrags_js' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg03Scoping04.nodeFrags_js

/-- info: 'SvelteStatic.Pkg03Scoping04.nameRefs_ref' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg03Scoping04.nameRefs_ref

/-- info: 'SvelteStatic.Pkg03Scoping04.slotRefs_complete' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg03Scoping04.slotRefs_complete

/-- info: 'SvelteStatic.Pkg03Scoping04.letBindings_scope' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg03Scoping04.letBindings_scope

/-- info: 'SvelteStatic.Pkg03Scoping04.scoped_by_let' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg03Scoping04.scoped_by_let

/-- info: 'SvelteStatic.Pkg03Scoping04.last_var_rune' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg03Scoping04.last_var_rune

/-- info: 'SvelteStatic.Pkg03Scoping04.last_var_store' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg03Scoping04.last_var_store

/-- info: 'SvelteStatic.Pkg03Scoping04.moduleCheck_es' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg03Scoping04.moduleCheck_es

/-- info: 'SvelteStatic.Pkg03Scoping04.DollarName.length' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg03Scoping04.DollarName.length

/-- info: 'SvelteStatic.Pkg03Scoping04.DollarName.not_global' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg03Scoping04.DollarName.not_global

/-- info: 'SvelteStatic.Pkg03Scoping04.module_dollar_reference' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg03Scoping04.module_dollar_reference

/-- info: 'SvelteStatic.Pkg03Scoping04.onlyNameAt_sound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg03Scoping04.onlyNameAt_sound

/-- info: 'SvelteStatic.Pkg03Scoping04.module_store_error' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg03Scoping04.module_store_error

/-! ## Declarations at the top level, and the number of warnings -/

/-- info: 'SvelteStatic.Pkg03Scoping04.topDeclared_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg03Scoping04.topDeclared_iff

/-- info: 'SvelteStatic.Pkg03Scoping04.topDecl_some' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg03Scoping04.topDecl_some

/-- info: 'SvelteStatic.Pkg03Scoping04.topDecl_none_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg03Scoping04.topDecl_none_iff

/-- info: 'SvelteStatic.Pkg03Scoping04.declared_name_store' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg03Scoping04.declared_name_store

/-- info: 'SvelteStatic.Pkg03Scoping04.mem_storeCheck' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg03Scoping04.mem_storeCheck

/-- info: 'SvelteStatic.Pkg03Scoping04.count_eraseDups' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg03Scoping04.count_eraseDups

/-- info: 'SvelteStatic.Pkg03Scoping04.conflict_once' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg03Scoping04.conflict_once

/-- info: 'SvelteStatic.Pkg03Scoping04.nested_var_declared' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg03Scoping04.nested_var_declared

/-- info: 'SvelteStatic.Pkg03Scoping04.Examples.param_local' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg03Scoping04.Examples.param_local

/-- info: 'SvelteStatic.Pkg03Scoping04.Examples.count_free' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg03Scoping04.Examples.count_free

/-- info: 'SvelteStatic.Pkg03Scoping04.Examples.count_top' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg03Scoping04.Examples.count_top
