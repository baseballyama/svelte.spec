/-
  Annex D.5 (SvelteStatic), package 03-scoping-10: the axioms used by every theorem about rune callees
  in the module script (`Pkg03Scoping10*.lean`). `#guard_msgs` makes the build fail if a proof depends on
  another axiom: only `propext`, `Quot.sound` and `Classical.choice` of the Lean core library are allowed.
-/
import SvelteStatic.Pkg03Scoping10Examples

/-! ## `Pkg03Scoping10.lean` -/

/-- info: 'SvelteStatic.Pkg03Scoping10.runeCallee_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg03Scoping10.runeCallee_iff

/-- info: 'SvelteStatic.Pkg03Scoping10.nodeFrags_place' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg03Scoping10.nodeFrags_place

/-- info: 'SvelteStatic.Pkg03Scoping10.module_scopes' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg03Scoping10.module_scopes

/-- info: 'SvelteStatic.Pkg03Scoping10.module_binding' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg03Scoping10.module_binding

/-- info: 'SvelteStatic.Pkg03Scoping10.not_store' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg03Scoping10.not_store

/-- info: 'SvelteStatic.Pkg03Scoping10.not_off' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg03Scoping10.not_off

/-- info: 'SvelteStatic.Pkg03Scoping10.is_rune' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg03Scoping10.is_rune

/-- info: 'SvelteStatic.Pkg03Scoping10.only_callees' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg03Scoping10.only_callees

/-- info: 'SvelteStatic.Pkg03Scoping10.ownMode_mkCtx' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg03Scoping10.ownMode_mkCtx

/-- info: 'SvelteStatic.Pkg03Scoping10.ownMode_storeCtx' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg03Scoping10.ownMode_storeCtx

/-- info: 'SvelteStatic.Pkg03Scoping10.mem_runeRefs' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg03Scoping10.mem_runeRefs

/-- info: 'SvelteStatic.Pkg03Scoping10.rune_rules' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg03Scoping10.rune_rules

/-- info: 'SvelteStatic.Pkg03Scoping10.placementCode_error' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg03Scoping10.placementCode_error

/-- info: 'SvelteStatic.Pkg03Scoping10.mem_runeDiags' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg03Scoping10.mem_runeDiags

/-- info: 'SvelteStatic.Pkg03Scoping10.wrong_placement' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg03Scoping10.wrong_placement

/-- info: 'SvelteStatic.Pkg03Scoping10.wrong_arguments' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg03Scoping10.wrong_arguments

/-- info: 'SvelteStatic.Pkg03Scoping10.wrong_spread' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg03Scoping10.wrong_spread

/-- info: 'SvelteStatic.Pkg03Scoping10.wrong_inspect' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg03Scoping10.wrong_inspect

/-- info: 'SvelteStatic.Pkg03Scoping10.wrong_no_arguments' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg03Scoping10.wrong_no_arguments

/-- info: 'SvelteStatic.Pkg03Scoping10.wrong_host' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg03Scoping10.wrong_host

/-- info: 'SvelteStatic.Pkg03Scoping10.declaration_silent' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg03Scoping10.declaration_silent

/-- info: 'SvelteStatic.Pkg03Scoping10.module_props' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg03Scoping10.module_props

/-- info: 'SvelteStatic.Pkg03Scoping10.declares_rune' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg03Scoping10.declares_rune

/-- info: 'SvelteStatic.Pkg03Scoping10.parent_call' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg03Scoping10.parent_call

/-- info: 'SvelteStatic.Pkg03Scoping10.conflict_kept' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg03Scoping10.conflict_kept

/-- info: 'SvelteStatic.Pkg03Scoping10.accepted' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg03Scoping10.accepted

/-- info: 'SvelteStatic.Pkg03Scoping10.legacy_call' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg03Scoping10.legacy_call

/-! ## `Pkg03Scoping10Tree.lean` -/

/-- info: 'SvelteStatic.Pkg03Scoping10.Within.refl' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg03Scoping10.Within.refl

/-- info: 'SvelteStatic.Pkg03Scoping10.Within.push' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg03Scoping10.Within.push

/-- info: 'SvelteStatic.Pkg03Scoping10.Within.label' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg03Scoping10.Within.label

/-- info: 'SvelteStatic.Pkg03Scoping10.kids_within' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg03Scoping10.kids_within

/-- info: 'SvelteStatic.Pkg03Scoping10.sw_within' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg03Scoping10.sw_within

/-- info: 'SvelteStatic.Pkg03Scoping10.site_scopes' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg03Scoping10.site_scopes

/-- info: 'SvelteStatic.Pkg03Scoping10.runes_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg03Scoping10.runes_iff

/-- info: 'SvelteStatic.Pkg03Scoping10.runes_of_option' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg03Scoping10.runes_of_option

/-- info: 'SvelteStatic.Pkg03Scoping10.source_runes' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg03Scoping10.source_runes

/-- info: 'SvelteStatic.Pkg03Scoping10.unbound_of_free' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg03Scoping10.unbound_of_free

/-- info: 'SvelteStatic.Pkg03Scoping10.call_site' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg03Scoping10.call_site

/-- info: 'SvelteStatic.Pkg03Scoping10.calleeRune' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg03Scoping10.calleeRune

/-- info: 'SvelteStatic.Pkg03Scoping10.store_elsewhere' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg03Scoping10.store_elsewhere

/-- info: 'SvelteStatic.Pkg03Scoping10.legacy_not_rune' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg03Scoping10.legacy_not_rune

/-- info: 'SvelteStatic.Pkg03Scoping10.moduleFrag_mem' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg03Scoping10.moduleFrag_mem

/-- info: 'SvelteStatic.Pkg03Scoping10.instance_not_module' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg03Scoping10.instance_not_module

/-- info: 'SvelteStatic.Pkg03Scoping10.module_runeAt' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg03Scoping10.module_runeAt

/-- info: 'SvelteStatic.Pkg03Scoping10.module_stateCall' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg03Scoping10.module_stateCall

/-- info: 'SvelteStatic.Pkg03Scoping10.module_runeCall' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg03Scoping10.module_runeCall

/-- info: 'SvelteStatic.Pkg03Scoping10.module_state_diags' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg03Scoping10.module_state_diags

/-- info: 'SvelteStatic.Pkg03Scoping10.module_derived_diags' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg03Scoping10.module_derived_diags

/-- info: 'SvelteStatic.Pkg03Scoping10.module_state_variable' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg03Scoping10.module_state_variable

/-! ## `Pkg03Scoping10Examples.lean` -/

/-- info: 'SvelteStatic.Pkg03Scoping10.Examples.tree_diags' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg03Scoping10.Examples.tree_diags

/-- info: 'SvelteStatic.Pkg03Scoping10.Examples.tree_legacy' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg03Scoping10.Examples.tree_legacy

/-- info: 'SvelteStatic.Pkg03Scoping10.Examples.tree_unbound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg03Scoping10.Examples.tree_unbound

/-! ## Theorems that the package adds to earlier modules -/

/-- info: 'SvelteStatic.Pkg03Scoping04.notCallee_place' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg03Scoping04.notCallee_place

/-- info: 'SvelteStatic.Pkg03Scoping04.notCallee_name' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg03Scoping04.notCallee_name

/-- info: 'SvelteStatic.Pkg03Scoping04.not_rune_of_store' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg03Scoping04.not_rune_of_store

/-- info: 'SvelteStatic.Pkg03Scoping04.store_or_rune' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg03Scoping04.store_or_rune

/-- info: 'SvelteStatic.Pkg03Scoping04.runesOff_legacy' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg03Scoping04.runesOff_legacy

/-- info: 'SvelteStatic.Pkg05DerivedEffects01.Prog.isRune_of_free' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg05DerivedEffects01.Prog.isRune_of_free
