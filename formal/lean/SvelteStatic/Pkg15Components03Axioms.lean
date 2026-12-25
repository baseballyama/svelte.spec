/-
  Annex D.3 (SvelteStatic): axiom audit of the package 15-components-03, in the form of
  sec-annex-d-lean-checking. Each `#guard_msgs` fails the build if a theorem depends on anything
  beyond Lean's standard axioms (`propext`, `Classical.choice`, `Quot.sound`). Every theorem of
  `Pkg15Components03.lean`,
  `Pkg15Components03Unresolved.lean`,
  `Pkg15Components03Examples.lean`
  is listed here, in file order.
-/

import SvelteStatic.Pkg15Components03
import SvelteStatic.Pkg15Components03Unresolved
import SvelteStatic.Pkg15Components03Examples

/-- info: 'SvelteStatic.Pkg15Components03.splitDots_cons' does not depend on any axioms -/
#guard_msgs in #print axioms SvelteStatic.Pkg15Components03.splitDots_cons

/-- info: 'SvelteStatic.Pkg15Components03.splitDots_plain' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteStatic.Pkg15Components03.splitDots_plain

/-- info: 'SvelteStatic.Pkg15Components03.splitDots_join' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteStatic.Pkg15Components03.splitDots_join

/-- info: 'SvelteStatic.Pkg15Components03.name_parts' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg15Components03.name_parts

/-- info: 'SvelteStatic.Pkg15Components03.splitDots_spec' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg15Components03.splitDots_spec

/-- info: 'SvelteStatic.Pkg15Components03.name_plain' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg15Components03.name_plain

/-- info: 'SvelteStatic.Pkg15Components03.name_dotted' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg15Components03.name_dotted

/-- info: 'SvelteStatic.Pkg15Components03.rootName_first' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg15Components03.rootName_first

/-- info: 'SvelteStatic.Pkg15Components03.component_occ' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg15Components03.component_occ

/-- info: 'SvelteStatic.Pkg15Components03.component_innermost' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg15Components03.component_innermost

/-- info: 'SvelteStatic.Pkg15Components03.reactiveRune_false' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteStatic.Pkg15Components03.reactiveRune_false

/-- info: 'SvelteStatic.Pkg15Components03.reactive_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg15Components03.reactive_iff

/-- info: 'SvelteStatic.Pkg15Components03.isDynamic_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg15Components03.isDynamic_iff

/-- info: 'SvelteStatic.Pkg15Components03.dynamic_legacy' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg15Components03.dynamic_legacy

/-- info: 'SvelteStatic.Pkg15Components03.let_static' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg15Components03.let_static

/-- info: 'SvelteStatic.Pkg15Components03.component_non_reactive' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg15Components03.component_non_reactive

/-- info: 'SvelteStatic.Pkg15Components03.harmless_parts' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg15Components03.harmless_parts

/-- info: 'SvelteStatic.Pkg15Components03.kept_filterMap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg15Components03.kept_filterMap

/-- info: 'SvelteStatic.Pkg15Components03.kept_filter' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg15Components03.kept_filter

/-- info: 'SvelteStatic.Pkg15Components03.kept_any' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg15Components03.kept_any

/-- info: 'SvelteStatic.Pkg15Components03.drop_storeSub' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg15Components03.drop_storeSub

/-- info: 'SvelteStatic.Pkg15Components03.drop_isRune' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg15Components03.drop_isRune

/-- info: 'SvelteStatic.Pkg15Components03.drop_subs' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg15Components03.drop_subs

/-- info: 'SvelteStatic.Pkg15Components03.drop_checkGlobalRefs' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg15Components03.drop_checkGlobalRefs

/-- info: 'SvelteStatic.Pkg15Components03.drop_checkArguments' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg15Components03.drop_checkArguments

/-- info: 'SvelteStatic.Pkg15Components03.drop_checkAssignments' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg15Components03.drop_checkAssignments

/-- info: 'SvelteStatic.Pkg15Components03.drop_storeDiags' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg15Components03.drop_storeDiags

/-- info: 'SvelteStatic.Pkg15Components03.drop_storeNames' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg15Components03.drop_storeNames

/-- info: 'SvelteStatic.Pkg15Components03.drop_checkStores' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg15Components03.drop_checkStores

/-- info: 'SvelteStatic.Pkg15Components03.drop_checkDollarSnippets' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg15Components03.drop_checkDollarSnippets

/-- info: 'SvelteStatic.Pkg15Components03.drop_reassigned' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg15Components03.drop_reassigned

/-- info: 'SvelteStatic.Pkg15Components03.drop_checkImportsExports' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg15Components03.drop_checkImportsExports

/-- info: 'SvelteStatic.Pkg15Components03.drop_checkMode' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg15Components03.drop_checkMode

/-- info: 'SvelteStatic.Pkg15Components03.drop_runeRefs' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg15Components03.drop_runeRefs

/-- info: 'SvelteStatic.Pkg15Components03.drop_checkRunes' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg15Components03.drop_checkRunes

/-- info: 'SvelteStatic.Pkg15Components03.drop_checkProps' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg15Components03.drop_checkProps

/-- info: 'SvelteStatic.Pkg15Components03.drop_checkNonReactive' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg15Components03.drop_checkNonReactive

/-- info: 'SvelteStatic.Pkg15Components03.drop_stmtRefs' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg15Components03.drop_stmtRefs

/-- info: 'SvelteStatic.Pkg15Components03.drop_checkLegacy' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg15Components03.drop_checkLegacy

/-- info: 'SvelteStatic.Pkg15Components03.drop_base' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg15Components03.drop_base

/-- info: 'SvelteStatic.Pkg15Components03.drop_withRef' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg15Components03.drop_withRef

/-- info: 'SvelteStatic.Pkg15Components03.check_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg15Components03.check_eq

/-- info: 'SvelteStatic.Pkg15Components03.check_drop' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg15Components03.check_drop

/-- info: 'SvelteStatic.Pkg15Components03.unresolved_harmless' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg15Components03.unresolved_harmless

/-- info: 'SvelteStatic.Pkg15Components03.unresolved_accepted' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg15Components03.unresolved_accepted

/-- info: 'SvelteStatic.Pkg15Components03.Examples.scope' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg15Components03.Examples.scope

/-- info: 'SvelteStatic.Pkg15Components03.Examples.name_X' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg15Components03.Examples.name_X

/-- info: 'SvelteStatic.Pkg15Components03.Examples.resolves' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg15Components03.Examples.resolves
