/-
  Annex D.3 (SvelteStatic): axiom audit of the package 04-state-01, in the form of
  sec-annex-d-lean-checking. Each `#guard_msgs` fails the build if a theorem depends on anything
  beyond Lean's standard axioms (`propext`, `Classical.choice`, `Quot.sound`). Every theorem of
  `Pkg04State01.lean`, `Pkg04State01Tree.lean`, `Pkg04State01Clean.lean`,
  `Pkg04State01Component.lean` and `Pkg04State01Usage.lean` is listed here, in file order.
-/

import SvelteStatic.Pkg04State01Tree
import SvelteStatic.Pkg04State01Usage

/-- info: 'SvelteStatic.Pkg04State01.callG_some' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg04State01.callG_some

/-- info: 'SvelteStatic.Pkg04State01.callG_none' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg04State01.callG_none

/-- info: 'SvelteStatic.Pkg04State01.modCallCodes_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg04State01.modCallCodes_eq

/-- info: 'SvelteStatic.Pkg04State01.modKeypathCodes_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg04State01.modKeypathCodes_eq

/-- info: 'SvelteStatic.Pkg04State01.callDiags_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg04State01.callDiags_eq

/-- info: 'SvelteStatic.Pkg04State01.walk_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg04State01.walk_eq

/-- info: 'SvelteStatic.Pkg04State01.runeDiags_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg04State01.runeDiags_eq

/-- info: 'SvelteStatic.Pkg04State01.keypath_nil' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg04State01.keypath_nil

/-- info: 'SvelteStatic.Pkg04State01.keypath_computed' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg04State01.keypath_computed

/-- info: 'SvelteStatic.Pkg04State01.keypath_callee' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg04State01.keypath_callee

/-- info: 'SvelteStatic.Pkg04State01.keypath_member' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg04State01.keypath_member

/-- info: 'SvelteStatic.Pkg04State01.runeCallAt_member' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg04State01.runeCallAt_member

/-- info: 'SvelteStatic.Pkg04State01.not_runeCallAt_nil' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg04State01.not_runeCallAt_nil

/-- info: 'SvelteStatic.Pkg04State01.not_runeCallAt_computed' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg04State01.not_runeCallAt_computed

/-- info: 'SvelteStatic.Pkg04State01.runeCallAt_callee' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg04State01.runeCallAt_callee

/-- info: 'SvelteStatic.Pkg04State01.runeErr_member' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg04State01.runeErr_member

/-- info: 'SvelteStatic.Pkg04State01.mem_callG' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg04State01.mem_callG

/-- info: 'SvelteStatic.Pkg04State01.mem_codesG' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg04State01.mem_codesG

/-- info: 'SvelteStatic.Pkg04State01.memberStep_some' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteStatic.Pkg04State01.memberStep_some

/-- info: 'SvelteStatic.Pkg04State01.memberStep_none' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteStatic.Pkg04State01.memberStep_none

/-- info: 'SvelteStatic.Pkg04State01.ofName_some' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg04State01.ofName_some

/-- info: 'SvelteStatic.Pkg04State01.name_dots' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg04State01.name_dots

/-- info: 'SvelteStatic.Pkg04State01.two_dots' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg04State01.two_dots

/-- info: 'SvelteStatic.Pkg04State01.one_dot' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg04State01.one_dot

/-- info: 'SvelteStatic.Pkg04State01.inspect_with' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg04State01.inspect_with

/-- info: 'SvelteStatic.Pkg04State01.base_isRuneName' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg04State01.base_isRuneName

/-- info: 'SvelteStatic.Pkg04State01.RunePath.rootOf' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg04State01.RunePath.rootOf

/-- info: 'SvelteStatic.Pkg04State01.rune_callee' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg04State01.rune_callee

/-- info: 'SvelteStatic.Pkg04State01.listPos_st' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg04State01.listPos_st

/-- info: 'SvelteStatic.Pkg04State01.listPos_size' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg04State01.listPos_size

/-- info: 'SvelteStatic.Pkg04State01.stmtPos_st' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteStatic.Pkg04State01.stmtPos_st

/-- info: 'SvelteStatic.Pkg04State01.stmtPos_size' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg04State01.stmtPos_size

/-- info: 'SvelteStatic.Pkg04State01.declPos_st' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg04State01.declPos_st

/-- info: 'SvelteStatic.Pkg04State01.declPos_size' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg04State01.declPos_size

/-- info: 'SvelteStatic.Pkg04State01.kids_size' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg04State01.kids_size

/-- info: 'SvelteStatic.Pkg04State01.sw_pos' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg04State01.sw_pos

/-- info: 'SvelteStatic.Pkg04State01.mem_siteRefs' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg04State01.mem_siteRefs

/-- info: 'SvelteStatic.Pkg04State01.rootPos_st' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg04State01.rootPos_st

/-- info: 'SvelteStatic.Pkg04State01.outer' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg04State01.outer

/-- info: 'SvelteStatic.Pkg04State01.Keypath.snoc' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg04State01.Keypath.snoc

/-- info: 'SvelteStatic.Pkg04State01.climb' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg04State01.climb

/-- info: 'SvelteStatic.Pkg04State01.descend' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg04State01.descend

/-- info: 'SvelteStatic.Pkg04State01.runeAt_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg04State01.runeAt_iff

/-- info: 'SvelteStatic.Pkg04State01.mem_module_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg04State01.mem_module_iff

/-- info: 'SvelteStatic.Pkg04State01.memberOf_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg04State01.memberOf_iff

/-- info: 'SvelteStatic.Pkg04State01.exists_ref' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg04State01.exists_ref

/-- info: 'SvelteStatic.Pkg04State01.computedProperty_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg04State01.computedProperty_iff

/-- info: 'SvelteStatic.Pkg04State01.member_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg04State01.member_iff

/-- info: 'SvelteStatic.Pkg04State01.renamed_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg04State01.renamed_iff

/-- info: 'SvelteStatic.Pkg04State01.removedStateIs_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg04State01.removedStateIs_iff

/-- info: 'SvelteStatic.Pkg04State01.invalidName_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg04State01.invalidName_iff

/-- info: 'SvelteStatic.Pkg04State01.st_nil_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg04State01.st_nil_iff

/-- info: 'SvelteStatic.Pkg04State01.missingParentheses_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg04State01.missingParentheses_iff

/-- info: 'SvelteStatic.Pkg04State01.missingParentheses_argument' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg04State01.missingParentheses_argument

/-- info: 'SvelteStatic.Pkg04State01.getRuneNameEs_call' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg04State01.getRuneNameEs_call

/-- info: 'SvelteStatic.Pkg04State01.runeCall_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg04State01.runeCall_iff

/-- info: 'SvelteStatic.Pkg04State01.hidden_iff' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg04State01.hidden_iff

/-- info: 'SvelteStatic.Pkg04State01.call_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg04State01.call_iff

/-- info: 'SvelteStatic.Pkg04State01.spread_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg04State01.spread_iff

/-- info: 'SvelteStatic.Pkg04State01.noArguments_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg04State01.noArguments_iff

/-- info: 'SvelteStatic.Pkg04State01.argsAllowed_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg04State01.argsAllowed_iff

/-- info: 'SvelteStatic.Pkg04State01.argumentsLength_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg04State01.argumentsLength_iff

/-- info: 'SvelteStatic.Pkg04State01.noArguments_rejected' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg04State01.noArguments_rejected

/-- info: 'SvelteStatic.Pkg04State01.argumentsState' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg04State01.argumentsState

/-- info: 'SvelteStatic.Pkg04State01.argumentsSnapshotEager' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg04State01.argumentsSnapshotEager

/-- info: 'SvelteStatic.Pkg04State01.arguments_accepted' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg04State01.arguments_accepted

/-- info: 'SvelteStatic.Pkg04State01.shadowed_module' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg04State01.shadowed_module

/-- info: 'SvelteStatic.Pkg04State01.shadowed_getRuneName' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg04State01.shadowed_getRuneName

/-- info: 'SvelteStatic.Pkg04State01.runePath_diags' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg04State01.runePath_diags

/-- info: 'SvelteStatic.Pkg04State01.optionalCall_static' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg04State01.optionalCall_static

/-- info: 'SvelteStatic.Pkg04State01.Clean.clean_nil' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteStatic.Pkg04State01.Clean.clean_nil

/-- info: 'SvelteStatic.Pkg04State01.Clean.clean_cons' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteStatic.Pkg04State01.Clean.clean_cons

/-- info: 'SvelteStatic.Pkg04State01.Clean.clean_append' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteStatic.Pkg04State01.Clean.clean_append

/-- info: 'SvelteStatic.Pkg04State01.Clean.clean_flatMap' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg04State01.Clean.clean_flatMap

/-- info: 'SvelteStatic.Pkg04State01.Clean.clean_map' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg04State01.Clean.clean_map

/-- info: 'SvelteStatic.Pkg04State01.Clean.clean_filterMap' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg04State01.Clean.clean_filterMap

/-- info: 'SvelteStatic.Pkg04State01.Clean.clean_warn' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg04State01.Clean.clean_warn

/-- info: 'SvelteStatic.Pkg04State01.Clean.cleanO_none' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteStatic.Pkg04State01.Clean.cleanO_none

/-- info: 'SvelteStatic.Pkg04State01.Clean.cleanO_some' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteStatic.Pkg04State01.Clean.cleanO_some

/-- info: 'SvelteStatic.Pkg04State01.Clean.cleanO_map' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteStatic.Pkg04State01.Clean.cleanO_map

/-- info: 'SvelteStatic.Pkg04State01.Clean.clean_toList_map' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteStatic.Pkg04State01.Clean.clean_toList_map

/-- info: 'SvelteStatic.Pkg04State01.Clean.cleanC_none' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteStatic.Pkg04State01.Clean.cleanC_none

/-- info: 'SvelteStatic.Pkg04State01.Clean.cleanC_some' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteStatic.Pkg04State01.Clean.cleanC_some

/-- info: 'SvelteStatic.Pkg04State01.Clean.cleanO_bind' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteStatic.Pkg04State01.Clean.cleanO_bind

/-- info: 'SvelteStatic.Pkg04State01.Clean.clean_checkDuplicates' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg04State01.Clean.clean_checkDuplicates

/-- info: 'SvelteStatic.Pkg04State01.Clean.cleanC_checkDeclaredName' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg04State01.Clean.cleanC_checkDeclaredName

/-- info: 'SvelteStatic.Pkg04State01.Clean.clean_checkDollarNames' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg04State01.Clean.clean_checkDollarNames

/-- info: 'SvelteStatic.Pkg04State01.Clean.clean_checkGlobalRefs' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg04State01.Clean.clean_checkGlobalRefs

/-- info: 'SvelteStatic.Pkg04State01.Clean.clean_checkArguments' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg04State01.Clean.clean_checkArguments

/-- info: 'SvelteStatic.Pkg04State01.Clean.clean_storeDiags' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg04State01.Clean.clean_storeDiags

/-- info: 'SvelteStatic.Pkg04State01.Clean.clean_checkStores' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg04State01.Clean.clean_checkStores

/-- info: 'SvelteStatic.Pkg04State01.Clean.clean_checkDollarSnippets' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg04State01.Clean.clean_checkDollarSnippets

/-- info: 'SvelteStatic.Pkg04State01.Clean.clean_checkImportsExports' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg04State01.Clean.clean_checkImportsExports

/-- info: 'SvelteStatic.Pkg04State01.Clean.clean_checkMode' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg04State01.Clean.clean_checkMode

/-- info: 'SvelteStatic.Pkg04State01.Clean.cleanC_assignCode' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg04State01.Clean.cleanC_assignCode

/-- info: 'SvelteStatic.Pkg04State01.Clean.clean_checkBinds' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg04State01.Clean.clean_checkBinds

/-- info: 'SvelteStatic.Pkg04State01.Clean.clean_checkAwait' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg04State01.Clean.clean_checkAwait

/-- info: 'SvelteStatic.Pkg04State01.Clean.cleanC_placementCode' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg04State01.Clean.cleanC_placementCode

/-- info: 'SvelteStatic.Pkg04State01.Clean.clean_checkProps' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg04State01.Clean.clean_checkProps

/-- info: 'SvelteStatic.Pkg04State01.Clean.clean_checkAssignments' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg04State01.Clean.clean_checkAssignments

/-- info: 'SvelteStatic.Pkg04State01.Clean.clean_checkScriptWarnings' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg04State01.Clean.clean_checkScriptWarnings

/-- info: 'SvelteStatic.Pkg04State01.Clean.clean_checkNonReactive' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg04State01.Clean.clean_checkNonReactive

/-- info: 'SvelteStatic.Pkg04State01.Clean.clean_checkLegacy' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg04State01.Clean.clean_checkLegacy

/-- info: 'SvelteStatic.Pkg04State01.Clean.clean_checkAttributeDuplicates' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg04State01.Clean.clean_checkAttributeDuplicates

/-- info: 'SvelteStatic.Pkg04State01.Clean.clean_checkOptionsElement' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg04State01.Clean.clean_checkOptionsElement

/-- info: 'SvelteStatic.Pkg04State01.Clean.clean_checkComponentWide' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg04State01.Clean.clean_checkComponentWide

/-- info: 'SvelteStatic.Pkg04State01.Clean.clean_directiveDiags' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg04State01.Clean.clean_directiveDiags

/-- info: 'SvelteStatic.Pkg04State01.Clean.clean_dups' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg04State01.Clean.clean_dups

/-- info: 'SvelteStatic.Pkg04State01.Clean.clean_legacyElementDiags' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg04State01.Clean.clean_legacyElementDiags

/-- info: 'SvelteStatic.Pkg04State01.Clean.clean_elementDiags' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg04State01.Clean.clean_elementDiags

/-- info: 'SvelteStatic.Pkg04State01.Clean.clean_checkTemplate' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg04State01.Clean.clean_checkTemplate

/-- info: 'SvelteStatic.Pkg04State01.mem_runeRefs' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg04State01.mem_runeRefs

/-- info: 'SvelteStatic.Pkg04State01.compPlace_free' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg04State01.compPlace_free

/-- info: 'SvelteStatic.Pkg04State01.compExtra_free' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteStatic.Pkg04State01.compExtra_free

/-- info: 'SvelteStatic.Pkg04State01.mem_runeDiags' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg04State01.mem_runeDiags

/-- info: 'SvelteStatic.Pkg04State01.mem_checkRunes' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg04State01.mem_checkRunes

/-- info: 'SvelteStatic.Pkg04State01.mem_base' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg04State01.mem_base

/-- info: 'SvelteStatic.Pkg04State01.runeCode_error' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteStatic.Pkg04State01.runeCode_error

/-- info: 'SvelteStatic.Pkg04State01.check_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg04State01.check_iff

/-- info: 'SvelteStatic.Pkg04State01.shadowed_component' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg04State01.shadowed_component

/-- info: 'SvelteStatic.Pkg04State01.shadowed_check' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg04State01.shadowed_check

/-- info: 'SvelteStatic.Pkg04State01.shadowed_getRuneName_component' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg04State01.shadowed_getRuneName_component

/-- info: 'SvelteStatic.Pkg04State01.oneG_plain' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteStatic.Pkg04State01.oneG_plain

/-- info: 'SvelteStatic.Pkg04State01.codesG_plain' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg04State01.codesG_plain

/-- info: 'SvelteStatic.Pkg04State01.compPlace_plain' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg04State01.compPlace_plain

/-- info: 'SvelteStatic.Pkg04State01.optionalCall_component' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg04State01.optionalCall_component

/-- info: 'SvelteStatic.Pkg04State01.runesFalse_classification' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg04State01.runesFalse_classification

/-- info: 'SvelteStatic.Pkg04State01.runesFalse_no_rune_errors' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg04State01.runesFalse_no_rune_errors

/-- info: 'SvelteStatic.Pkg04State01.runesFalse_checkRunes' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg04State01.runesFalse_checkRunes

/-- info: 'SvelteStatic.Pkg04State01.runesFalse_store_accepted' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg04State01.runesFalse_store_accepted

/-- info: 'SvelteStatic.Pkg04State01.Usage.nil' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteStatic.Pkg04State01.Usage.nil

/-- info: 'SvelteStatic.Pkg04State01.Usage.cons' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteStatic.Pkg04State01.Usage.cons

/-- info: 'SvelteStatic.Pkg04State01.Usage.append' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteStatic.Pkg04State01.Usage.append

/-- info: 'SvelteStatic.Pkg04State01.Usage.flatMap' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg04State01.Usage.flatMap

/-- info: 'SvelteStatic.Pkg04State01.Usage.map' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg04State01.Usage.map

/-- info: 'SvelteStatic.Pkg04State01.Usage.filterMap' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg04State01.Usage.filterMap

/-- info: 'SvelteStatic.Pkg04State01.Usage.warn' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg04State01.Usage.warn

/-- info: 'SvelteStatic.Pkg04State01.Usage.noneO' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteStatic.Pkg04State01.Usage.noneO

/-- info: 'SvelteStatic.Pkg04State01.Usage.someO' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteStatic.Pkg04State01.Usage.someO

/-- info: 'SvelteStatic.Pkg04State01.Usage.noneC' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteStatic.Pkg04State01.Usage.noneC

/-- info: 'SvelteStatic.Pkg04State01.Usage.someC' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteStatic.Pkg04State01.Usage.someC

/-- info: 'SvelteStatic.Pkg04State01.Usage.mapO' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteStatic.Pkg04State01.Usage.mapO

/-- info: 'SvelteStatic.Pkg04State01.Usage.toListMap' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteStatic.Pkg04State01.Usage.toListMap

/-- info: 'SvelteStatic.Pkg04State01.Usage.validateFlat_clean' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg04State01.Usage.validateFlat_clean

/-- info: 'SvelteStatic.Pkg04State01.Usage.checkValue_clean' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg04State01.Usage.checkValue_clean

/-- info: 'SvelteStatic.Pkg04State01.Usage.foldlM_clean' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg04State01.Usage.foldlM_clean

/-- info: 'SvelteStatic.Pkg04State01.Usage.validate_clean' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg04State01.Usage.validate_clean

/-- info: 'SvelteStatic.Pkg04State01.Usage.checkCompileOptions_clean' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg04State01.Usage.checkCompileOptions_clean

/-- info: 'SvelteStatic.Pkg04State01.Usage.validateTagName_clean' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg04State01.Usage.validateTagName_clean

/-- info: 'SvelteStatic.Pkg04State01.Usage.ite_error' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteStatic.Pkg04State01.Usage.ite_error

/-- info: 'SvelteStatic.Pkg04State01.Usage.readCustomElement_clean' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg04State01.Usage.readCustomElement_clean

/-- info: 'SvelteStatic.Pkg04State01.Usage.checkOptionsAttributes_clean' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg04State01.Usage.checkOptionsAttributes_clean

/-- info: 'SvelteStatic.Pkg04State01.Usage.checkCustomElementProps_clean' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg04State01.Usage.checkCustomElementProps_clean

/-- info: 'SvelteStatic.Pkg04State01.Usage.checkStructure_clean' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg04State01.Usage.checkStructure_clean

/-- info: 'SvelteStatic.Pkg04State01.Usage.checkPlacement_clean' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg04State01.Usage.checkPlacement_clean

/-- info: 'SvelteStatic.Pkg04State01.Usage.checkAutoClosed_clean' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg04State01.Usage.checkAutoClosed_clean

/-- info: 'SvelteStatic.Pkg04State01.Usage.checkElements_clean' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg04State01.Usage.checkElements_clean

/-- info: 'SvelteStatic.Pkg04State01.Usage.validateBindTarget_clean' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg04State01.Usage.validateBindTarget_clean

/-- info: 'SvelteStatic.Pkg04State01.Usage.checkBindings_clean' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg04State01.Usage.checkBindings_clean

/-- info: 'SvelteStatic.Pkg04State01.Usage.checkTags_clean' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg04State01.Usage.checkTags_clean

/-- info: 'SvelteStatic.Pkg04State01.Usage.checkCustomRenderer_clean' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg04State01.Usage.checkCustomRenderer_clean

/-- info: 'SvelteStatic.Pkg04State01.Usage.checkTypeScript_clean' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg04State01.Usage.checkTypeScript_clean

/-- info: 'SvelteStatic.Pkg04State01.Usage.checkBidi_clean' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg04State01.Usage.checkBidi_clean

/-- info: 'SvelteStatic.Pkg04State01.Usage.ignoreWordCode_clean' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg04State01.Usage.ignoreWordCode_clean

/-- info: 'SvelteStatic.Pkg04State01.Usage.wordDiags_clean' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg04State01.Usage.wordDiags_clean

/-- info: 'SvelteStatic.Pkg04State01.Usage.checkIgnoreWords_clean' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg04State01.Usage.checkIgnoreWords_clean

/-- info: 'SvelteStatic.Pkg04State01.Usage.complexDiags_clean' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg04State01.Usage.complexDiags_clean

/-- info: 'SvelteStatic.Pkg04State01.Usage.ruleDiags_clean' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg04State01.Usage.ruleDiags_clean

/-- info: 'SvelteStatic.Pkg04State01.Usage.nodesDiags_clean' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg04State01.Usage.nodesDiags_clean

/-- info: 'SvelteStatic.Pkg04State01.Usage.nodeDiags_clean' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg04State01.Usage.nodeDiags_clean

/-- info: 'SvelteStatic.Pkg04State01.legacy_isStoreSubscription' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg04State01.legacy_isStoreSubscription

/-- info: 'SvelteStatic.Pkg04State01.mem_checkRuneUsage' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg04State01.mem_checkRuneUsage

/-- info: 'SvelteStatic.Pkg04State01.invalidUsage_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg04State01.invalidUsage_iff

/-- info: 'SvelteStatic.Pkg04State01.invalidUsage_instance' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg04State01.invalidUsage_instance

/-- info: 'SvelteStatic.Pkg04State01.invalidUsage_runes' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg04State01.invalidUsage_runes

/-- info: 'SvelteStatic.Pkg04State01.legacy_no_export_errors' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStatic.Pkg04State01.legacy_no_export_errors
