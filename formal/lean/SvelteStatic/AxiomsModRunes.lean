/-
  Annex D.5 (SvelteStatic): axiom audit of the theorems about the runes of Svelte modules
  (SvelteStatic/ModRunesTheorems.lean, ModRunesWalk.lean and ModRunesParent.lean, sec-annex-d-static-es, sec-svelte-modules,
  sec-runes-early-errors). Each `#guard_msgs` fails the build if a theorem depends on anything
  beyond Lean's standard axioms (`propext`, `Classical.choice`, `Quot.sound`), for example
  `sorryAx` or `Lean.ofReduceBool`. Every theorem of those files is listed here, in their order.
-/

import SvelteStatic.ModRunesTheorems
import SvelteStatic.ModRunesWalk
import SvelteStatic.ModRunesParent

open SvelteCore SvelteStatic SvelteStatic.Es

/-- info: 'SvelteStatic.Es.swList_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms swList_eq

/-- info: 'SvelteStatic.Es.swStmts_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms swStmts_eq

/-- info: 'SvelteStatic.Es.swDecls_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms swDecls_eq

/-- info: 'SvelteStatic.Es.sw_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms sw_eq

/-- info: 'SvelteStatic.Es.siteRefs_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms siteRefs_eq

/-- info: 'SvelteStatic.Es.SOcc.sub' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SOcc.sub

/-- info: 'SvelteStatic.Es.SOcc.ident' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SOcc.ident

/-- info: 'SvelteStatic.Es.mem_listPos' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms mem_listPos

/-- info: 'SvelteStatic.Es.SOcc.callee' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SOcc.callee

/-- info: 'SvelteStatic.Es.SOcc.arg' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SOcc.arg

/-- info: 'SvelteStatic.Es.SOcc.object' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SOcc.object

/-- info: 'SvelteStatic.Es.SOcc.newCallee' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SOcc.newCallee

/-- info: 'SvelteStatic.Es.SOcc.exprStmt' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SOcc.exprStmt

/-- info: 'SvelteStatic.Es.SOcc.chain' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SOcc.chain

/-- info: 'SvelteStatic.Es.SOcc.operand' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SOcc.operand

/-- info: 'SvelteStatic.Es.mem_declPos_init' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms mem_declPos_init

/-- info: 'SvelteStatic.Es.SOcc.declInit' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SOcc.declInit

/-- info: 'SvelteStatic.Es.resolveIn_none_of_undeclared' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms resolveIn_none_of_undeclared

/-- info: 'SvelteStatic.Es.mem_moduleRuneDiags' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms mem_moduleRuneDiags

/-- info: 'SvelteStatic.Es.moduleRuneDiags_sound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms moduleRuneDiags_sound

/-- info: 'SvelteStatic.Es.ofName_state' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms ofName_state

/-- info: 'SvelteStatic.Es.ofName_derived' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms ofName_derived

/-- info: 'SvelteStatic.Es.ofName_effect' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms ofName_effect

/-- info: 'SvelteStatic.Es.ofName_props' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms ofName_props

/-- info: 'SvelteStatic.Es.ofName_propsId' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms ofName_propsId

/-- info: 'SvelteStatic.Es.ofName_host' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms ofName_host

/-- info: 'SvelteStatic.Es.ofName_stateFoo' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms ofName_stateFoo

/-- info: 'SvelteStatic.Es.stateLike_call_invalid' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms stateLike_call_invalid

/-- info: 'SvelteStatic.Es.state_call_ok' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms state_call_ok

/-- info: 'SvelteStatic.Es.modKeypath_span' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms modKeypath_span

/-- info: 'SvelteStatic.Es.no_spread' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms no_spread

/-- info: 'SvelteStatic.Es.effect_call_ok' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms effect_call_ok

/-- info: 'SvelteStatic.Es.effect_call_invalid' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms effect_call_invalid

/-- info: 'SvelteStatic.Es.props_call_invalid' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms props_call_invalid

/-- info: 'SvelteStatic.Es.propsId_call_invalid' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms propsId_call_invalid

/-- info: 'SvelteStatic.Es.host_call_invalid' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms host_call_invalid

/-- info: 'SvelteStatic.Es.state_call_length' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms state_call_length

/-- info: 'SvelteStatic.Es.baseNames_state' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms baseNames_state

/-- info: 'SvelteStatic.Es.baseNames_derived' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms baseNames_derived

/-- info: 'SvelteStatic.Es.baseNames_effect' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms baseNames_effect

/-- info: 'SvelteStatic.Es.baseNames_props' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms baseNames_props

/-- info: 'SvelteStatic.Es.baseNames_host' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms baseNames_host

/-- info: 'SvelteStatic.Es.module_state_argument' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms module_state_argument

/-- info: 'SvelteStatic.Es.module_state_statement' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms module_state_statement

/-- info: 'SvelteStatic.Es.module_state_operand' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms module_state_operand

/-- info: 'SvelteStatic.Es.module_state_declarator' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms module_state_declarator

/-- info: 'SvelteStatic.Es.module_state_optional_call' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms module_state_optional_call

/-- info: 'SvelteStatic.Es.module_effect_statement' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms module_effect_statement

/-- info: 'SvelteStatic.Es.module_effect_argument' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms module_effect_argument

/-- info: 'SvelteStatic.Es.module_props' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms module_props

/-- info: 'SvelteStatic.Es.module_props_id' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms module_props_id

/-- info: 'SvelteStatic.Es.module_host' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms module_host

/-- info: 'SvelteStatic.Es.module_state_length' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms module_state_length

/-- info: 'SvelteStatic.Es.module_rune_argument' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms module_rune_argument

/-- info: 'SvelteStatic.Es.module_rune_new' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms module_rune_new

/-- info: 'SvelteStatic.Es.module_rune_invalid_name' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms module_rune_invalid_name

/-- info: 'SvelteStatic.Es.module_shadowed' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms module_shadowed

/-- info: 'SvelteStatic.Es.SOcc.classMember' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SOcc.classMember

/-- info: 'SvelteStatic.Es.SOcc.fieldValue' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SOcc.fieldValue

/-- info: 'SvelteStatic.Es.mem_stmtPos' depends on axioms: [propext] -/
#guard_msgs in #print axioms mem_stmtPos

/-- info: 'SvelteStatic.Es.SOcc.ctorStmt' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SOcc.ctorStmt

/-- info: 'SvelteStatic.Es.module_constructor_state' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms module_constructor_state

/-- info: 'SvelteStatic.Es.module_constructor_return' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms module_constructor_return

/-- info: 'SvelteStatic.Es.module_field_state' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms module_field_state

/-! ModRunesWalk.lean and ModRunesParent.lean -/

/-- info: 'SvelteStatic.Es.refs_append' depends on axioms: [propext] -/
#guard_msgs in #print axioms refs_append

/-- info: 'SvelteStatic.Es.SimRef.left' depends on axioms: [propext] -/
#guard_msgs in #print axioms SimRef.left

/-- info: 'SvelteStatic.Es.SimRef.right' depends on axioms: [propext] -/
#guard_msgs in #print axioms SimRef.right

/-- info: 'SvelteStatic.Es.simRef_ref' depends on axioms: [propext] -/
#guard_msgs in #print axioms simRef_ref

/-- info: 'SvelteStatic.Es.push_chain' depends on axioms: [propext] -/
#guard_msgs in #print axioms push_chain

/-- info: 'SvelteStatic.Es.enter_chain' depends on axioms: [propext] -/
#guard_msgs in #print axioms enter_chain

/-- info: 'SvelteStatic.Es.enterFn_chain' depends on axioms: [propext] -/
#guard_msgs in #print axioms enterFn_chain

/-- info: 'SvelteStatic.Es.runeArg_chain' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms runeArg_chain

/-- info: 'SvelteStatic.Es.pushIf_chain' depends on axioms: [propext] -/
#guard_msgs in #print axioms pushIf_chain

/-- info: 'SvelteStatic.Es.sw_walk' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms sw_walk

/-- info: 'SvelteStatic.Es.swList_sim' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms swList_sim

/-- info: 'SvelteStatic.Es.swStmts_sim' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms swStmts_sim

/-- info: 'SvelteStatic.Es.swDecls_sim' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms swDecls_sim

/-- info: 'SvelteStatic.Es.siteRefs_walk' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms siteRefs_walk

/-- info: 'SvelteStatic.Es.isModRuneRef_walk' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms isModRuneRef_walk

/-- info: 'SvelteStatic.Es.moduleRuneDiags_walk' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms moduleRuneDiags_walk

/-- info: 'SvelteStatic.Es.here_stmt' depends on axioms: [propext] -/
#guard_msgs in #print axioms here_stmt

/-- info: 'SvelteStatic.Es.here_ctorStmt' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms here_ctorStmt

/-- info: 'SvelteStatic.Es.here_ctorFn' depends on axioms: [propext] -/
#guard_msgs in #print axioms here_ctorFn

/-- info: 'SvelteStatic.Es.inv_child' depends on axioms: [propext] -/
#guard_msgs in #print axioms inv_child

/-- info: 'SvelteStatic.Es.mem_listPos_iff' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms mem_listPos_iff

/-- info: 'SvelteStatic.Es.mem_stmtPos_iff' depends on axioms: [propext] -/
#guard_msgs in #print axioms mem_stmtPos_iff

/-- info: 'SvelteStatic.Es.mem_declPos_iff' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms mem_declPos_iff

/-- info: 'SvelteStatic.Es.declPos_inv' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms declPos_inv

/-- info: 'SvelteStatic.Es.nodeParent_inv' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms nodeParent_inv

/-- info: 'SvelteStatic.Es.stmtNodeParent_inv' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms stmtNodeParent_inv

/-- info: 'SvelteStatic.Es.kid_inv' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms kid_inv

/-- info: 'SvelteStatic.Es.SOcc.inv' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SOcc.inv

/-- info: 'SvelteStatic.Es.validMemberKey_spec' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms validMemberKey_spec

/-- info: 'SvelteStatic.Es.modValidState_valid' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms modValidState_valid

/-- info: 'SvelteStatic.Es.ofName_stateRaw' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms ofName_stateRaw

/-- info: 'SvelteStatic.Es.ofName_derivedBy' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms ofName_derivedBy

/-- info: 'SvelteStatic.Es.ofName_inspectTrace' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms ofName_inspectTrace

/-- info: 'SvelteStatic.Es.baseNames_inspect' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms baseNames_inspect

/-- info: 'SvelteStatic.Es.stateCall_codes' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms stateCall_codes

/-- info: 'SvelteStatic.Es.module_state_accepted' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms module_state_accepted

/-- info: 'SvelteStatic.Es.module_effect_accepted' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms module_effect_accepted

/-- info: 'SvelteStatic.Es.module_inspect_trace_accepted' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms module_inspect_trace_accepted

/-- info: 'SvelteStatic.Es.module_constructor_operand' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms module_constructor_operand
