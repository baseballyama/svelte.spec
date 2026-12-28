/-
  Annex D.6 (SvelteRender): axiom audit of the package 00-front-21, in the form of
  sec-annex-d-lean-checking. Each `#guard_msgs` fails the build if a theorem depends on anything beyond
  Lean's standard axioms (`propext`, `Classical.choice`, `Quot.sound`). Every theorem of the modules
  `SvelteRender/Pkg00Front21*.lean` is listed here, in the order of the imports.
-/
import SvelteRender.Pkg00Front21Examples

/-- info: 'SvelteRender.Pkg00Front21.js_kind' does not depend on any axioms -/
#guard_msgs in #print axioms SvelteRender.Pkg00Front21.js_kind

/-- info: 'SvelteRender.Pkg00Front21.js_priv' does not depend on any axioms -/
#guard_msgs in #print axioms SvelteRender.Pkg00Front21.js_priv

/-- info: 'SvelteRender.Pkg00Front21.js_suspends' does not depend on any axioms -/
#guard_msgs in #print axioms SvelteRender.Pkg00Front21.js_suspends

/-- info: 'SvelteRender.Pkg00Front21.js_tracks' does not depend on any axioms -/
#guard_msgs in #print axioms SvelteRender.Pkg00Front21.js_tracks

/-- info: 'SvelteRender.Pkg00Front21.js_used' does not depend on any axioms -/
#guard_msgs in #print axioms SvelteRender.Pkg00Front21.js_used

/-- info: 'SvelteRender.Pkg00Front21.js_checksEq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg00Front21.js_checksEq

/-- info: 'SvelteRender.Pkg00Front21.js_runeOf' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg00Front21.js_runeOf

/-- info: 'SvelteRender.Pkg00Front21.js_initRune' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg00Front21.js_initRune

/-- info: 'SvelteRender.Pkg00Front21.js_loggedOf' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg00Front21.js_loggedOf

/-- info: 'SvelteRender.Pkg00Front21.js_ctorField' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg00Front21.js_ctorField

/-- info: 'SvelteRender.Pkg00Front21.js_ctorStmts' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg00Front21.js_ctorStmts

/-- info: 'SvelteRender.Pkg00Front21.js_ctorFields' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg00Front21.js_ctorFields

/-- info: 'SvelteRender.Pkg00Front21.js_ctorNames' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg00Front21.js_ctorNames

/-- info: 'SvelteRender.Pkg00Front21.js_alwaysPut' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteRender.Pkg00Front21.js_alwaysPut

/-- info: 'SvelteRender.Pkg00Front21.repeats_nil' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg00Front21.repeats_nil

/-- info: 'SvelteRender.Pkg00Front21.compL_isEmpty' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg00Front21.compL_isEmpty

/-- info: 'SvelteRender.Pkg00Front21.compL_length' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg00Front21.compL_length

/-- info: 'SvelteRender.Pkg00Front21.compRune_neutral' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg00Front21.compRune_neutral

/-- info: 'SvelteRender.Pkg00Front21.compAssign_neutral' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg00Front21.compAssign_neutral

/-- info: 'SvelteRender.Pkg00Front21.compCall_neutral' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg00Front21.compCall_neutral

/-- info: 'SvelteRender.Pkg00Front21.compMember_neutral' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg00Front21.compMember_neutral

/-- info: 'SvelteRender.Pkg00Front21.isSpread_comp' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg00Front21.isSpread_comp

/-- info: 'SvelteRender.Pkg00Front21.isHole_comp' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg00Front21.isHole_comp

/-- info: 'SvelteRender.Pkg00Front21.isRest_comp' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg00Front21.isRest_comp

/-- info: 'SvelteRender.Pkg00Front21.hoisted_comp' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg00Front21.hoisted_comp

/-- info: 'SvelteRender.Pkg00Front21.isDefault_comp' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg00Front21.isDefault_comp

/-- info: 'SvelteRender.Pkg00Front21.findIdx_comp' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg00Front21.findIdx_comp

/-- info: 'SvelteRender.Pkg00Front21.boundOf_comp' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg00Front21.boundOf_comp

/-- info: 'SvelteRender.Pkg00Front21.boundL_comp' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg00Front21.boundL_comp

/-- info: 'SvelteRender.Pkg00Front21.declOf_comp' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg00Front21.declOf_comp

/-- info: 'SvelteRender.Pkg00Front21.declL_comp' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg00Front21.declL_comp

/-- info: 'SvelteRender.Pkg00Front21.headVars_comp' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg00Front21.headVars_comp

/-- info: 'SvelteRender.Pkg00Front21.headLex_comp' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg00Front21.headLex_comp

/-- info: 'SvelteRender.Pkg00Front21.varOf_comp' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg00Front21.varOf_comp

/-- info: 'SvelteRender.Pkg00Front21.varL_comp' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg00Front21.varL_comp

/-- info: 'SvelteRender.Pkg00Front21.lexOf_comp' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg00Front21.lexOf_comp

/-- info: 'SvelteRender.Pkg00Front21.lexL_comp' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg00Front21.lexL_comp

/-- info: 'SvelteRender.Pkg00Front21.privL_append' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg00Front21.privL_append

/-- info: 'SvelteRender.Pkg00Front21.privL_slots' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg00Front21.privL_slots

/-- info: 'SvelteRender.Pkg00Front21.privOf_comp' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg00Front21.privOf_comp

/-- info: 'SvelteRender.Pkg00Front21.privL_comp' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg00Front21.privL_comp

/-- info: 'SvelteRender.Pkg00Front21.rawRef_get' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg00Front21.rawRef_get

/-- info: 'SvelteRender.Pkg00Front21.lastV_one' does not depend on any axioms -/
#guard_msgs in #print axioms SvelteRender.Pkg00Front21.lastV_one

/-- info: 'SvelteRender.Pkg00Front21.val_get' does not depend on any axioms -/
#guard_msgs in #print axioms SvelteRender.Pkg00Front21.val_get

/-- info: 'SvelteRender.Pkg00Front21.unit_get' does not depend on any axioms -/
#guard_msgs in #print axioms SvelteRender.Pkg00Front21.unit_get

/-- info: 'SvelteRender.Pkg00Front21.out_arg' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg00Front21.out_arg

/-- info: 'SvelteRender.Pkg00Front21.out_ident' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg00Front21.out_ident

/-- info: 'SvelteRender.Pkg00Front21.out_rt1' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg00Front21.out_rt1

/-- info: 'SvelteRender.Pkg00Front21.out_rt2' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg00Front21.out_rt2

/-- info: 'SvelteRender.Pkg00Front21.out_getJ' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg00Front21.out_getJ

/-- info: 'SvelteRender.Pkg00Front21.out_signalJ' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg00Front21.out_signalJ

/-- info: 'SvelteRender.Pkg00Front21.out_writeJ' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg00Front21.out_writeJ

/-- info: 'SvelteRender.Pkg00Front21.out_priv' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg00Front21.out_priv

/-- info: 'SvelteRender.Pkg00Front21.out_thisPriv' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg00Front21.out_thisPriv

/-- info: 'SvelteRender.Pkg00Front21.varTgt' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg00Front21.varTgt

/-- info: 'SvelteRender.Pkg00Front21.stateTgt' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg00Front21.stateTgt

/-- info: 'SvelteRender.Pkg00Front21.fieldTgt' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg00Front21.fieldTgt

/-- info: 'SvelteRender.Pkg00Front21.evMembers_accessorJ' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg00Front21.evMembers_accessorJ

/-- info: 'SvelteRender.Pkg00Front21.evMembers_slotsJ' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg00Front21.evMembers_slotsJ

/-- info: 'SvelteRender.Pkg00Front21.out_thunk' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg00Front21.out_thunk

/-- info: 'SvelteRender.Pkg00Front21.out_asyncThunk' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg00Front21.out_asyncThunk

/-- info: 'SvelteRender.Pkg00Front21.out_rt0' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg00Front21.out_rt0

/-- info: 'SvelteRender.Pkg00Front21.out_undef' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg00Front21.out_undef

/-- info: 'SvelteRender.Pkg00Front21.out_await' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg00Front21.out_await

/-- info: 'SvelteRender.Pkg00Front21.out_seq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg00Front21.out_seq

/-- info: 'SvelteRender.Pkg00Front21.out_array' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg00Front21.out_array

/-- info: 'SvelteRender.Pkg00Front21.out_init' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg00Front21.out_init

/-- info: 'SvelteRender.Pkg00Front21.out_letv' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg00Front21.out_letv

/-- info: 'SvelteRender.Pkg00Front21.out_orElse' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg00Front21.out_orElse

/-- info: 'SvelteRender.Pkg00Front21.out_restOf' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg00Front21.out_restOf

/-- info: 'SvelteRender.Pkg00Front21.out_propOf' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg00Front21.out_propOf

/-- info: 'SvelteRender.Pkg00Front21.evVs_cons' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg00Front21.evVs_cons

/-- info: 'SvelteRender.Pkg00Front21.compD_other' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg00Front21.compD_other

/-- info: 'SvelteRender.Pkg00Front21.comp_field' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg00Front21.comp_field

/-- info: 'SvelteRender.Pkg00Front21.out_compRune' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg00Front21.out_compRune

/-- info: 'SvelteRender.Pkg00Front21.compRune_val' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg00Front21.compRune_val

/-- info: 'SvelteRender.Pkg00Front21.compRune_mode' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg00Front21.compRune_mode

/-- info: 'SvelteRender.Pkg00Front21.compD_new' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg00Front21.compD_new

/-- info: 'SvelteRender.Pkg00Front21.ev_comp' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg00Front21.ev_comp

/-- info: 'SvelteRender.Pkg00Front21.compD_ok' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg00Front21.compD_ok

/-- info: 'SvelteRender.Pkg00Front21.compEl_ok' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg00Front21.compEl_ok

/-- info: 'SvelteRender.Pkg00Front21.compDP_ok' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg00Front21.compDP_ok

/-- info: 'SvelteRender.Pkg00Front21.compDE_ok' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg00Front21.compDE_ok

/-- info: 'SvelteRender.Pkg00Front21.evVs_comp' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg00Front21.evVs_comp

/-- info: 'SvelteRender.Pkg00Front21.evStrs_comp' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg00Front21.evStrs_comp

/-- info: 'SvelteRender.Pkg00Front21.evArgs_comp' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg00Front21.evArgs_comp

/-- info: 'SvelteRender.Pkg00Front21.evProps_comp' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg00Front21.evProps_comp

/-- info: 'SvelteRender.Pkg00Front21.evPats_comp' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg00Front21.evPats_comp

/-- info: 'SvelteRender.Pkg00Front21.evElems_comp' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg00Front21.evElems_comp

/-- info: 'SvelteRender.Pkg00Front21.evKeys_comp' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg00Front21.evKeys_comp

/-- info: 'SvelteRender.Pkg00Front21.evL_comp' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg00Front21.evL_comp

/-- info: 'SvelteRender.Pkg00Front21.hoist_comp' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg00Front21.hoist_comp

/-- info: 'SvelteRender.Pkg00Front21.evMembers_comp' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg00Front21.evMembers_comp

/-- info: 'SvelteRender.Pkg00Front21.evCaught_comp' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg00Front21.evCaught_comp

/-- info: 'SvelteRender.Pkg00Front21.evSel_comp' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg00Front21.evSel_comp

/-- info: 'SvelteRender.Pkg00Front21.evFrom_comp' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg00Front21.evFrom_comp

/-- info: 'SvelteRender.Pkg00Front21.esRune_toEs' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg00Front21.esRune_toEs

/-- info: 'SvelteRender.Pkg00Front21.esInit_toEs' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg00Front21.esInit_toEs

/-- info: 'SvelteRender.Pkg00Front21.infoOf_kind' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg00Front21.infoOf_kind

/-- info: 'SvelteRender.Pkg00Front21.infoOf_unchecked' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg00Front21.infoOf_unchecked

/-- info: 'SvelteRender.Pkg00Front21.infoOf_free' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg00Front21.infoOf_free

/-- info: 'SvelteRender.Pkg00Front21.each_congr' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg00Front21.each_congr

/-- info: 'SvelteRender.Pkg00Front21.evMod_compRec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg00Front21.evMod_compRec

/-- info: 'SvelteRender.Pkg00Front21.module_compiles' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg00Front21.module_compiles

/-- info: 'SvelteRender.Pkg00Front21.isSig_toTs' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteRender.Pkg00Front21.isSig_toTs

/-- info: 'SvelteRender.Pkg00Front21.removed_toTs' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteRender.Pkg00Front21.removed_toTs

/-- info: 'SvelteRender.Pkg00Front21.isThis_toTs' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg00Front21.isThis_toTs

/-- info: 'SvelteRender.Pkg00Front21.elision_strip' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg00Front21.elision_strip

/-- info: 'SvelteRender.Pkg00Front21.elision_gone' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteRender.Pkg00Front21.elision_gone

/-- info: 'SvelteRender.Pkg00Front21.removed_single' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteRender.Pkg00Front21.removed_single

/-- info: 'SvelteRender.Pkg00Front21.erase_single' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg00Front21.erase_single

/-- info: 'SvelteRender.Pkg00Front21.eraseL_append' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg00Front21.eraseL_append

/-- info: 'SvelteRender.Pkg00Front21.eraseL_quasis' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg00Front21.eraseL_quasis

/-- info: 'SvelteRender.Pkg00Front21.erase_head' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg00Front21.erase_head

/-- info: 'SvelteRender.Pkg00Front21.toEsE_cons' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteRender.Pkg00Front21.toEsE_cons

/-- info: 'SvelteRender.Pkg00Front21.strip_toEs' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg00Front21.strip_toEs

/-- info: 'SvelteRender.Pkg00Front21.stripL_toEs' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg00Front21.stripL_toEs

/-- info: 'SvelteRender.Pkg00Front21.stripP_toEs' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg00Front21.stripP_toEs

/-- info: 'SvelteRender.Pkg00Front21.stripE_toEs' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg00Front21.stripE_toEs

/-- info: 'SvelteRender.Pkg00Front21.item_strip' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg00Front21.item_strip

/-- info: 'SvelteRender.Pkg00Front21.strip_source' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg00Front21.strip_source

/-- info: 'SvelteRender.Pkg00Front21.ts_module_compiles' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg00Front21.ts_module_compiles

/-- info: 'SvelteRender.Pkg00Front21.strip_none' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg00Front21.strip_none

/-- info: 'SvelteRender.Pkg00Front21.fieldRef_recv' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteRender.Pkg00Front21.fieldRef_recv

/-- info: 'SvelteRender.Pkg00Front21.call_private' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg00Front21.call_private

/-- info: 'SvelteRender.Pkg00Front21.tag_private' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg00Front21.tag_private
