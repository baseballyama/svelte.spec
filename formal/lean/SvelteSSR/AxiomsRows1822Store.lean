/-
  Annex D.7 (SvelteSSR): axiom audit of `SvelteSSR/Rows1822Claim.lean`, `SvelteSSR/Rows1822Store.lean`
  and `SvelteSSR/Rows1822HydRun.lean` (sec-annex-d-ssr-rows1822-store): the claim of the server's
  nodes by the hydration cursor on the node store, hydration as a program of the renderer derived
  from the client model, followed by the updates of the client model, and the calls of
  `hydratable` of a render that fails at a clobbering call. Each `#guard_msgs` fails the build if a
  theorem depends on anything beyond Lean's standard axioms (`propext`, `Classical.choice`,
  `Quot.sound`), for example `sorryAx`. Every theorem of these files is listed here
  (sec-annex-d-lean-checking).
-/
import SvelteSSR.Rows1822Store
import SvelteSSR.Rows1822HydRun

/-- info: 'SvelteSSR.R1822St.getAttr_filterK' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteSSR.R1822St.getAttr_filterK

/-- info: 'SvelteSSR.R1822St.getAttr_filterK_rev' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteSSR.R1822St.getAttr_filterK_rev

/-- info: 'SvelteSSR.R1822St.getAttr_hA' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteSSR.R1822St.getAttr_hA

/-- info: 'SvelteSSR.R1822St.hAttrProg_ref' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteSSR.R1822St.hAttrProg_ref

/-- info: 'SvelteSSR.R1822St.attrsProg_listenerCalls' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteSSR.R1822St.attrsProg_listenerCalls

/-- info: 'SvelteSSR.R1822St.rems_listenerCalls' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteSSR.R1822St.rems_listenerCalls

/-- info: 'SvelteSSR.R1822St.hAttrProg_listenerCalls' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteSSR.R1822St.hAttrProg_listenerCalls

/-- info: 'SvelteSSR.R1822St.attrsProg_attrCalls' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteSSR.R1822St.attrsProg_attrCalls

/-- info: 'SvelteSSR.R1822St.rems_attrCalls' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteSSR.R1822St.rems_attrCalls

/-- info: 'SvelteSSR.R1822St.hAttrProg_attrCalls' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteSSR.R1822St.hAttrProg_attrCalls

/-- info: 'SvelteSSR.R1822St.insBefore_mid' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteSSR.R1822St.insBefore_mid

/-- info: 'SvelteSSR.R1822St.insertX_new_before' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteSSR.R1822St.insertX_new_before

/-- info: 'SvelteSSR.R1822St.keptA_pre' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteSSR.R1822St.keptA_pre

/-- info: 'SvelteSSR.R1822St.keptA_text' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteSSR.R1822St.keptA_text

/-- info: 'SvelteSSR.R1822St.mem_wPos_text' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteSSR.R1822St.mem_wPos_text

/-- info: 'SvelteSSR.R1822St.hydL_ref' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteSSR.R1822St.hydL_ref

/-- info: 'SvelteSSR.R1822St.hydL_listenerCalls' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteSSR.R1822St.hydL_listenerCalls

/-- info: 'SvelteSSR.R1822St.hydL_attrCalls' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteSSR.R1822St.hydL_attrCalls

/-- info: 'SvelteSSR.R1822St.evsProg_exact' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteSSR.R1822St.evsProg_exact

/-- info: 'SvelteSSR.R1822St.lisP_ref' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteSSR.R1822St.lisP_ref

/-- info: 'SvelteSSR.R1822St.lisPL_ref' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteSSR.R1822St.lisPL_ref

/-- info: 'SvelteSSR.R1822St.hydrate_store' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteSSR.R1822St.hydrate_store

/-- info: 'SvelteSSR.R1822St.keq_refl' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteSSR.R1822St.keq_refl

/-- info: 'SvelteSSR.R1822St.keqL_refl' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteSSR.R1822St.keqL_refl

/-- info: 'SvelteSSR.R1822St.keq_ids' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteSSR.R1822St.keq_ids

/-- info: 'SvelteSSR.R1822St.keqL_ids' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteSSR.R1822St.keqL_ids

/-- info: 'SvelteSSR.R1822St.keqL_mem' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteSSR.R1822St.keqL_mem

/-- info: 'SvelteSSR.R1822St.matchT_keq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteSSR.R1822St.matchT_keq

/-- info: 'SvelteSSR.R1822St.matchL_keq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteSSR.R1822St.matchL_keq

/-- info: 'SvelteSSR.R1822St.lastOr_ne' does not depend on any axioms -/
#guard_msgs in #print axioms SvelteSSR.R1822St.lastOr_ne

/-- info: 'SvelteSSR.R1822St.upd_keeps_k' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteSSR.R1822St.upd_keeps_k

/-- info: 'SvelteSSR.R1822St.hydrate_run_store' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteSSR.R1822St.hydrate_run_store

/-- info: 'SvelteSSR.R1822St.hydrate_run_update_keeps' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteSSR.R1822St.hydrate_run_update_keeps

/-- info: 'SvelteSSR.R1822St.claim_append' does not depend on any axioms -/
#guard_msgs in #print axioms SvelteSSR.R1822St.claim_append

/-- info: 'SvelteSSR.R1822St.claim_sOf' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteSSR.R1822St.claim_sOf

/-- info: 'SvelteSSR.R1822St.claim_sOfL' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteSSR.R1822St.claim_sOfL

/-- info: 'SvelteSSR.R1822St.shDL_append' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteSSR.R1822St.shDL_append

/-- info: 'SvelteSSR.R1822St.shDL_blk1' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteSSR.R1822St.shDL_blk1

/-- info: 'SvelteSSR.R1822St.shDL_rootOut' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteSSR.R1822St.shDL_rootOut

/-- info: 'SvelteSSR.R1822St.shTL_append' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteSSR.R1822St.shTL_append

/-- info: 'SvelteSSR.R1822St.shD_srvOf' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteSSR.R1822St.shD_srvOf

/-- info: 'SvelteSSR.R1822St.shD_srvOfL' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteSSR.R1822St.shD_srvOfL

/-- info: 'SvelteSSR.R1822St.shD_srvItems' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteSSR.R1822St.shD_srvItems

/-- info: 'SvelteSSR.R1822St.ssr_hydrate_store' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteSSR.R1822St.ssr_hydrate_store

/-- info: 'SvelteSSR.HSer.srvRunR_some' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteSSR.HSer.srvRunR_some

/-- info: 'SvelteSSR.HSer.srvRunR_isSome' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteSSR.HSer.srvRunR_isSome

/-- info: 'SvelteSSR.HSer.srvRunR_prod' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteSSR.HSer.srvRunR_prod

/-- info: 'SvelteSSR.HSer.find_append_ne' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteSSR.HSer.find_append_ne

/-- info: 'SvelteSSR.HSer.regSer_skip' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteSSR.HSer.regSer_skip

/-- info: 'SvelteSSR.HSer.regSer_reg' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteSSR.HSer.regSer_reg

/-- info: 'SvelteSSR.HSer.exists_shift' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteSSR.HSer.exists_shift

/-- info: 'SvelteSSR.HSer.srvRunR_none_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteSSR.HSer.srvRunR_none_iff

/-- info: 'SvelteSSR.HSer.render_fails_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteSSR.HSer.render_fails_iff

/-- info: 'SvelteSSR.HSer.render_hydrate_ref' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteSSR.HSer.render_hydrate_ref
