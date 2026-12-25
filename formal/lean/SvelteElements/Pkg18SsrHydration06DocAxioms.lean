/-
  Annex D.12 (SvelteElements), package 18-ssr-hydration-06: axiom audit of `Pkg18SsrHydration06Doc.lean`
  (sec-annex-d-guarantees).
-/
import SvelteElements.Pkg18SsrHydration06Doc
import SvelteElements.Pkg18SsrHydration06DocEvents

/-- info: 'SvelteElements.Pkg18SsrHydration06Doc.docX_create' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteElements.Pkg18SsrHydration06Doc.docX_create

/-- info: 'SvelteElements.Pkg18SsrHydration06Doc.exec_inv' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteElements.Pkg18SsrHydration06Doc.exec_inv

/-- info: 'SvelteElements.Pkg18SsrHydration06Doc.parentOf_upd' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteElements.Pkg18SsrHydration06Doc.parentOf_upd

/-- info: 'SvelteElements.Pkg18SsrHydration06Doc.parentOf_detach' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteElements.Pkg18SsrHydration06Doc.parentOf_detach

/-- info: 'SvelteElements.Pkg18SsrHydration06Doc.parentOf_insert_ne' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteElements.Pkg18SsrHydration06Doc.parentOf_insert_ne

/-- info: 'SvelteElements.Pkg18SsrHydration06Doc.parentOf_insert_self' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteElements.Pkg18SsrHydration06Doc.parentOf_insert_self

/-- info: 'SvelteElements.Pkg18SsrHydration06Doc.climb_iff' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteElements.Pkg18SsrHydration06Doc.climb_iff

/-- info: 'SvelteElements.Pkg18SsrHydration06Doc.up_add' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteElements.Pkg18SsrHydration06Doc.up_add

/-- info: 'SvelteElements.Pkg18SsrHydration06Doc.pigeon' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteElements.Pkg18SsrHydration06Doc.pigeon

/-- info: 'SvelteElements.Pkg18SsrHydration06Doc.bound_parent' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteElements.Pkg18SsrHydration06Doc.bound_parent

/-- info: 'SvelteElements.Pkg18SsrHydration06Doc.up_short' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteElements.Pkg18SsrHydration06Doc.up_short

/-- info: 'SvelteElements.Pkg18SsrHydration06Doc.climb_step' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteElements.Pkg18SsrHydration06Doc.climb_step

/-- info: 'SvelteElements.Pkg18SsrHydration06Doc.climb_self' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteElements.Pkg18SsrHydration06Doc.climb_self

/-- info: 'SvelteElements.Pkg18SsrHydration06Doc.bound_upd' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteElements.Pkg18SsrHydration06Doc.bound_upd

/-- info: 'SvelteElements.Pkg18SsrHydration06Doc.ins_docInv' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteElements.Pkg18SsrHydration06Doc.ins_docInv

/-- info: 'SvelteElements.Pkg18SsrHydration06Doc.insX_ind' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteElements.Pkg18SsrHydration06Doc.insX_ind

/-- info: 'SvelteElements.Pkg18SsrHydration06Doc.exec_docInv' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteElements.Pkg18SsrHydration06Doc.exec_docInv

/-- info: 'SvelteElements.Pkg18SsrHydration06Doc.docs_up' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteElements.Pkg18SsrHydration06Doc.docs_up

/-- info: 'SvelteElements.Pkg18SsrHydration06Doc.upd_attrs' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteElements.Pkg18SsrHydration06Doc.upd_attrs

/-- info: 'SvelteElements.Pkg18SsrHydration06Doc.upd_evs' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteElements.Pkg18SsrHydration06Doc.upd_evs

/-- info: 'SvelteElements.Pkg18SsrHydration06Doc.upd_attrPatch' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteElements.Pkg18SsrHydration06Doc.upd_attrPatch

/-- info: 'SvelteElements.Pkg18SsrHydration06Doc.upd_mountNode' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteElements.Pkg18SsrHydration06Doc.upd_mountNode

/-- info: 'SvelteElements.Pkg18SsrHydration06Doc.upd_mountList' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteElements.Pkg18SsrHydration06Doc.upd_mountList

/-- info: 'SvelteElements.Pkg18SsrHydration06Doc.pos_mem_posT' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteElements.Pkg18SsrHydration06Doc.pos_mem_posT

/-- info: 'SvelteElements.Pkg18SsrHydration06Doc.posL_append' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteElements.Pkg18SsrHydration06Doc.posL_append

/-- info: 'SvelteElements.Pkg18SsrHydration06Doc.upd_removeAll' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteElements.Pkg18SsrHydration06Doc.upd_removeAll

/-- info: 'SvelteElements.Pkg18SsrHydration06Doc.pick_ge' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteElements.Pkg18SsrHydration06Doc.pick_ge

/-- info: 'SvelteElements.Pkg18SsrHydration06Doc.upd_patchP' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteElements.Pkg18SsrHydration06Doc.upd_patchP

/-- info: 'SvelteElements.Pkg18SsrHydration06Doc.upd_updL' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteElements.Pkg18SsrHydration06Doc.upd_updL

/-- info: 'SvelteElements.Pkg18SsrHydration06Doc.resP_ge' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteElements.Pkg18SsrHydration06Doc.resP_ge

/-- info: 'SvelteElements.Pkg18SsrHydration06Doc.resL_ge' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteElements.Pkg18SsrHydration06Doc.resL_ge

/-- info: 'SvelteElements.Pkg18SsrHydration06Doc.upd_chain' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteElements.Pkg18SsrHydration06Doc.upd_chain

/-- info: 'SvelteElements.Pkg18SsrHydration06Doc.upd_runProg' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteElements.Pkg18SsrHydration06Doc.upd_runProg

/-- info: 'SvelteElements.Pkg18SsrHydration06Doc.climb_host' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteElements.Pkg18SsrHydration06Doc.climb_host

/-- info: 'SvelteElements.Pkg18SsrHydration06Doc.kind_upd' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteElements.Pkg18SsrHydration06Doc.kind_upd

/-- info: 'SvelteElements.Pkg18SsrHydration06Doc.kind_detach' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteElements.Pkg18SsrHydration06Doc.kind_detach

/-- info: 'SvelteElements.Pkg18SsrHydration06Doc.withText_type' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteElements.Pkg18SsrHydration06Doc.withText_type

/-- info: 'SvelteElements.Pkg18SsrHydration06Doc.withAttr_type' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteElements.Pkg18SsrHydration06Doc.withAttr_type

/-- info: 'SvelteElements.Pkg18SsrHydration06Doc.withoutAttr_type' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteElements.Pkg18SsrHydration06Doc.withoutAttr_type

/-- info: 'SvelteElements.Pkg18SsrHydration06Doc.host_upd' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteElements.Pkg18SsrHydration06Doc.host_upd

/-- info: 'SvelteElements.Pkg18SsrHydration06Doc.host_ins' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteElements.Pkg18SsrHydration06Doc.host_ins

/-- info: 'SvelteElements.Pkg18SsrHydration06Doc.insX_eq' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteElements.Pkg18SsrHydration06Doc.insX_eq

/-- info: 'SvelteElements.Pkg18SsrHydration06Doc.range_get' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteElements.Pkg18SsrHydration06Doc.range_get

/-- info: 'SvelteElements.Pkg18SsrHydration06Doc.hasType_lt' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteElements.Pkg18SsrHydration06Doc.hasType_lt

/-- info: 'SvelteElements.Pkg18SsrHydration06Doc.exec_ref' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteElements.Pkg18SsrHydration06Doc.exec_ref

/-- info: 'SvelteElements.Pkg18SsrHydration06Doc.insX_same' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteElements.Pkg18SsrHydration06Doc.insX_same

/-- info: 'SvelteElements.Pkg18SsrHydration06Doc.exec_forget' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteElements.Pkg18SsrHydration06Doc.exec_forget

/-- info: 'SvelteElements.Pkg18SsrHydration06Doc.pathTo_up' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteElements.Pkg18SsrHydration06Doc.pathTo_up

/-- info: 'SvelteElements.Pkg18SsrHydration06Doc.dispatch_path' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteElements.Pkg18SsrHydration06Doc.dispatch_path

/-- info: 'SvelteElements.Pkg18SsrHydration06Doc.mount_other_document' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteElements.Pkg18SsrHydration06Doc.mount_other_document

/-- info: 'SvelteElements.Pkg18SsrHydration06Doc.exec_calls' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteElements.Pkg18SsrHydration06Doc.exec_calls

/-- info: 'SvelteElements.Pkg18SsrHydration06Doc.Has.mono' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in #print axioms SvelteElements.Pkg18SsrHydration06Doc.Has.mono

/-- info: 'SvelteElements.Pkg18SsrHydration06Doc.calls_attrs' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteElements.Pkg18SsrHydration06Doc.calls_attrs

/-- info: 'SvelteElements.Pkg18SsrHydration06Doc.calls_evs' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteElements.Pkg18SsrHydration06Doc.calls_evs

/-- info: 'SvelteElements.Pkg18SsrHydration06Doc.calls_attrPatch' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteElements.Pkg18SsrHydration06Doc.calls_attrPatch

/-- info: 'SvelteElements.Pkg18SsrHydration06Doc.calls_removeAll' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteElements.Pkg18SsrHydration06Doc.calls_removeAll

/-- info: 'SvelteElements.Pkg18SsrHydration06Doc.mount_calls' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteElements.Pkg18SsrHydration06Doc.mount_calls

/-- info: 'SvelteElements.Pkg18SsrHydration06Doc.mountL_calls' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteElements.Pkg18SsrHydration06Doc.mountL_calls

/-- info: 'SvelteElements.Pkg18SsrHydration06Doc.elsL_append' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteElements.Pkg18SsrHydration06Doc.elsL_append

/-- info: 'SvelteElements.Pkg18SsrHydration06Doc.pick_els' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteElements.Pkg18SsrHydration06Doc.pick_els

/-- info: 'SvelteElements.Pkg18SsrHydration06Doc.patch_calls' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteElements.Pkg18SsrHydration06Doc.patch_calls

/-- info: 'SvelteElements.Pkg18SsrHydration06Doc.upd_calls' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteElements.Pkg18SsrHydration06Doc.upd_calls

/-- info: 'SvelteElements.Pkg18SsrHydration06Doc.chain_calls' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteElements.Pkg18SsrHydration06Doc.chain_calls

/-- info: 'SvelteElements.Pkg18SsrHydration06Doc.run_calls' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteElements.Pkg18SsrHydration06Doc.run_calls

/-- info: 'SvelteElements.Pkg18SsrHydration06Doc.lays_up' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteElements.Pkg18SsrHydration06Doc.lays_up

/-- info: 'SvelteElements.Pkg18SsrHydration06Doc.laysL_up' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteElements.Pkg18SsrHydration06Doc.laysL_up

/-- info: 'SvelteElements.Pkg18SsrHydration06Doc.handlers_run' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteElements.Pkg18SsrHydration06Doc.handlers_run
