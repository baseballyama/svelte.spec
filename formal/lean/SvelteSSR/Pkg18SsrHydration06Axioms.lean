/-
  Annex D.7 (SvelteSSR), package 18-ssr-hydration-06: axiom audit of `Pkg18SsrHydration06Proofs.lean`
  (sec-annex-d-guarantees).
-/
import SvelteSSR.Pkg18SsrHydration06Proofs
import SvelteSSR.Pkg18SsrHydration06Audit

/-- info: 'SvelteSSR.Pkg18SsrHydration06.sim_bind' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSSR.Pkg18SsrHydration06.sim_bind

/-- info: 'SvelteSSR.Pkg18SsrHydration06.sim_catch' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSSR.Pkg18SsrHydration06.sim_catch

/-- info: 'SvelteSSR.Pkg18SsrHydration06.inst_sim' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSSR.Pkg18SsrHydration06.inst_sim

/-- info: 'SvelteSSR.Pkg18SsrHydration06.instL_sim' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSSR.Pkg18SsrHydration06.instL_sim

/-- info: 'SvelteSSR.Pkg18SsrHydration06.shown_er' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSSR.Pkg18SsrHydration06.shown_er

/-- info: 'SvelteSSR.Pkg18SsrHydration06.shownL_er' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSSR.Pkg18SsrHydration06.shownL_er

/-- info: 'SvelteSSR.Pkg18SsrHydration06.comps_er' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSSR.Pkg18SsrHydration06.comps_er

/-- info: 'SvelteSSR.Pkg18SsrHydration06.compsL_er' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSSR.Pkg18SsrHydration06.compsL_er

/-- info: 'SvelteSSR.Pkg18SsrHydration06.ftNode_er' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSSR.Pkg18SsrHydration06.ftNode_er

/-- info: 'SvelteSSR.Pkg18SsrHydration06.ftList_er' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSSR.Pkg18SsrHydration06.ftList_er

/-- info: 'SvelteSSR.Pkg18SsrHydration06.settleT_er' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSSR.Pkg18SsrHydration06.settleT_er

/-- info: 'SvelteSSR.Pkg18SsrHydration06.settleL_er' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSSR.Pkg18SsrHydration06.settleL_er

/-- info: 'SvelteSSR.Pkg18SsrHydration06.er_er' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSSR.Pkg18SsrHydration06.er_er

/-- info: 'SvelteSSR.Pkg18SsrHydration06.erL_erL' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSSR.Pkg18SsrHydration06.erL_erL

/-- info: 'SvelteSSR.Pkg18SsrHydration06.settle_congr' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSSR.Pkg18SsrHydration06.settle_congr

/-- info: 'SvelteSSR.Pkg18SsrHydration06.post_ok' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSSR.Pkg18SsrHydration06.post_ok

/-- info: 'SvelteSSR.Pkg18SsrHydration06.post_mis' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSSR.Pkg18SsrHydration06.post_mis

/-- info: 'SvelteSSR.Pkg18SsrHydration06.post_bind' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSSR.Pkg18SsrHydration06.post_bind

/-- info: 'SvelteSSR.Pkg18SsrHydration06.runScript_code' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSSR.Pkg18SsrHydration06.runScript_code

/-- info: 'SvelteSSR.Pkg18SsrHydration06.checkTarget_call' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSSR.Pkg18SsrHydration06.checkTarget_call

/-- info: 'SvelteSSR.Pkg18SsrHydration06.inst_post' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSSR.Pkg18SsrHydration06.inst_post

/-- info: 'SvelteSSR.Pkg18SsrHydration06.instL_post' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSSR.Pkg18SsrHydration06.instL_post

/-- info: 'SvelteSSR.Pkg18SsrHydration06.instRoot_shape' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSSR.Pkg18SsrHydration06.instRoot_shape

/-- info: 'SvelteSSR.Pkg18SsrHydration06.mountApp_ok' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSSR.Pkg18SsrHydration06.mountApp_ok

/-- info: 'SvelteSSR.Pkg18SsrHydration06.mountApp_error' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSSR.Pkg18SsrHydration06.mountApp_error

/-- info: 'SvelteSSR.Pkg18SsrHydration06.hydrateRoot_ok' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSSR.Pkg18SsrHydration06.hydrateRoot_ok

/-- info: 'SvelteSSR.Pkg18SsrHydration06.hydrate_cases' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSSR.Pkg18SsrHydration06.hydrate_cases

/-- info: 'SvelteSSR.Pkg18SsrHydration06.obj_er' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSSR.Pkg18SsrHydration06.obj_er

/-- info: 'SvelteSSR.Pkg18SsrHydration06.sameApp_of' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSSR.Pkg18SsrHydration06.sameApp_of

/-- info: 'SvelteSSR.Pkg18SsrHydration06.hydrate_as_mount' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSSR.Pkg18SsrHydration06.hydrate_as_mount

/-- info: 'SvelteSSR.Pkg18SsrHydration06.hydrate_error_as_mount' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSSR.Pkg18SsrHydration06.hydrate_error_as_mount

/-- info: 'SvelteSSR.Pkg18SsrHydration06.recover_as_mount' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSSR.Pkg18SsrHydration06.recover_as_mount

/-- info: 'SvelteSSR.Pkg18SsrHydration06.shown_ft' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSSR.Pkg18SsrHydration06.shown_ft

/-- info: 'SvelteSSR.Pkg18SsrHydration06.shown_ftL' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSSR.Pkg18SsrHydration06.shown_ftL

/-- info: 'SvelteSSR.Pkg18SsrHydration06.hydrate_boundary_error' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSSR.Pkg18SsrHydration06.hydrate_boundary_error

/-- info: 'SvelteSSR.Pkg18SsrHydration06.settleT_events' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSSR.Pkg18SsrHydration06.settleT_events

/-- info: 'SvelteSSR.Pkg18SsrHydration06.settleL_events' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSSR.Pkg18SsrHydration06.settleL_events

/-- info: 'SvelteSSR.Pkg18SsrHydration06.settle_events' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSSR.Pkg18SsrHydration06.settle_events

/-- info: 'SvelteSSR.Pkg18SsrHydration06.lookup_of' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSSR.Pkg18SsrHydration06.lookup_of

/-- info: 'SvelteSSR.Pkg18SsrHydration06.mkObj_changed' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSSR.Pkg18SsrHydration06.mkObj_changed

/-- info: 'SvelteSSR.Pkg18SsrHydration06.mkObj_binding' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSSR.Pkg18SsrHydration06.mkObj_binding

/-- info: 'SvelteSSR.Pkg18SsrHydration06.returns_live' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSSR.Pkg18SsrHydration06.returns_live

/-- info: 'SvelteSSR.Pkg18SsrHydration06.mount_returns' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSSR.Pkg18SsrHydration06.mount_returns

/-- info: 'SvelteSSR.Pkg18SsrHydration06.ret_read' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSSR.Pkg18SsrHydration06.ret_read

/-- info: 'SvelteSSR.Pkg18SsrHydration06.ret_set' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSSR.Pkg18SsrHydration06.ret_set

/-- info: 'SvelteSSR.Pkg18SsrHydration06.comps_ft' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSSR.Pkg18SsrHydration06.comps_ft

/-- info: 'SvelteSSR.Pkg18SsrHydration06.comps_ftL' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSSR.Pkg18SsrHydration06.comps_ftL

/-- info: 'SvelteSSR.Pkg18SsrHydration06.comps_settle' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSSR.Pkg18SsrHydration06.comps_settle

/-- info: 'SvelteSSR.Pkg18SsrHydration06.compsL_settle' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSSR.Pkg18SsrHydration06.compsL_settle

/-- info: 'SvelteSSR.Pkg18SsrHydration06.later_comps' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSSR.Pkg18SsrHydration06.later_comps

/-- info: 'SvelteSSR.Pkg18SsrHydration06.root_good' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSSR.Pkg18SsrHydration06.root_good

/-- info: 'SvelteSSR.Pkg18SsrHydration06.app_good' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSSR.Pkg18SsrHydration06.app_good

/-- info: 'SvelteSSR.Pkg18SsrHydration06.legacy_methods' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSSR.Pkg18SsrHydration06.legacy_methods

/-- info: 'SvelteSSR.Pkg18SsrHydration06.legacy_methods_refs' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSSR.Pkg18SsrHydration06.legacy_methods_refs

/-- info: 'SvelteSSR.Pkg18SsrHydration06.legacy_methods_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSSR.Pkg18SsrHydration06.legacy_methods_iff

/-- info: 'SvelteSSR.Pkg18SsrHydration06.runScript_new' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSSR.Pkg18SsrHydration06.runScript_new

/-- info: 'SvelteSSR.Pkg18SsrHydration06.instRoot_new' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSSR.Pkg18SsrHydration06.instRoot_new

/-- info: 'SvelteSSR.Pkg18SsrHydration06.new_mount' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSSR.Pkg18SsrHydration06.new_mount

/-- info: 'SvelteSSR.Pkg18SsrHydration06.new_hydrate' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSSR.Pkg18SsrHydration06.new_hydrate

/-- info: 'SvelteSSR.Pkg18SsrHydration06.new_only' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSSR.Pkg18SsrHydration06.new_only

/-- info: 'SvelteSSR.Pkg18SsrHydration06.new_only_hydrate' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSSR.Pkg18SsrHydration06.new_only_hydrate

/-- info: 'SvelteSSR.Pkg18SsrHydration06.checkTarget_iff' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSSR.Pkg18SsrHydration06.checkTarget_iff

/-- info: 'SvelteSSR.Pkg18SsrHydration06.Keep.refl' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSSR.Pkg18SsrHydration06.Keep.refl

/-- info: 'SvelteSSR.Pkg18SsrHydration06.Keep.trans' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSSR.Pkg18SsrHydration06.Keep.trans

/-- info: 'SvelteSSR.Pkg18SsrHydration06.keep_bind' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSSR.Pkg18SsrHydration06.keep_bind

/-- info: 'SvelteSSR.Pkg18SsrHydration06.keep_catch' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSSR.Pkg18SsrHydration06.keep_catch

/-- info: 'SvelteSSR.Pkg18SsrHydration06.inst_keep' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSSR.Pkg18SsrHydration06.inst_keep

/-- info: 'SvelteSSR.Pkg18SsrHydration06.instL_keep' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSSR.Pkg18SsrHydration06.instL_keep

/-- info: 'SvelteSSR.Pkg18SsrHydration06.lookup_skip' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSSR.Pkg18SsrHydration06.lookup_skip

/-- info: 'SvelteSSR.Pkg18SsrHydration06.lookup_exports' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSSR.Pkg18SsrHydration06.lookup_exports

/-- info: 'SvelteSSR.Pkg18SsrHydration06.instRoot_cells' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSSR.Pkg18SsrHydration06.instRoot_cells

/-- info: 'SvelteSSR.Pkg18SsrHydration06.ret_init' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSSR.Pkg18SsrHydration06.ret_init

/-- info: 'SvelteSSR.Pkg18SsrHydration06.ret_prop' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSSR.Pkg18SsrHydration06.ret_prop

/-- info: 'SvelteSSR.Pkg18SsrHydration06.runScript_noCtx' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSSR.Pkg18SsrHydration06.runScript_noCtx

/-- info: 'SvelteSSR.Pkg18SsrHydration06.ret_ctx' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSSR.Pkg18SsrHydration06.ret_ctx

/-- info: 'SvelteSSR.Pkg18SsrHydration06.skip_srvN' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSSR.Pkg18SsrHydration06.skip_srvN

/-- info: 'SvelteSSR.Pkg18SsrHydration06.skip_srvL' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSSR.Pkg18SsrHydration06.skip_srvL

/-- info: 'SvelteSSR.Pkg18SsrHydration06.hydrate_boundary' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSSR.Pkg18SsrHydration06.hydrate_boundary

/-- info: 'SvelteSSR.Pkg18SsrHydration06.hydrate_boundary_steps' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSSR.Pkg18SsrHydration06.hydrate_boundary_steps

/-- info: 'SvelteSSR.Pkg18SsrHydration06.inst_new' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSSR.Pkg18SsrHydration06.inst_new

/-- info: 'SvelteSSR.Pkg18SsrHydration06.new_in_boundary' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSSR.Pkg18SsrHydration06.new_in_boundary

/-- info: 'SvelteSSR.Pkg18SsrHydration06.construct_throws' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSSR.Pkg18SsrHydration06.construct_throws

/-- info: 'SvelteSSR.Pkg18SsrHydration06.construct_v4' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSSR.Pkg18SsrHydration06.construct_v4
