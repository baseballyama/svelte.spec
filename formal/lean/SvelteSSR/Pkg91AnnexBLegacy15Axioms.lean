/-
  Annex D.7 (SvelteSSR), package 91-annex-b-legacy-15: axiom audit of the theorems of the package
  (sec-annex-d-guarantees).
-/
import SvelteSSR.Pkg91AnnexBLegacy15Reqs
import SvelteSSR.Pkg91AnnexBLegacy15Examples

/-- info: 'SvelteSSR.Pkg91AnnexBLegacy15.completionCsp_sync' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSSR.Pkg91AnnexBLegacy15.completionCsp_sync

/-- info: 'SvelteSSR.Pkg91AnnexBLegacy15.renderCsp_sync' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSSR.Pkg91AnnexBLegacy15.renderCsp_sync

/-- info: 'SvelteSSR.Pkg91AnnexBLegacy15.perform_sync' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSSR.Pkg91AnnexBLegacy15.perform_sync

/-- info: 'SvelteSSR.Pkg91AnnexBLegacy15.sync_hashes' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSSR.Pkg91AnnexBLegacy15.sync_hashes

/-- info: 'SvelteSSR.Pkg91AnnexBLegacy15.renderCsp_ok' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSSR.Pkg91AnnexBLegacy15.renderCsp_ok

/-- info: 'SvelteSSR.Pkg91AnnexBLegacy15.perform_async' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSSR.Pkg91AnnexBLegacy15.perform_async

/-- info: 'SvelteSSR.Pkg91AnnexBLegacy15.render_context' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSSR.Pkg91AnnexBLegacy15.render_context

/-- info: 'SvelteSSR.Pkg91AnnexBLegacy15.rParams_values' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSSR.Pkg91AnnexBLegacy15.rParams_values

/-- info: 'SvelteSSR.Pkg91AnnexBLegacy15.render_props' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSSR.Pkg91AnnexBLegacy15.render_props

/-- info: 'SvelteSSR.Pkg91AnnexBLegacy15.boundary_transform' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSSR.Pkg91AnnexBLegacy15.boundary_transform

/-- info: 'SvelteSSR.Pkg91AnnexBLegacy15.boundary_no_transform' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSSR.Pkg91AnnexBLegacy15.boundary_no_transform

/-- info: 'SvelteSSR.Pkg91AnnexBLegacy15.Same.refl' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSSR.Pkg91AnnexBLegacy15.Same.refl

/-- info: 'SvelteSSR.Pkg91AnnexBLegacy15.keeps_pure' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSSR.Pkg91AnnexBLegacy15.keeps_pure

/-- info: 'SvelteSSR.Pkg91AnnexBLegacy15.keeps_bind' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSSR.Pkg91AnnexBLegacy15.keeps_bind

/-- info: 'SvelteSSR.Pkg91AnnexBLegacy15.Same.bind' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSSR.Pkg91AnnexBLegacy15.Same.bind

/-- info: 'SvelteSSR.Pkg91AnnexBLegacy15.keeps_ctxRef' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSSR.Pkg91AnnexBLegacy15.keeps_ctxRef

/-- info: 'SvelteSSR.Pkg91AnnexBLegacy15.keeps_closed' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSSR.Pkg91AnnexBLegacy15.keeps_closed

/-- info: 'SvelteSSR.Pkg91AnnexBLegacy15.keeps_ev' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSSR.Pkg91AnnexBLegacy15.keeps_ev

/-- info: 'SvelteSSR.Pkg91AnnexBLegacy15.keeps_evAt' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSSR.Pkg91AnnexBLegacy15.keeps_evAt

/-- info: 'SvelteSSR.Pkg91AnnexBLegacy15.keeps_rAttrs' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSSR.Pkg91AnnexBLegacy15.keeps_rAttrs

/-- info: 'SvelteSSR.Pkg91AnnexBLegacy15.keeps_rExprs' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSSR.Pkg91AnnexBLegacy15.keeps_rExprs

/-- info: 'SvelteSSR.Pkg91AnnexBLegacy15.keeps_rArgs' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSSR.Pkg91AnnexBLegacy15.keeps_rArgs

/-- info: 'SvelteSSR.Pkg91AnnexBLegacy15.keeps_allocs' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSSR.Pkg91AnnexBLegacy15.keeps_allocs

/-- info: 'SvelteSSR.Pkg91AnnexBLegacy15.keeps_rParams' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSSR.Pkg91AnnexBLegacy15.keeps_rParams

/-- info: 'SvelteSSR.Pkg91AnnexBLegacy15.same_rScript' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSSR.Pkg91AnnexBLegacy15.same_rScript

/-- info: 'SvelteSSR.Pkg91AnnexBLegacy15.same_settle' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSSR.Pkg91AnnexBLegacy15.same_settle

/-- info: 'SvelteSSR.Pkg91AnnexBLegacy15.same_rItems' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSSR.Pkg91AnnexBLegacy15.same_rItems

/-- info: 'SvelteSSR.Pkg91AnnexBLegacy15.keeps_writeBack' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSSR.Pkg91AnnexBLegacy15.keeps_writeBack

/-- info: 'SvelteSSR.Pkg91AnnexBLegacy15.same_guard' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSSR.Pkg91AnnexBLegacy15.same_guard

/-- info: 'SvelteSSR.Pkg91AnnexBLegacy15.same_rNode' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSSR.Pkg91AnnexBLegacy15.same_rNode

/-- info: 'SvelteSSR.Pkg91AnnexBLegacy15.same_rFrag' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSSR.Pkg91AnnexBLegacy15.same_rFrag

/-- info: 'SvelteSSR.Pkg91AnnexBLegacy15.same_rBrs' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSSR.Pkg91AnnexBLegacy15.same_rBrs

/-- info: 'SvelteSSR.Pkg91AnnexBLegacy15.same_rComp' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSSR.Pkg91AnnexBLegacy15.same_rComp

/-- info: 'SvelteSSR.Pkg91AnnexBLegacy15.scriptAt_quiet' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSSR.Pkg91AnnexBLegacy15.scriptAt_quiet

/-- info: 'SvelteSSR.Pkg91AnnexBLegacy15.quiet_modes' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSSR.Pkg91AnnexBLegacy15.quiet_modes

/-- info: 'SvelteSSR.Pkg91AnnexBLegacy15.Obj.Le.refl' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSSR.Pkg91AnnexBLegacy15.Obj.Le.refl

/-- info: 'SvelteSSR.Pkg91AnnexBLegacy15.Obj.Le.trans' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSSR.Pkg91AnnexBLegacy15.Obj.Le.trans

/-- info: 'SvelteSSR.Pkg91AnnexBLegacy15.Later.refl' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSSR.Pkg91AnnexBLegacy15.Later.refl

/-- info: 'SvelteSSR.Pkg91AnnexBLegacy15.Later.trans' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSSR.Pkg91AnnexBLegacy15.Later.trans

/-- info: 'SvelteSSR.Pkg91AnnexBLegacy15.get_set' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSSR.Pkg91AnnexBLegacy15.get_set

/-- info: 'SvelteSSR.Pkg91AnnexBLegacy15.set_get' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSSR.Pkg91AnnexBLegacy15.set_get

/-- info: 'SvelteSSR.Pkg91AnnexBLegacy15.Later.set' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSSR.Pkg91AnnexBLegacy15.Later.set

/-- info: 'SvelteSSR.Pkg91AnnexBLegacy15.getSync_objs' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSSR.Pkg91AnnexBLegacy15.getSync_objs

/-- info: 'SvelteSSR.Pkg91AnnexBLegacy15.getSync_later' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSSR.Pkg91AnnexBLegacy15.getSync_later

/-- info: 'SvelteSSR.Pkg91AnnexBLegacy15.later_add' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSSR.Pkg91AnnexBLegacy15.later_add

/-- info: 'SvelteSSR.Pkg91AnnexBLegacy15.readKey_later' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSSR.Pkg91AnnexBLegacy15.readKey_later

/-- info: 'SvelteSSR.Pkg91AnnexBLegacy15.advance_later' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSSR.Pkg91AnnexBLegacy15.advance_later

/-- info: 'SvelteSSR.Pkg91AnnexBLegacy15.advanceAll_later' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSSR.Pkg91AnnexBLegacy15.advanceAll_later

/-- info: 'SvelteSSR.Pkg91AnnexBLegacy15.thenCall_later' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSSR.Pkg91AnnexBLegacy15.thenCall_later

/-- info: 'SvelteSSR.Pkg91AnnexBLegacy15.create_later' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSSR.Pkg91AnnexBLegacy15.create_later

/-- info: 'SvelteSSR.Pkg91AnnexBLegacy15.step_later' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSSR.Pkg91AnnexBLegacy15.step_later

/-- info: 'SvelteSSR.Pkg91AnnexBLegacy15.run_later' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSSR.Pkg91AnnexBLegacy15.run_later

/-- info: 'SvelteSSR.Pkg91AnnexBLegacy15.run_append' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSSR.Pkg91AnnexBLegacy15.run_append

/-- info: 'SvelteSSR.Pkg91AnnexBLegacy15.SyncInv.set' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSSR.Pkg91AnnexBLegacy15.SyncInv.set

/-- info: 'SvelteSSR.Pkg91AnnexBLegacy15.getSync_syncInv' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSSR.Pkg91AnnexBLegacy15.getSync_syncInv

/-- info: 'SvelteSSR.Pkg91AnnexBLegacy15.advance_syncInv' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSSR.Pkg91AnnexBLegacy15.advance_syncInv

/-- info: 'SvelteSSR.Pkg91AnnexBLegacy15.advanceAll_syncInv' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSSR.Pkg91AnnexBLegacy15.advanceAll_syncInv

/-- info: 'SvelteSSR.Pkg91AnnexBLegacy15.thenCall_syncInv' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSSR.Pkg91AnnexBLegacy15.thenCall_syncInv

/-- info: 'SvelteSSR.Pkg91AnnexBLegacy15.step_syncInv' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSSR.Pkg91AnnexBLegacy15.step_syncInv

/-- info: 'SvelteSSR.Pkg91AnnexBLegacy15.run_syncInv' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSSR.Pkg91AnnexBLegacy15.run_syncInv

/-- info: 'SvelteSSR.Pkg91AnnexBLegacy15.Store.Le.refl' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSSR.Pkg91AnnexBLegacy15.Store.Le.refl

/-- info: 'SvelteSSR.Pkg91AnnexBLegacy15.Inv0.update' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSSR.Pkg91AnnexBLegacy15.Inv0.update

/-- info: 'SvelteSSR.Pkg91AnnexBLegacy15.filter_on_map' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSSR.Pkg91AnnexBLegacy15.filter_on_map

/-- info: 'SvelteSSR.Pkg91AnnexBLegacy15.number_map_called' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSSR.Pkg91AnnexBLegacy15.number_map_called

/-- info: 'SvelteSSR.Pkg91AnnexBLegacy15.advance_inv' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSSR.Pkg91AnnexBLegacy15.advance_inv

/-- info: 'SvelteSSR.Pkg91AnnexBLegacy15.advanceAll_inv' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSSR.Pkg91AnnexBLegacy15.advanceAll_inv

/-- info: 'SvelteSSR.Pkg91AnnexBLegacy15.Inv.sync' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSSR.Pkg91AnnexBLegacy15.Inv.sync

/-- info: 'SvelteSSR.Pkg91AnnexBLegacy15.Inv.log' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSSR.Pkg91AnnexBLegacy15.Inv.log

/-- info: 'SvelteSSR.Pkg91AnnexBLegacy15.thenCall_inv' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSSR.Pkg91AnnexBLegacy15.thenCall_inv

/-- info: 'SvelteSSR.Pkg91AnnexBLegacy15.readKey_inv' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSSR.Pkg91AnnexBLegacy15.readKey_inv

/-- info: 'SvelteSSR.Pkg91AnnexBLegacy15.step_inv' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSSR.Pkg91AnnexBLegacy15.step_inv

/-- info: 'SvelteSSR.Pkg91AnnexBLegacy15.run_inv' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSSR.Pkg91AnnexBLegacy15.run_inv

/-- info: 'SvelteSSR.Pkg91AnnexBLegacy15.step_render' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSSR.Pkg91AnnexBLegacy15.step_render

/-- info: 'SvelteSSR.Pkg91AnnexBLegacy15.cspInvalid_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSSR.Pkg91AnnexBLegacy15.cspInvalid_iff

/-- info: 'SvelteSSR.Pkg91AnnexBLegacy15.as_class_csp_invalid' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSSR.Pkg91AnnexBLegacy15.as_class_csp_invalid

/-- info: 'SvelteSSR.Pkg91AnnexBLegacy15.step_read' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSSR.Pkg91AnnexBLegacy15.step_read

/-- info: 'SvelteSSR.Pkg91AnnexBLegacy15.static_obj' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSSR.Pkg91AnnexBLegacy15.static_obj

/-- info: 'SvelteSSR.Pkg91AnnexBLegacy15.getSync_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSSR.Pkg91AnnexBLegacy15.getSync_spec

/-- info: 'SvelteSSR.Pkg91AnnexBLegacy15.static_reads' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSSR.Pkg91AnnexBLegacy15.static_reads

/-- info: 'SvelteSSR.Pkg91AnnexBLegacy15.as_class_css' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSSR.Pkg91AnnexBLegacy15.as_class_css

/-- info: 'SvelteSSR.Pkg91AnnexBLegacy15.kept' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSSR.Pkg91AnnexBLegacy15.kept

/-- info: 'SvelteSSR.Pkg91AnnexBLegacy15.reads_one_render' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSSR.Pkg91AnnexBLegacy15.reads_one_render

/-- info: 'SvelteSSR.Pkg91AnnexBLegacy15.static_context' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSSR.Pkg91AnnexBLegacy15.static_context

/-- info: 'SvelteSSR.Pkg91AnnexBLegacy15.static_props' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSSR.Pkg91AnnexBLegacy15.static_props

/-- info: 'SvelteSSR.Pkg91AnnexBLegacy15.as_class_transform' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSSR.Pkg91AnnexBLegacy15.as_class_transform

/-- info: 'SvelteSSR.Pkg91AnnexBLegacy15.step_then_sync' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSSR.Pkg91AnnexBLegacy15.step_then_sync

/-- info: 'SvelteSSR.Pkg91AnnexBLegacy15.as_class_then' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSSR.Pkg91AnnexBLegacy15.as_class_then

/-- info: 'SvelteSSR.Pkg91AnnexBLegacy15.as_class_then_fails' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSSR.Pkg91AnnexBLegacy15.as_class_then_fails

/-- info: 'SvelteSSR.Pkg91AnnexBLegacy15.before_filter' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSSR.Pkg91AnnexBLegacy15.before_filter

/-- info: 'SvelteSSR.Pkg91AnnexBLegacy15.firstOpen_awaits' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSSR.Pkg91AnnexBLegacy15.firstOpen_awaits

/-- info: 'SvelteSSR.Pkg91AnnexBLegacy15.waitsFor_awaits' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSSR.Pkg91AnnexBLegacy15.waitsFor_awaits

/-- info: 'SvelteSSR.Pkg91AnnexBLegacy15.scriptAt_open' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSSR.Pkg91AnnexBLegacy15.scriptAt_open

/-- info: 'SvelteSSR.Pkg91AnnexBLegacy15.rScript_append' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSSR.Pkg91AnnexBLegacy15.rScript_append

/-- info: 'SvelteSSR.Pkg91AnnexBLegacy15.instBody_prefix' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSSR.Pkg91AnnexBLegacy15.instBody_prefix

/-- info: 'SvelteSSR.Pkg91AnnexBLegacy15.complete_final' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSSR.Pkg91AnnexBLegacy15.complete_final

/-- info: 'SvelteSSR.Pkg91AnnexBLegacy15.filter_once' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSSR.Pkg91AnnexBLegacy15.filter_once

/-- info: 'SvelteSSR.Pkg91AnnexBLegacy15.filter_none' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSSR.Pkg91AnnexBLegacy15.filter_none

/-- info: 'SvelteSSR.Pkg91AnnexBLegacy15.filter_pairs' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSSR.Pkg91AnnexBLegacy15.filter_pairs

/-- info: 'SvelteSSR.Pkg91AnnexBLegacy15.isCall_filter' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSSR.Pkg91AnnexBLegacy15.isCall_filter

/-- info: 'SvelteSSR.Pkg91AnnexBLegacy15.then_async' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSSR.Pkg91AnnexBLegacy15.then_async

/-- info: 'SvelteSSR.Pkg91AnnexBLegacy15.as_class_then_async' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSSR.Pkg91AnnexBLegacy15.as_class_then_async

/-- info: 'SvelteSSR.Pkg91AnnexBLegacy15.as_class_hashes' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSSR.Pkg91AnnexBLegacy15.as_class_hashes

/-- info: 'SvelteSSR.Pkg91AnnexBLegacy15.as_class_then_quiet' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSSR.Pkg91AnnexBLegacy15.as_class_then_quiet

/-- info: 'SvelteSSR.Pkg91AnnexBLegacy15.stubs_do_nothing' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSSR.Pkg91AnnexBLegacy15.stubs_do_nothing

/-- info: 'SvelteSSR.Pkg91AnnexBLegacy15.stubs_replaced' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSSR.Pkg91AnnexBLegacy15.stubs_replaced

/-- info: 'SvelteSSR.Pkg91AnnexBLegacy15.v4_then' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSSR.Pkg91AnnexBLegacy15.v4_then

/-- info: 'SvelteSSR.Pkg91AnnexBLegacy15.v4_then_async' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSSR.Pkg91AnnexBLegacy15.v4_then_async

/-- info: 'SvelteSSR.Pkg91AnnexBLegacy15.as_class_then_same' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSSR.Pkg91AnnexBLegacy15.as_class_then_same
