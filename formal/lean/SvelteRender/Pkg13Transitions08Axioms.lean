/-
  Annex D.6 (SvelteRender): axiom audit of the package 13-transitions-08, in the form of
  sec-annex-d-lean-checking. Each `#guard_msgs` fails the build if a theorem depends on anything
  beyond Lean's standard axioms (`propext`, `Classical.choice`, `Quot.sound`). Every theorem of
  `Pkg13Transitions08.lean`,
  `Pkg13Transitions08Command.lean`,
  `Pkg13Transitions08Inv.lean`,
  `Pkg13Transitions08Steps.lean`,
  `Pkg13Transitions08Reach.lean`,
  `Pkg13Transitions08Place.lean`,
  `Pkg13Transitions08At.lean`,
  `Pkg13Transitions08Units.lean`,
  `Pkg13Transitions08Reqs.lean`,
  `Pkg13Transitions08Settle.lean`,
  `Pkg13Transitions08Examples.lean`
  is listed here, in file order.
-/

import SvelteRender.Pkg13Transitions08
import SvelteRender.Pkg13Transitions08Command
import SvelteRender.Pkg13Transitions08Inv
import SvelteRender.Pkg13Transitions08Steps
import SvelteRender.Pkg13Transitions08Reach
import SvelteRender.Pkg13Transitions08Place
import SvelteRender.Pkg13Transitions08At
import SvelteRender.Pkg13Transitions08Units
import SvelteRender.Pkg13Transitions08Reqs
import SvelteRender.Pkg13Transitions08Settle
import SvelteRender.Pkg13Transitions08Examples

/-- info: 'SvelteRender.Pkg13Transitions08.ment.about' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg13Transitions08.ment.about

/-- info: 'SvelteRender.Pkg13Transitions08.Loc.mono' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg13Transitions08.Loc.mono

/-- info: 'SvelteRender.Pkg13Transitions08.Ext.refl' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg13Transitions08.Ext.refl

/-- info: 'SvelteRender.Pkg13Transitions08.Ext.trans' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg13Transitions08.Ext.trans

/-- info: 'SvelteRender.Pkg13Transitions08.Ext.weaken' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg13Transitions08.Ext.weaken

/-- info: 'SvelteRender.Pkg13Transitions08.Ext.emit' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg13Transitions08.Ext.emit

/-- info: 'SvelteRender.Pkg13Transitions08.Ext.withIe' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg13Transitions08.Ext.withIe

/-- info: 'SvelteRender.Pkg13Transitions08.crOf_eq' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg13Transitions08.crOf_eq

/-- info: 'SvelteRender.Pkg13Transitions08.SInv.emit' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg13Transitions08.SInv.emit

/-- info: 'SvelteRender.Pkg13Transitions08.SInv.withIe' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg13Transitions08.SInv.withIe

/-- info: 'SvelteRender.Pkg13Transitions08.SInv.unique' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg13Transitions08.SInv.unique

/-- info: 'SvelteRender.Pkg13Transitions08.items_els' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg13Transitions08.items_els

/-- info: 'SvelteRender.Pkg13Transitions08.mem_els_of_item' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg13Transitions08.mem_els_of_item

/-- info: 'SvelteRender.Pkg13Transitions08.item_of_mem_els' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg13Transitions08.item_of_mem_els

/-- info: 'SvelteRender.Pkg13Transitions08.item_unique' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg13Transitions08.item_unique

/-- info: 'SvelteRender.Pkg13Transitions08.items_false' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg13Transitions08.items_false

/-- info: 'SvelteRender.Pkg13Transitions08.mem_doc' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg13Transitions08.mem_doc

/-- info: 'SvelteRender.Pkg13Transitions08.els_append' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg13Transitions08.els_append

/-- info: 'SvelteRender.Pkg13Transitions08.items_append' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg13Transitions08.items_append

/-- info: 'SvelteRender.Pkg13Transitions08.els_shown' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg13Transitions08.els_shown

/-- info: 'SvelteRender.Pkg13Transitions08.Hid.ext' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg13Transitions08.Hid.ext

/-- info: 'SvelteRender.Pkg13Transitions08.Shn.ext' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg13Transitions08.Shn.ext

/-- info: 'SvelteRender.Pkg13Transitions08.Shn.close' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg13Transitions08.Shn.close

/-- info: 'SvelteRender.Pkg13Transitions08.Shn.open' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg13Transitions08.Shn.open

/-- info: 'SvelteRender.Pkg13Transitions08.OK.of_vis' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg13Transitions08.OK.of_vis

/-- info: 'SvelteRender.Pkg13Transitions08.OK.of_hid' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg13Transitions08.OK.of_hid

/-- info: 'SvelteRender.Pkg13Transitions08.OK.open' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg13Transitions08.OK.open

/-- info: 'SvelteRender.Pkg13Transitions08.OK.close' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg13Transitions08.OK.close

/-- info: 'SvelteRender.Pkg13Transitions08.OK.ext' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg13Transitions08.OK.ext

/-- info: 'SvelteRender.Pkg13Transitions08.Hid.play' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg13Transitions08.Hid.play

/-- info: 'SvelteRender.Pkg13Transitions08.mem_waits' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg13Transitions08.mem_waits

/-- info: 'SvelteRender.Pkg13Transitions08.waits_nodup' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg13Transitions08.waits_nodup

/-- info: 'SvelteRender.Pkg13Transitions08.BOK.mono' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg13Transitions08.BOK.mono

/-- info: 'SvelteRender.Pkg13Transitions08.BOK.emit' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg13Transitions08.BOK.emit

/-- info: 'SvelteRender.Pkg13Transitions08.BOK.shown' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg13Transitions08.BOK.shown

/-- info: 'SvelteRender.Pkg13Transitions08.BOK.append' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg13Transitions08.BOK.append

/-- info: 'SvelteRender.Pkg13Transitions08.playEvs_mem' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg13Transitions08.playEvs_mem

/-- info: 'SvelteRender.Pkg13Transitions08.playEvs_ment' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg13Transitions08.playEvs_ment

/-- info: 'SvelteRender.Pkg13Transitions08.playEvs_noOp' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg13Transitions08.playEvs_noOp

/-- info: 'SvelteRender.Pkg13Transitions08.Played.wrap' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg13Transitions08.Played.wrap

/-- info: 'SvelteRender.Pkg13Transitions08.items_shown' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg13Transitions08.items_shown

/-- info: 'SvelteRender.Pkg13Transitions08.split_evs' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg13Transitions08.split_evs

/-- info: 'SvelteRender.Pkg13Transitions08.Ext.new_only' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg13Transitions08.Ext.new_only

/-- info: 'SvelteRender.Pkg13Transitions08.InstOK.keep' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg13Transitions08.InstOK.keep

/-- info: 'SvelteRender.Pkg13Transitions08.made_trans' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg13Transitions08.made_trans

/-- info: 'SvelteRender.Pkg13Transitions08.nodup_app' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg13Transitions08.nodup_app

/-- info: 'SvelteRender.Pkg13Transitions08.ext_nil_trans' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg13Transitions08.ext_nil_trans

/-- info: 'SvelteRender.Pkg13Transitions08.ext_enter' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg13Transitions08.ext_enter

/-- info: 'SvelteRender.Pkg13Transitions08.inv_enter' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg13Transitions08.inv_enter

/-- info: 'SvelteRender.Pkg13Transitions08.ext_leave' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg13Transitions08.ext_leave

/-- info: 'SvelteRender.Pkg13Transitions08.inv_leave' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg13Transitions08.inv_leave

/-- info: 'SvelteRender.Pkg13Transitions08.leave_hist' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg13Transitions08.leave_hist

/-- info: 'SvelteRender.Pkg13Transitions08.enter_eq' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg13Transitions08.enter_eq

/-- info: 'SvelteRender.Pkg13Transitions08.InstOK.leave' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg13Transitions08.InstOK.leave

/-- info: 'SvelteRender.Pkg13Transitions08.instKeys_ok' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg13Transitions08.instKeys_ok

/-- info: 'SvelteRender.Pkg13Transitions08.inst_ok' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg13Transitions08.inst_ok

/-- info: 'SvelteRender.Pkg13Transitions08.Pre.step' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg13Transitions08.Pre.step

/-- info: 'SvelteRender.Pkg13Transitions08.gone_nil' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg13Transitions08.gone_nil

/-- info: 'SvelteRender.Pkg13Transitions08.Pre.same' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg13Transitions08.Pre.same

/-- info: 'SvelteRender.Pkg13Transitions08.Post.weaken' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg13Transitions08.Post.weaken

/-- info: 'SvelteRender.Pkg13Transitions08.Post.before' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg13Transitions08.Post.before

/-- info: 'SvelteRender.Pkg13Transitions08.Post.join' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg13Transitions08.Post.join

/-- info: 'SvelteRender.Pkg13Transitions08.Post.play' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg13Transitions08.Post.play

/-- info: 'SvelteRender.Pkg13Transitions08.InstOK.post' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg13Transitions08.InstOK.post

/-- info: 'SvelteRender.Pkg13Transitions08.tOf_mem' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg13Transitions08.tOf_mem

/-- info: 'SvelteRender.Pkg13Transitions08.Pre.resume' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg13Transitions08.Pre.resume

/-- info: 'SvelteRender.Pkg13Transitions08.no_gone' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg13Transitions08.no_gone

/-- info: 'SvelteRender.Pkg13Transitions08.Pre.unit' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg13Transitions08.Pre.unit

/-- info: 'SvelteRender.Pkg13Transitions08.Post.unit' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg13Transitions08.Post.unit

/-- info: 'SvelteRender.Pkg13Transitions08.updUnits_keep' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg13Transitions08.updUnits_keep

/-- info: 'SvelteRender.Pkg13Transitions08.updUnits_wait' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg13Transitions08.updUnits_wait

/-- info: 'SvelteRender.Pkg13Transitions08.updUnits_show' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg13Transitions08.updUnits_show

/-- info: 'SvelteRender.Pkg13Transitions08.updUnits_leaving' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg13Transitions08.updUnits_leaving

/-- info: 'SvelteRender.Pkg13Transitions08.updUnits_drop' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg13Transitions08.updUnits_drop

/-- info: 'SvelteRender.Pkg13Transitions08.updUnits_pause' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg13Transitions08.updUnits_pause

/-- info: 'SvelteRender.Pkg13Transitions08.removal_mem' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg13Transitions08.removal_mem

/-- info: 'SvelteRender.Pkg13Transitions08.emit_about' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg13Transitions08.emit_about

/-- info: 'SvelteRender.Pkg13Transitions08.gone_evs' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg13Transitions08.gone_evs

/-- info: 'SvelteRender.Pkg13Transitions08.outro_evs' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg13Transitions08.outro_evs

/-- info: 'SvelteRender.Pkg13Transitions08.updUnits_ok' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg13Transitions08.updUnits_ok

/-- info: 'SvelteRender.Pkg13Transitions08.Post.withIe' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg13Transitions08.Post.withIe

/-- info: 'SvelteRender.Pkg13Transitions08.upd_slot' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg13Transitions08.upd_slot

/-- info: 'SvelteRender.Pkg13Transitions08.newUnits_ok' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg13Transitions08.newUnits_ok

/-- info: 'SvelteRender.Pkg13Transitions08.Pre.slot_units' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg13Transitions08.Pre.slot_units

/-- info: 'SvelteRender.Pkg13Transitions08.Pre.slot_next' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg13Transitions08.Pre.slot_next

/-- info: 'SvelteRender.Pkg13Transitions08.units_ok' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg13Transitions08.units_ok

/-- info: 'SvelteRender.Pkg13Transitions08.upd_ok' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg13Transitions08.upd_ok

/-- info: 'SvelteRender.Pkg13Transitions08.endL_ok' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg13Transitions08.endL_ok

/-- info: 'SvelteRender.Pkg13Transitions08.endL_blk' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg13Transitions08.endL_blk

/-- info: 'SvelteRender.Pkg13Transitions08.WInv.op' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg13Transitions08.WInv.op

/-- info: 'SvelteRender.Pkg13Transitions08.flush_post' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg13Transitions08.flush_post

/-- info: 'SvelteRender.Pkg13Transitions08.WInv.flush' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg13Transitions08.WInv.flush

/-- info: 'SvelteRender.Pkg13Transitions08.WInv.ends' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg13Transitions08.WInv.ends

/-- info: 'SvelteRender.Pkg13Transitions08.init_inv' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg13Transitions08.init_inv

/-- info: 'SvelteRender.Pkg13Transitions08.start_inst' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg13Transitions08.start_inst

/-- info: 'SvelteRender.Pkg13Transitions08.start_eq' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg13Transitions08.start_eq

/-- info: 'SvelteRender.Pkg13Transitions08.start_inv' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg13Transitions08.start_inv

/-- info: 'SvelteRender.Pkg13Transitions08.Run.inv' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg13Transitions08.Run.inv

/-- info: 'SvelteRender.Pkg13Transitions08.Reach.inv' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg13Transitions08.Reach.inv

/-- info: 'SvelteRender.Pkg13Transitions08.Reach.flush' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg13Transitions08.Reach.flush

/-- info: 'SvelteRender.Pkg13Transitions08.Reach.ends' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg13Transitions08.Reach.ends

/-- info: 'SvelteRender.Pkg13Transitions08.mem_units_append' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg13Transitions08.mem_units_append

/-- info: 'SvelteRender.Pkg13Transitions08.chain_append' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg13Transitions08.chain_append

/-- info: 'SvelteRender.Pkg13Transitions08.chain_updUnits' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg13Transitions08.chain_updUnits

/-- info: 'SvelteRender.Pkg13Transitions08.updUnits_cons' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg13Transitions08.updUnits_cons

/-- info: 'SvelteRender.Pkg13Transitions08.mem_out' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg13Transitions08.mem_out

/-- info: 'SvelteRender.Pkg13Transitions08.els_unit_sub' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg13Transitions08.els_unit_sub

/-- info: 'SvelteRender.Pkg13Transitions08.updUnits_at' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg13Transitions08.updUnits_at

/-- info: 'SvelteRender.Pkg13Transitions08.Fits.shown' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg13Transitions08.Fits.shown

/-- info: 'SvelteRender.Pkg13Transitions08.units_shown' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg13Transitions08.units_shown

/-- info: 'SvelteRender.Pkg13Transitions08.chain_shown' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg13Transitions08.chain_shown

/-- info: 'SvelteRender.Pkg13Transitions08.Full.shown' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg13Transitions08.Full.shown

/-- info: 'SvelteRender.Pkg13Transitions08.units_instKeys' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg13Transitions08.units_instKeys

/-- info: 'SvelteRender.Pkg13Transitions08.unit_state' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg13Transitions08.unit_state

/-- info: 'SvelteRender.Pkg13Transitions08.inst_env' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg13Transitions08.inst_env

/-- info: 'SvelteRender.Pkg13Transitions08.inst_full' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg13Transitions08.inst_full

/-- info: 'SvelteRender.Pkg13Transitions08.Pre.resumeSt' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg13Transitions08.Pre.resumeSt

/-- info: 'SvelteRender.Pkg13Transitions08.units_updUnits' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg13Transitions08.units_updUnits

/-- info: 'SvelteRender.Pkg13Transitions08.upd_full' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg13Transitions08.upd_full

/-- info: 'SvelteRender.Pkg13Transitions08.units_endL' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg13Transitions08.units_endL

/-- info: 'SvelteRender.Pkg13Transitions08.Fits.endL' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg13Transitions08.Fits.endL

/-- info: 'SvelteRender.Pkg13Transitions08.Full.endL' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg13Transitions08.Full.endL

/-- info: 'SvelteRender.Pkg13Transitions08.Reach.full' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg13Transitions08.Reach.full

/-- info: 'SvelteRender.Pkg13Transitions08.Place.at' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg13Transitions08.Place.at

/-- info: 'SvelteRender.Pkg13Transitions08.Place.sub' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg13Transitions08.Place.sub

/-- info: 'SvelteRender.Pkg13Transitions08.At.sub' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg13Transitions08.At.sub

/-- info: 'SvelteRender.Pkg13Transitions08.At.ran' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg13Transitions08.At.ran

/-- info: 'SvelteRender.Pkg13Transitions08.At.ends' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg13Transitions08.At.ends

/-- info: 'SvelteRender.Pkg13Transitions08.At.upd' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg13Transitions08.At.upd

/-- info: 'SvelteRender.Pkg13Transitions08.waits_plan' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg13Transitions08.waits_plan

/-- info: 'SvelteRender.Pkg13Transitions08.mem_plan' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg13Transitions08.mem_plan

/-- info: 'SvelteRender.Pkg13Transitions08.Plan.back' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg13Transitions08.Plan.back

/-- info: 'SvelteRender.Pkg13Transitions08.instKeys_plan' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg13Transitions08.instKeys_plan

/-- info: 'SvelteRender.Pkg13Transitions08.inst_plan' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg13Transitions08.inst_plan

/-- info: 'SvelteRender.Pkg13Transitions08.item_unit' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg13Transitions08.item_unit

/-- info: 'SvelteRender.Pkg13Transitions08.Ext.about' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg13Transitions08.Ext.about

/-- info: 'SvelteRender.Pkg13Transitions08.new_unit' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg13Transitions08.new_unit

/-- info: 'SvelteRender.Pkg13Transitions08.flush_at' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg13Transitions08.flush_at

/-- info: 'SvelteRender.Pkg13Transitions08.unit_added' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg13Transitions08.unit_added

/-- info: 'SvelteRender.Pkg13Transitions08.unit_removed' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg13Transitions08.unit_removed

/-- info: 'SvelteRender.Pkg13Transitions08.intro_plays' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg13Transitions08.intro_plays

/-- info: 'SvelteRender.Pkg13Transitions08.intro_global' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg13Transitions08.intro_global

/-- info: 'SvelteRender.Pkg13Transitions08.intro_local' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg13Transitions08.intro_local

/-- info: 'SvelteRender.Pkg13Transitions08.start_intros' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg13Transitions08.start_intros

/-- info: 'SvelteRender.Pkg13Transitions08.start_false' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg13Transitions08.start_false

/-- info: 'SvelteRender.Pkg13Transitions08.Run.hist' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg13Transitions08.Run.hist

/-- info: 'SvelteRender.Pkg13Transitions08.mount_option' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg13Transitions08.mount_option

/-- info: 'SvelteRender.Pkg13Transitions08.hydrate_option' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg13Transitions08.hydrate_option

/-- info: 'SvelteRender.Pkg13Transitions08.Same.refl' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg13Transitions08.Same.refl

/-- info: 'SvelteRender.Pkg13Transitions08.Same.trans' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg13Transitions08.Same.trans

/-- info: 'SvelteRender.Pkg13Transitions08.Same.emit' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg13Transitions08.Same.emit

/-- info: 'SvelteRender.Pkg13Transitions08.updUnits_same' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg13Transitions08.updUnits_same

/-- info: 'SvelteRender.Pkg13Transitions08.upd_same' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg13Transitions08.upd_same

/-- info: 'SvelteRender.Pkg13Transitions08.after_mount' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg13Transitions08.after_mount

/-- info: 'SvelteRender.Pkg13Transitions08.intro_async' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg13Transitions08.intro_async

/-- info: 'SvelteRender.Pkg13Transitions08.fixed_shown' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg13Transitions08.fixed_shown

/-- info: 'SvelteRender.Pkg13Transitions08.fixed_endL' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg13Transitions08.fixed_endL

/-- info: 'SvelteRender.Pkg13Transitions08.fixed_upd' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg13Transitions08.fixed_upd

/-- info: 'SvelteRender.Pkg13Transitions08.fixed_doc' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg13Transitions08.fixed_doc

/-- info: 'SvelteRender.Pkg13Transitions08.doc_unit' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg13Transitions08.doc_unit

/-- info: 'SvelteRender.Pkg13Transitions08.Place.doc' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg13Transitions08.Place.doc

/-- info: 'SvelteRender.Pkg13Transitions08.At.item' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg13Transitions08.At.item

/-- info: 'SvelteRender.Pkg13Transitions08.flush_unit' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg13Transitions08.flush_unit

/-- info: 'SvelteRender.Pkg13Transitions08.async_settled' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg13Transitions08.async_settled

/-- info: 'SvelteRender.Pkg13Transitions08.At.done' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg13Transitions08.At.done

/-- info: 'SvelteRender.Pkg13Transitions08.intro_transparent' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg13Transitions08.intro_transparent

/-- info: 'SvelteRender.Pkg13Transitions08.svelte_element_replace' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg13Transitions08.svelte_element_replace

/-- info: 'SvelteRender.Pkg13Transitions08.outs_doc' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg13Transitions08.outs_doc

/-- info: 'SvelteRender.Pkg13Transitions08.outs_own' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg13Transitions08.outs_own

/-- info: 'SvelteRender.Pkg13Transitions08.svelte_element_hide' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg13Transitions08.svelte_element_hide

/-- info: 'SvelteRender.Pkg13Transitions08.leaving_stays' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg13Transitions08.leaving_stays

/-- info: 'SvelteRender.Pkg13Transitions08.At.gone' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg13Transitions08.At.gone

/-- info: 'SvelteRender.Pkg13Transitions08.At.full' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg13Transitions08.At.full

/-- info: 'SvelteRender.Pkg13Transitions08.units_gone' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg13Transitions08.units_gone

/-- info: 'SvelteRender.Pkg13Transitions08.leaving_ends' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg13Transitions08.leaving_ends

/-- info: 'SvelteRender.Pkg13Transitions08.svelte_element_show' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg13Transitions08.svelte_element_show

/-- info: 'SvelteRender.Pkg13Transitions08.Settle.run' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg13Transitions08.Settle.run

/-- info: 'SvelteRender.Pkg13Transitions08.Step.refl' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg13Transitions08.Step.refl

/-- info: 'SvelteRender.Pkg13Transitions08.Step.trans' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg13Transitions08.Step.trans

/-- info: 'SvelteRender.Pkg13Transitions08.Step.emit' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg13Transitions08.Step.emit

/-- info: 'SvelteRender.Pkg13Transitions08.silent_play' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg13Transitions08.silent_play

/-- info: 'SvelteRender.Pkg13Transitions08.dry_units' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg13Transitions08.dry_units

/-- info: 'SvelteRender.Pkg13Transitions08.Calm.dry' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg13Transitions08.Calm.dry

/-- info: 'SvelteRender.Pkg13Transitions08.dry_shown' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg13Transitions08.dry_shown

/-- info: 'SvelteRender.Pkg13Transitions08.keys_shown' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg13Transitions08.keys_shown

/-- info: 'SvelteRender.Pkg13Transitions08.Calm.shown' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg13Transitions08.Calm.shown

/-- info: 'SvelteRender.Pkg13Transitions08.instKeys_calm' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg13Transitions08.instKeys_calm

/-- info: 'SvelteRender.Pkg13Transitions08.step_enter' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg13Transitions08.step_enter

/-- info: 'SvelteRender.Pkg13Transitions08.step_leave' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg13Transitions08.step_leave

/-- info: 'SvelteRender.Pkg13Transitions08.inst_calm' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg13Transitions08.inst_calm

/-- info: 'SvelteRender.Pkg13Transitions08.comp_of' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg13Transitions08.comp_of

/-- info: 'SvelteRender.Pkg13Transitions08.wants_comp' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg13Transitions08.wants_comp

/-- info: 'SvelteRender.Pkg13Transitions08.updUnits_calm' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg13Transitions08.updUnits_calm

/-- info: 'SvelteRender.Pkg13Transitions08.keys_append' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg13Transitions08.keys_append

/-- info: 'SvelteRender.Pkg13Transitions08.upd_calm' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg13Transitions08.upd_calm

/-- info: 'SvelteRender.Pkg13Transitions08.playEvs_endL' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg13Transitions08.playEvs_endL

/-- info: 'SvelteRender.Pkg13Transitions08.endL_calm' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg13Transitions08.endL_calm

/-- info: 'SvelteRender.Pkg13Transitions08.Settle.calm' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg13Transitions08.Settle.calm

/-- info: 'SvelteRender.Pkg13Transitions08.async_initial' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg13Transitions08.async_initial

/-- info: 'SvelteRender.Pkg13Transitions08.At.calm' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg13Transitions08.At.calm

/-- info: 'SvelteRender.Pkg13Transitions08.wait_mark' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg13Transitions08.wait_mark

/-- info: 'SvelteRender.Pkg13Transitions08.wait_settled' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg13Transitions08.wait_settled

/-- info: 'SvelteRender.Pkg13Transitions08.tOf_iff' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg13Transitions08.tOf_iff

/-- info: 'SvelteRender.Pkg13Transitions08.At.blk' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg13Transitions08.At.blk

/-- info: 'SvelteRender.Pkg13Transitions08.At.blk.blk_unit' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg13Transitions08.At.blk.blk_unit

/-- info: 'SvelteRender.Pkg13Transitions08.outs_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg13Transitions08.outs_iff

/-- info: 'SvelteRender.Pkg13Transitions08.svelte_element_replace_resume' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg13Transitions08.svelte_element_replace_resume

/-- info: 'SvelteRender.Pkg13Transitions08.ex_reach' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg13Transitions08.ex_reach

/-- info: 'SvelteRender.Pkg13Transitions08.exW_prom' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg13Transitions08.exW_prom
