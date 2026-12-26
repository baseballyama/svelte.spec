/-
  The axioms of the theorems of work package 21-stdlib-motion-06 in SvelteRender
  (formal/lean/README.md, sec-annex-d-lean-checking).
-/
import SvelteRender.Pkg21StdlibMotion06Examples

/-- info: 'SvelteRender.Pkg21StdlibMotion06.mem_insertAfter' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg21StdlibMotion06.mem_insertAfter
/-- info: 'SvelteRender.Pkg21StdlibMotion06.mem_arrange' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg21StdlibMotion06.mem_arrange
/-- info: 'SvelteRender.Pkg21StdlibMotion06.filter_insertAfter' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg21StdlibMotion06.filter_insertAfter
/-- info: 'SvelteRender.Pkg21StdlibMotion06.filter_arrange' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg21StdlibMotion06.filter_arrange
/-- info: 'SvelteRender.Pkg21StdlibMotion06.mem_ids' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg21StdlibMotion06.mem_ids
/-- info: 'SvelteRender.Pkg21StdlibMotion06.SameSkel.ids' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg21StdlibMotion06.SameSkel.ids
/-- info: 'SvelteRender.Pkg21StdlibMotion06.SameSkel.refl' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg21StdlibMotion06.SameSkel.refl
/-- info: 'SvelteRender.Pkg21StdlibMotion06.SameSkel.trans' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg21StdlibMotion06.SameSkel.trans
/-- info: 'SvelteRender.Pkg21StdlibMotion06.BI.same' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg21StdlibMotion06.BI.same
/-- info: 'SvelteRender.Pkg21StdlibMotion06.BI.item' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg21StdlibMotion06.BI.item
/-- info: 'SvelteRender.Pkg21StdlibMotion06.mem_items' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg21StdlibMotion06.mem_items
/-- info: 'SvelteRender.Pkg21StdlibMotion06.find_some' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg21StdlibMotion06.find_some
/-- info: 'SvelteRender.Pkg21StdlibMotion06.findOut_some' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg21StdlibMotion06.findOut_some
/-- info: 'SvelteRender.Pkg21StdlibMotion06.find_none' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg21StdlibMotion06.find_none
/-- info: 'SvelteRender.Pkg21StdlibMotion06.findOut_none' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg21StdlibMotion06.findOut_none
/-- info: 'SvelteRender.Pkg21StdlibMotion06.BI.find' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg21StdlibMotion06.BI.find
/-- info: 'SvelteRender.Pkg21StdlibMotion06.BI.findOut' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg21StdlibMotion06.BI.findOut
/-- info: 'SvelteRender.Pkg21StdlibMotion06.BI.disjoint' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg21StdlibMotion06.BI.disjoint
/-- info: 'SvelteRender.Pkg21StdlibMotion06.itemFor_key' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg21StdlibMotion06.itemFor_key
/-- info: 'SvelteRender.Pkg21StdlibMotion06.itemFor_cases' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg21StdlibMotion06.itemFor_cases
/-- info: 'SvelteRender.Pkg21StdlibMotion06.updDom_self' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg21StdlibMotion06.updDom_self
/-- info: 'SvelteRender.Pkg21StdlibMotion06.updDom_other' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg21StdlibMotion06.updDom_other
/-- info: 'SvelteRender.Pkg21StdlibMotion06.updDom_ids' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg21StdlibMotion06.updDom_ids
/-- info: 'SvelteRender.Pkg21StdlibMotion06.nodup_map' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg21StdlibMotion06.nodup_map
/-- info: 'SvelteRender.Pkg21StdlibMotion06.idxOf_inj' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg21StdlibMotion06.idxOf_inj
/-- info: 'SvelteRender.Pkg21StdlibMotion06.updDom_bi' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg21StdlibMotion06.updDom_bi
/-- info: 'SvelteRender.Pkg21StdlibMotion06.updDom_shown' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg21StdlibMotion06.updDom_shown
/-- info: 'SvelteRender.Pkg21StdlibMotion06.mem_dead' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg21StdlibMotion06.mem_dead
/-- info: 'SvelteRender.Pkg21StdlibMotion06.shown_alive' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg21StdlibMotion06.shown_alive
/-- info: 'SvelteRender.Pkg21StdlibMotion06.sweep_shown' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg21StdlibMotion06.sweep_shown
/-- info: 'SvelteRender.Pkg21StdlibMotion06.sweep_ids' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg21StdlibMotion06.sweep_ids
/-- info: 'SvelteRender.Pkg21StdlibMotion06.sweep_alive' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg21StdlibMotion06.sweep_alive
/-- info: 'SvelteRender.Pkg21StdlibMotion06.sweep_bi' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg21StdlibMotion06.sweep_bi
/-- info: 'SvelteRender.Pkg21StdlibMotion06.callT_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg21StdlibMotion06.callT_eq
/-- info: 'SvelteRender.Pkg21StdlibMotion06.Seen.mono' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg21StdlibMotion06.Seen.mono
/-- info: 'SvelteRender.Pkg21StdlibMotion06.GotOk.mono' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg21StdlibMotion06.GotOk.mono
/-- info: 'SvelteRender.Pkg21StdlibMotion06.Keep.refl' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg21StdlibMotion06.Keep.refl
/-- info: 'SvelteRender.Pkg21StdlibMotion06.Keep.trans' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg21StdlibMotion06.Keep.trans
/-- info: 'SvelteRender.Pkg21StdlibMotion06.Le.refl' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg21StdlibMotion06.Le.refl
/-- info: 'SvelteRender.Pkg21StdlibMotion06.Le.trans' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg21StdlibMotion06.Le.trans
/-- info: 'SvelteRender.Pkg21StdlibMotion06.Ref.mono' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg21StdlibMotion06.Ref.mono
/-- info: 'SvelteRender.Pkg21StdlibMotion06.PhaseOk.mono' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg21StdlibMotion06.PhaseOk.mono
/-- info: 'SvelteRender.Pkg21StdlibMotion06.RunOk.mono' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg21StdlibMotion06.RunOk.mono
/-- info: 'SvelteRender.Pkg21StdlibMotion06.ItemOk.mono' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg21StdlibMotion06.ItemOk.mono
/-- info: 'SvelteRender.Pkg21StdlibMotion06.Core.congr' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg21StdlibMotion06.Core.congr
/-- info: 'SvelteRender.Pkg21StdlibMotion06.onRun_get' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg21StdlibMotion06.onRun_get
/-- info: 'SvelteRender.Pkg21StdlibMotion06.onRun_onRun' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg21StdlibMotion06.onRun_onRun
/-- info: 'SvelteRender.Pkg21StdlibMotion06.onRun_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg21StdlibMotion06.onRun_le
/-- info: 'SvelteRender.Pkg21StdlibMotion06.Core.onRun' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg21StdlibMotion06.Core.onRun
/-- info: 'SvelteRender.Pkg21StdlibMotion06.abort_ok' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg21StdlibMotion06.abort_ok
/-- info: 'SvelteRender.Pkg21StdlibMotion06.Core.abortOpt' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg21StdlibMotion06.Core.abortOpt
/-- info: 'SvelteRender.Pkg21StdlibMotion06.Core.deactivate' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg21StdlibMotion06.Core.deactivate
/-- info: 'SvelteRender.Pkg21StdlibMotion06.onItem_shown' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg21StdlibMotion06.onItem_shown
/-- info: 'SvelteRender.Pkg21StdlibMotion06.onItem_leaving' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg21StdlibMotion06.onItem_leaving
/-- info: 'SvelteRender.Pkg21StdlibMotion06.onItem_skel' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg21StdlibMotion06.onItem_skel
/-- info: 'SvelteRender.Pkg21StdlibMotion06.Core.onItem' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg21StdlibMotion06.Core.onItem
/-- info: 'SvelteRender.Pkg21StdlibMotion06.Timed.of' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg21StdlibMotion06.Timed.of
/-- info: 'SvelteRender.Pkg21StdlibMotion06.Ended.of' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg21StdlibMotion06.Ended.of
/-- info: 'SvelteRender.Pkg21StdlibMotion06.Soft.refl' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg21StdlibMotion06.Soft.refl
/-- info: 'SvelteRender.Pkg21StdlibMotion06.Soft.trans' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg21StdlibMotion06.Soft.trans
/-- info: 'SvelteRender.Pkg21StdlibMotion06.ItemEff.refl' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg21StdlibMotion06.ItemEff.refl
/-- info: 'SvelteRender.Pkg21StdlibMotion06.Eff.refl' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg21StdlibMotion06.Eff.refl
/-- info: 'SvelteRender.Pkg21StdlibMotion06.Eff.onRun' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg21StdlibMotion06.Eff.onRun
/-- info: 'SvelteRender.Pkg21StdlibMotion06.Eff.counterpart' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg21StdlibMotion06.Eff.counterpart
/-- info: 'SvelteRender.Pkg21StdlibMotion06.Eff.onItem' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg21StdlibMotion06.Eff.onItem
/-- info: 'SvelteRender.Pkg21StdlibMotion06.ItemEff.trans' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg21StdlibMotion06.ItemEff.trans
/-- info: 'SvelteRender.Pkg21StdlibMotion06.Eff.trans' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg21StdlibMotion06.Eff.trans
/-- info: 'SvelteRender.Pkg21StdlibMotion06.onMan_ok' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg21StdlibMotion06.onMan_ok
/-- info: 'SvelteRender.Pkg21StdlibMotion06.fin_ok' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg21StdlibMotion06.fin_ok
/-- info: 'SvelteRender.Pkg21StdlibMotion06.finish_core' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg21StdlibMotion06.finish_core
/-- info: 'SvelteRender.Pkg21StdlibMotion06.finish_play' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg21StdlibMotion06.finish_play
/-- info: 'SvelteRender.Pkg21StdlibMotion06.self_unchanged' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg21StdlibMotion06.self_unchanged
/-- info: 'SvelteRender.Pkg21StdlibMotion06.start_core' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg21StdlibMotion06.start_core
/-- info: 'SvelteRender.Pkg21StdlibMotion06.run_lt' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg21StdlibMotion06.run_lt
/-- info: 'SvelteRender.Pkg21StdlibMotion06.Le.back' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg21StdlibMotion06.Le.back
/-- info: 'SvelteRender.Pkg21StdlibMotion06.Eff.skel' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg21StdlibMotion06.Eff.skel
/-- info: 'SvelteRender.Pkg21StdlibMotion06.Eff.block' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg21StdlibMotion06.Eff.block
/-- info: 'SvelteRender.Pkg21StdlibMotion06.made_mono' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg21StdlibMotion06.made_mono
/-- info: 'SvelteRender.Pkg21StdlibMotion06.Mid.eff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg21StdlibMotion06.Mid.eff
/-- info: 'SvelteRender.Pkg21StdlibMotion06.Mid.launch' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg21StdlibMotion06.Mid.launch
/-- info: 'SvelteRender.Pkg21StdlibMotion06.Asked.mono' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg21StdlibMotion06.Asked.mono
/-- info: 'SvelteRender.Pkg21StdlibMotion06.Mid.step' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg21StdlibMotion06.Mid.step
/-- info: 'SvelteRender.Pkg21StdlibMotion06.clos_inj' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg21StdlibMotion06.clos_inj
/-- info: 'SvelteRender.Pkg21StdlibMotion06.Ent.keep' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg21StdlibMotion06.Ent.keep
/-- info: 'SvelteRender.Pkg21StdlibMotion06.Ent.call' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg21StdlibMotion06.Ent.call
/-- info: 'SvelteRender.Pkg21StdlibMotion06.LibFn.mem_six' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg21StdlibMotion06.LibFn.mem_six
/-- info: 'SvelteRender.Pkg21StdlibMotion06.lib_some' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg21StdlibMotion06.lib_some
/-- info: 'SvelteRender.Pkg21StdlibMotion06.runTransition_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg21StdlibMotion06.runTransition_eq
/-- info: 'SvelteRender.Pkg21StdlibMotion06.Core.append' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg21StdlibMotion06.Core.append
/-- info: 'SvelteRender.Pkg21StdlibMotion06.callDir_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg21StdlibMotion06.callDir_eq
/-- info: 'SvelteRender.Pkg21StdlibMotion06.modify_append' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg21StdlibMotion06.modify_append
/-- info: 'SvelteRender.Pkg21StdlibMotion06.abort_soft' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg21StdlibMotion06.abort_soft
/-- info: 'SvelteRender.Pkg21StdlibMotion06.abortOpt_old' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg21StdlibMotion06.abortOpt_old
/-- info: 'SvelteRender.Pkg21StdlibMotion06.Mid.request' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg21StdlibMotion06.Mid.request
/-- info: 'SvelteRender.Pkg21StdlibMotion06.itemAt_eq' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg21StdlibMotion06.itemAt_eq
/-- info: 'SvelteRender.Pkg21StdlibMotion06.updDom_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg21StdlibMotion06.updDom_le
/-- info: 'SvelteRender.Pkg21StdlibMotion06.updDom_items' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg21StdlibMotion06.updDom_items
/-- info: 'SvelteRender.Pkg21StdlibMotion06.updDom_core' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg21StdlibMotion06.updDom_core
/-- info: 'SvelteRender.Pkg21StdlibMotion06.Mid.updDom' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg21StdlibMotion06.Mid.updDom
/-- info: 'SvelteRender.Pkg21StdlibMotion06.ReqOk.same' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg21StdlibMotion06.ReqOk.same
/-- info: 'SvelteRender.Pkg21StdlibMotion06.Mid.requests' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg21StdlibMotion06.Mid.requests
/-- info: 'SvelteRender.Pkg21StdlibMotion06.mem_reqsFor' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg21StdlibMotion06.mem_reqsFor
/-- info: 'SvelteRender.Pkg21StdlibMotion06.reqsFor_apart' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg21StdlibMotion06.reqsFor_apart
/-- info: 'SvelteRender.Pkg21StdlibMotion06.flat_apart' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg21StdlibMotion06.flat_apart
/-- info: 'SvelteRender.Pkg21StdlibMotion06.mem_updReqs' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg21StdlibMotion06.mem_updReqs
/-- info: 'SvelteRender.Pkg21StdlibMotion06.updReqs_apart' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg21StdlibMotion06.updReqs_apart
/-- info: 'SvelteRender.Pkg21StdlibMotion06.mem_newReqs' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg21StdlibMotion06.mem_newReqs
/-- info: 'SvelteRender.Pkg21StdlibMotion06.newReqs_apart' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg21StdlibMotion06.newReqs_apart
/-- info: 'SvelteRender.Pkg21StdlibMotion06.updReqs_ok' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg21StdlibMotion06.updReqs_ok
/-- info: 'SvelteRender.Pkg21StdlibMotion06.Mid.updBlock' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg21StdlibMotion06.Mid.updBlock
/-- info: 'SvelteRender.Pkg21StdlibMotion06.itemFor_congr' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg21StdlibMotion06.itemFor_congr
/-- info: 'SvelteRender.Pkg21StdlibMotion06.Upd.next' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg21StdlibMotion06.Upd.next
/-- info: 'SvelteRender.Pkg21StdlibMotion06.Upd.all' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg21StdlibMotion06.Upd.all
/-- info: 'SvelteRender.Pkg21StdlibMotion06.Upd.new_ok' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg21StdlibMotion06.Upd.new_ok
/-- info: 'SvelteRender.Pkg21StdlibMotion06.Upd.intros' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg21StdlibMotion06.Upd.intros
/-- info: 'SvelteRender.Pkg21StdlibMotion06.sweep_get' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg21StdlibMotion06.sweep_get
/-- info: 'SvelteRender.Pkg21StdlibMotion06.sweep_core' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg21StdlibMotion06.sweep_core
/-- info: 'SvelteRender.Pkg21StdlibMotion06.pend_alive' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg21StdlibMotion06.pend_alive
/-- info: 'SvelteRender.Pkg21StdlibMotion06.sweep_mid' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg21StdlibMotion06.sweep_mid
/-- info: 'SvelteRender.Pkg21StdlibMotion06.Mid.taskRun' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg21StdlibMotion06.Mid.taskRun
/-- info: 'SvelteRender.Pkg21StdlibMotion06.Mid.skip' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg21StdlibMotion06.Mid.skip
/-- info: 'SvelteRender.Pkg21StdlibMotion06.Core.maps' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg21StdlibMotion06.Core.maps
/-- info: 'SvelteRender.Pkg21StdlibMotion06.Calm.refl' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg21StdlibMotion06.Calm.refl
/-- info: 'SvelteRender.Pkg21StdlibMotion06.Calm.trans' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg21StdlibMotion06.Calm.trans
/-- info: 'SvelteRender.Pkg21StdlibMotion06.callDeferred_maps' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg21StdlibMotion06.callDeferred_maps
/-- info: 'SvelteRender.Pkg21StdlibMotion06.list_other' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg21StdlibMotion06.list_other
/-- info: 'SvelteRender.Pkg21StdlibMotion06.doTask_deferred' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg21StdlibMotion06.doTask_deferred
/-- info: 'SvelteRender.Pkg21StdlibMotion06.doTask_begin' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg21StdlibMotion06.doTask_begin
/-- info: 'SvelteRender.Pkg21StdlibMotion06.FlipRun.mono' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg21StdlibMotion06.FlipRun.mono
/-- info: 'SvelteRender.Pkg21StdlibMotion06.applyAnimation_mid' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg21StdlibMotion06.applyAnimation_mid
/-- info: 'SvelteRender.Pkg21StdlibMotion06.Mid.shift' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg21StdlibMotion06.Mid.shift
/-- info: 'SvelteRender.Pkg21StdlibMotion06.ApplyOk.calm' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg21StdlibMotion06.ApplyOk.calm
/-- info: 'SvelteRender.Pkg21StdlibMotion06.Calm.doc' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg21StdlibMotion06.Calm.doc
/-- info: 'SvelteRender.Pkg21StdlibMotion06.apply_fold' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg21StdlibMotion06.apply_fold
/-- info: 'SvelteRender.Pkg21StdlibMotion06.doTask_mid' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg21StdlibMotion06.doTask_mid
/-- info: 'SvelteRender.Pkg21StdlibMotion06.ApplyOk.tail' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg21StdlibMotion06.ApplyOk.tail
/-- info: 'SvelteRender.Pkg21StdlibMotion06.tasks_mid' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg21StdlibMotion06.tasks_mid
/-- info: 'SvelteRender.Pkg21StdlibMotion06.begins_mid' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg21StdlibMotion06.begins_mid
/-- info: 'SvelteRender.Pkg21StdlibMotion06.Waits.step' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg21StdlibMotion06.Waits.step
/-- info: 'SvelteRender.Pkg21StdlibMotion06.at_norm' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg21StdlibMotion06.at_norm
/-- info: 'SvelteRender.Pkg21StdlibMotion06.Clears.same' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg21StdlibMotion06.Clears.same
/-- info: 'SvelteRender.Pkg21StdlibMotion06.doTask_clears' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg21StdlibMotion06.doTask_clears
/-- info: 'SvelteRender.Pkg21StdlibMotion06.tasks_clear' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg21StdlibMotion06.tasks_clear
/-- info: 'SvelteRender.Pkg21StdlibMotion06.Ent.clears' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg21StdlibMotion06.Ent.clears
/-- info: 'SvelteRender.Pkg21StdlibMotion06.due_some' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg21StdlibMotion06.due_some
/-- info: 'SvelteRender.Pkg21StdlibMotion06.Soft.due' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg21StdlibMotion06.Soft.due
/-- info: 'SvelteRender.Pkg21StdlibMotion06.insertDue_perm' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg21StdlibMotion06.insertDue_perm
/-- info: 'SvelteRender.Pkg21StdlibMotion06.sortDue_perm' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg21StdlibMotion06.sortDue_perm
/-- info: 'SvelteRender.Pkg21StdlibMotion06.mem_dueRuns' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg21StdlibMotion06.mem_dueRuns
/-- info: 'SvelteRender.Pkg21StdlibMotion06.dueRuns_nodup' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg21StdlibMotion06.dueRuns_nodup
/-- info: 'SvelteRender.Pkg21StdlibMotion06.Framing.next' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg21StdlibMotion06.Framing.next
/-- info: 'SvelteRender.Pkg21StdlibMotion06.stepDue_frame' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg21StdlibMotion06.stepDue_frame
/-- info: 'SvelteRender.Pkg21StdlibMotion06.sweep_soft' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg21StdlibMotion06.sweep_soft
/-- info: 'SvelteRender.Pkg21StdlibMotion06.sweep_calmed' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg21StdlibMotion06.sweep_calmed
/-- info: 'SvelteRender.Pkg21StdlibMotion06.sweep_frame' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg21StdlibMotion06.sweep_frame
/-- info: 'SvelteRender.Pkg21StdlibMotion06.frame_rest' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg21StdlibMotion06.frame_rest
/-- info: 'SvelteRender.Pkg21StdlibMotion06.empty_core' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg21StdlibMotion06.empty_core
/-- info: 'SvelteRender.Pkg21StdlibMotion06.mount_rest' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg21StdlibMotion06.mount_rest
/-- info: 'SvelteRender.Pkg21StdlibMotion06.keep_cf' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg21StdlibMotion06.keep_cf
/-- info: 'SvelteRender.Pkg21StdlibMotion06.paired' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg21StdlibMotion06.paired
/-- info: 'SvelteRender.Pkg21StdlibMotion06.alone' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg21StdlibMotion06.alone
/-- info: 'SvelteRender.Pkg21StdlibMotion06.rest_mid' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg21StdlibMotion06.rest_mid
/-- info: 'SvelteRender.Pkg21StdlibMotion06.flush_parts' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg21StdlibMotion06.flush_parts
/-- info: 'SvelteRender.Pkg21StdlibMotion06.Flushed.le2' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg21StdlibMotion06.Flushed.le2
/-- info: 'SvelteRender.Pkg21StdlibMotion06.reach_rest' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg21StdlibMotion06.reach_rest
/-- info: 'SvelteRender.Pkg21StdlibMotion06.parts_no' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg21StdlibMotion06.parts_no
/-- info: 'SvelteRender.Pkg21StdlibMotion06.parts_semi' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg21StdlibMotion06.parts_semi
/-- info: 'SvelteRender.Pkg21StdlibMotion06.dropWhile_all' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg21StdlibMotion06.dropWhile_all
/-- info: 'SvelteRender.Pkg21StdlibMotion06.dropWhile_nil' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg21StdlibMotion06.dropWhile_nil
/-- info: 'SvelteRender.Pkg21StdlibMotion06.trim_around' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg21StdlibMotion06.trim_around
/-- info: 'SvelteRender.Pkg21StdlibMotion06.trim_solid' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg21StdlibMotion06.trim_solid
/-- info: 'SvelteRender.Pkg21StdlibMotion06.css_ws' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg21StdlibMotion06.css_ws
/-- info: 'SvelteRender.Pkg21StdlibMotion06.blank_ws' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg21StdlibMotion06.blank_ws
/-- info: 'SvelteRender.Pkg21StdlibMotion06.decl_part' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg21StdlibMotion06.decl_part
/-- info: 'SvelteRender.Pkg21StdlibMotion06.parse_spells' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg21StdlibMotion06.parse_spells
/-- info: 'SvelteRender.Pkg21StdlibMotion06.value_clean' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg21StdlibMotion06.value_clean
/-- info: 'SvelteRender.Pkg21StdlibMotion06.Plays.imp' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg21StdlibMotion06.Plays.imp
/-- info: 'SvelteRender.Pkg21StdlibMotion06.Follows.imp' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg21StdlibMotion06.Follows.imp
/-- info: 'SvelteRender.Pkg21StdlibMotion06.floor_cases' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg21StdlibMotion06.floor_cases
/-- info: 'SvelteRender.Pkg21StdlibMotion06.sample_plays' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg21StdlibMotion06.sample_plays
/-- info: 'SvelteRender.Pkg21StdlibMotion06.run_follows' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg21StdlibMotion06.run_follows
/-- info: 'SvelteRender.Pkg21StdlibMotion06.Shows.declares' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg21StdlibMotion06.Shows.declares
/-- info: 'SvelteRender.Pkg21StdlibMotion06.CssIs.has' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg21StdlibMotion06.CssIs.has
/-- info: 'SvelteRender.Pkg21StdlibMotion06.lib_follows' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg21StdlibMotion06.lib_follows
/-- info: 'SvelteRender.Pkg21StdlibMotion06.lib_css' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg21StdlibMotion06.lib_css
/-- info: 'SvelteRender.Pkg21StdlibMotion06.Queues.refl' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg21StdlibMotion06.Queues.refl
/-- info: 'SvelteRender.Pkg21StdlibMotion06.Queues.trans' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg21StdlibMotion06.Queues.trans
/-- info: 'SvelteRender.Pkg21StdlibMotion06.Queues.same' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg21StdlibMotion06.Queues.same
/-- info: 'SvelteRender.Pkg21StdlibMotion06.Queues.onRun' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg21StdlibMotion06.Queues.onRun
/-- info: 'SvelteRender.Pkg21StdlibMotion06.abort_got' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg21StdlibMotion06.abort_got
/-- info: 'SvelteRender.Pkg21StdlibMotion06.Queues.abortOpt' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg21StdlibMotion06.Queues.abortOpt
/-- info: 'SvelteRender.Pkg21StdlibMotion06.Queues.onItem' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg21StdlibMotion06.Queues.onItem
/-- info: 'SvelteRender.Pkg21StdlibMotion06.Queues.finish' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg21StdlibMotion06.Queues.finish
/-- info: 'SvelteRender.Pkg21StdlibMotion06.Queues.start' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg21StdlibMotion06.Queues.start
/-- info: 'SvelteRender.Pkg21StdlibMotion06.Queues.launch' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg21StdlibMotion06.Queues.launch
/-- info: 'SvelteRender.Pkg21StdlibMotion06.Queues.run' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg21StdlibMotion06.Queues.run
/-- info: 'SvelteRender.Pkg21StdlibMotion06.Queues.request' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg21StdlibMotion06.Queues.request
/-- info: 'SvelteRender.Pkg21StdlibMotion06.Queues.fold' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg21StdlibMotion06.Queues.fold
/-- info: 'SvelteRender.Pkg21StdlibMotion06.Queues.updDom' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg21StdlibMotion06.Queues.updDom
/-- info: 'SvelteRender.Pkg21StdlibMotion06.Queues.update' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg21StdlibMotion06.Queues.update
/-- info: 'SvelteRender.Pkg21StdlibMotion06.Flushed.asks' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg21StdlibMotion06.Flushed.asks
/-- info: 'SvelteRender.Pkg21StdlibMotion06.RunOf.mono' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg21StdlibMotion06.RunOf.mono
/-- info: 'SvelteRender.Pkg21StdlibMotion06.Flushed.shown1' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg21StdlibMotion06.Flushed.shown1
/-- info: 'SvelteRender.Pkg21StdlibMotion06.Flushed.made' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg21StdlibMotion06.Flushed.made
/-- info: 'SvelteRender.Pkg21StdlibMotion06.Flushed.origin' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg21StdlibMotion06.Flushed.origin
/-- info: 'SvelteRender.Pkg21StdlibMotion06.Flushed.got' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg21StdlibMotion06.Flushed.got
/-- info: 'SvelteRender.Pkg21StdlibMotion06.Flushed.same' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg21StdlibMotion06.Flushed.same
/-- info: 'SvelteRender.Pkg21StdlibMotion06.Flushed.pair' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg21StdlibMotion06.Flushed.pair
/-- info: 'SvelteRender.Pkg21StdlibMotion06.Flushed.alone' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg21StdlibMotion06.Flushed.alone
/-- info: 'SvelteRender.Pkg21StdlibMotion06.fresh' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg21StdlibMotion06.fresh
/-- info: 'SvelteRender.Pkg21StdlibMotion06.apply_ran' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg21StdlibMotion06.apply_ran
/-- info: 'SvelteRender.Pkg21StdlibMotion06.onRun_stats' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg21StdlibMotion06.onRun_stats
/-- info: 'SvelteRender.Pkg21StdlibMotion06.abort_stat' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg21StdlibMotion06.abort_stat
/-- info: 'SvelteRender.Pkg21StdlibMotion06.abortOpt_stats' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg21StdlibMotion06.abortOpt_stats
/-- info: 'SvelteRender.Pkg21StdlibMotion06.finish_stats' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg21StdlibMotion06.finish_stats
/-- info: 'SvelteRender.Pkg21StdlibMotion06.start_stats' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg21StdlibMotion06.start_stats
/-- info: 'SvelteRender.Pkg21StdlibMotion06.launch_stats' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg21StdlibMotion06.launch_stats
/-- info: 'SvelteRender.Pkg21StdlibMotion06.run_stats' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg21StdlibMotion06.run_stats
/-- info: 'SvelteRender.Pkg21StdlibMotion06.sweep_stats' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg21StdlibMotion06.sweep_stats
/-- info: 'SvelteRender.Pkg21StdlibMotion06.stepDue_stats' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg21StdlibMotion06.stepDue_stats
/-- info: 'SvelteRender.Pkg21StdlibMotion06.frame_stats' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg21StdlibMotion06.frame_stats
/-- info: 'SvelteRender.Pkg21StdlibMotion06.Adds.of_eq' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg21StdlibMotion06.Adds.of_eq
/-- info: 'SvelteRender.Pkg21StdlibMotion06.Adds.trans' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg21StdlibMotion06.Adds.trans
/-- info: 'SvelteRender.Pkg21StdlibMotion06.Adds.fold' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg21StdlibMotion06.Adds.fold
/-- info: 'SvelteRender.Pkg21StdlibMotion06.Adds.old' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg21StdlibMotion06.Adds.old
/-- info: 'SvelteRender.Pkg21StdlibMotion06.apply_stats' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg21StdlibMotion06.apply_stats
/-- info: 'SvelteRender.Pkg21StdlibMotion06.apply_flips' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg21StdlibMotion06.apply_flips
/-- info: 'SvelteRender.Pkg21StdlibMotion06.doTask_flips' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg21StdlibMotion06.doTask_flips
/-- info: 'SvelteRender.Pkg21StdlibMotion06.flush_flips' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg21StdlibMotion06.flush_flips
/-- info: 'SvelteRender.Pkg21StdlibMotion06.stat_get' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg21StdlibMotion06.stat_get
/-- info: 'SvelteRender.Pkg21StdlibMotion06.callDir_stats' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg21StdlibMotion06.callDir_stats
/-- info: 'SvelteRender.Pkg21StdlibMotion06.request_stats' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg21StdlibMotion06.request_stats
/-- info: 'SvelteRender.Pkg21StdlibMotion06.request_dirs' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg21StdlibMotion06.request_dirs
/-- info: 'SvelteRender.Pkg21StdlibMotion06.request_prefix' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg21StdlibMotion06.request_prefix
/-- info: 'SvelteRender.Pkg21StdlibMotion06.prefix_fold' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg21StdlibMotion06.prefix_fold
/-- info: 'SvelteRender.Pkg21StdlibMotion06.kept_eq' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg21StdlibMotion06.kept_eq
/-- info: 'SvelteRender.Pkg21StdlibMotion06.range_split' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg21StdlibMotion06.range_split
/-- info: 'SvelteRender.Pkg21StdlibMotion06.updDom_stats' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg21StdlibMotion06.updDom_stats
/-- info: 'SvelteRender.Pkg21StdlibMotion06.updBlock_prefix' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg21StdlibMotion06.updBlock_prefix
/-- info: 'SvelteRender.Pkg21StdlibMotion06.update_dirs' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg21StdlibMotion06.update_dirs
/-- info: 'SvelteRender.Pkg21StdlibMotion06.updBlocks_other' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg21StdlibMotion06.updBlocks_other
/-- info: 'SvelteRender.Pkg21StdlibMotion06.During.prefix' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg21StdlibMotion06.During.prefix
/-- info: 'SvelteRender.Pkg21StdlibMotion06.moment' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg21StdlibMotion06.moment
/-- info: 'SvelteRender.Pkg21StdlibMotion06.upd_man' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg21StdlibMotion06.upd_man
/-- info: 'SvelteRender.Pkg21StdlibMotion06.asked_at' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg21StdlibMotion06.asked_at
/-- info: 'SvelteRender.Pkg21StdlibMotion06.run_made' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg21StdlibMotion06.run_made
/-- info: 'SvelteRender.Pkg21StdlibMotion06.Quiet.refl' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg21StdlibMotion06.Quiet.refl
/-- info: 'SvelteRender.Pkg21StdlibMotion06.Quiet.of_eq' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg21StdlibMotion06.Quiet.of_eq
/-- info: 'SvelteRender.Pkg21StdlibMotion06.Again.of' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg21StdlibMotion06.Again.of
/-- info: 'SvelteRender.Pkg21StdlibMotion06.Quiet.trans' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg21StdlibMotion06.Quiet.trans
/-- info: 'SvelteRender.Pkg21StdlibMotion06.Quiet.fold' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg21StdlibMotion06.Quiet.fold
/-- info: 'SvelteRender.Pkg21StdlibMotion06.Quiet.onRun' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg21StdlibMotion06.Quiet.onRun
/-- info: 'SvelteRender.Pkg21StdlibMotion06.abort_quiet' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg21StdlibMotion06.abort_quiet
/-- info: 'SvelteRender.Pkg21StdlibMotion06.Quiet.abortOpt' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg21StdlibMotion06.Quiet.abortOpt
/-- info: 'SvelteRender.Pkg21StdlibMotion06.Quiet.finish' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg21StdlibMotion06.Quiet.finish
/-- info: 'SvelteRender.Pkg21StdlibMotion06.Quiet.start' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg21StdlibMotion06.Quiet.start
/-- info: 'SvelteRender.Pkg21StdlibMotion06.Quiet.launch' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg21StdlibMotion06.Quiet.launch
/-- info: 'SvelteRender.Pkg21StdlibMotion06.Quiet.run' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg21StdlibMotion06.Quiet.run
/-- info: 'SvelteRender.Pkg21StdlibMotion06.Quiet.request' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg21StdlibMotion06.Quiet.request
/-- info: 'SvelteRender.Pkg21StdlibMotion06.Quiet.sweep' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg21StdlibMotion06.Quiet.sweep
/-- info: 'SvelteRender.Pkg21StdlibMotion06.frame_quiet' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg21StdlibMotion06.frame_quiet
/-- info: 'SvelteRender.Pkg21StdlibMotion06.Quiet.task' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg21StdlibMotion06.Quiet.task
/-- info: 'SvelteRender.Pkg21StdlibMotion06.Stops.quiet' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg21StdlibMotion06.Stops.quiet
/-- info: 'SvelteRender.Pkg21StdlibMotion06.Stops.abort' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg21StdlibMotion06.Stops.abort
/-- info: 'SvelteRender.Pkg21StdlibMotion06.requests_stops' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg21StdlibMotion06.requests_stops
/-- info: 'SvelteRender.Pkg21StdlibMotion06.update_stops' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg21StdlibMotion06.update_stops
/-- info: 'SvelteRender.Pkg21StdlibMotion06.Fresh.of_eq' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg21StdlibMotion06.Fresh.of_eq
/-- info: 'SvelteRender.Pkg21StdlibMotion06.apply_step' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg21StdlibMotion06.apply_step
/-- info: 'SvelteRender.Pkg21StdlibMotion06.applies_stops' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg21StdlibMotion06.applies_stops
/-- info: 'SvelteRender.Pkg21StdlibMotion06.tasks_stops' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg21StdlibMotion06.tasks_stops
/-- info: 'SvelteRender.Pkg21StdlibMotion06.finish_tasks' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg21StdlibMotion06.finish_tasks
/-- info: 'SvelteRender.Pkg21StdlibMotion06.launch_apps' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg21StdlibMotion06.launch_apps
/-- info: 'SvelteRender.Pkg21StdlibMotion06.run_apps' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg21StdlibMotion06.run_apps
/-- info: 'SvelteRender.Pkg21StdlibMotion06.request_apps' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg21StdlibMotion06.request_apps
/-- info: 'SvelteRender.Pkg21StdlibMotion06.requests_apps' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg21StdlibMotion06.requests_apps
/-- info: 'SvelteRender.Pkg21StdlibMotion06.update_apps' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg21StdlibMotion06.update_apps
/-- info: 'SvelteRender.Pkg21StdlibMotion06.moving_keys' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg21StdlibMotion06.moving_keys
/-- info: 'SvelteRender.Pkg21StdlibMotion06.flush_stops' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg21StdlibMotion06.flush_stops
/-- info: 'SvelteRender.Pkg21StdlibMotion06.flush_origin' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg21StdlibMotion06.flush_origin
/-- info: 'SvelteRender.Pkg21StdlibMotion06.flush_lives' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg21StdlibMotion06.flush_lives
/-- info: 'SvelteRender.Pkg21StdlibMotion06.Later.reach' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg21StdlibMotion06.Later.reach
/-- info: 'SvelteRender.Pkg21StdlibMotion06.Later.run' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg21StdlibMotion06.Later.run
/-- info: 'SvelteRender.Pkg21StdlibMotion06.transition_directive' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg21StdlibMotion06.transition_directive
/-- info: 'SvelteRender.Pkg21StdlibMotion06.run_origin' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg21StdlibMotion06.run_origin
/-- info: 'SvelteRender.Pkg21StdlibMotion06.directive_requested' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg21StdlibMotion06.directive_requested
/-- info: 'SvelteRender.Pkg21StdlibMotion06.directive_kept' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg21StdlibMotion06.directive_kept
/-- info: 'SvelteRender.Pkg21StdlibMotion06.directive_called' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg21StdlibMotion06.directive_called
/-- info: 'SvelteRender.Pkg21StdlibMotion06.frame_lives' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg21StdlibMotion06.frame_lives
/-- info: 'SvelteRender.Pkg21StdlibMotion06.style_of_last' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg21StdlibMotion06.style_of_last
/-- info: 'SvelteRender.Pkg21StdlibMotion06.runs_onRun' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg21StdlibMotion06.runs_onRun
/-- info: 'SvelteRender.Pkg21StdlibMotion06.reversed_start' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg21StdlibMotion06.reversed_start
/-- info: 'SvelteRender.Pkg21StdlibMotion06.Shows.single' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg21StdlibMotion06.Shows.single
/-- info: 'SvelteRender.Pkg21StdlibMotion06.fade_opacity' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg21StdlibMotion06.fade_opacity
/-- info: 'SvelteRender.Pkg21StdlibMotion06.fade_element' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg21StdlibMotion06.fade_element
/-- info: 'SvelteRender.Pkg21StdlibMotion06.crossfade_pair' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg21StdlibMotion06.crossfade_pair
/-- info: 'SvelteRender.Pkg21StdlibMotion06.crossfade_alone' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg21StdlibMotion06.crossfade_alone
/-- info: 'SvelteRender.Pkg21StdlibMotion06.crossfade_fresh' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg21StdlibMotion06.crossfade_fresh
/-- info: 'SvelteRender.Pkg21StdlibMotion06.flip_directive' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg21StdlibMotion06.flip_directive
/-- info: 'SvelteRender.Pkg21StdlibMotion06.flip_lives' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg21StdlibMotion06.flip_lives
/-- info: 'SvelteRender.Pkg21StdlibMotion06.flip_styles' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg21StdlibMotion06.flip_styles
/-- info: 'SvelteRender.Pkg21StdlibMotion06.flush_order' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg21StdlibMotion06.flush_order
/-- info: 'SvelteRender.Pkg21StdlibMotion06.Examples.before_nodup' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg21StdlibMotion06.Examples.before_nodup
/-- info: 'SvelteRender.Pkg21StdlibMotion06.Examples.after_nodup' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg21StdlibMotion06.Examples.after_nodup
/-- info: 'SvelteRender.Pkg21StdlibMotion06.Examples.reached' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg21StdlibMotion06.Examples.reached
/-- info: 'SvelteRender.Pkg21StdlibMotion06.Examples.asks_send' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg21StdlibMotion06.Examples.asks_send
/-- info: 'SvelteRender.Pkg21StdlibMotion06.Examples.asks_receive' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg21StdlibMotion06.Examples.asks_receive
/-- info: 'SvelteRender.Pkg21StdlibMotion06.Examples.only_two' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg21StdlibMotion06.Examples.only_two
