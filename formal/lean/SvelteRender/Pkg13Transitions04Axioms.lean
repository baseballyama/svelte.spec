/-
  Annex D.6 (SvelteRender): axiom audit of the package 13-transitions-04, in the form of
  sec-annex-d-lean-checking. Each `#guard_msgs` fails the build if a theorem depends on anything
  beyond Lean's standard axioms (`propext`, `Classical.choice`, `Quot.sound`). Every theorem of
  `Pkg13Transitions04.lean`,
  `Pkg13Transitions04Command.lean`,
  `Pkg13Transitions04Steps.lean`,
  `Pkg13Transitions04Live.lean`,
  `Pkg13Transitions04Order.lean`,
  `Pkg13Transitions04Reach.lean`,
  `Pkg13Transitions04Events.lean`,
  `Pkg13Transitions04Reqs.lean`,
  `Pkg13Transitions04Blocks.lean`,
  `Pkg13Transitions04Examples.lean`
  is listed here, in file order.
-/

import SvelteRender.Pkg13Transitions04
import SvelteRender.Pkg13Transitions04Command
import SvelteRender.Pkg13Transitions04Steps
import SvelteRender.Pkg13Transitions04Live
import SvelteRender.Pkg13Transitions04Order
import SvelteRender.Pkg13Transitions04Reach
import SvelteRender.Pkg13Transitions04Events
import SvelteRender.Pkg13Transitions04Reqs
import SvelteRender.Pkg13Transitions04Blocks
import SvelteRender.Pkg13Transitions04Examples

/-- info: 'SvelteRender.Pkg13Transitions04.Calm.des' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg13Transitions04.Calm.des

/-- info: 'SvelteRender.Pkg13Transitions04.Calm.noUnbind' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg13Transitions04.Calm.noUnbind

/-- info: 'SvelteRender.Pkg13Transitions04.Sta.refl' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg13Transitions04.Sta.refl

/-- info: 'SvelteRender.Pkg13Transitions04.Sta.trans' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg13Transitions04.Sta.trans

/-- info: 'SvelteRender.Pkg13Transitions04.Sta.bsOf' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg13Transitions04.Sta.bsOf

/-- info: 'SvelteRender.Pkg13Transitions04.EvOK.mono' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg13Transitions04.EvOK.mono

/-- info: 'SvelteRender.Pkg13Transitions04.EvSc.mono' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg13Transitions04.EvSc.mono

/-- info: 'SvelteRender.Pkg13Transitions04.ScOK.mono' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg13Transitions04.ScOK.mono

/-- info: 'SvelteRender.Pkg13Transitions04.ScOK.append' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg13Transitions04.ScOK.append

/-- info: 'SvelteRender.Pkg13Transitions04.Le.trans' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg13Transitions04.Le.trans

/-- info: 'SvelteRender.Pkg13Transitions04.Le.imp' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg13Transitions04.Le.imp

/-- info: 'SvelteRender.Pkg13Transitions04.Le.any' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg13Transitions04.Le.any

/-- info: 'SvelteRender.Pkg13Transitions04.le_frame' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg13Transitions04.le_frame

/-- info: 'SvelteRender.Pkg13Transitions04.le_refl' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg13Transitions04.le_refl

/-- info: 'SvelteRender.Pkg13Transitions04.step_lis' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg13Transitions04.step_lis

/-- info: 'SvelteRender.Pkg13Transitions04.sta_emit' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg13Transitions04.sta_emit

/-- info: 'SvelteRender.Pkg13Transitions04.le_emit' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg13Transitions04.le_emit

/-- info: 'SvelteRender.Pkg13Transitions04.le_foldl' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg13Transitions04.le_foldl

/-- info: 'SvelteRender.Pkg13Transitions04.CtxFor.of' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg13Transitions04.CtxFor.of

/-- info: 'SvelteRender.Pkg13Transitions04.act_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg13Transitions04.act_le

/-- info: 'SvelteRender.Pkg13Transitions04.runCode_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg13Transitions04.runCode_le

/-- info: 'SvelteRender.Pkg13Transitions04.inCtx_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg13Transitions04.inCtx_le

/-- info: 'SvelteRender.Pkg13Transitions04.runEff_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg13Transitions04.runEff_le

/-- info: 'SvelteRender.Pkg13Transitions04.dispatchEv_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg13Transitions04.dispatchEv_le

/-- info: 'SvelteRender.Pkg13Transitions04.runs_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg13Transitions04.runs_le

/-- info: 'SvelteRender.Pkg13Transitions04.setRun_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg13Transitions04.setRun_le

/-- info: 'SvelteRender.Pkg13Transitions04.decr_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg13Transitions04.decr_le

/-- info: 'SvelteRender.Pkg13Transitions04.abortOpt_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg13Transitions04.abortOpt_le

/-- info: 'SvelteRender.Pkg13Transitions04.setMgr_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg13Transitions04.setMgr_le

/-- info: 'SvelteRender.Pkg13Transitions04.finishRun_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg13Transitions04.finishRun_le

/-- info: 'SvelteRender.Pkg13Transitions04.startRun_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg13Transitions04.startRun_le

/-- info: 'SvelteRender.Pkg13Transitions04.runTransition_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg13Transitions04.runTransition_le

/-- info: 'SvelteRender.Pkg13Transitions04.evalPart_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg13Transitions04.evalPart_le

/-- info: 'SvelteRender.Pkg13Transitions04.evalDir_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg13Transitions04.evalDir_le

/-- info: 'SvelteRender.Pkg13Transitions04.unbind_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg13Transitions04.unbind_le

/-- info: 'SvelteRender.Pkg13Transitions04.stopMgr_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg13Transitions04.stopMgr_le

/-- info: 'SvelteRender.Pkg13Transitions04.Le.sub' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg13Transitions04.Le.sub

/-- info: 'SvelteRender.Pkg13Transitions04.Le.des' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg13Transitions04.Le.des

/-- info: 'SvelteRender.Pkg13Transitions04.Le.inl' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg13Transitions04.Le.inl

/-- info: 'SvelteRender.Pkg13Transitions04.Le.inr' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg13Transitions04.Le.inr

/-- info: 'SvelteRender.Pkg13Transitions04.Le.cons' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg13Transitions04.Le.cons

/-- info: 'SvelteRender.Pkg13Transitions04.destroy_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg13Transitions04.destroy_le

/-- info: 'SvelteRender.Pkg13Transitions04.added_fold' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg13Transitions04.added_fold

/-- info: 'SvelteRender.Pkg13Transitions04.ScOK_added' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg13Transitions04.ScOK_added

/-- info: 'SvelteRender.Pkg13Transitions04.newEl_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg13Transitions04.newEl_eq

/-- info: 'SvelteRender.Pkg13Transitions04.getElem?_append_some' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg13Transitions04.getElem?_append_some

/-- info: 'SvelteRender.Pkg13Transitions04.newEl_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg13Transitions04.newEl_le

/-- info: 'SvelteRender.Pkg13Transitions04.newEff_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg13Transitions04.newEff_le

/-- info: 'SvelteRender.Pkg13Transitions04.newUsers_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg13Transitions04.newUsers_le

/-- info: 'SvelteRender.Pkg13Transitions04.instU_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg13Transitions04.instU_le

/-- info: 'SvelteRender.Pkg13Transitions04.runNew_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg13Transitions04.runNew_le

/-- info: 'SvelteRender.Pkg13Transitions04.inst_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg13Transitions04.inst_le

/-- info: 'SvelteRender.Pkg13Transitions04.sweep_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg13Transitions04.sweep_le

/-- info: 'SvelteRender.Pkg13Transitions04.fireRun_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg13Transitions04.fireRun_le

/-- info: 'SvelteRender.Pkg13Transitions04.Le.noUnbind' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg13Transitions04.Le.noUnbind

/-- info: 'SvelteRender.Pkg13Transitions04.raise_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg13Transitions04.raise_le

/-- info: 'SvelteRender.Pkg13Transitions04.getConfig_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg13Transitions04.getConfig_le

/-- info: 'SvelteRender.Pkg13Transitions04.transitionIn_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg13Transitions04.transitionIn_le

/-- info: 'SvelteRender.Pkg13Transitions04.transitionOut_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg13Transitions04.transitionOut_le

/-- info: 'SvelteRender.Pkg13Transitions04.forMs_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg13Transitions04.forMs_le

/-- info: 'SvelteRender.Pkg13Transitions04.pause_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg13Transitions04.pause_le

/-- info: 'SvelteRender.Pkg13Transitions04.resume_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg13Transitions04.resume_le

/-- info: 'SvelteRender.Pkg13Transitions04.Le.top' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg13Transitions04.Le.top

/-- info: 'SvelteRender.Pkg13Transitions04.fail_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg13Transitions04.fail_le

/-- info: 'SvelteRender.Pkg13Transitions04.rerun_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg13Transitions04.rerun_le

/-- info: 'SvelteRender.Pkg13Transitions04.upd_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg13Transitions04.upd_le

/-- info: 'SvelteRender.Pkg13Transitions04.Pre.left' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg13Transitions04.Pre.left

/-- info: 'SvelteRender.Pkg13Transitions04.Pre.right' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg13Transitions04.Pre.right

/-- info: 'SvelteRender.Pkg13Transitions04.Pre.tail' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg13Transitions04.Pre.tail

/-- info: 'SvelteRender.Pkg13Transitions04.Pre.nil' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg13Transitions04.Pre.nil

/-- info: 'SvelteRender.Pkg13Transitions04.Pre.next' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg13Transitions04.Pre.next

/-- info: 'SvelteRender.Pkg13Transitions04.Live.pre' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg13Transitions04.Live.pre

/-- info: 'SvelteRender.Pkg13Transitions04.Live.append' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg13Transitions04.Live.append

/-- info: 'SvelteRender.Pkg13Transitions04.Live.trans' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg13Transitions04.Live.trans

/-- info: 'SvelteRender.Pkg13Transitions04.Le.len' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg13Transitions04.Le.len

/-- info: 'SvelteRender.Pkg13Transitions04.Le.unbounds' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg13Transitions04.Le.unbounds

/-- info: 'SvelteRender.Pkg13Transitions04.Le.live' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg13Transitions04.Le.live

/-- info: 'SvelteRender.Pkg13Transitions04.Le.gone' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg13Transitions04.Le.gone

/-- info: 'SvelteRender.Pkg13Transitions04.Live.swap' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg13Transitions04.Live.swap

/-- info: 'SvelteRender.Pkg13Transitions04.newEl_len' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg13Transitions04.newEl_len

/-- info: 'SvelteRender.Pkg13Transitions04.instU_live' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg13Transitions04.instU_live

/-- info: 'SvelteRender.Pkg13Transitions04.inst_live' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg13Transitions04.inst_live

/-- info: 'SvelteRender.Pkg13Transitions04.sweep_live' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg13Transitions04.sweep_live

/-- info: 'SvelteRender.Pkg13Transitions04.append_els' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg13Transitions04.append_els

/-- info: 'SvelteRender.Pkg13Transitions04.rerun_live' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg13Transitions04.rerun_live

/-- info: 'SvelteRender.Pkg13Transitions04.upd_live' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg13Transitions04.upd_live

/-- info: 'SvelteRender.Pkg13Transitions04.snoc_split' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg13Transitions04.snoc_split

/-- info: 'SvelteRender.Pkg13Transitions04.G.nil' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg13Transitions04.G.nil

/-- info: 'SvelteRender.Pkg13Transitions04.G.snoc' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg13Transitions04.G.snoc

/-- info: 'SvelteRender.Pkg13Transitions04.G.plain' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg13Transitions04.G.plain

/-- info: 'SvelteRender.Pkg13Transitions04.G.plains' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg13Transitions04.G.plains

/-- info: 'SvelteRender.Pkg13Transitions04.G.codes' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg13Transitions04.G.codes

/-- info: 'SvelteRender.Pkg13Transitions04.Thrown.close' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg13Transitions04.Thrown.close

/-- info: 'SvelteRender.Pkg13Transitions04.Des.plain' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg13Transitions04.Des.plain

/-- info: 'SvelteRender.Pkg13Transitions04.Le.g' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg13Transitions04.Le.g

/-- info: 'SvelteRender.Pkg13Transitions04.Le.gDes' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg13Transitions04.Le.gDes

/-- info: 'SvelteRender.Pkg13Transitions04.Le.gCalm' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg13Transitions04.Le.gCalm

/-- info: 'SvelteRender.Pkg13Transitions04.WT.mono' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg13Transitions04.WT.mono

/-- info: 'SvelteRender.Pkg13Transitions04.WT.append' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg13Transitions04.WT.append

/-- info: 'SvelteRender.Pkg13Transitions04.Le.mem' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg13Transitions04.Le.mem

/-- info: 'SvelteRender.Pkg13Transitions04.QB.mono' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg13Transitions04.QB.mono

/-- info: 'SvelteRender.Pkg13Transitions04.QOK.mono' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg13Transitions04.QOK.mono

/-- info: 'SvelteRender.Pkg13Transitions04.QOK.more' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg13Transitions04.QOK.more

/-- info: 'SvelteRender.Pkg13Transitions04.QOK.append' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg13Transitions04.QOK.append

/-- info: 'SvelteRender.Pkg13Transitions04.QOK.plain' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg13Transitions04.QOK.plain

/-- info: 'SvelteRender.Pkg13Transitions04.instU_post' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg13Transitions04.instU_post

/-- info: 'SvelteRender.Pkg13Transitions04.mem_newMs' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg13Transitions04.mem_newMs

/-- info: 'SvelteRender.Pkg13Transitions04.newEl_mgr' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg13Transitions04.newEl_mgr

/-- info: 'SvelteRender.Pkg13Transitions04.newEl_self' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg13Transitions04.newEl_self

/-- info: 'SvelteRender.Pkg13Transitions04.QOK.intros' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg13Transitions04.QOK.intros

/-- info: 'SvelteRender.Pkg13Transitions04.inst_post' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg13Transitions04.inst_post

/-- info: 'SvelteRender.Pkg13Transitions04.BM.mono' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg13Transitions04.BM.mono

/-- info: 'SvelteRender.Pkg13Transitions04.getConfig_post' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg13Transitions04.getConfig_post

/-- info: 'SvelteRender.Pkg13Transitions04.transitionIn_post' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg13Transitions04.transitionIn_post

/-- info: 'SvelteRender.Pkg13Transitions04.transitionOut_post' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg13Transitions04.transitionOut_post

/-- info: 'SvelteRender.Pkg13Transitions04.forMs_post' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg13Transitions04.forMs_post

/-- info: 'SvelteRender.Pkg13Transitions04.tOf_mem' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg13Transitions04.tOf_mem

/-- info: 'SvelteRender.Pkg13Transitions04.Cont.mono' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg13Transitions04.Cont.mono

/-- info: 'SvelteRender.Pkg13Transitions04.qb_append' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg13Transitions04.qb_append

/-- info: 'SvelteRender.Pkg13Transitions04.qok_append' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg13Transitions04.qok_append

/-- info: 'SvelteRender.Pkg13Transitions04.bm_of' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg13Transitions04.bm_of

/-- info: 'SvelteRender.Pkg13Transitions04.pause_post' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg13Transitions04.pause_post

/-- info: 'SvelteRender.Pkg13Transitions04.resume_post' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg13Transitions04.resume_post

/-- info: 'SvelteRender.Pkg13Transitions04.firstAble_skip' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg13Transitions04.firstAble_skip

/-- info: 'SvelteRender.Pkg13Transitions04.upd_post' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg13Transitions04.upd_post

/-- info: 'SvelteRender.Pkg13Transitions04.GI.le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg13Transitions04.GI.le

/-- info: 'SvelteRender.Pkg13Transitions04.Sta.same' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg13Transitions04.Sta.same

/-- info: 'SvelteRender.Pkg13Transitions04.GI.same' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg13Transitions04.GI.same

/-- info: 'SvelteRender.Pkg13Transitions04.Le.gr' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg13Transitions04.Le.gr

/-- info: 'SvelteRender.Pkg13Transitions04.Gr.trans' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg13Transitions04.Gr.trans

/-- info: 'SvelteRender.Pkg13Transitions04.QB.gr' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg13Transitions04.QB.gr

/-- info: 'SvelteRender.Pkg13Transitions04.QOK.gr' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg13Transitions04.QOK.gr

/-- info: 'SvelteRender.Pkg13Transitions04.perm_left' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg13Transitions04.perm_left

/-- info: 'SvelteRender.Pkg13Transitions04.perm_right' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg13Transitions04.perm_right

/-- info: 'SvelteRender.Pkg13Transitions04.failT_post' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg13Transitions04.failT_post

/-- info: 'SvelteRender.Pkg13Transitions04.RI.next' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg13Transitions04.RI.next

/-- info: 'SvelteRender.Pkg13Transitions04.halt_ri' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg13Transitions04.halt_ri

/-- info: 'SvelteRender.Pkg13Transitions04.runQ1_ri' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg13Transitions04.runQ1_ri

/-- info: 'SvelteRender.Pkg13Transitions04.runQ_inv' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg13Transitions04.runQ_inv

/-- info: 'SvelteRender.Pkg13Transitions04.sweep_post' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg13Transitions04.sweep_post

/-- info: 'SvelteRender.Pkg13Transitions04.step_inv' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg13Transitions04.step_inv

/-- info: 'SvelteRender.Pkg13Transitions04.Reach.inv' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg13Transitions04.Reach.inv

/-- info: 'SvelteRender.Pkg13Transitions04.walk_free' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg13Transitions04.walk_free

/-- info: 'SvelteRender.Pkg13Transitions04.dgo_free' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg13Transitions04.dgo_free

/-- info: 'SvelteRender.Pkg13Transitions04.ddel_free' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg13Transitions04.ddel_free

/-- info: 'SvelteRender.Pkg13Transitions04.call_free' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg13Transitions04.call_free

/-- info: 'SvelteRender.Pkg13Transitions04.invokeI_free' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg13Transitions04.invokeI_free

/-- info: 'SvelteRender.Pkg13Transitions04.invokeAll_free' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg13Transitions04.invokeAll_free

/-- info: 'SvelteRender.Pkg13Transitions04.invokeNode_free' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg13Transitions04.invokeNode_free

/-- info: 'SvelteRender.Pkg13Transitions04.capture_free' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg13Transitions04.capture_free

/-- info: 'SvelteRender.Pkg13Transitions04.callsOf_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg13Transitions04.callsOf_eq

/-- info: 'SvelteRender.Pkg13Transitions04.ScOK.at' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg13Transitions04.ScOK.at

/-- info: 'SvelteRender.Pkg13Transitions04.ScOK.init' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg13Transitions04.ScOK.init

/-- info: 'SvelteRender.Pkg13Transitions04.lookup_filter' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg13Transitions04.lookup_filter

/-- info: 'SvelteRender.Pkg13Transitions04.lookup_filter_self' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg13Transitions04.lookup_filter_self

/-- info: 'SvelteRender.Pkg13Transitions04.bound_of_lookup' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg13Transitions04.bound_of_lookup

/-- info: 'SvelteRender.Pkg13Transitions04.lookup_bound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg13Transitions04.lookup_bound

/-- info: 'SvelteRender.Pkg13Transitions04.mem_lis' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg13Transitions04.mem_lis

/-- info: 'SvelteRender.Pkg13Transitions04.mem_lisOf' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg13Transitions04.mem_lisOf

/-- info: 'SvelteRender.Pkg13Transitions04.bind_this_first' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg13Transitions04.bind_this_first

/-- info: 'SvelteRender.Pkg13Transitions04.bind_this_read' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg13Transitions04.bind_this_read

/-- info: 'SvelteRender.Pkg13Transitions04.directive_untracked' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg13Transitions04.directive_untracked

/-- info: 'SvelteRender.Pkg13Transitions04.runCode_quiet' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg13Transitions04.runCode_quiet

/-- info: 'SvelteRender.Pkg13Transitions04.evalDir_quiet' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg13Transitions04.evalDir_quiet

/-- info: 'SvelteRender.Pkg13Transitions04.getConfig_quiet' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg13Transitions04.getConfig_quiet

/-- info: 'SvelteRender.Pkg13Transitions04.dependencies' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg13Transitions04.dependencies

/-- info: 'SvelteRender.Pkg13Transitions04.Le.runs' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg13Transitions04.Le.runs

/-- info: 'SvelteRender.Pkg13Transitions04.Runs.trans' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg13Transitions04.Runs.trans

/-- info: 'SvelteRender.Pkg13Transitions04.halt_runs' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg13Transitions04.halt_runs

/-- info: 'SvelteRender.Pkg13Transitions04.failT_runs' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg13Transitions04.failT_runs

/-- info: 'SvelteRender.Pkg13Transitions04.runQ1_runs' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg13Transitions04.runQ1_runs

/-- info: 'SvelteRender.Pkg13Transitions04.runQ_runs' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg13Transitions04.runQ_runs

/-- info: 'SvelteRender.Pkg13Transitions04.flush_runs' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg13Transitions04.flush_runs

/-- info: 'SvelteRender.Pkg13Transitions04.error_boundary' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg13Transitions04.error_boundary

/-- info: 'SvelteRender.Pkg13Transitions04.content_boundaries' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg13Transitions04.content_boundaries

/-- info: 'SvelteRender.Pkg13Transitions04.transition_events' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg13Transitions04.transition_events

/-- info: 'SvelteRender.Pkg13Transitions04.handlers_untracked' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg13Transitions04.handlers_untracked

/-- info: 'SvelteRender.Pkg13Transitions04.runCode_hist' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg13Transitions04.runCode_hist

/-- info: 'SvelteRender.Pkg13Transitions04.runCalls_hist' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg13Transitions04.runCalls_hist

/-- info: 'SvelteRender.Pkg13Transitions04.dispatchEv_hist' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg13Transitions04.dispatchEv_hist

/-- info: 'SvelteRender.Pkg13Transitions04.startRun_event' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg13Transitions04.startRun_event

/-- info: 'SvelteRender.Pkg13Transitions04.finishRun_event' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg13Transitions04.finishRun_event

/-- info: 'SvelteRender.Pkg13Transitions04.attrLis_transition' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg13Transitions04.attrLis_transition

/-- info: 'SvelteRender.Pkg13Transitions04.event_calls' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg13Transitions04.event_calls

/-- info: 'SvelteRender.Pkg13Transitions04.event_attributes' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg13Transitions04.event_attributes

/-- info: 'SvelteRender.Pkg13Transitions04.event_listeners' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg13Transitions04.event_listeners

/-- info: 'SvelteRender.Pkg13Transitions04.throwsNow_env' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg13Transitions04.throwsNow_env

/-- info: 'SvelteRender.Pkg13Transitions04.evalPart_throws' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg13Transitions04.evalPart_throws

/-- info: 'SvelteRender.Pkg13Transitions04.evalDir_throws' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg13Transitions04.evalDir_throws

/-- info: 'SvelteRender.Pkg13Transitions04.getConfig_throws' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg13Transitions04.getConfig_throws

/-- info: 'SvelteRender.Pkg13Transitions04.Adds.refl' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg13Transitions04.Adds.refl

/-- info: 'SvelteRender.Pkg13Transitions04.Adds.trans' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg13Transitions04.Adds.trans

/-- info: 'SvelteRender.Pkg13Transitions04.Adds.imp' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg13Transitions04.Adds.imp

/-- info: 'SvelteRender.Pkg13Transitions04.Same.adds' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg13Transitions04.Same.adds

/-- info: 'SvelteRender.Pkg13Transitions04.Same.then' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg13Transitions04.Same.then

/-- info: 'SvelteRender.Pkg13Transitions04.inCtx_adds' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg13Transitions04.inCtx_adds

/-- info: 'SvelteRender.Pkg13Transitions04.Le.adds' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg13Transitions04.Le.adds

/-- info: 'SvelteRender.Pkg13Transitions04.Calm.by' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg13Transitions04.Calm.by

/-- info: 'SvelteRender.Pkg13Transitions04.Des.by' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg13Transitions04.Des.by

/-- info: 'SvelteRender.Pkg13Transitions04.By.imp' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg13Transitions04.By.imp

/-- info: 'SvelteRender.Pkg13Transitions04.Calm.callIn' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg13Transitions04.Calm.callIn

/-- info: 'SvelteRender.Pkg13Transitions04.MIn.mono' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg13Transitions04.MIn.mono

/-- info: 'SvelteRender.Pkg13Transitions04.getConfig_adds' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg13Transitions04.getConfig_adds

/-- info: 'SvelteRender.Pkg13Transitions04.transitionIn_adds' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg13Transitions04.transitionIn_adds

/-- info: 'SvelteRender.Pkg13Transitions04.transitionOut_adds' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg13Transitions04.transitionOut_adds

/-- info: 'SvelteRender.Pkg13Transitions04.forMs_adds' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg13Transitions04.forMs_adds

/-- info: 'SvelteRender.Pkg13Transitions04.pause_adds' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg13Transitions04.pause_adds

/-- info: 'SvelteRender.Pkg13Transitions04.resume_adds' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg13Transitions04.resume_adds

/-- info: 'SvelteRender.Pkg13Transitions04.Changes.mem' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg13Transitions04.Changes.mem

/-- info: 'SvelteRender.Pkg13Transitions04.Requests.mem' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg13Transitions04.Requests.mem

/-- info: 'SvelteRender.Pkg13Transitions04.Requests.block' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg13Transitions04.Requests.block

/-- info: 'SvelteRender.Pkg13Transitions04.rerun_env' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg13Transitions04.rerun_env

/-- info: 'SvelteRender.Pkg13Transitions04.upd_adds' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg13Transitions04.upd_adds

/-- info: 'SvelteRender.Pkg13Transitions04.failT_adds' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg13Transitions04.failT_adds

/-- info: 'SvelteRender.Pkg13Transitions04.halt_adds' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg13Transitions04.halt_adds

/-- info: 'SvelteRender.Pkg13Transitions04.runQ1_adds' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg13Transitions04.runQ1_adds

/-- info: 'SvelteRender.Pkg13Transitions04.runQ_adds' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg13Transitions04.runQ_adds

/-- info: 'SvelteRender.Pkg13Transitions04.flush_requests' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg13Transitions04.flush_requests

/-- info: 'SvelteRender.Pkg13Transitions04.raised_for' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg13Transitions04.raised_for

/-- info: 'SvelteRender.Pkg13Transitions04.error_outro' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg13Transitions04.error_outro

/-- info: 'SvelteRender.Pkg13Transitions04.error_outro_construct' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg13Transitions04.error_outro_construct

/-- info: 'SvelteRender.Pkg13Transitions04.error_new_content' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg13Transitions04.error_new_content

/-- info: 'SvelteRender.Pkg13Transitions04.Ex.after_reach' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg13Transitions04.Ex.after_reach

/-- info: 'SvelteRender.Pkg13Transitions04.Ex.split_of' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg13Transitions04.Ex.split_of
