/-
  Annex D.6 (SvelteRender): axiom audit of the package 15-components-10, in the form of
  sec-annex-d-lean-checking. Each `#guard_msgs` fails the build if a theorem depends on anything
  beyond Lean's standard axioms (`propext`, `Classical.choice`, `Quot.sound`). Every theorem of
  `Pkg15Components10*.lean` is listed here, in file order.
-/
import SvelteRender.Pkg15Components10Command
import SvelteRender.Pkg15Components10Examples

/-- info: 'SvelteRender.Pkg15Components10.Adds.refl' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg15Components10.Adds.refl

/-- info: 'SvelteRender.Pkg15Components10.Adds.trans' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg15Components10.Adds.trans

/-- info: 'SvelteRender.Pkg15Components10.Adds.q' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg15Components10.Adds.q

/-- info: 'SvelteRender.Pkg15Components10.Adds.eq' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg15Components10.Adds.eq

/-- info: 'SvelteRender.Pkg15Components10.map_modify_keep' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg15Components10.map_modify_keep

/-- info: 'SvelteRender.Pkg15Components10.Adds.setRun' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg15Components10.Adds.setRun

/-- info: 'SvelteRender.Pkg15Components10.Adds.setMgr' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg15Components10.Adds.setMgr

/-- info: 'SvelteRender.Pkg15Components10.Adds.log' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg15Components10.Adds.log

/-- info: 'SvelteRender.Pkg15Components10.Adds.abortRun' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg15Components10.Adds.abortRun

/-- info: 'SvelteRender.Pkg15Components10.Adds.abortOpt' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg15Components10.Adds.abortOpt

/-- info: 'SvelteRender.Pkg15Components10.Adds.decr' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg15Components10.Adds.decr

/-- info: 'SvelteRender.Pkg15Components10.Adds.ite' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg15Components10.Adds.ite

/-- info: 'SvelteRender.Pkg15Components10.Adds.finishRun' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg15Components10.Adds.finishRun

/-- info: 'SvelteRender.Pkg15Components10.Adds.startRun' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg15Components10.Adds.startRun

/-- info: 'SvelteRender.Pkg15Components10.Adds.getConfig' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg15Components10.Adds.getConfig

/-- info: 'SvelteRender.Pkg15Components10.Adds.runTransition' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg15Components10.Adds.runTransition

/-- info: 'SvelteRender.Pkg15Components10.getConfig_some' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg15Components10.getConfig_some

/-- info: 'SvelteRender.Pkg15Components10.tag_of' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg15Components10.tag_of

/-- info: 'SvelteRender.Pkg15Components10.Adds.transitionIn' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg15Components10.Adds.transitionIn

/-- info: 'SvelteRender.Pkg15Components10.Adds.transitionOut' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg15Components10.Adds.transitionOut

/-- info: 'SvelteRender.Pkg15Components10.Adds.intros' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg15Components10.Adds.intros

/-- info: 'SvelteRender.Pkg15Components10.Adds.outs' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg15Components10.Adds.outs

/-- info: 'SvelteRender.Pkg15Components10.Keeps.refl' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg15Components10.Keeps.refl

/-- info: 'SvelteRender.Pkg15Components10.Keeps.trans' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg15Components10.Keeps.trans

/-- info: 'SvelteRender.Pkg15Components10.Adds.keeps' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg15Components10.Adds.keeps

/-- info: 'SvelteRender.Pkg15Components10.Adds.keeps0' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg15Components10.Adds.keeps0

/-- info: 'SvelteRender.Pkg15Components10.inSig_pend' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg15Components10.inSig_pend

/-- info: 'SvelteRender.Pkg15Components10.outSig_pend' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg15Components10.outSig_pend

/-- info: 'SvelteRender.Pkg15Components10.Keeps.intros' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg15Components10.Keeps.intros

/-- info: 'SvelteRender.Pkg15Components10.Keeps.newEl' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg15Components10.Keeps.newEl

/-- info: 'SvelteRender.Pkg15Components10.Keeps.newMgrs' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg15Components10.Keeps.newMgrs

/-- info: 'SvelteRender.Pkg15Components10.Keeps.setDead' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg15Components10.Keeps.setDead

/-- info: 'SvelteRender.Pkg15Components10.pause_adds' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg15Components10.pause_adds

/-- info: 'SvelteRender.Pkg15Components10.resume_adds' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg15Components10.resume_adds

/-- info: 'SvelteRender.Pkg15Components10.destroyEl_spec' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg15Components10.destroyEl_spec

/-- info: 'SvelteRender.Pkg15Components10.Keeps.destroyL' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg15Components10.Keeps.destroyL

/-- info: 'SvelteRender.Pkg15Components10.Keeps.destroyU' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg15Components10.Keeps.destroyU

/-- info: 'SvelteRender.Pkg15Components10.Keeps.sweepL' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg15Components10.Keeps.sweepL

/-- info: 'SvelteRender.Pkg15Components10.Keeps.sweepU' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg15Components10.Keeps.sweepU

/-- info: 'SvelteRender.Pkg15Components10.Keeps.sweep' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg15Components10.Keeps.sweep

/-- info: 'SvelteRender.Pkg15Components10.idsIn_true' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg15Components10.idsIn_true

/-- info: 'SvelteRender.Pkg15Components10.idsA_true' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg15Components10.idsA_true

/-- info: 'SvelteRender.Pkg15Components10.perm3' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg15Components10.perm3

/-- info: 'SvelteRender.Pkg15Components10.perm4' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg15Components10.perm4

/-- info: 'SvelteRender.Pkg15Components10.Thread.inst' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg15Components10.Thread.inst

/-- info: 'SvelteRender.Pkg15Components10.Thread.instA' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg15Components10.Thread.instA

/-- info: 'SvelteRender.Pkg15Components10.Thread.newIf' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg15Components10.Thread.newIf

/-- info: 'SvelteRender.Pkg15Components10.Thread.newDyn' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg15Components10.Thread.newDyn

/-- info: 'SvelteRender.Pkg15Components10.Thread.foldU' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg15Components10.Thread.foldU

/-- info: 'SvelteRender.Pkg15Components10.Thread.slotUpd' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg15Components10.Thread.slotUpd

/-- info: 'SvelteRender.Pkg15Components10.Thread.inInst' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg15Components10.Thread.inInst

/-- info: 'SvelteRender.Pkg15Components10.Thread.upd' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg15Components10.Thread.upd

/-- info: 'SvelteRender.Pkg15Components10.Thread.updA' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg15Components10.Thread.updA

/-- info: 'SvelteRender.Pkg15Components10.flat_ownU' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg15Components10.flat_ownU

/-- info: 'SvelteRender.Pkg15Components10.flat_remsU' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg15Components10.flat_remsU

/-- info: 'SvelteRender.Pkg15Components10.threadInv' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg15Components10.threadInv

/-- info: 'SvelteRender.Pkg15Components10.threadRI' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg15Components10.threadRI

/-- info: 'SvelteRender.Pkg15Components10.gL_grp' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg15Components10.gL_grp

/-- info: 'SvelteRender.Pkg15Components10.gU_grp' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg15Components10.gU_grp

/-- info: 'SvelteRender.Pkg15Components10.flat_grpU' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg15Components10.flat_grpU

/-- info: 'SvelteRender.Pkg15Components10.threadG' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg15Components10.threadG

/-- info: 'SvelteRender.Pkg15Components10.Via.refl' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg15Components10.Via.refl

/-- info: 'SvelteRender.Pkg15Components10.Via.trans' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg15Components10.Via.trans

/-- info: 'SvelteRender.Pkg15Components10.Via.same' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg15Components10.Via.same

/-- info: 'SvelteRender.Pkg15Components10.Via.weak' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg15Components10.Via.weak

/-- info: 'SvelteRender.Pkg15Components10.Via.push' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg15Components10.Via.push

/-- info: 'SvelteRender.Pkg15Components10.Via.pause' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg15Components10.Via.pause

/-- info: 'SvelteRender.Pkg15Components10.Via.resume' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg15Components10.Via.resume

/-- info: 'SvelteRender.Pkg15Components10.threadVia' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg15Components10.threadVia

/-- info: 'SvelteRender.Pkg15Components10.Via.inst' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg15Components10.Via.inst

/-- info: 'SvelteRender.Pkg15Components10.Via.instA' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg15Components10.Via.instA

/-- info: 'SvelteRender.Pkg15Components10.Via.upd' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg15Components10.Via.upd

/-- info: 'SvelteRender.Pkg15Components10.Via.updA' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg15Components10.Via.updA

/-- info: 'SvelteRender.Pkg15Components10.Via.newIf' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg15Components10.Via.newIf

/-- info: 'SvelteRender.Pkg15Components10.Via.newDyn' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg15Components10.Via.newDyn

/-- info: 'SvelteRender.Pkg15Components10.flat_itU' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg15Components10.flat_itU

/-- info: 'SvelteRender.Pkg15Components10.ElsOK.perm' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg15Components10.ElsOK.perm

/-- info: 'SvelteRender.Pkg15Components10.ElsOK.same' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg15Components10.ElsOK.same

/-- info: 'SvelteRender.Pkg15Components10.ElsOK.push' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg15Components10.ElsOK.push

/-- info: 'SvelteRender.Pkg15Components10.threadE' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg15Components10.threadE

/-- info: 'SvelteRender.Pkg15Components10.els_destroyL' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg15Components10.els_destroyL

/-- info: 'SvelteRender.Pkg15Components10.els_destroyU' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg15Components10.els_destroyU

/-- info: 'SvelteRender.Pkg15Components10.els_sweepL' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg15Components10.els_sweepL

/-- info: 'SvelteRender.Pkg15Components10.els_sweepU' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg15Components10.els_sweepU

/-- info: 'SvelteRender.Pkg15Components10.foldl_foldS' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg15Components10.foldl_foldS

/-- info: 'SvelteRender.Pkg15Components10.slotUpd_eq' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg15Components10.slotUpd_eq

/-- info: 'SvelteRender.Pkg15Components10.settleU_on' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg15Components10.settleU_on

/-- info: 'SvelteRender.Pkg15Components10.foldS_at' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg15Components10.foldS_at

/-- info: 'SvelteRender.Pkg15Components10.foldS_keys' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg15Components10.foldS_keys

/-- info: 'SvelteRender.Pkg15Components10.pick_key' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg15Components10.pick_key

/-- info: 'SvelteRender.Pkg15Components10.settleU_key' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg15Components10.settleU_key

/-- info: 'SvelteRender.Pkg15Components10.pick_other' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg15Components10.pick_other

/-- info: 'SvelteRender.Pkg15Components10.Via.true' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg15Components10.Via.true

/-- info: 'SvelteRender.Pkg15Components10.slotUpd_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg15Components10.slotUpd_spec

/-- info: 'SvelteRender.Pkg15Components10.foldS_append' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg15Components10.foldS_append

/-- info: 'SvelteRender.Pkg15Components10.foldS_id' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg15Components10.foldS_id

/-- info: 'SvelteRender.Pkg15Components10.slotUpd_one' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg15Components10.slotUpd_one

/-- info: 'SvelteRender.Pkg15Components10.Calm.refl' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg15Components10.Calm.refl

/-- info: 'SvelteRender.Pkg15Components10.Calm.trans' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg15Components10.Calm.trans

/-- info: 'SvelteRender.Pkg15Components10.Calm.clock' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg15Components10.Calm.clock

/-- info: 'SvelteRender.Pkg15Components10.settle_ind' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg15Components10.settle_ind

/-- info: 'SvelteRender.Pkg15Components10.finish_ind' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg15Components10.finish_ind

/-- info: 'SvelteRender.Pkg15Components10.frame_ind' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg15Components10.frame_ind

/-- info: 'SvelteRender.Pkg15Components10.els_calm' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg15Components10.els_calm

/-- info: 'SvelteRender.Pkg15Components10.els_sweep' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg15Components10.els_sweep

/-- info: 'SvelteRender.Pkg15Components10.Doc0.finish' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg15Components10.Doc0.finish

/-- info: 'SvelteRender.Pkg15Components10.Doc.frame' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg15Components10.Doc.frame

/-- info: 'SvelteRender.Pkg15Components10.Doc0.of_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg15Components10.Doc0.of_eq

/-- info: 'SvelteRender.Pkg15Components10.Units.none' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg15Components10.Units.none

/-- info: 'SvelteRender.Pkg15Components10.inner_none' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg15Components10.inner_none

/-- info: 'SvelteRender.Pkg15Components10.cf_none' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg15Components10.cf_none

/-- info: 'SvelteRender.Pkg15Components10.cfA_none' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg15Components10.cfA_none

/-- info: 'SvelteRender.Pkg15Components10.liveU_mem' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg15Components10.liveU_mem

/-- info: 'SvelteRender.Pkg15Components10.cf_map' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg15Components10.cf_map

/-- info: 'SvelteRender.Pkg15Components10.cfA_map' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg15Components10.cfA_map

/-- info: 'SvelteRender.Pkg15Components10.cf_mapN' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg15Components10.cf_mapN

/-- info: 'SvelteRender.Pkg15Components10.cfA_mapN' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg15Components10.cfA_mapN

/-- info: 'SvelteRender.Pkg15Components10.pre_get' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg15Components10.pre_get

/-- info: 'SvelteRender.Pkg15Components10.Rec.mono' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg15Components10.Rec.mono

/-- info: 'SvelteRender.Pkg15Components10.cf_keep' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg15Components10.cf_keep

/-- info: 'SvelteRender.Pkg15Components10.cfA_keep' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg15Components10.cfA_keep

/-- info: 'SvelteRender.Pkg15Components10.var_env' depends on axioms: [Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg15Components10.var_env

/-- info: 'SvelteRender.Pkg15Components10.rec_new' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg15Components10.rec_new

/-- info: 'SvelteRender.Pkg15Components10.units_one' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg15Components10.units_one

/-- info: 'SvelteRender.Pkg15Components10.units_nil' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg15Components10.units_nil

/-- info: 'SvelteRender.Pkg15Components10.instC_cf' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg15Components10.instC_cf

/-- info: 'SvelteRender.Pkg15Components10.instA_cf' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg15Components10.instA_cf

/-- info: 'SvelteRender.Pkg15Components10.rec_none' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg15Components10.rec_none

/-- info: 'SvelteRender.Pkg15Components10.units_upd' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg15Components10.units_upd

/-- info: 'SvelteRender.Pkg15Components10.inInst_one' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg15Components10.inInst_one

/-- info: 'SvelteRender.Pkg15Components10.via_inInst' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg15Components10.via_inInst

/-- info: 'SvelteRender.Pkg15Components10.if_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg15Components10.if_spec

/-- info: 'SvelteRender.Pkg15Components10.dyn_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg15Components10.dyn_spec

/-- info: 'SvelteRender.Pkg15Components10.newDyn_cf' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg15Components10.newDyn_cf

/-- info: 'SvelteRender.Pkg15Components10.truthy_keyOf' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg15Components10.truthy_keyOf

/-- info: 'SvelteRender.Pkg15Components10.updC_cf' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg15Components10.updC_cf

/-- info: 'SvelteRender.Pkg15Components10.updA_cf' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg15Components10.updA_cf

/-- info: 'SvelteRender.Pkg15Components10.idsIn_of' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg15Components10.idsIn_of

/-- info: 'SvelteRender.Pkg15Components10.idsA_of' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg15Components10.idsA_of

/-- info: 'SvelteRender.Pkg15Components10.idsIn_weak' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg15Components10.idsIn_weak

/-- info: 'SvelteRender.Pkg15Components10.idsA_weak' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg15Components10.idsA_weak

/-- info: 'SvelteRender.Pkg15Components10.idsIn_or' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg15Components10.idsIn_or

/-- info: 'SvelteRender.Pkg15Components10.idsC_get' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg15Components10.idsC_get

/-- info: 'SvelteRender.Pkg15Components10.at_mem' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg15Components10.at_mem

/-- info: 'SvelteRender.Pkg15Components10.updA_get' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg15Components10.updA_get

/-- info: 'SvelteRender.Pkg15Components10.cfA_get' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg15Components10.cfA_get

/-- info: 'SvelteRender.Pkg15Components10.upd_cons' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg15Components10.upd_cons

/-- info: 'SvelteRender.Pkg15Components10.split_nodup' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg15Components10.split_nodup

/-- info: 'SvelteRender.Pkg15Components10.at_upd' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg15Components10.at_upd

/-- info: 'SvelteRender.Pkg15Components10.sweepU_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg15Components10.sweepU_spec

/-- info: 'SvelteRender.Pkg15Components10.withKids_key' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg15Components10.withKids_key

/-- info: 'SvelteRender.Pkg15Components10.withKids_st' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg15Components10.withKids_st

/-- info: 'SvelteRender.Pkg15Components10.withKids_grp' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg15Components10.withKids_grp

/-- info: 'SvelteRender.Pkg15Components10.withKids_kids' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg15Components10.withKids_kids

/-- info: 'SvelteRender.Pkg15Components10.units_sweep' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg15Components10.units_sweep

/-- info: 'SvelteRender.Pkg15Components10.sweep_cf' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg15Components10.sweep_cf

/-- info: 'SvelteRender.Pkg15Components10.sweepA_cf' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg15Components10.sweepA_cf

/-- info: 'SvelteRender.Pkg15Components10.own_sweep' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg15Components10.own_sweep

/-- info: 'SvelteRender.Pkg15Components10.own_upd' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg15Components10.own_upd

/-- info: 'SvelteRender.Pkg15Components10.own_updA' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg15Components10.own_updA

/-- info: 'SvelteRender.Pkg15Components10.live_sweepL' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg15Components10.live_sweepL

/-- info: 'SvelteRender.Pkg15Components10.live_sweepU' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg15Components10.live_sweepU

/-- info: 'SvelteRender.Pkg15Components10.Left.refl' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg15Components10.Left.refl

/-- info: 'SvelteRender.Pkg15Components10.Left.trans' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg15Components10.Left.trans

/-- info: 'SvelteRender.Pkg15Components10.unitDone_pend' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg15Components10.unitDone_pend

/-- info: 'SvelteRender.Pkg15Components10.left_sweepU' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg15Components10.left_sweepU

/-- info: 'SvelteRender.Pkg15Components10.at_sweep' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg15Components10.at_sweep

/-- info: 'SvelteRender.Pkg15Components10.trk_calm' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg15Components10.trk_calm

/-- info: 'SvelteRender.Pkg15Components10.trk_sweep' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg15Components10.trk_sweep

/-- info: 'SvelteRender.Pkg15Components10.fin_at' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg15Components10.fin_at

/-- info: 'SvelteRender.Pkg15Components10.frame_at' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg15Components10.frame_at

/-- info: 'SvelteRender.Pkg15Components10.it_sweepL' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg15Components10.it_sweepL

/-- info: 'SvelteRender.Pkg15Components10.it_sweepU' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg15Components10.it_sweepU

/-- info: 'SvelteRender.Pkg15Components10.shr_calm' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg15Components10.shr_calm

/-- info: 'SvelteRender.Pkg15Components10.shr_sweep' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg15Components10.shr_sweep

/-- info: 'SvelteRender.Pkg15Components10.info_destroyL' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg15Components10.info_destroyL

/-- info: 'SvelteRender.Pkg15Components10.info_destroyU' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg15Components10.info_destroyU

/-- info: 'SvelteRender.Pkg15Components10.info_sweepL' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg15Components10.info_sweepL

/-- info: 'SvelteRender.Pkg15Components10.info_sweepU' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg15Components10.info_sweepU

/-- info: 'SvelteRender.Pkg15Components10.fin_shr' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg15Components10.fin_shr

/-- info: 'SvelteRender.Pkg15Components10.frame_shr' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg15Components10.frame_shr

/-- info: 'SvelteRender.Pkg15Components10.Fit.frame' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg15Components10.Fit.frame

/-- info: 'SvelteRender.Pkg15Components10.flushC_eq' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg15Components10.flushC_eq

/-- info: 'SvelteRender.Pkg15Components10.updated_ok' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg15Components10.updated_ok

/-- info: 'SvelteRender.Pkg15Components10.Fit.flush' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg15Components10.Fit.flush

/-- info: 'SvelteRender.Pkg15Components10.mountC_eq' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg15Components10.mountC_eq

/-- info: 'SvelteRender.Pkg15Components10.mounting_ok' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg15Components10.mounting_ok

/-- info: 'SvelteRender.Pkg15Components10.Fit.mount' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg15Components10.Fit.mount

/-- info: 'SvelteRender.Pkg15Components10.mem_itU' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg15Components10.mem_itU

/-- info: 'SvelteRender.Pkg15Components10.at_it' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg15Components10.at_it

/-- info: 'SvelteRender.Pkg15Components10.mem_remsU' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg15Components10.mem_remsU

/-- info: 'SvelteRender.Pkg15Components10.at_rems' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg15Components10.at_rems

/-- info: 'SvelteRender.Pkg15Components10.at_live' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg15Components10.at_live

/-- info: 'SvelteRender.Pkg15Components10.live_it' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg15Components10.live_it

/-- info: 'SvelteRender.Pkg15Components10.live_itU' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg15Components10.live_itU

/-- info: 'SvelteRender.Pkg15Components10.leaving_it' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg15Components10.leaving_it

/-- info: 'SvelteRender.Pkg15Components10.at_cf' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg15Components10.at_cf

/-- info: 'SvelteRender.Pkg15Components10.unit_eq' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg15Components10.unit_eq

/-- info: 'SvelteRender.Pkg15Components10.rem_unit' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg15Components10.rem_unit

/-- info: 'SvelteRender.Pkg15Components10.blocks_kid' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg15Components10.blocks_kid

/-- info: 'SvelteRender.Pkg15Components10.cf_rem' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg15Components10.cf_rem

/-- info: 'SvelteRender.Pkg15Components10.cfA_rem' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg15Components10.cfA_rem

/-- info: 'SvelteRender.Pkg15Components10.Fit.pend' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg15Components10.Fit.pend

/-- info: 'SvelteRender.Pkg15Components10.sweepU_pres' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg15Components10.sweepU_pres

/-- info: 'SvelteRender.Pkg15Components10.kids_apart' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg15Components10.kids_apart

/-- info: 'SvelteRender.Pkg15Components10.pres_in' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg15Components10.pres_in

/-- info: 'SvelteRender.Pkg15Components10.at_pres' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg15Components10.at_pres

/-- info: 'SvelteRender.Pkg15Components10.own_leaving' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg15Components10.own_leaving

/-- info: 'SvelteRender.Pkg15Components10.lt_of_live' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg15Components10.lt_of_live

/-- info: 'SvelteRender.Pkg15Components10.lv_calm' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg15Components10.lv_calm

/-- info: 'SvelteRender.Pkg15Components10.lv_sweep' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg15Components10.lv_sweep

/-- info: 'SvelteRender.Pkg15Components10.threadNL' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg15Components10.threadNL

/-- info: 'SvelteRender.Pkg15Components10.Mv.fit' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg15Components10.Mv.fit

/-- info: 'SvelteRender.Pkg15Components10.mv_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg15Components10.mv_spec

/-- info: 'SvelteRender.Pkg15Components10.NoNew.of_via' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg15Components10.NoNew.of_via

/-- info: 'SvelteRender.Pkg15Components10.dyn_slot' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg15Components10.dyn_slot

/-- info: 'SvelteRender.Pkg15Components10.keyOf_eq' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg15Components10.keyOf_eq

/-- info: 'SvelteRender.Pkg15Components10.own_inInst' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg15Components10.own_inInst

/-- info: 'SvelteRender.Pkg15Components10.mv_same' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg15Components10.mv_same

/-- info: 'SvelteRender.Pkg15Components10.owner_mem' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg15Components10.owner_mem

/-- info: 'SvelteRender.Pkg15Components10.owner_memU' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg15Components10.owner_memU

/-- info: 'SvelteRender.Pkg15Components10.gone_or' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg15Components10.gone_or

/-- info: 'SvelteRender.Pkg15Components10.stage_end' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg15Components10.stage_end

/-- info: 'SvelteRender.Pkg15Components10.mv_live' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg15Components10.mv_live

/-- info: 'SvelteRender.Pkg15Components10.threadGone' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg15Components10.threadGone

/-- info: 'SvelteRender.Pkg15Components10.mv_gone' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg15Components10.mv_gone

/-- info: 'SvelteRender.Pkg15Components10.fin_live' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg15Components10.fin_live

/-- info: 'SvelteRender.Pkg15Components10.stage_step' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg15Components10.stage_step

/-- info: 'SvelteRender.Pkg15Components10.runsTo_keep' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg15Components10.runsTo_keep

/-- info: 'SvelteRender.Pkg15Components10.mem_ownU' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg15Components10.mem_ownU

/-- info: 'SvelteRender.Pkg15Components10.at_own' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg15Components10.at_own

/-- info: 'SvelteRender.Pkg15Components10.tOfL_congr' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg15Components10.tOfL_congr

/-- info: 'SvelteRender.Pkg15Components10.tOfU_congr' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg15Components10.tOfU_congr

/-- info: 'SvelteRender.Pkg15Components10.dir_keep' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg15Components10.dir_keep

/-- info: 'SvelteRender.Pkg15Components10.tOfL_own' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg15Components10.tOfL_own

/-- info: 'SvelteRender.Pkg15Components10.tOfU_own' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg15Components10.tOfU_own

/-- info: 'SvelteRender.Pkg15Components10.outs_keep' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg15Components10.outs_keep

/-- info: 'SvelteRender.Pkg15Components10.runsTo_none' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg15Components10.runsTo_none

/-- info: 'SvelteRender.Pkg15Components10.mv_switch' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg15Components10.mv_switch

/-- info: 'SvelteRender.Pkg15Components10.OneNew.of' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg15Components10.OneNew.of

/-- info: 'SvelteRender.Pkg15Components10.mv_new' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg15Components10.mv_new

/-- info: 'SvelteRender.Pkg15Components10.mv_keys' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg15Components10.mv_keys

/-- info: 'SvelteRender.Pkg15Components10.mv_info' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg15Components10.mv_info

/-- info: 'SvelteRender.Pkg15Components10.IQ.of_good' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg15Components10.IQ.of_good

/-- info: 'SvelteRender.Pkg15Components10.IQ.quiet' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg15Components10.IQ.quiet

/-- info: 'SvelteRender.Pkg15Components10.Hn.eq' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg15Components10.Hn.eq

/-- info: 'SvelteRender.Pkg15Components10.Hn.setRun' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg15Components10.Hn.setRun

/-- info: 'SvelteRender.Pkg15Components10.fin_of_quiet' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg15Components10.fin_of_quiet

/-- info: 'SvelteRender.Pkg15Components10.Hn.abort' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg15Components10.Hn.abort

/-- info: 'SvelteRender.Pkg15Components10.Hn.abortOpt' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg15Components10.Hn.abortOpt

/-- info: 'SvelteRender.Pkg15Components10.Hn.setMgr' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg15Components10.Hn.setMgr

/-- info: 'SvelteRender.Pkg15Components10.liveb_decr' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg15Components10.liveb_decr

/-- info: 'SvelteRender.Pkg15Components10.decr_mgrs' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg15Components10.decr_mgrs

/-- info: 'SvelteRender.Pkg15Components10.Hn.decr' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg15Components10.Hn.decr

/-- info: 'SvelteRender.Pkg15Components10.Hn.finishRun' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg15Components10.Hn.finishRun

/-- info: 'SvelteRender.Pkg15Components10.Hn.startRun' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg15Components10.Hn.startRun

/-- info: 'SvelteRender.Pkg15Components10.Hn.push' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg15Components10.Hn.push

/-- info: 'SvelteRender.Pkg15Components10.Hn.runTransition' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg15Components10.Hn.runTransition

/-- info: 'SvelteRender.Pkg15Components10.runTransition_snd' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg15Components10.runTransition_snd

/-- info: 'SvelteRender.Pkg15Components10.rt_last' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg15Components10.rt_last

/-- info: 'SvelteRender.Pkg15Components10.Hn.getConfig' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg15Components10.Hn.getConfig

/-- info: 'SvelteRender.Pkg15Components10.Hn.transitionIn' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg15Components10.Hn.transitionIn

/-- info: 'SvelteRender.Pkg15Components10.Hn.transitionOut' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg15Components10.Hn.transitionOut

/-- info: 'SvelteRender.Pkg15Components10.Hn.outs' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg15Components10.Hn.outs

/-- info: 'SvelteRender.Pkg15Components10.Hn.intros' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg15Components10.Hn.intros

/-- info: 'SvelteRender.Pkg15Components10.inv_cancel' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg15Components10.inv_cancel

/-- info: 'SvelteRender.Pkg15Components10.Hn.resume' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg15Components10.Hn.resume

/-- info: 'SvelteRender.Pkg15Components10.countP_same' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg15Components10.countP_same

/-- info: 'SvelteRender.Pkg15Components10.Hn.destroy' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg15Components10.Hn.destroy

/-- info: 'SvelteRender.Pkg15Components10.len_destroyEl' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg15Components10.len_destroyEl

/-- info: 'SvelteRender.Pkg15Components10.len_destroyL' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg15Components10.len_destroyL

/-- info: 'SvelteRender.Pkg15Components10.len_destroyU' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg15Components10.len_destroyU

/-- info: 'SvelteRender.Pkg15Components10.len_sweepL' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg15Components10.len_sweepL

/-- info: 'SvelteRender.Pkg15Components10.len_sweepU' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg15Components10.len_sweepU

/-- info: 'SvelteRender.Pkg15Components10.Hn.sweep' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg15Components10.Hn.sweep

/-- info: 'SvelteRender.Pkg15Components10.Hn.settle' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg15Components10.Hn.settle

/-- info: 'SvelteRender.Pkg15Components10.Hn.finish' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg15Components10.Hn.finish

/-- info: 'SvelteRender.Pkg15Components10.Hn.frame' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg15Components10.Hn.frame

/-- info: 'SvelteRender.Pkg15Components10.threadHn' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg15Components10.threadHn

/-- info: 'SvelteRender.Pkg15Components10.Hn.flush' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg15Components10.Hn.flush

/-- info: 'SvelteRender.Pkg15Components10.Hn.mount' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg15Components10.Hn.mount

/-- info: 'SvelteRender.Pkg15Components10.ctx_noThrow' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg15Components10.ctx_noThrow

/-- info: 'SvelteRender.Pkg15Components10.ok_next' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg15Components10.ok_next

/-- info: 'SvelteRender.Pkg15Components10.step_unmount' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg15Components10.step_unmount

/-- info: 'SvelteRender.Pkg15Components10.step_mv' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg15Components10.step_mv

/-- info: 'SvelteRender.Pkg15Components10.step_ok' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg15Components10.step_ok

/-- info: 'SvelteRender.Pkg15Components10.run_ok' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg15Components10.run_ok

/-- info: 'SvelteRender.Pkg15Components10.run_append' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg15Components10.run_append

/-- info: 'SvelteRender.Pkg15Components10.along_cons' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg15Components10.along_cons

/-- info: 'SvelteRender.Pkg15Components10.along_ind' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg15Components10.along_ind

/-- info: 'SvelteRender.Pkg15Components10.ok_disp' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg15Components10.ok_disp

/-- info: 'SvelteRender.Pkg15Components10.playing_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg15Components10.playing_iff

/-- info: 'SvelteRender.Pkg15Components10.stage_pages' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg15Components10.stage_pages

/-- info: 'SvelteRender.Pkg15Components10.stage_doc' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg15Components10.stage_doc

/-- info: 'SvelteRender.Pkg15Components10.noNew_trans' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg15Components10.noNew_trans

/-- info: 'SvelteRender.Pkg15Components10.infoOf_get' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg15Components10.infoOf_get

/-- info: 'SvelteRender.Pkg15Components10.created_none' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg15Components10.created_none

/-- info: 'SvelteRender.Pkg15Components10.created_one' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg15Components10.created_one

/-- info: 'SvelteRender.Pkg15Components10.step_binds' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg15Components10.step_binds

/-- info: 'SvelteRender.Pkg15Components10.mem_outrosOf' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg15Components10.mem_outrosOf

/-- info: 'SvelteRender.Pkg15Components10.shows_of' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg15Components10.shows_of

/-- info: 'SvelteRender.Pkg15Components10.only_step' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg15Components10.only_step

/-- info: 'SvelteRender.Pkg15Components10.only_gone' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg15Components10.only_gone

/-- info: 'SvelteRender.Pkg15Components10.dynamic_switch' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg15Components10.dynamic_switch

/-- info: 'SvelteRender.Pkg15Components10.noNew_refl' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg15Components10.noNew_refl

/-- info: 'SvelteRender.Pkg15Components10.kept_step' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg15Components10.kept_step

/-- info: 'SvelteRender.Pkg15Components10.kept_pages' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg15Components10.kept_pages

/-- info: 'SvelteRender.Pkg15Components10.kept_shows' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg15Components10.kept_shows

/-- info: 'SvelteRender.Pkg15Components10.dynamic_same' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg15Components10.dynamic_same

/-- info: 'SvelteRender.Pkg15Components10.dynamic_resume' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg15Components10.dynamic_resume

/-- info: 'SvelteRender.Pkg15Components10.root_at' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg15Components10.root_at

/-- info: 'SvelteRender.Pkg15Components10.at_root' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg15Components10.at_root

/-- info: 'SvelteRender.Pkg15Components10.all_one' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg15Components10.all_one

/-- info: 'SvelteRender.Pkg15Components10.shift_lookup' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg15Components10.shift_lookup

/-- info: 'SvelteRender.Pkg15Components10.flush_var' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg15Components10.flush_var

/-- info: 'SvelteRender.Pkg15Components10.frame_var' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg15Components10.frame_var

/-- info: 'SvelteRender.Pkg15Components10.set_var0' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg15Components10.set_var0

/-- info: 'SvelteRender.Pkg15Components10.rootOn_step' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg15Components10.rootOn_step

/-- info: 'SvelteRender.Pkg15Components10.prom_some' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg15Components10.prom_some

/-- info: 'SvelteRender.Pkg15Components10.mount_root' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg15Components10.mount_root

/-- info: 'SvelteRender.Pkg15Components10.rootOn_run' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg15Components10.rootOn_run

/-- info: 'SvelteRender.Pkg15Components10.rootOff_step' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg15Components10.rootOff_step

/-- info: 'SvelteRender.Pkg15Components10.rootOff_doc' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg15Components10.rootOff_doc

/-- info: 'SvelteRender.Pkg15Components10.unmount_outro' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg15Components10.unmount_outro

/-- info: 'SvelteRender.Pkg15Components10.unmount_none' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg15Components10.unmount_none

/-- info: 'SvelteRender.Pkg15Components10.inst_rems' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg15Components10.inst_rems

/-- info: 'SvelteRender.Pkg15Components10.instA_rems' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg15Components10.instA_rems

/-- info: 'SvelteRender.Pkg15Components10.sweep_idL' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg15Components10.sweep_idL

/-- info: 'SvelteRender.Pkg15Components10.sweep_idU' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg15Components10.sweep_idU

/-- info: 'SvelteRender.Pkg15Components10.sweep_id' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg15Components10.sweep_id

/-- info: 'SvelteRender.Pkg15Components10.mine_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg15Components10.mine_eq

/-- info: 'SvelteRender.Pkg15Components10.ite_app' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg15Components10.ite_app

/-- info: 'SvelteRender.Pkg15Components10.inst_mine' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg15Components10.inst_mine

/-- info: 'SvelteRender.Pkg15Components10.instA_mine' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg15Components10.instA_mine

/-- info: 'SvelteRender.Pkg15Components10.fin_calm' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg15Components10.fin_calm

/-- info: 'SvelteRender.Pkg15Components10.mem_introsOf' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg15Components10.mem_introsOf

/-- info: 'SvelteRender.Pkg15Components10.flat_filter' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg15Components10.flat_filter

/-- info: 'SvelteRender.Pkg15Components10.Pl.of_eq' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg15Components10.Pl.of_eq

/-- info: 'SvelteRender.Pkg15Components10.Pl.setRun' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg15Components10.Pl.setRun

/-- info: 'SvelteRender.Pkg15Components10.Pl.setMgr' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg15Components10.Pl.setMgr

/-- info: 'SvelteRender.Pkg15Components10.Pl.setRunOf' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg15Components10.Pl.setRunOf

/-- info: 'SvelteRender.Pkg15Components10.Pl.setMgrOf' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg15Components10.Pl.setMgrOf

/-- info: 'SvelteRender.Pkg15Components10.Pl.finishRun' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg15Components10.Pl.finishRun

/-- info: 'SvelteRender.Pkg15Components10.Pl.startRun' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg15Components10.Pl.startRun

/-- info: 'SvelteRender.Pkg15Components10.Pl.transitionIn' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg15Components10.Pl.transitionIn

/-- info: 'SvelteRender.Pkg15Components10.Pl.intros' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg15Components10.Pl.intros

/-- info: 'SvelteRender.Pkg15Components10.Pl.settle' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg15Components10.Pl.settle

/-- info: 'SvelteRender.Pkg15Components10.still_newMgrs' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg15Components10.still_newMgrs

/-- info: 'SvelteRender.Pkg15Components10.still_inst' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg15Components10.still_inst

/-- info: 'SvelteRender.Pkg15Components10.still_instA' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg15Components10.still_instA

/-- info: 'SvelteRender.Pkg15Components10.tOfL_sub' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg15Components10.tOfL_sub

/-- info: 'SvelteRender.Pkg15Components10.tOfU_sub' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg15Components10.tOfU_sub

/-- info: 'SvelteRender.Pkg15Components10.mount_first' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg15Components10.mount_first

/-- info: 'SvelteRender.Pkg15Components10.mount_intro' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg15Components10.mount_intro

/-- info: 'SvelteRender.Pkg15Components10.mount_no_intro' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg15Components10.mount_no_intro

/-- info: 'SvelteRender.Pkg15Components10.rec_mem' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg15Components10.rec_mem

/-- info: 'SvelteRender.Pkg15Components10.dir_man' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg15Components10.dir_man

/-- info: 'SvelteRender.Pkg15Components10.dirA_man' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg15Components10.dirA_man

/-- info: 'SvelteRender.Pkg15Components10.outros_man' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg15Components10.outros_man

/-- info: 'SvelteRender.Pkg15Components10.intros_man' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg15Components10.intros_man

/-- info: 'SvelteRender.Pkg15Components10.outros_page' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg15Components10.outros_page

/-- info: 'SvelteRender.Pkg15Components10.outros_unit' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg15Components10.outros_unit

/-- info: 'SvelteRender.Pkg15Components10.intros_page' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg15Components10.intros_page

/-- info: 'SvelteRender.Pkg15Components10.Examples.distinct' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg15Components10.Examples.distinct

/-- info: 'SvelteRender.Pkg15Components10.Examples.sameL_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg15Components10.Examples.sameL_eq

/-- info: 'SvelteRender.Pkg15Components10.Examples.sameU_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg15Components10.Examples.sameU_eq

/-- info: 'SvelteRender.Pkg15Components10.Examples.tree0' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg15Components10.Examples.tree0

/-- info: 'SvelteRender.Pkg15Components10.Examples.tree1' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg15Components10.Examples.tree1

/-- info: 'SvelteRender.Pkg15Components10.Examples.at_of' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg15Components10.Examples.at_of

/-- info: 'SvelteRender.Pkg15Components10.Examples.along_one' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg15Components10.Examples.along_one
