/-
  Annex D.1, package 07-reactivity-07 (sec-processbatch, sec-traverseeffecttree, sec-runusereffects, sec-runeagerblocks):
  axiom audit of the theorems of `Pkg07Reactivity07*.lean`. Each `#guard_msgs` fails the build if a theorem depends on
  anything beyond Lean's standard axioms (`propext`, `Classical.choice`, `Quot.sound`), for example `sorryAx`. The checks of
  `Pkg07Reactivity07Examples.lean` are imported so that they are built.
-/
import SvelteReactivity.Pkg07Reactivity07Examples
import SvelteReactivity.Pkg07Reactivity07Examples2
import SvelteReactivity.Pkg07Reactivity07Command

/-- info: 'SvelteReactivity.Pkg07Reactivity07.markUpN_eq' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity07.markUpN_eq

/-- info: 'SvelteReactivity.Pkg07Reactivity07.markUp_eq' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity07.markUp_eq

/-- info: 'SvelteReactivity.Pkg07Reactivity07.Left.prec' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity07.Left.prec

/-- info: 'SvelteReactivity.Pkg07Reactivity07.Left.app' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity07.Left.app

/-- info: 'SvelteReactivity.Pkg07Reactivity07.Left.sib' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity07.Left.sib

/-- info: 'SvelteReactivity.Pkg07Reactivity07.Prec.ext' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity07.Prec.ext

/-- info: 'SvelteReactivity.Pkg07Reactivity07.Prec.app' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity07.Prec.app

/-- info: 'SvelteReactivity.Pkg07Reactivity07.Prec.irrefl' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity07.Prec.irrefl

/-- info: 'SvelteReactivity.Pkg07Reactivity07.Prec.trans' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity07.Prec.trans

/-- info: 'SvelteReactivity.Pkg07Reactivity07.Prec.asymm' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity07.Prec.asymm

/-- info: 'SvelteReactivity.Pkg07Reactivity07.WF.kidLt' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity07.WF.kidLt

/-- info: 'SvelteReactivity.Pkg07Reactivity07.SameS.refl' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity07.SameS.refl

/-- info: 'SvelteReactivity.Pkg07Reactivity07.SameS.trans' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity07.SameS.trans

/-- info: 'SvelteReactivity.Pkg07Reactivity07.SameT.refl' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity07.SameT.refl

/-- info: 'SvelteReactivity.Pkg07Reactivity07.Lst.step' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity07.Lst.step

/-- info: 'SvelteReactivity.Pkg07Reactivity07.EGrow.refl' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity07.EGrow.refl

/-- info: 'SvelteReactivity.Pkg07Reactivity07.EGrow.of' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity07.EGrow.of

/-- info: 'SvelteReactivity.Pkg07Reactivity07.Got.commit' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity07.Got.commit

/-- info: 'SvelteReactivity.Pkg07Reactivity07.Got.idle' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity07.Got.idle

/-- info: 'SvelteReactivity.Pkg07Reactivity07.EGrow.trans' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity07.EGrow.trans

/-- info: 'SvelteReactivity.Pkg07Reactivity07.Got.mono' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity07.Got.mono

/-- info: 'SvelteReactivity.Pkg07Reactivity07.Chg.refl' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity07.Chg.refl

/-- info: 'SvelteReactivity.Pkg07Reactivity07.Chg.still' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity07.Chg.still

/-- info: 'SvelteReactivity.Pkg07Reactivity07.Chg.trans' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity07.Chg.trans

/-- info: 'SvelteReactivity.Pkg07Reactivity07.Fr.weaken' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity07.Fr.weaken

/-- info: 'SvelteReactivity.Pkg07Reactivity07.Fr.norun' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity07.Fr.norun

/-- info: 'SvelteReactivity.Pkg07Reactivity07.Listed.mono' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity07.Listed.mono

/-- info: 'SvelteReactivity.Pkg07Reactivity07.Fr.trans' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity07.Fr.trans

/-- info: 'SvelteReactivity.Pkg07Reactivity07.isSkip_congr' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity07.isSkip_congr

/-- info: 'SvelteReactivity.Pkg07Reactivity07.Soft.fr' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity07.Soft.fr

/-- info: 'SvelteReactivity.Pkg07Reactivity07.WF.congr' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity07.WF.congr

/-- info: 'SvelteReactivity.Pkg07Reactivity07.Soft.wf' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity07.Soft.wf

/-- info: 'SvelteReactivity.Pkg07Reactivity07.Soft.refl' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity07.Soft.refl

/-- info: 'SvelteReactivity.Pkg07Reactivity07.Fr.refl' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity07.Fr.refl

/-- info: 'SvelteReactivity.Pkg07Reactivity07.desc_eq' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity07.desc_eq

/-- info: 'SvelteReactivity.Pkg07Reactivity07.mem_desc' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity07.mem_desc

/-- info: 'SvelteReactivity.Pkg07Reactivity07.desc_self' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity07.desc_self

/-- info: 'SvelteReactivity.Pkg07Reactivity07.desc_ind' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity07.desc_ind

/-- info: 'SvelteReactivity.Pkg07Reactivity07.desc_le' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity07.desc_le

/-- info: 'SvelteReactivity.Pkg07Reactivity07.desc_kids' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity07.desc_kids

/-- info: 'SvelteReactivity.Pkg07Reactivity07.desc_parent' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity07.desc_parent

/-- info: 'SvelteReactivity.Pkg07Reactivity07.preorder_eq' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity07.preorder_eq

/-- info: 'SvelteReactivity.Pkg07Reactivity07.preorder_path' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity07.preorder_path

/-- info: 'SvelteReactivity.Pkg07Reactivity07.preorder_sorted' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity07.preorder_sorted

/-- info: 'SvelteReactivity.Pkg07Reactivity07.mem_preorder' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity07.mem_preorder

/-- info: 'SvelteReactivity.Pkg07Reactivity07.get_ds' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity07.get_ds

/-- info: 'SvelteReactivity.Pkg07Reactivity07.setS_ds' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity07.setS_ds

/-- info: 'SvelteReactivity.Pkg07Reactivity07.checkDeps_ds' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity07.checkDeps_ds

/-- info: 'SvelteReactivity.Pkg07Reactivity07.Go.trans' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity07.Go.trans

/-- info: 'SvelteReactivity.Pkg07Reactivity07.Go.seq' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity07.Go.seq

/-- info: 'SvelteReactivity.Pkg07Reactivity07.Go.refl' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity07.Go.refl

/-- info: 'SvelteReactivity.Pkg07Reactivity07.Soft.go' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity07.Soft.go

/-- info: 'SvelteReactivity.Pkg07Reactivity07.Fr.live' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity07.Fr.live

/-- info: 'SvelteReactivity.Pkg07Reactivity07.soft_ds' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity07.soft_ds

/-- info: 'SvelteReactivity.Pkg07Reactivity07.soft_get' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity07.soft_get

/-- info: 'SvelteReactivity.Pkg07Reactivity07.soft_els' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity07.soft_els

/-- info: 'SvelteReactivity.Pkg07Reactivity07.soft_say' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity07.soft_say

/-- info: 'SvelteReactivity.Pkg07Reactivity07.up_other' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity07.up_other

/-- info: 'SvelteReactivity.Pkg07Reactivity07.up_self' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity07.up_self

/-- info: 'SvelteReactivity.Pkg07Reactivity07.soft_up' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity07.soft_up

/-- info: 'SvelteReactivity.Pkg07Reactivity07.Soft0.trans' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity07.Soft0.trans

/-- info: 'SvelteReactivity.Pkg07Reactivity07.Soft0.ncl' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity07.Soft0.ncl

/-- info: 'SvelteReactivity.Pkg07Reactivity07.Soft.trans' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity07.Soft.trans

/-- info: 'SvelteReactivity.Pkg07Reactivity07.keys_addUn' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity07.keys_addUn

/-- info: 'SvelteReactivity.Pkg07Reactivity07.keys_addAll' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity07.keys_addAll

/-- info: 'SvelteReactivity.Pkg07Reactivity07.addUn_ne' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity07.addUn_ne

/-- info: 'SvelteReactivity.Pkg07Reactivity07.addAll_ne' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity07.addAll_ne

/-- info: 'SvelteReactivity.Pkg07Reactivity07.markOf_ne' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity07.markOf_ne

/-- info: 'SvelteReactivity.Pkg07Reactivity07.setSt_effs' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity07.setSt_effs

/-- info: 'SvelteReactivity.Pkg07Reactivity07.soft0_setSt' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity07.soft0_setSt

/-- info: 'SvelteReactivity.Pkg07Reactivity07.setSt_kind' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity07.setSt_kind

/-- info: 'SvelteReactivity.Pkg07Reactivity07.mem_marked' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity07.mem_marked

/-- info: 'SvelteReactivity.Pkg07Reactivity07.marked_kind' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity07.marked_kind

/-- info: 'SvelteReactivity.Pkg07Reactivity07.soft0_mark' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity07.soft0_mark

/-- info: 'SvelteReactivity.Pkg07Reactivity07.mark_got' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity07.mark_got

/-- info: 'SvelteReactivity.Pkg07Reactivity07.vi_write' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity07.vi_write

/-- info: 'SvelteReactivity.Pkg07Reactivity07.write_eq' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity07.write_eq

/-- info: 'SvelteReactivity.Pkg07Reactivity07.mark_ds' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity07.mark_ds

/-- info: 'SvelteReactivity.Pkg07Reactivity07.setS_sver' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity07.setS_sver

/-- info: 'SvelteReactivity.Pkg07Reactivity07.setS_sval' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity07.setS_sval

/-- info: 'SvelteReactivity.Pkg07Reactivity07.soft_write' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity07.soft_write

/-- info: 'SvelteReactivity.Pkg07Reactivity07.soft_schedSelf' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity07.soft_schedSelf

/-- info: 'SvelteReactivity.Pkg07Reactivity07.begin_self' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity07.begin_self

/-- info: 'SvelteReactivity.Pkg07Reactivity07.begin_other' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity07.begin_other

/-- info: 'SvelteReactivity.Pkg07Reactivity07.soft_begin' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity07.soft_begin

/-- info: 'SvelteReactivity.Pkg07Reactivity07.soft_weaken' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity07.soft_weaken

/-- info: 'SvelteReactivity.Pkg07Reactivity07.soft_selfInval' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity07.soft_selfInval

/-- info: 'SvelteReactivity.Pkg07Reactivity07.soft_recheck' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity07.soft_recheck

/-- info: 'SvelteReactivity.Pkg07Reactivity07.soft_finish' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity07.soft_finish

/-- info: 'SvelteReactivity.Pkg07Reactivity07.mem_insKid' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity07.mem_insKid

/-- info: 'SvelteReactivity.Pkg07Reactivity07.sorted_insKid' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity07.sorted_insKid

/-- info: 'SvelteReactivity.Pkg07Reactivity07.create_new' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity07.create_new

/-- info: 'SvelteReactivity.Pkg07Reactivity07.create_par' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity07.create_par

/-- info: 'SvelteReactivity.Pkg07Reactivity07.create_old' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity07.create_old

/-- info: 'SvelteReactivity.Pkg07Reactivity07.create_sameS' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity07.create_sameS

/-- info: 'SvelteReactivity.Pkg07Reactivity07.create_dead' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity07.create_dead

/-- info: 'SvelteReactivity.Pkg07Reactivity07.create_wf' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity07.create_wf

/-- info: 'SvelteReactivity.Pkg07Reactivity07.new_fr' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity07.new_fr

/-- info: 'SvelteReactivity.Pkg07Reactivity07.drop_go' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity07.drop_go

/-- info: 'SvelteReactivity.Pkg07Reactivity07.tdLog_say' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity07.tdLog_say

/-- info: 'SvelteReactivity.Pkg07Reactivity07.applySel_go' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity07.applySel_go

/-- info: 'SvelteReactivity.Pkg07Reactivity07.acts_go' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity07.acts_go

/-- info: 'SvelteReactivity.Pkg07Reactivity07.soft_revalid' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity07.soft_revalid

/-- info: 'SvelteReactivity.Pkg07Reactivity07.Go.live' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity07.Go.live

/-- info: 'SvelteReactivity.Pkg07Reactivity07.select_go' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity07.select_go

/-- info: 'SvelteReactivity.Pkg07Reactivity07.create_live' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity07.create_live

/-- info: 'SvelteReactivity.Pkg07Reactivity07.start_go' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity07.start_go

/-- info: 'SvelteReactivity.Pkg07Reactivity07.child_go' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity07.child_go

/-- info: 'SvelteReactivity.Pkg07Reactivity07.enlist_go' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity07.enlist_go

/-- info: 'SvelteReactivity.Pkg07Reactivity07.cnt_new' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity07.cnt_new

/-- info: 'SvelteReactivity.Pkg07Reactivity07.hasKey_false' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity07.hasKey_false

/-- info: 'SvelteReactivity.Pkg07Reactivity07.exec_pick' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity07.exec_pick

/-- info: 'SvelteReactivity.Pkg07Reactivity07.exec_spawn' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity07.exec_spawn

/-- info: 'SvelteReactivity.Pkg07Reactivity07.picks_go' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity07.picks_go

/-- info: 'SvelteReactivity.Pkg07Reactivity07.exec_go' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity07.exec_go

/-- info: 'SvelteReactivity.Pkg07Reactivity07.rerun_eq' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity07.rerun_eq

/-- info: 'SvelteReactivity.Pkg07Reactivity07.prep_go' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity07.prep_go

/-- info: 'SvelteReactivity.Pkg07Reactivity07.rerun_go' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity07.rerun_go

/-- info: 'SvelteReactivity.Pkg07Reactivity07.isDirty_soft' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity07.isDirty_soft

/-- info: 'SvelteReactivity.Pkg07Reactivity07.Anc.trans' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity07.Anc.trans

/-- info: 'SvelteReactivity.Pkg07Reactivity07.Anc.total' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity07.Anc.total

/-- info: 'SvelteReactivity.Pkg07Reactivity07.Anc.child' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity07.Anc.child

/-- info: 'SvelteReactivity.Pkg07Reactivity07.Anc.le' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity07.Anc.le

/-- info: 'SvelteReactivity.Pkg07Reactivity07.Anc.live' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity07.Anc.live

/-- info: 'SvelteReactivity.Pkg07Reactivity07.Anc.path' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity07.Anc.path

/-- info: 'SvelteReactivity.Pkg07Reactivity07.Anc.prec' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity07.Anc.prec

/-- info: 'SvelteReactivity.Pkg07Reactivity07.Anc.congr' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity07.Anc.congr

/-- info: 'SvelteReactivity.Pkg07Reactivity07.Anc.root' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity07.Anc.root

/-- info: 'SvelteReactivity.Pkg07Reactivity07.mem_ancs' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity07.mem_ancs

/-- info: 'SvelteReactivity.Pkg07Reactivity07.skipped_iff' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity07.skipped_iff

/-- info: 'SvelteReactivity.Pkg07Reactivity07.isSkip_kind' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity07.isSkip_kind

/-- info: 'SvelteReactivity.Pkg07Reactivity07.isSkip_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity07.isSkip_iff

/-- info: 'SvelteReactivity.Pkg07Reactivity07.Chain.trans' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity07.Chain.trans

/-- info: 'SvelteReactivity.Pkg07Reactivity07.Chain.sub' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity07.Chain.sub

/-- info: 'SvelteReactivity.Pkg07Reactivity07.Go.weaken' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity07.Go.weaken

/-- info: 'SvelteReactivity.Pkg07Reactivity07.isDirty_same' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity07.isDirty_same

/-- info: 'SvelteReactivity.Pkg07Reactivity07.tstep_vis' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity07.tstep_vis

/-- info: 'SvelteReactivity.Pkg07Reactivity07.Chain.keep' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity07.Chain.keep

/-- info: 'SvelteReactivity.Pkg07Reactivity07.live_mono' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity07.live_mono

/-- info: 'SvelteReactivity.Pkg07Reactivity07.Vis.rch' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity07.Vis.rch

/-- info: 'SvelteReactivity.Pkg07Reactivity07.Left.irrefl' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity07.Left.irrefl

/-- info: 'SvelteReactivity.Pkg07Reactivity07.Left.nil' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity07.Left.nil

/-- info: 'SvelteReactivity.Pkg07Reactivity07.Left.nil'' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity07.Left.nil'

/-- info: 'SvelteReactivity.Pkg07Reactivity07.Left.asymm' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity07.Left.asymm

/-- info: 'SvelteReactivity.Pkg07Reactivity07.Left.cancel' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity07.Left.cancel

/-- info: 'SvelteReactivity.Pkg07Reactivity07.Vis.ti' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity07.Vis.ti

/-- info: 'SvelteReactivity.Pkg07Reactivity07.trace_cons' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity07.trace_cons

/-- info: 'SvelteReactivity.Pkg07Reactivity07.trav_cons' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity07.trav_cons

/-- info: 'SvelteReactivity.Pkg07Reactivity07.trav_ind' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity07.trav_ind

/-- info: 'SvelteReactivity.Pkg07Reactivity07.trace_stat' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity07.trace_stat

/-- info: 'SvelteReactivity.Pkg07Reactivity07.trav_go' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity07.trav_go

/-- info: 'SvelteReactivity.Pkg07Reactivity07.trace_after' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity07.trace_after

/-- info: 'SvelteReactivity.Pkg07Reactivity07.trace_order' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity07.trace_order

/-- info: 'SvelteReactivity.Pkg07Reactivity07.trav_rch' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity07.trav_rch

/-- info: 'SvelteReactivity.Pkg07Reactivity07.trace_anc' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity07.trace_anc

/-- info: 'SvelteReactivity.Pkg07Reactivity07.trace_clean' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity07.trace_clean

/-- info: 'SvelteReactivity.Pkg07Reactivity07.key_inj' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity07.key_inj

/-- info: 'SvelteReactivity.Pkg07Reactivity07.TI.later' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity07.TI.later

/-- info: 'SvelteReactivity.Pkg07Reactivity07.Mk.refl' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity07.Mk.refl

/-- info: 'SvelteReactivity.Pkg07Reactivity07.Mk.trans' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity07.Mk.trans

/-- info: 'SvelteReactivity.Pkg07Reactivity07.Mk.next' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity07.Mk.next

/-- info: 'SvelteReactivity.Pkg07Reactivity07.Mk.wf' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity07.Mk.wf

/-- info: 'SvelteReactivity.Pkg07Reactivity07.Mk.live' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity07.Mk.live

/-- info: 'SvelteReactivity.Pkg07Reactivity07.Mk.anc' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity07.Mk.anc

/-- info: 'SvelteReactivity.Pkg07Reactivity07.Mk.skip' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity07.Mk.skip

/-- info: 'SvelteReactivity.Pkg07Reactivity07.Mk.nc' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity07.Mk.nc

/-- info: 'SvelteReactivity.Pkg07Reactivity07.Mk.chain' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity07.Mk.chain

/-- info: 'SvelteReactivity.Pkg07Reactivity07.Mk.hid' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity07.Mk.hid

/-- info: 'SvelteReactivity.Pkg07Reactivity07.markUp_spec' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity07.markUp_spec

/-- info: 'SvelteReactivity.Pkg07Reactivity07.Anc.of' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity07.Anc.of

/-- info: 'SvelteReactivity.Pkg07Reactivity07.Hid.of' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity07.Hid.of

/-- info: 'SvelteReactivity.Pkg07Reactivity07.Jh.of' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity07.Jh.of

/-- info: 'SvelteReactivity.Pkg07Reactivity07.markUp_jn' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity07.markUp_jn

/-- info: 'SvelteReactivity.Pkg07Reactivity07.resolve_fold' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity07.resolve_fold

/-- info: 'SvelteReactivity.Pkg07Reactivity07.ti_root' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity07.ti_root

/-- info: 'SvelteReactivity.Pkg07Reactivity07.resolve_spec' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity07.resolve_spec

/-- info: 'SvelteReactivity.Pkg07Reactivity07.resolve_mk' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity07.resolve_mk

/-- info: 'SvelteReactivity.Pkg07Reactivity07.rtrav_go' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity07.rtrav_go

/-- info: 'SvelteReactivity.Pkg07Reactivity07.resolve_eq' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity07.resolve_eq

/-- info: 'SvelteReactivity.Pkg07Reactivity07.rtrav_jh' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity07.rtrav_jh

/-- info: 'SvelteReactivity.Pkg07Reactivity07.round_eq' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity07.round_eq

/-- info: 'SvelteReactivity.Pkg07Reactivity07.round_rj' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity07.round_rj

/-- info: 'SvelteReactivity.Pkg07Reactivity07.round_stuck' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity07.round_stuck

/-- info: 'SvelteReactivity.Pkg07Reactivity07.round_ri' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity07.round_ri

/-- info: 'SvelteReactivity.Pkg07Reactivity07.rounds_stuck' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity07.rounds_stuck

/-- info: 'SvelteReactivity.Pkg07Reactivity07.rounds_ind' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity07.rounds_ind

/-- info: 'SvelteReactivity.Pkg07Reactivity07.round_visit' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity07.round_visit

/-- info: 'SvelteReactivity.Pkg07Reactivity07.ov_go' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity07.ov_go

/-- info: 'SvelteReactivity.Pkg07Reactivity07.applySel_status' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity07.applySel_status

/-- info: 'SvelteReactivity.Pkg07Reactivity07.applySel_dead' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity07.applySel_dead

/-- info: 'SvelteReactivity.Pkg07Reactivity07.applyAct_status' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity07.applyAct_status

/-- info: 'SvelteReactivity.Pkg07Reactivity07.applyAct_go' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity07.applyAct_go

/-- info: 'SvelteReactivity.Pkg07Reactivity07.applyAct_dead' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity07.applyAct_dead

/-- info: 'SvelteReactivity.Pkg07Reactivity07.acts_foldl' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity07.acts_foldl

/-- info: 'SvelteReactivity.Pkg07Reactivity07.closeB_keys' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity07.closeB_keys

/-- info: 'SvelteReactivity.Pkg07Reactivity07.commitB_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity07.commitB_spec

/-- info: 'SvelteReactivity.Pkg07Reactivity07.nz_eag' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity07.nz_eag

/-- info: 'SvelteReactivity.Pkg07Reactivity07.WF.nzE' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity07.WF.nzE

/-- info: 'SvelteReactivity.Pkg07Reactivity07.WF.ofnz' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity07.WF.ofnz

/-- info: 'SvelteReactivity.Pkg07Reactivity07.Got.nzE' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity07.Got.nzE

/-- info: 'SvelteReactivity.Pkg07Reactivity07.Go.nzE' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity07.Go.nzE

/-- info: 'SvelteReactivity.Pkg07Reactivity07.Go.useq' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity07.Go.useq

/-- info: 'SvelteReactivity.Pkg07Reactivity07.Ebk.grow' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity07.Ebk.grow

/-- info: 'SvelteReactivity.Pkg07Reactivity07.eagerRun_go' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity07.eagerRun_go

/-- info: 'SvelteReactivity.Pkg07Reactivity07.mem_cturns' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity07.mem_cturns

/-- info: 'SvelteReactivity.Pkg07Reactivity07.chain_go' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity07.chain_go

/-- info: 'SvelteReactivity.Pkg07Reactivity07.estep_go' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity07.estep_go

/-- info: 'SvelteReactivity.Pkg07Reactivity07.eagerLoop_go' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity07.eagerLoop_go

/-- info: 'SvelteReactivity.Pkg07Reactivity07.userVisit_run' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity07.userVisit_run

/-- info: 'SvelteReactivity.Pkg07Reactivity07.userVisit_go' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity07.userVisit_go

/-- info: 'SvelteReactivity.Pkg07Reactivity07.users_go' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity07.users_go

/-- info: 'SvelteReactivity.Pkg07Reactivity07.uturns_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity07.uturns_spec

/-- info: 'SvelteReactivity.Pkg07Reactivity07.UI.pi' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity07.UI.pi

/-- info: 'SvelteReactivity.Pkg07Reactivity07.openB_status' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity07.openB_status

/-- info: 'SvelteReactivity.Pkg07Reactivity07.openB_same' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity07.openB_same

/-- info: 'SvelteReactivity.Pkg07Reactivity07.openB_un' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity07.openB_un

/-- info: 'SvelteReactivity.Pkg07Reactivity07.openB_rj' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity07.openB_rj

/-- info: 'SvelteReactivity.Pkg07Reactivity07.rounds_rj' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity07.rounds_rj

/-- info: 'SvelteReactivity.Pkg07Reactivity07.process_eq' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity07.process_eq

/-- info: 'SvelteReactivity.Pkg07Reactivity07.pruneV_pi' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity07.pruneV_pi

/-- info: 'SvelteReactivity.Pkg07Reactivity07.process_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity07.process_spec

/-- info: 'SvelteReactivity.Pkg07Reactivity07.Go.pi' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity07.Go.pi

/-- info: 'SvelteReactivity.Pkg07Reactivity07.mount_eq' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity07.mount_eq

/-- info: 'SvelteReactivity.Pkg07Reactivity07.mount_go' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity07.mount_go

/-- info: 'SvelteReactivity.Pkg07Reactivity07.mount_pi' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity07.mount_pi

/-- info: 'SvelteReactivity.Pkg07Reactivity07.batches_pi' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity07.batches_pi

/-- info: 'SvelteReactivity.Pkg07Reactivity07.flush_pi' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity07.flush_pi

/-- info: 'SvelteReactivity.Pkg07Reactivity07.reach_pi' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity07.reach_pi

/-- info: 'SvelteReactivity.Pkg07Reactivity07.batch_pi' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity07.batch_pi

/-- info: 'SvelteReactivity.Pkg07Reactivity07.Dk.mono' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity07.Dk.mono

/-- info: 'SvelteReactivity.Pkg07Reactivity07.Dk.nil' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity07.Dk.nil

/-- info: 'SvelteReactivity.Pkg07Reactivity07.DK.of' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity07.DK.of

/-- info: 'SvelteReactivity.Pkg07Reactivity07.mark_deps' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity07.mark_deps

/-- info: 'SvelteReactivity.Pkg07Reactivity07.write_dk' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity07.write_dk

/-- info: 'SvelteReactivity.Pkg07Reactivity07.schedSelf_deps' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity07.schedSelf_deps

/-- info: 'SvelteReactivity.Pkg07Reactivity07.finish_deps' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity07.finish_deps

/-- info: 'SvelteReactivity.Pkg07Reactivity07.finish_ds' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity07.finish_ds

/-- info: 'SvelteReactivity.Pkg07Reactivity07.finish_dk' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity07.finish_dk

/-- info: 'SvelteReactivity.Pkg07Reactivity07.applySel_deps' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity07.applySel_deps

/-- info: 'SvelteReactivity.Pkg07Reactivity07.select_same' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity07.select_same

/-- info: 'SvelteReactivity.Pkg07Reactivity07.create_dk' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity07.create_dk

/-- info: 'SvelteReactivity.Pkg07Reactivity07.begin_dk' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity07.begin_dk

/-- info: 'SvelteReactivity.Pkg07Reactivity07.exec_dk' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity07.exec_dk

/-- info: 'SvelteReactivity.Pkg07Reactivity07.prep_dk' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity07.prep_dk

/-- info: 'SvelteReactivity.Pkg07Reactivity07.rerun_dk' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity07.rerun_dk

/-- info: 'SvelteReactivity.Pkg07Reactivity07.isDirty_deps' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity07.isDirty_deps

/-- info: 'SvelteReactivity.Pkg07Reactivity07.isDirty_dk' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity07.isDirty_dk

/-- info: 'SvelteReactivity.Pkg07Reactivity07.isDirty_stale' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity07.isDirty_stale

/-- info: 'SvelteReactivity.Pkg07Reactivity07.tstep_dk' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity07.tstep_dk

/-- info: 'SvelteReactivity.Pkg07Reactivity07.trav_dk' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity07.trav_dk

/-- info: 'SvelteReactivity.Pkg07Reactivity07.round_dk' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity07.round_dk

/-- info: 'SvelteReactivity.Pkg07Reactivity07.rounds_dk' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity07.rounds_dk

/-- info: 'SvelteReactivity.Pkg07Reactivity07.commitB_dk' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity07.commitB_dk

/-- info: 'SvelteReactivity.Pkg07Reactivity07.eagerRun_dk' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity07.eagerRun_dk

/-- info: 'SvelteReactivity.Pkg07Reactivity07.chain_dk' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity07.chain_dk

/-- info: 'SvelteReactivity.Pkg07Reactivity07.estep_dk' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity07.estep_dk

/-- info: 'SvelteReactivity.Pkg07Reactivity07.eagerLoop_dk' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity07.eagerLoop_dk

/-- info: 'SvelteReactivity.Pkg07Reactivity07.urun_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity07.urun_spec

/-- info: 'SvelteReactivity.Pkg07Reactivity07.userVisit_dk' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity07.userVisit_dk

/-- info: 'SvelteReactivity.Pkg07Reactivity07.users_dk' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity07.users_dk

/-- info: 'SvelteReactivity.Pkg07Reactivity07.process_dk' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity07.process_dk

/-- info: 'SvelteReactivity.Pkg07Reactivity07.batches_dk' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity07.batches_dk

/-- info: 'SvelteReactivity.Pkg07Reactivity07.reach_dk' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity07.reach_dk

/-- info: 'SvelteReactivity.Pkg07Reactivity07.batch_dk' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity07.batch_dk

/-- info: 'SvelteReactivity.Pkg07Reactivity07.NewU.nil' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity07.NewU.nil

/-- info: 'SvelteReactivity.Pkg07Reactivity07.NewU.weaken' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity07.NewU.weaken

/-- info: 'SvelteReactivity.Pkg07Reactivity07.NewU.down' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity07.NewU.down

/-- info: 'SvelteReactivity.Pkg07Reactivity07.NewU.trans' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity07.NewU.trans

/-- info: 'SvelteReactivity.Pkg07Reactivity07.NewU.pre' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity07.NewU.pre

/-- info: 'SvelteReactivity.Pkg07Reactivity07.NewU.post' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity07.NewU.post

/-- info: 'SvelteReactivity.Pkg07Reactivity07.finish_coll' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity07.finish_coll

/-- info: 'SvelteReactivity.Pkg07Reactivity07.write_coll' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity07.write_coll

/-- info: 'SvelteReactivity.Pkg07Reactivity07.select_coll' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity07.select_coll

/-- info: 'SvelteReactivity.Pkg07Reactivity07.sortKeys_sorted' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity07.sortKeys_sorted

/-- info: 'SvelteReactivity.Pkg07Reactivity07.exec_coll' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity07.exec_coll

/-- info: 'SvelteReactivity.Pkg07Reactivity07.prep_same' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity07.prep_same

/-- info: 'SvelteReactivity.Pkg07Reactivity07.rerun_coll' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity07.rerun_coll

/-- info: 'SvelteReactivity.Pkg07Reactivity07.rerun_drops' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity07.rerun_drops

/-- info: 'SvelteReactivity.Pkg07Reactivity07.trace_fwd' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity07.trace_fwd

/-- info: 'SvelteReactivity.Pkg07Reactivity07.Fr.new_anc' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity07.Fr.new_anc

/-- info: 'SvelteReactivity.Pkg07Reactivity07.trace_side' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity07.trace_side

/-- info: 'SvelteReactivity.Pkg07Reactivity07.trav_coll' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity07.trav_coll

/-- info: 'SvelteReactivity.Pkg07Reactivity07.finish_els' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity07.finish_els

/-- info: 'SvelteReactivity.Pkg07Reactivity07.write_els' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity07.write_els

/-- info: 'SvelteReactivity.Pkg07Reactivity07.select_els' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity07.select_els

/-- info: 'SvelteReactivity.Pkg07Reactivity07.enlist_els' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity07.enlist_els

/-- info: 'SvelteReactivity.Pkg07Reactivity07.prep_els' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity07.prep_els

/-- info: 'SvelteReactivity.Pkg07Reactivity07.txt_of' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity07.txt_of

/-- info: 'SvelteReactivity.Pkg07Reactivity07.exec_txt' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity07.exec_txt

/-- info: 'SvelteReactivity.Pkg07Reactivity07.rerun_txt' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity07.rerun_txt

/-- info: 'SvelteReactivity.Pkg07Reactivity07.trace_txt' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity07.trace_txt

/-- info: 'SvelteReactivity.Pkg07Reactivity07.BLT.of' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity07.BLT.of

/-- info: 'SvelteReactivity.Pkg07Reactivity07.effOps_append' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity07.effOps_append

/-- info: 'SvelteReactivity.Pkg07Reactivity07.Rest.of' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity07.Rest.of

/-- info: 'SvelteReactivity.Pkg07Reactivity07.Rest.vac' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity07.Rest.vac

/-- info: 'SvelteReactivity.Pkg07Reactivity07.create_blt' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity07.create_blt

/-- info: 'SvelteReactivity.Pkg07Reactivity07.exec_blt' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity07.exec_blt

/-- info: 'SvelteReactivity.Pkg07Reactivity07.rerun_blt' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity07.rerun_blt

/-- info: 'SvelteReactivity.Pkg07Reactivity07.isDirty_blt' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity07.isDirty_blt

/-- info: 'SvelteReactivity.Pkg07Reactivity07.trav_blt' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity07.trav_blt

/-- info: 'SvelteReactivity.Pkg07Reactivity07.round_blt' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity07.round_blt

/-- info: 'SvelteReactivity.Pkg07Reactivity07.rounds_blt' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity07.rounds_blt

/-- info: 'SvelteReactivity.Pkg07Reactivity07.acts_next' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity07.acts_next

/-- info: 'SvelteReactivity.Pkg07Reactivity07.eagerRun_blt' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity07.eagerRun_blt

/-- info: 'SvelteReactivity.Pkg07Reactivity07.chain_blt' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity07.chain_blt

/-- info: 'SvelteReactivity.Pkg07Reactivity07.estep_blt' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity07.estep_blt

/-- info: 'SvelteReactivity.Pkg07Reactivity07.eagerLoop_blt' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity07.eagerLoop_blt

/-- info: 'SvelteReactivity.Pkg07Reactivity07.userVisit_blt' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity07.userVisit_blt

/-- info: 'SvelteReactivity.Pkg07Reactivity07.users_blt' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity07.users_blt

/-- info: 'SvelteReactivity.Pkg07Reactivity07.process_blt' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity07.process_blt

/-- info: 'SvelteReactivity.Pkg07Reactivity07.batches_blt' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity07.batches_blt

/-- info: 'SvelteReactivity.Pkg07Reactivity07.reach_blt' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity07.reach_blt

/-- info: 'SvelteReactivity.Pkg07Reactivity07.batch_blt' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity07.batch_blt

/-- info: 'SvelteReactivity.Pkg07Reactivity07.NR.refl' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity07.NR.refl

/-- info: 'SvelteReactivity.Pkg07Reactivity07.NR.trans' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity07.NR.trans

/-- info: 'SvelteReactivity.Pkg07Reactivity07.NR.of' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity07.NR.of

/-- info: 'SvelteReactivity.Pkg07Reactivity07.NR.not' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity07.NR.not

/-- info: 'SvelteReactivity.Pkg07Reactivity07.Fr.nr' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity07.Fr.nr

/-- info: 'SvelteReactivity.Pkg07Reactivity07.prep_log' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity07.prep_log

/-- info: 'SvelteReactivity.Pkg07Reactivity07.rerun_log' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity07.rerun_log

/-- info: 'SvelteReactivity.Pkg07Reactivity07.tstep_snd' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity07.tstep_snd

/-- info: 'SvelteReactivity.Pkg07Reactivity07.vlog_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity07.vlog_eq

/-- info: 'SvelteReactivity.Pkg07Reactivity07.vlog_run' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity07.vlog_run

/-- info: 'SvelteReactivity.Pkg07Reactivity07.trace_log' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity07.trace_log

/-- info: 'SvelteReactivity.Pkg07Reactivity07.Stl.fr' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity07.Stl.fr

/-- info: 'SvelteReactivity.Pkg07Reactivity07.Stl.of' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity07.Stl.of

/-- info: 'SvelteReactivity.Pkg07Reactivity07.Wt.fr' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity07.Wt.fr

/-- info: 'SvelteReactivity.Pkg07Reactivity07.Wt.of' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity07.Wt.of

/-- info: 'SvelteReactivity.Pkg07Reactivity07.Wt.dirty' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity07.Wt.dirty

/-- info: 'SvelteReactivity.Pkg07Reactivity07.Wt.resolve' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity07.Wt.resolve

/-- info: 'SvelteReactivity.Pkg07Reactivity07.trace_split' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity07.trace_split

/-- info: 'SvelteReactivity.Pkg07Reactivity07.trace_at' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity07.trace_at

/-- info: 'SvelteReactivity.Pkg07Reactivity07.visit_wt' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity07.visit_wt

/-- info: 'SvelteReactivity.Pkg07Reactivity07.round_effs' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity07.round_effs

/-- info: 'SvelteReactivity.Pkg07Reactivity07.round_wt' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity07.round_wt

/-- info: 'SvelteReactivity.Pkg07Reactivity07.round_next' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity07.round_next

/-- info: 'SvelteReactivity.Pkg07Reactivity07.rounds_next' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity07.rounds_next

/-- info: 'SvelteReactivity.Pkg07Reactivity07.rounds_cont' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity07.rounds_cont

/-- info: 'SvelteReactivity.Pkg07Reactivity07.rounds_visit' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity07.rounds_visit

/-- info: 'SvelteReactivity.Pkg07Reactivity07.rounds_user' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity07.rounds_user

/-- info: 'SvelteReactivity.Pkg07Reactivity07.openB_wt' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity07.openB_wt

/-- info: 'SvelteReactivity.Pkg07Reactivity07.commit_dead' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity07.commit_dead

/-- info: 'SvelteReactivity.Pkg07Reactivity07.due_visit' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity07.due_visit

/-- info: 'SvelteReactivity.Pkg07Reactivity07.commitB_deps' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity07.commitB_deps

/-- info: 'SvelteReactivity.Pkg07Reactivity07.uturn_at' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity07.uturn_at

/-- info: 'SvelteReactivity.Pkg07Reactivity07.mem_uturns' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity07.mem_uturns

/-- info: 'SvelteReactivity.Pkg07Reactivity07.first_split' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity07.first_split

/-- info: 'SvelteReactivity.Pkg07Reactivity07.turn_of' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity07.turn_of

/-- info: 'SvelteReactivity.Pkg07Reactivity07.due_user_any' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity07.due_user_any

/-- info: 'SvelteReactivity.Pkg07Reactivity07.due_user' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity07.due_user

/-- info: 'SvelteReactivity.Pkg07Reactivity07.Fr.got' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity07.Fr.got

/-- info: 'SvelteReactivity.Pkg07Reactivity07.write_reaches' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity07.write_reaches

/-- info: 'SvelteReactivity.Pkg07Reactivity07.uvisit_log' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity07.uvisit_log

/-- info: 'SvelteReactivity.Pkg07Reactivity07.trace_fin' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity07.trace_fin

/-- info: 'SvelteReactivity.Pkg07Reactivity07.round_same' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity07.round_same

/-- info: 'SvelteReactivity.Pkg07Reactivity07.rounds_same' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity07.rounds_same

/-- info: 'SvelteReactivity.Pkg07Reactivity07.starts_same' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity07.starts_same

/-- info: 'SvelteReactivity.Pkg07Reactivity07.trace_nodup' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity07.trace_nodup

/-- info: 'SvelteReactivity.Pkg07Reactivity07.split_unique' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity07.split_unique

/-- info: 'SvelteReactivity.Pkg07Reactivity07.visited_not_again' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity07.visited_not_again

/-- info: 'SvelteReactivity.Pkg07Reactivity07.rounds_log' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity07.rounds_log

/-- info: 'SvelteReactivity.Pkg07Reactivity07.starts_rj' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity07.starts_rj

/-- info: 'SvelteReactivity.Pkg07Reactivity07.uturns_log' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity07.uturns_log

/-- info: 'SvelteReactivity.Pkg07Reactivity07.applyAct_log' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity07.applyAct_log

/-- info: 'SvelteReactivity.Pkg07Reactivity07.commitB_log' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity07.commitB_log

/-- info: 'SvelteReactivity.Pkg07Reactivity07.rounds_last' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity07.rounds_last

/-- info: 'SvelteReactivity.Pkg07Reactivity07.traversal_order' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity07.traversal_order

/-- info: 'SvelteReactivity.Pkg07Reactivity07.user_order' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity07.user_order

/-- info: 'SvelteReactivity.Pkg07Reactivity07.batch_log' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity07.batch_log

/-- info: 'SvelteReactivity.Pkg07Reactivity07.ancestors_first' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity07.ancestors_first

/-- info: 'SvelteReactivity.Pkg07Reactivity07.check_stops' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity07.check_stops

/-- info: 'SvelteReactivity.Pkg07Reactivity07.markUp_only' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity07.markUp_only

/-- info: 'SvelteReactivity.Pkg07Reactivity07.resolve_only' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity07.resolve_only

/-- info: 'SvelteReactivity.Pkg07Reactivity07.skips_clean' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity07.skips_clean

/-- info: 'SvelteReactivity.Pkg07Reactivity07.hit_spec' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity07.hit_spec

/-- info: 'SvelteReactivity.Pkg07Reactivity07.visit_inv' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity07.visit_inv

/-- info: 'SvelteReactivity.Pkg07Reactivity07.invalidated_same_traversal' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity07.invalidated_same_traversal

/-- info: 'SvelteReactivity.Pkg07Reactivity07.later_same_traversal' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity07.later_same_traversal

/-- info: 'SvelteReactivity.Pkg07Reactivity07.upds_due' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity07.upds_due

/-- info: 'SvelteReactivity.Pkg07Reactivity07.invalidated_next_batch' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity07.invalidated_next_batch

/-- info: 'SvelteReactivity.Pkg07Reactivity07.visited_next_batch' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity07.visited_next_batch

/-- info: 'SvelteReactivity.Pkg07Reactivity07.clean_stays' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity07.clean_stays

/-- info: 'SvelteReactivity.Pkg07Reactivity07.reached_by_user' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity07.reached_by_user

/-- info: 'SvelteReactivity.Pkg07Reactivity07.invalidated_by_user' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity07.invalidated_by_user

/-- info: 'SvelteReactivity.Pkg07Reactivity07.nested_user' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity07.nested_user

/-- info: 'SvelteReactivity.Pkg07Reactivity07.created_user' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity07.created_user

/-- info: 'SvelteReactivity.Pkg07Reactivity07.mounted_user' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity07.mounted_user

/-- info: 'SvelteReactivity.Pkg07Reactivity07.waits_write' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity07.waits_write

/-- info: 'SvelteReactivity.Pkg07Reactivity07.user_sees_dom' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity07.user_sees_dom

/-- info: 'SvelteReactivity.Pkg07Reactivity07.pre_at_creation' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity07.pre_at_creation

/-- info: 'SvelteReactivity.Pkg07Reactivity07.UFn.quiet' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity07.UFn.quiet

/-- info: 'SvelteReactivity.Pkg07Reactivity07.UFn.els' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity07.UFn.els

/-- info: 'SvelteReactivity.Pkg07Reactivity07.component_pres' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity07.component_pres

/-- info: 'SvelteReactivity.Pkg07Reactivity07.sib_prec' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity07.sib_prec

/-- info: 'SvelteReactivity.Pkg07Reactivity07.effOps_script' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity07.effOps_script

/-- info: 'SvelteReactivity.Pkg07Reactivity07.effOps_els' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity07.effOps_els

/-- info: 'SvelteReactivity.Pkg07Reactivity07.effOps_comp' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity07.effOps_comp

/-- info: 'SvelteReactivity.Pkg07Reactivity07.visit_blt' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity07.visit_blt

/-- info: 'SvelteReactivity.Pkg07Reactivity07.pre_sees_old' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity07.pre_sees_old

/-- info: 'SvelteReactivity.Pkg07Reactivity07.look_txt' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity07.look_txt

/-- info: 'SvelteReactivity.Pkg07Reactivity07.children_first' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity07.children_first

/-- info: 'SvelteReactivity.Pkg07Reactivity07.RK.refl' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity07.RK.refl

/-- info: 'SvelteReactivity.Pkg07Reactivity07.RK.trans' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity07.RK.trans

/-- info: 'SvelteReactivity.Pkg07Reactivity07.RK.ra' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity07.RK.ra

/-- info: 'SvelteReactivity.Pkg07Reactivity07.RK.of' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity07.RK.of

/-- info: 'SvelteReactivity.Pkg07Reactivity07.mark_ran' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity07.mark_ran

/-- info: 'SvelteReactivity.Pkg07Reactivity07.write_ran' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity07.write_ran

/-- info: 'SvelteReactivity.Pkg07Reactivity07.finish_ran' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity07.finish_ran

/-- info: 'SvelteReactivity.Pkg07Reactivity07.finish_rk' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity07.finish_rk

/-- info: 'SvelteReactivity.Pkg07Reactivity07.applySel_ran' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity07.applySel_ran

/-- info: 'SvelteReactivity.Pkg07Reactivity07.revalid_effs' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity07.revalid_effs

/-- info: 'SvelteReactivity.Pkg07Reactivity07.select_rk' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity07.select_rk

/-- info: 'SvelteReactivity.Pkg07Reactivity07.exec_rk' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity07.exec_rk

/-- info: 'SvelteReactivity.Pkg07Reactivity07.prep_ran' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity07.prep_ran

/-- info: 'SvelteReactivity.Pkg07Reactivity07.rerun_rk' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity07.rerun_rk

/-- info: 'SvelteReactivity.Pkg07Reactivity07.isDirty_rk' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity07.isDirty_rk

/-- info: 'SvelteReactivity.Pkg07Reactivity07.isDirty_ran' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity07.isDirty_ran

/-- info: 'SvelteReactivity.Pkg07Reactivity07.resolve_ran' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity07.resolve_ran

/-- info: 'SvelteReactivity.Pkg07Reactivity07.trav_rk' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity07.trav_rk

/-- info: 'SvelteReactivity.Pkg07Reactivity07.round_rk' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity07.round_rk

/-- info: 'SvelteReactivity.Pkg07Reactivity07.rounds_rk' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity07.rounds_rk

/-- info: 'SvelteReactivity.Pkg07Reactivity07.commitB_ran' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity07.commitB_ran

/-- info: 'SvelteReactivity.Pkg07Reactivity07.eagerRun_rk' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity07.eagerRun_rk

/-- info: 'SvelteReactivity.Pkg07Reactivity07.cturns_ind' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity07.cturns_ind

/-- info: 'SvelteReactivity.Pkg07Reactivity07.eturn_ind' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity07.eturn_ind

/-- info: 'SvelteReactivity.Pkg07Reactivity07.eturns_ind' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity07.eturns_ind

/-- info: 'SvelteReactivity.Pkg07Reactivity07.dfr_ok' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity07.dfr_ok

/-- info: 'SvelteReactivity.Pkg07Reactivity07.RA.eff' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity07.RA.eff

/-- info: 'SvelteReactivity.Pkg07Reactivity07.estart_ok' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity07.estart_ok

/-- info: 'SvelteReactivity.Pkg07Reactivity07.urun_rk' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity07.urun_rk

/-- info: 'SvelteReactivity.Pkg07Reactivity07.userVisit_ra' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity07.userVisit_ra

/-- info: 'SvelteReactivity.Pkg07Reactivity07.users_ra' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity07.users_ra

/-- info: 'SvelteReactivity.Pkg07Reactivity07.process_ra' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity07.process_ra

/-- info: 'SvelteReactivity.Pkg07Reactivity07.batches_ra' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity07.batches_ra

/-- info: 'SvelteReactivity.Pkg07Reactivity07.reach_ra' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity07.reach_ra

/-- info: 'SvelteReactivity.Pkg07Reactivity07.batch_ran' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity07.batch_ran

/-- info: 'SvelteReactivity.Pkg07Reactivity07.isDirty_other' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity07.isDirty_other

/-- info: 'SvelteReactivity.Pkg07Reactivity07.isDirty_sver' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity07.isDirty_sver

/-- info: 'SvelteReactivity.Pkg07Reactivity07.ancs_congr' depends on axioms: [Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity07.ancs_congr

/-- info: 'SvelteReactivity.Pkg07Reactivity07.skipped_congr' depends on axioms: [Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity07.skipped_congr

/-- info: 'SvelteReactivity.Pkg07Reactivity07.cturns_log' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity07.cturns_log

/-- info: 'SvelteReactivity.Pkg07Reactivity07.elog_skip' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity07.elog_skip

/-- info: 'SvelteReactivity.Pkg07Reactivity07.eturn_log' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity07.eturn_log

/-- info: 'SvelteReactivity.Pkg07Reactivity07.eagerLoop_log' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity07.eagerLoop_log

/-- info: 'SvelteReactivity.Pkg07Reactivity07.turn_log' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity07.turn_log

/-- info: 'SvelteReactivity.Pkg07Reactivity07.eager_turn_any' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity07.eager_turn_any

/-- info: 'SvelteReactivity.Pkg07Reactivity07.eager_turn' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity07.eager_turn

/-- info: 'SvelteReactivity.Pkg07Reactivity07.bfn_exec' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity07.bfn_exec

/-- info: 'SvelteReactivity.Pkg07Reactivity07.bfn_quiet' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity07.bfn_quiet

/-- info: 'SvelteReactivity.Pkg07Reactivity07.Kp.trans' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity07.Kp.trans

/-- info: 'SvelteReactivity.Pkg07Reactivity07.child_kp' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity07.child_kp

/-- info: 'SvelteReactivity.Pkg07Reactivity07.picks_kp' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity07.picks_kp

/-- info: 'SvelteReactivity.Pkg07Reactivity07.select_eager' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity07.select_eager

/-- info: 'SvelteReactivity.Pkg07Reactivity07.eager_select' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity07.eager_select

/-- info: 'SvelteReactivity.Pkg07Reactivity07.deselected_not_run' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity07.deselected_not_run

/-- info: 'SvelteReactivity.Pkg07Reactivity07.dead_not_run' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity07.dead_not_run

/-- info: 'SvelteReactivity.Pkg07Reactivity07.acts_ds' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity07.acts_ds

/-- info: 'SvelteReactivity.Pkg07Reactivity07.acts_view' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity07.acts_view

/-- info: 'SvelteReactivity.Pkg07Reactivity07.round_view' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity07.round_view

/-- info: 'SvelteReactivity.Pkg07Reactivity07.rounds_views' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity07.rounds_views

/-- info: 'SvelteReactivity.Pkg07Reactivity07.round_vw' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity07.round_vw

/-- info: 'SvelteReactivity.Pkg07Reactivity07.process_view' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity07.process_view

/-- info: 'SvelteReactivity.Pkg07Reactivity07.batch_view' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity07.batch_view

/-- info: 'SvelteReactivity.Pkg07Reactivity07.commit_view' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity07.commit_view

/-- info: 'SvelteReactivity.Pkg07Reactivity07.flatMap_ext' depends on axioms: [Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity07.flatMap_ext

/-- info: 'SvelteReactivity.Pkg07Reactivity07.commit_teardowns' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity07.commit_teardowns

/-- info: 'SvelteReactivity.Pkg07Reactivity07.early_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity07.early_spec

/-- info: 'SvelteReactivity.Pkg07Reactivity07.Examples.g_acyclic' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity07.Examples.g_acyclic

/-- info: 'SvelteReactivity.Pkg07Reactivity07.Examples.m0_reach' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity07.Examples.m0_reach

/-- info: 'SvelteReactivity.Pkg07Reactivity07.Examples.s1_reach' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity07.Examples.s1_reach

/-- info: 'SvelteReactivity.Pkg07Reactivity07.Examples.s_batch' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity07.Examples.s_batch

/-- info: 'SvelteReactivity.Pkg07Reactivity07.Examples.s_pi' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity07.Examples.s_pi

/-- info: 'SvelteReactivity.Pkg07Reactivity07.Examples.s_fuel' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity07.Examples.s_fuel

/-- info: 'SvelteReactivity.Pkg07Reactivity07.Examples.s_next' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity07.Examples.s_next

/-- info: 'SvelteReactivity.Pkg07Reactivity07.Examples.s_fuel'' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity07.Examples.s_fuel'

/-- info: 'SvelteReactivity.Pkg07Reactivity07.Examples.nth_split' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity07.Examples.nth_split

/-- info: 'SvelteReactivity.Pkg07Reactivity07.Examples.s_starts' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity07.Examples.s_starts

/-- info: 'SvelteReactivity.Pkg07Reactivity07.Examples.tr_ids' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity07.Examples.tr_ids

/-- info: 'SvelteReactivity.Pkg07Reactivity07.Examples.tr_se' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity07.Examples.tr_se

/-- info: 'SvelteReactivity.Pkg07Reactivity07.Examples.se_mem' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity07.Examples.se_mem

/-- info: 'SvelteReactivity.Pkg07Reactivity07.Examples.se_runs' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity07.Examples.se_runs

/-- info: 'SvelteReactivity.Pkg07Reactivity07.Examples.hits' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity07.Examples.hits

/-- info: 'SvelteReactivity.Pkg07Reactivity07.Examples.tu_ids' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity07.Examples.tu_ids

/-- info: 'SvelteReactivity.Pkg07Reactivity07.Examples.su_mem' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity07.Examples.su_mem

/-- info: 'SvelteReactivity.Pkg07Reactivity07.Examples.root_fn' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity07.Examples.root_fn

/-- info: 'SvelteReactivity.Pkg07Reactivity07.Examples.r_batch' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity07.Examples.r_batch

/-- info: 'SvelteReactivity.Pkg07Reactivity07.created_first' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity07.created_first

/-- info: 'SvelteReactivity.Pkg07Reactivity07.block_new_first' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity07.block_new_first

/-- info: 'SvelteReactivity.Pkg07Reactivity07.rounds_or' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity07.rounds_or

/-- info: 'SvelteReactivity.Pkg07Reactivity07.starts_tail' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity07.starts_tail

/-- info: 'SvelteReactivity.Pkg07Reactivity07.invalidated_later' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity07.invalidated_later

/-- info: 'SvelteReactivity.Pkg07Reactivity07.txt_set' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity07.txt_set

/-- info: 'SvelteReactivity.Pkg07Reactivity07.tpl_exec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity07.tpl_exec

/-- info: 'SvelteReactivity.Pkg07Reactivity07.template_updates' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity07.template_updates

/-- info: 'SvelteReactivity.Pkg07Reactivity07.tplFn_quiet' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity07.tplFn_quiet

/-- info: 'SvelteReactivity.Pkg07Reactivity07.bfn_quiet'' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity07.bfn_quiet'

/-- info: 'SvelteReactivity.Pkg07Reactivity07.comp_quiet' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity07.comp_quiet

/-- info: 'SvelteReactivity.Pkg07Reactivity07.items_quiet' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity07.items_quiet

/-- info: 'SvelteReactivity.Pkg07Reactivity07.component_updates' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity07.component_updates

/-- info: 'SvelteReactivity.Pkg07Reactivity07.Sm.refl' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity07.Sm.refl

/-- info: 'SvelteReactivity.Pkg07Reactivity07.Anc.par' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity07.Anc.par

/-- info: 'SvelteReactivity.Pkg07Reactivity07.Ds.still' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity07.Ds.still

/-- info: 'SvelteReactivity.Pkg07Reactivity07.Ds.step' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity07.Ds.step

/-- info: 'SvelteReactivity.Pkg07Reactivity07.isDirty_sm' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity07.isDirty_sm

/-- info: 'SvelteReactivity.Pkg07Reactivity07.Ds.dirty' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity07.Ds.dirty

/-- info: 'SvelteReactivity.Pkg07Reactivity07.Ds.eager' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity07.Ds.eager

/-- info: 'SvelteReactivity.Pkg07Reactivity07.cturns_from' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity07.cturns_from

/-- info: 'SvelteReactivity.Pkg07Reactivity07.eturn_from' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity07.eturn_from

/-- info: 'SvelteReactivity.Pkg07Reactivity07.eturns_from' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity07.eturns_from

/-- info: 'SvelteReactivity.Pkg07Reactivity07.Ds.user' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity07.Ds.user

/-- info: 'SvelteReactivity.Pkg07Reactivity07.Ds.users' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity07.Ds.users

/-- info: 'SvelteReactivity.Pkg07Reactivity07.tstep_norun' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity07.tstep_norun

/-- info: 'SvelteReactivity.Pkg07Reactivity07.Ds.trav' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity07.Ds.trav

/-- info: 'SvelteReactivity.Pkg07Reactivity07.Ds.rounds' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity07.Ds.rounds

/-- info: 'SvelteReactivity.Pkg07Reactivity07.deselected_stays' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity07.deselected_stays

/-- info: 'SvelteReactivity.Pkg07Reactivity07.Examples.p_batch' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity07.Examples.p_batch

/-- info: 'SvelteReactivity.Pkg07Reactivity07.Examples.p_fuel' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity07.Examples.p_fuel

/-- info: 'SvelteReactivity.Pkg07Reactivity07.Examples.starts_one' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity07.Examples.starts_one

/-- info: 'SvelteReactivity.Pkg07Reactivity07.Examples.rr_ids' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity07.Examples.rr_ids

/-- info: 'SvelteReactivity.Pkg07Reactivity07.Examples.et_ids' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg07Reactivity07.Examples.et_ids
