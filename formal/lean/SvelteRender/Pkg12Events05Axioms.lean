/-
  Annex D.6 (SvelteRender): axiom audit of the modules `Pkg12Events05*.lean`, in the form of
  sec-annex-d-lean-checking. Each `#guard_msgs` fails the build if a theorem depends on anything
  beyond Lean's standard axioms (`propext`, `Classical.choice`, `Quot.sound`). Every theorem of the
  modules is listed here.
-/
import SvelteRender.Pkg12Events05Examples

/-- info: 'SvelteRender.Pkg12Events05.mem_lis' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteRender.Pkg12Events05.mem_lis

/-- info: 'SvelteRender.Pkg12Events05.Fr.refl' does not depend on any axioms -/
#guard_msgs in #print axioms SvelteRender.Pkg12Events05.Fr.refl

/-- info: 'SvelteRender.Pkg12Events05.Fr.trans' does not depend on any axioms -/
#guard_msgs in #print axioms SvelteRender.Pkg12Events05.Fr.trans

/-- info: 'SvelteRender.Pkg12Events05.step_ok' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg12Events05.step_ok

/-- info: 'SvelteRender.Pkg12Events05.lis_upd' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteRender.Pkg12Events05.lis_upd

/-- info: 'SvelteRender.Pkg12Events05.step_managed' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg12Events05.step_managed

/-- info: 'SvelteRender.Pkg12Events05.step_native' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg12Events05.step_native

/-- info: 'SvelteRender.Pkg12Events05.filter_roots' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg12Events05.filter_roots

/-- info: 'SvelteRender.Pkg12Events05.listen_fr' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg12Events05.listen_fr

/-- info: 'SvelteRender.Pkg12Events05.register_fr' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg12Events05.register_fr

/-- info: 'SvelteRender.Pkg12Events05.step_delegate' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg12Events05.step_delegate

/-- info: 'SvelteRender.Pkg12Events05.step_mount' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg12Events05.step_mount

/-- info: 'SvelteRender.Pkg12Events05.step_unmount' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg12Events05.step_unmount

/-- info: 'SvelteRender.Pkg12Events05.step_create' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg12Events05.step_create

/-- info: 'SvelteRender.Pkg12Events05.step_new' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg12Events05.step_new

/-- info: 'SvelteRender.Pkg12Events05.step_remove' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg12Events05.step_remove

/-- info: 'SvelteRender.Pkg12Events05.mOf_some' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteRender.Pkg12Events05.mOf_some

/-- info: 'SvelteRender.Pkg12Events05.qOf_some' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteRender.Pkg12Events05.qOf_some

/-- info: 'SvelteRender.Pkg12Events05.mem_ms' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg12Events05.mem_ms

/-- info: 'SvelteRender.Pkg12Events05.ms_now' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg12Events05.ms_now

/-- info: 'SvelteRender.Pkg12Events05.addManaged_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg12Events05.addManaged_eq

/-- info: 'SvelteRender.Pkg12Events05.drain_fold' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg12Events05.drain_fold

/-- info: 'SvelteRender.Pkg12Events05.drain_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg12Events05.drain_eq

/-- info: 'SvelteRender.Pkg12Events05.hasId_managed' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteRender.Pkg12Events05.hasId_managed

/-- info: 'SvelteRender.Pkg12Events05.isRootAny_or' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteRender.Pkg12Events05.isRootAny_or

/-- info: 'SvelteRender.Pkg12Events05.filterMap_hasId' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg12Events05.filterMap_hasId

/-- info: 'SvelteRender.Pkg12Events05.removeRef_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg12Events05.removeRef_eq

/-- info: 'SvelteRender.Pkg12Events05.SrcOk.perm' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg12Events05.SrcOk.perm

/-- info: 'SvelteRender.Pkg12Events05.Inv.perm' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg12Events05.Inv.perm

/-- info: 'SvelteRender.Pkg12Events05.Has.congr' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg12Events05.Has.congr

/-- info: 'SvelteRender.Pkg12Events05.mem_append_managed' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteRender.Pkg12Events05.mem_append_managed

/-- info: 'SvelteRender.Pkg12Events05.bfirst_append' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg12Events05.bfirst_append

/-- info: 'SvelteRender.Pkg12Events05.Inv.frame' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg12Events05.Inv.frame

/-- info: 'SvelteRender.Pkg12Events05.Inv.data' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg12Events05.Inv.data

/-- info: 'SvelteRender.Pkg12Events05.Inv.drained' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg12Events05.Inv.drained

/-- info: 'SvelteRender.Pkg12Events05.SrcOk.cons' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg12Events05.SrcOk.cons

/-- info: 'SvelteRender.Pkg12Events05.Inv.addEl' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg12Events05.Inv.addEl

/-- info: 'SvelteRender.Pkg12Events05.Inv.addInst' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg12Events05.Inv.addInst

/-- info: 'SvelteRender.Pkg12Events05.get_append' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg12Events05.get_append

/-- info: 'SvelteRender.Pkg12Events05.get_append_left' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteRender.Pkg12Events05.get_append_left

/-- info: 'SvelteRender.Pkg12Events05.Own.append' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg12Events05.Own.append

/-- info: 'SvelteRender.Pkg12Events05.mem_tears' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteRender.Pkg12Events05.mem_tears

/-- info: 'SvelteRender.Pkg12Events05.Inv.addAttr' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg12Events05.Inv.addAttr

/-- info: 'SvelteRender.Pkg12Events05.Own.append'' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg12Events05.Own.append'

/-- info: 'SvelteRender.Pkg12Events05.lookup_setDel_ne' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg12Events05.lookup_setDel_ne

/-- info: 'SvelteRender.Pkg12Events05.target_ext' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteRender.Pkg12Events05.target_ext

/-- info: 'SvelteRender.Pkg12Events05.noncap_of_delegates' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg12Events05.noncap_of_delegates

/-- info: 'SvelteRender.Pkg12Events05.Inv.addDeleg' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg12Events05.Inv.addDeleg

/-- info: 'SvelteRender.Pkg12Events05.SameData.trans' does not depend on any axioms -/
#guard_msgs in #print axioms SvelteRender.Pkg12Events05.SameData.trans

/-- info: 'SvelteRender.Pkg12Events05.SameData.refl' does not depend on any axioms -/
#guard_msgs in #print axioms SvelteRender.Pkg12Events05.SameData.refl

/-- info: 'SvelteRender.Pkg12Events05.Grow.refl' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg12Events05.Grow.refl

/-- info: 'SvelteRender.Pkg12Events05.Grow.trans' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteRender.Pkg12Events05.Grow.trans

/-- info: 'SvelteRender.Pkg12Events05.Evo.refl' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteRender.Pkg12Events05.Evo.refl

/-- info: 'SvelteRender.Pkg12Events05.Evo.trans' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteRender.Pkg12Events05.Evo.trans

/-- info: 'SvelteRender.Pkg12Events05.tears_append' does not depend on any axioms -/
#guard_msgs in #print axioms SvelteRender.Pkg12Events05.tears_append

/-- info: 'SvelteRender.Pkg12Events05.tears_cons' does not depend on any axioms -/
#guard_msgs in #print axioms SvelteRender.Pkg12Events05.tears_cons

/-- info: 'SvelteRender.Pkg12Events05.addManaged_grow' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg12Events05.addManaged_grow

/-- info: 'SvelteRender.Pkg12Events05.attach_inv' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg12Events05.attach_inv

/-- info: 'SvelteRender.Pkg12Events05.SrcOk.swap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg12Events05.SrcOk.swap

/-- info: 'SvelteRender.Pkg12Events05.Inv.addBind' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg12Events05.Inv.addBind

/-- info: 'SvelteRender.Pkg12Events05.bindTypes_inv' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg12Events05.bindTypes_inv

/-- info: 'SvelteRender.Pkg12Events05.bindAll_inv' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg12Events05.bindAll_inv

/-- info: 'SvelteRender.Pkg12Events05.Inv.setHi' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg12Events05.Inv.setHi

/-- info: 'SvelteRender.Pkg12Events05.flat_us' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteRender.Pkg12Events05.flat_us

/-- info: 'SvelteRender.Pkg12Events05.mem_us' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg12Events05.mem_us

/-- info: 'SvelteRender.Pkg12Events05.specials_le' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg12Events05.specials_le

/-- info: 'SvelteRender.Pkg12Events05.Built.evo' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg12Events05.Built.evo

/-- info: 'SvelteRender.Pkg12Events05.added3' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteRender.Pkg12Events05.added3

/-- info: 'SvelteRender.Pkg12Events05.Built.stop' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg12Events05.Built.stop

/-- info: 'SvelteRender.Pkg12Events05.build_inv' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg12Events05.build_inv

/-- info: 'SvelteRender.Pkg12Events05.mem_refs' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg12Events05.mem_refs

/-- info: 'SvelteRender.Pkg12Events05.mem_tops' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteRender.Pkg12Events05.mem_tops

/-- info: 'SvelteRender.Pkg12Events05.gone_refs' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg12Events05.gone_refs

/-- info: 'SvelteRender.Pkg12Events05.gone_tops' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg12Events05.gone_tops

/-- info: 'SvelteRender.Pkg12Events05.gone_destroy' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg12Events05.gone_destroy

/-- info: 'SvelteRender.Pkg12Events05.destroy_inv' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg12Events05.destroy_inv

/-- info: 'SvelteRender.Pkg12Events05.upd_inv' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg12Events05.upd_inv

/-- info: 'SvelteRender.Pkg12Events05.Inv.addUser' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg12Events05.Inv.addUser

/-- info: 'SvelteRender.Pkg12Events05.Inv.removeUser' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg12Events05.Inv.removeUser

/-- info: 'SvelteRender.Pkg12Events05.Inv.drop' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg12Events05.Inv.drop

/-- info: 'SvelteRender.Pkg12Events05.below_trans' does not depend on any axioms -/
#guard_msgs in #print axioms SvelteRender.Pkg12Events05.below_trans

/-- info: 'SvelteRender.Pkg12Events05.flat_below' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteRender.Pkg12Events05.flat_below

/-- info: 'SvelteRender.Pkg12Events05.Rooted.frame' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteRender.Pkg12Events05.Rooted.frame

/-- info: 'SvelteRender.Pkg12Events05.Tr.refl' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg12Events05.Tr.refl

/-- info: 'SvelteRender.Pkg12Events05.units_trans' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg12Events05.units_trans

/-- info: 'SvelteRender.Pkg12Events05.Tr.trans' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg12Events05.Tr.trans

/-- info: 'SvelteRender.Pkg12Events05.Tr.quiet' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg12Events05.Tr.quiet

/-- info: 'SvelteRender.Pkg12Events05.Evo.same' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteRender.Pkg12Events05.Evo.same

/-- info: 'SvelteRender.Pkg12Events05.fire_tr' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg12Events05.fire_tr

/-- info: 'SvelteRender.Pkg12Events05.userOn_tr' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg12Events05.userOn_tr

/-- info: 'SvelteRender.Pkg12Events05.mem_fresh' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteRender.Pkg12Events05.mem_fresh

/-- info: 'SvelteRender.Pkg12Events05.acts_tr' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg12Events05.acts_tr

/-- info: 'SvelteRender.Pkg12Events05.runActs_tr' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg12Events05.runActs_tr

/-- info: 'SvelteRender.Pkg12Events05.mem_flats' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg12Events05.mem_flats

/-- info: 'SvelteRender.Pkg12Events05.WInv.rooted' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg12Events05.WInv.rooted

/-- info: 'SvelteRender.Pkg12Events05.Step.trans' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg12Events05.Step.trans

/-- info: 'SvelteRender.Pkg12Events05.runActs_handles' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg12Events05.runActs_handles

/-- info: 'SvelteRender.Pkg12Events05.flat_ranAll' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteRender.Pkg12Events05.flat_ranAll

/-- info: 'SvelteRender.Pkg12Events05.us_ranAll' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteRender.Pkg12Events05.us_ranAll

/-- info: 'SvelteRender.Pkg12Events05.good_ranAll' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg12Events05.good_ranAll

/-- info: 'SvelteRender.Pkg12Events05.updAll_inv' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg12Events05.updAll_inv

/-- info: 'SvelteRender.Pkg12Events05.drain_evo' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg12Events05.drain_evo

/-- info: 'SvelteRender.Pkg12Events05.drain_same' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg12Events05.drain_same

/-- info: 'SvelteRender.Pkg12Events05.WInv.drained' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg12Events05.WInv.drained

/-- info: 'SvelteRender.Pkg12Events05.round_step' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg12Events05.round_step

/-- info: 'SvelteRender.Pkg12Events05.WInv.fin' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg12Events05.WInv.fin

/-- info: 'SvelteRender.Pkg12Events05.flush_step' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg12Events05.flush_step

/-- info: 'SvelteRender.Pkg12Events05.flush_quiet' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg12Events05.flush_quiet

/-- info: 'SvelteRender.Pkg12Events05.Inv.mounted' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg12Events05.Inv.mounted

/-- info: 'SvelteRender.Pkg12Events05.Inv.unmounted' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg12Events05.Inv.unmounted

/-- info: 'SvelteRender.Pkg12Events05.finish_step' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg12Events05.finish_step

/-- info: 'SvelteRender.Pkg12Events05.comp_ok' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg12Events05.comp_ok

/-- info: 'SvelteRender.Pkg12Events05.mount_built' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg12Events05.mount_built

/-- info: 'SvelteRender.Pkg12Events05.mount_step' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg12Events05.mount_step

/-- info: 'SvelteRender.Pkg12Events05.abandon_step' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg12Events05.abandon_step

/-- info: 'SvelteRender.Pkg12Events05.hydrate_step' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg12Events05.hydrate_step

/-- info: 'SvelteRender.Pkg12Events05.flats_erase' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg12Events05.flats_erase

/-- info: 'SvelteRender.Pkg12Events05.unmount_step' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg12Events05.unmount_step

/-- info: 'SvelteRender.Pkg12Events05.step_size' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg12Events05.step_size

/-- info: 'SvelteRender.Pkg12Events05.MadeOk.mono' does not depend on any axioms -/
#guard_msgs in #print axioms SvelteRender.Pkg12Events05.MadeOk.mono

/-- info: 'SvelteRender.Pkg12Events05.addManaged_made' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg12Events05.addManaged_made

/-- info: 'SvelteRender.Pkg12Events05.attach_made' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg12Events05.attach_made

/-- info: 'SvelteRender.Pkg12Events05.bindTypes_made' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg12Events05.bindTypes_made

/-- info: 'SvelteRender.Pkg12Events05.bindAll_made' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg12Events05.bindAll_made

/-- info: 'SvelteRender.Pkg12Events05.newEl_made' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg12Events05.newEl_made

/-- info: 'SvelteRender.Pkg12Events05.build_made' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg12Events05.build_made

/-- info: 'SvelteRender.Pkg12Events05.destroy_made' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg12Events05.destroy_made

/-- info: 'SvelteRender.Pkg12Events05.upd_made' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg12Events05.upd_made

/-- info: 'SvelteRender.Pkg12Events05.updAll_made' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg12Events05.updAll_made

/-- info: 'SvelteRender.Pkg12Events05.drain_made' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg12Events05.drain_made

/-- info: 'SvelteRender.Pkg12Events05.runActs_made' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg12Events05.runActs_made

/-- info: 'SvelteRender.Pkg12Events05.flush_made' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg12Events05.flush_made

/-- info: 'SvelteRender.Pkg12Events05.finish_made' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg12Events05.finish_made

/-- info: 'SvelteRender.Pkg12Events05.hydrate_made' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg12Events05.hydrate_made

/-- info: 'SvelteRender.Pkg12Events05.lookup_mem' does not depend on any axioms -/
#guard_msgs in #print axioms SvelteRender.Pkg12Events05.lookup_mem

/-- info: 'SvelteRender.Pkg12Events05.PInv.node' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg12Events05.PInv.node

/-- info: 'SvelteRender.Pkg12Events05.init_inv' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg12Events05.init_inv

/-- info: 'SvelteRender.Pkg12Events05.page_step' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg12Events05.page_step

/-- info: 'SvelteRender.Pkg12Events05.onlyOff_true' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg12Events05.onlyOff_true

/-- info: 'SvelteRender.Pkg12Events05.page_steps' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg12Events05.page_steps

/-- info: 'SvelteRender.Pkg12Events05.Reach.inv' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg12Events05.Reach.inv

/-- info: 'SvelteRender.Pkg12Events05.Reach.steps' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg12Events05.Reach.steps

/-- info: 'SvelteRender.Pkg12Events05.Reach.fires' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg12Events05.Reach.fires

/-- info: 'SvelteRender.Pkg12Events05.M.log_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg12Events05.M.log_eq

/-- info: 'SvelteRender.Pkg12Events05.target_entry' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg12Events05.target_entry

/-- info: 'SvelteRender.Pkg12Events05.attr_reached' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg12Events05.attr_reached

/-- info: 'SvelteRender.Pkg12Events05.mem_own' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg12Events05.mem_own

/-- info: 'SvelteRender.Pkg12Events05.deleg_src' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg12Events05.deleg_src

/-- info: 'SvelteRender.Pkg12Events05.call_cases' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg12Events05.call_cases

/-- info: 'SvelteRender.Pkg12Events05.attr_live' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg12Events05.attr_live

/-- info: 'SvelteRender.Pkg12Events05.own_pairwise' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg12Events05.own_pairwise

/-- info: 'SvelteRender.Pkg12Events05.log_order' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg12Events05.log_order

/-- info: 'SvelteRender.Pkg12Events05.managed_order' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg12Events05.managed_order

/-- info: 'SvelteRender.Pkg12Events05.Reach.step' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg12Events05.Reach.step

/-- info: 'SvelteRender.Pkg12Events05.Reach.later' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg12Events05.Reach.later

/-- info: 'SvelteRender.Pkg12Events05.fire_records' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg12Events05.fire_records

/-- info: 'SvelteRender.Pkg12Events05.placed' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg12Events05.placed

/-- info: 'SvelteRender.Pkg12Events05.flushed' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg12Events05.flushed

/-- info: 'SvelteRender.Pkg12Events05.attach_timing' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg12Events05.attach_timing

/-- info: 'SvelteRender.Pkg12Events05.attach_timing_element' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg12Events05.attach_timing_element

/-- info: 'SvelteRender.Pkg12Events05.before_actions' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg12Events05.before_actions

/-- info: 'SvelteRender.Pkg12Events05.pair_split' does not depend on any axioms -/
#guard_msgs in #print axioms SvelteRender.Pkg12Events05.pair_split

/-- info: 'SvelteRender.Pkg12Events05.bind_first' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg12Events05.bind_first

/-- info: 'SvelteRender.Pkg12Events05.after_bindings' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg12Events05.after_bindings

/-- info: 'SvelteRender.Pkg12Events05.play_state' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteRender.Pkg12Events05.play_state

/-- info: 'SvelteRender.Pkg12Events05.play_seen' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteRender.Pkg12Events05.play_seen

/-- info: 'SvelteRender.Pkg12Events05.observes_binding' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg12Events05.observes_binding

/-- info: 'SvelteRender.Pkg12Events05.binding_listens' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg12Events05.binding_listens

/-- info: 'SvelteRender.Pkg12Events05.tear_units' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteRender.Pkg12Events05.tear_units

/-- info: 'SvelteRender.Pkg12Events05.attr_tear' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg12Events05.attr_tear

/-- info: 'SvelteRender.Pkg12Events05.destroyed_forever' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg12Events05.destroyed_forever

/-- info: 'SvelteRender.Pkg12Events05.teardown_media' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg12Events05.teardown_media

/-- info: 'SvelteRender.Pkg12Events05.unmount_destroys' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg12Events05.unmount_destroys

/-- info: 'SvelteRender.Pkg12Events05.under_us' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteRender.Pkg12Events05.under_us

/-- info: 'SvelteRender.Pkg12Events05.nodup_us' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg12Events05.nodup_us

/-- info: 'SvelteRender.Pkg12Events05.upd_under' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg12Events05.upd_under

/-- info: 'SvelteRender.Pkg12Events05.updAll_under' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg12Events05.updAll_under

/-- info: 'SvelteRender.Pkg12Events05.under_ranAll' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteRender.Pkg12Events05.under_ranAll

/-- info: 'SvelteRender.Pkg12Events05.round_under' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg12Events05.round_under

/-- info: 'SvelteRender.Pkg12Events05.live_back' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg12Events05.live_back

/-- info: 'SvelteRender.Pkg12Events05.flush_under' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg12Events05.flush_under

/-- info: 'SvelteRender.Pkg12Events05.under_cur' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteRender.Pkg12Events05.under_cur

/-- info: 'SvelteRender.Pkg12Events05.if_destroys' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg12Events05.if_destroys

/-- info: 'SvelteRender.Pkg12Events05.only_delayed' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg12Events05.only_delayed

/-- info: 'SvelteRender.Pkg12Events05.checkpoint_queue' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg12Events05.checkpoint_queue

/-- info: 'SvelteRender.Pkg12Events05.listener_added' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg12Events05.listener_added

/-- info: 'SvelteRender.Pkg12Events05.idx_unique' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg12Events05.idx_unique

/-- info: 'SvelteRender.Pkg12Events05.onlyOff_index' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg12Events05.onlyOff_index

/-- info: 'SvelteRender.Pkg12Events05.on_reached' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg12Events05.on_reached

/-- info: 'SvelteRender.Pkg12Events05.removed_never' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg12Events05.removed_never

/-- info: 'SvelteRender.Pkg12Events05.renders_ids' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteRender.Pkg12Events05.renders_ids

/-- info: 'SvelteRender.Pkg12Events05.parent_listeners_first' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg12Events05.parent_listeners_first

/-- info: 'SvelteRender.Pkg12Events05.parent_first' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg12Events05.parent_first

/-- info: 'SvelteRender.Pkg12Events05.request_order' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg12Events05.request_order

/-- info: 'SvelteRender.Pkg12Events05.abandon_ms' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg12Events05.abandon_ms

/-- info: 'SvelteRender.Pkg12Events05.failed_mount' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg12Events05.failed_mount

/-- info: 'SvelteRender.Pkg12Events05.built_exact' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg12Events05.built_exact

/-- info: 'SvelteRender.Pkg12Events05.build_shape' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg12Events05.build_shape

/-- info: 'SvelteRender.Pkg12Events05.mounted_once' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg12Events05.mounted_once

/-- info: 'SvelteRender.Pkg12Events05.attached_before_actions' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg12Events05.attached_before_actions

/-- info: 'SvelteRender.Pkg12Events05.seen_state' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg12Events05.seen_state

/-- info: 'SvelteRender.Pkg12Events05.teardown_unit' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg12Events05.teardown_unit

/-- info: 'SvelteRender.Pkg12Events05.not_mounted' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg12Events05.not_mounted

/-- info: 'SvelteRender.Pkg12Events05.Examples.reach0' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg12Events05.Examples.reach0

/-- info: 'SvelteRender.Pkg12Events05.Examples.reach1' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg12Events05.Examples.reach1

/-- info: 'SvelteRender.Pkg12Events05.Examples.complete' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg12Events05.Examples.complete

/-- info: 'SvelteRender.Pkg12Events05.Examples.video' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg12Events05.Examples.video

/-- info: 'SvelteRender.Pkg12Events05.Examples.calls' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg12Events05.Examples.calls

/-- info: 'SvelteRender.Pkg12Events05.Examples.action' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg12Events05.Examples.action

/-- info: 'SvelteRender.Pkg12Events05.Examples.destroyed' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg12Events05.Examples.destroyed

/-- info: 'SvelteRender.Pkg12Events05.Examples.user_listener' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg12Events05.Examples.user_listener
