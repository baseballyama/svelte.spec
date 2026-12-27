/-
  Annex D.1, package 04-state-11 (sec-state-snapshot): axiom audit of the theorems of `Pkg04State11*.lean`. Each `#guard_msgs` fails the build if a theorem depends on anything beyond Lean's standard axioms
  (`propext`, `Classical.choice`, `Quot.sound`), for example `sorryAx`. The checks of `Pkg04State11Examples.lean` are imported so that they are built.
-/
import SvelteReactivity.Pkg04State11Examples

/-- info: 'SvelteReactivity.Pkg04State11.Run.congr' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg04State11.Run.congr

/-- info: 'SvelteReactivity.Pkg04State11.Run.bind' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg04State11.Run.bind

/-- info: 'SvelteReactivity.Pkg04State11.Run.ret' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg04State11.Run.ret

/-- info: 'SvelteReactivity.Pkg04State11.Run.then' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg04State11.Run.then

/-- info: 'SvelteReactivity.Pkg04State11.Run.unique' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg04State11.Run.unique

/-- info: 'SvelteReactivity.Pkg04State11.Goes.one' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg04State11.Goes.one

/-- info: 'SvelteReactivity.Pkg04State11.Goes.trans' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg04State11.Goes.trans

/-- info: 'SvelteReactivity.Pkg04State11.Rd.did' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg04State11.Rd.did

/-- info: 'SvelteReactivity.Pkg04State11.Keep.refl' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg04State11.Keep.refl

/-- info: 'SvelteReactivity.Pkg04State11.Keep.trans' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg04State11.Keep.trans

/-- info: 'SvelteReactivity.Pkg04State11.Keep.fut' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg04State11.Keep.fut

/-- info: 'SvelteReactivity.Pkg04State11.Fut.refl' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg04State11.Fut.refl

/-- info: 'SvelteReactivity.Pkg04State11.some_lt' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg04State11.some_lt

/-- info: 'SvelteReactivity.Pkg04State11.Keep.len' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg04State11.Keep.len

/-- info: 'SvelteReactivity.Pkg04State11.getElem?_app' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg04State11.getElem?_app

/-- info: 'SvelteReactivity.Pkg04State11.Keep.append' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg04State11.Keep.append

/-- info: 'SvelteReactivity.Pkg04State11.seen_cons' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg04State11.seen_cons

/-- info: 'SvelteReactivity.Pkg04State11.New.refl' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg04State11.New.refl

/-- info: 'SvelteReactivity.Pkg04State11.New.weaken' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg04State11.New.weaken

/-- info: 'SvelteReactivity.Pkg04State11.New.trans' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg04State11.New.trans

/-- info: 'SvelteReactivity.Pkg04State11.Part.did' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg04State11.Part.did

/-- info: 'SvelteReactivity.Pkg04State11.Part.rd' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg04State11.Part.rd

/-- info: 'SvelteReactivity.Pkg04State11.Past.step' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg04State11.Past.step

/-- info: 'SvelteReactivity.Pkg04State11.Part.past' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg04State11.Part.past

/-- info: 'SvelteReactivity.Pkg04State11.Part.left' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg04State11.Part.left

/-- info: 'SvelteReactivity.Pkg04State11.Part.right' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg04State11.Part.right

/-- info: 'SvelteReactivity.Pkg04State11.Part.start' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg04State11.Part.start

/-- info: 'SvelteReactivity.Pkg04State11.Inner.tail' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg04State11.Inner.tail

/-- info: 'SvelteReactivity.Pkg04State11.idx_post' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg04State11.idx_post

/-- info: 'SvelteReactivity.Pkg04State11.keys_post' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg04State11.keys_post

/-- info: 'SvelteReactivity.Pkg04State11.seen_add' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg04State11.seen_add

/-- info: 'SvelteReactivity.Pkg04State11.seen_added' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg04State11.seen_added

/-- info: 'SvelteReactivity.Pkg04State11.seen_add_self' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg04State11.seen_add_self

/-- info: 'SvelteReactivity.Pkg04State11.lset_at' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg04State11.lset_at

/-- info: 'SvelteReactivity.Pkg04State11.isObj_of_cls' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg04State11.isObj_of_cls

/-- info: 'SvelteReactivity.Pkg04State11.jsonOf_some_ref' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg04State11.jsonOf_some_ref

/-- info: 'SvelteReactivity.Pkg04State11.clone_post' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg04State11.clone_post

/-- info: 'SvelteReactivity.Pkg04State11.Prm.pgop' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg04State11.Prm.pgop

/-- info: 'SvelteReactivity.Pkg04State11.Prm.present' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg04State11.Prm.present

/-- info: 'SvelteReactivity.Pkg04State11.Prm.added' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg04State11.Prm.added

/-- info: 'SvelteReactivity.Pkg04State11.Prm.pownKeys' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg04State11.Prm.pownKeys

/-- info: 'SvelteReactivity.Pkg04State11.Prm.vGop' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg04State11.Prm.vGop

/-- info: 'SvelteReactivity.Pkg04State11.Prm.vOwnKeys' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg04State11.Prm.vOwnKeys

/-- info: 'SvelteReactivity.Pkg04State11.Prm.keysGo' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg04State11.Prm.keysGo

/-- info: 'SvelteReactivity.Pkg04State11.Prm.vKeys' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg04State11.Prm.vKeys

/-- info: 'SvelteReactivity.Pkg04State11.Prm.iterate' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg04State11.Prm.iterate

/-- info: 'SvelteReactivity.Pkg04State11.Prm.newMap' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg04State11.Prm.newMap

/-- info: 'SvelteReactivity.Pkg04State11.Prm.newSet' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg04State11.Prm.newSet

/-- info: 'SvelteReactivity.Pkg04State11.Prm.dateValue' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg04State11.Prm.dateValue

/-- info: 'SvelteReactivity.Pkg04State11.Prm.getTime' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg04State11.Prm.getTime

/-- info: 'SvelteReactivity.Pkg04State11.Prm.newDate' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg04State11.Prm.newDate

/-- info: 'SvelteReactivity.Pkg04State11.Prm.callFn' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg04State11.Prm.callFn

/-- info: 'SvelteReactivity.Pkg04State11.Prm.jsonOf' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg04State11.Prm.jsonOf

/-- info: 'SvelteReactivity.Pkg04State11.Prm.lenOf' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg04State11.Prm.lenOf

/-- info: 'SvelteReactivity.Pkg04State11.Prm.serList' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg04State11.Prm.serList

/-- info: 'SvelteReactivity.Pkg04State11.Prm.serKeys' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg04State11.Prm.serKeys

/-- info: 'SvelteReactivity.Pkg04State11.Prm.serial' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg04State11.Prm.serial

/-- info: 'SvelteReactivity.Pkg04State11.Prm.op' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg04State11.Prm.op

/-- info: 'SvelteReactivity.Pkg04State11.Prm.cloneIdx' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg04State11.Prm.cloneIdx

/-- info: 'SvelteReactivity.Pkg04State11.Prm.cloneKeys' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg04State11.Prm.cloneKeys

/-- info: 'SvelteReactivity.Pkg04State11.Prm.clone' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg04State11.Prm.clone

/-- info: 'SvelteReactivity.Pkg04State11.goes_rel' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg04State11.goes_rel

/-- info: 'SvelteReactivity.Pkg04State11.all_attempt' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg04State11.all_attempt

/-- info: 'SvelteReactivity.Pkg04State11.tag_arr' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg04State11.tag_arr

/-- info: 'SvelteReactivity.Pkg04State11.SameK.refl' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg04State11.SameK.refl

/-- info: 'SvelteReactivity.Pkg04State11.SameK.trans' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg04State11.SameK.trans

/-- info: 'SvelteReactivity.Pkg04State11.SameK.same' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg04State11.SameK.same

/-- info: 'SvelteReactivity.Pkg04State11.KindAt.bind' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg04State11.KindAt.bind

/-- info: 'SvelteReactivity.Pkg04State11.KindAt.addSource' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg04State11.KindAt.addSource

/-- info: 'SvelteReactivity.Pkg04State11.KindAt.mkProxyO' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg04State11.KindAt.mkProxyO

/-- info: 'SvelteReactivity.Pkg04State11.KindAt.proxifyO' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg04State11.KindAt.proxifyO

/-- info: 'SvelteReactivity.Pkg04State11.SameK.write' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg04State11.SameK.write

/-- info: 'SvelteReactivity.Pkg04State11.prm_kind' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg04State11.prm_kind

/-- info: 'SvelteReactivity.Pkg04State11.goes_kind' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg04State11.goes_kind

/-- info: 'SvelteReactivity.Pkg04State11.tag_ord' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg04State11.tag_ord

/-- info: 'SvelteReactivity.Pkg04State11.protoO_kept' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg04State11.protoO_kept

/-- info: 'SvelteReactivity.Pkg04State11.getProto_kept' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg04State11.getProto_kept

/-- info: 'SvelteReactivity.Pkg04State11.protoOf_kept' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg04State11.protoOf_kept

/-- info: 'SvelteReactivity.Pkg04State11.instOf_kept' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg04State11.instOf_kept

/-- info: 'SvelteReactivity.Pkg04State11.cls_real' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg04State11.cls_real

/-- info: 'SvelteReactivity.Pkg04State11.cls_kept' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg04State11.cls_kept

/-- info: 'SvelteReactivity.Pkg04State11.is_end' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg04State11.is_end

/-- info: 'SvelteReactivity.Pkg04State11.is_unique' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg04State11.is_unique

/-- info: 'SvelteReactivity.Pkg04State11.evt_end' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg04State11.evt_end

/-- info: 'SvelteReactivity.Pkg04State11.MuteAt.bind' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg04State11.MuteAt.bind

/-- info: 'SvelteReactivity.Pkg04State11.prm_mute' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg04State11.prm_mute

/-- info: 'SvelteReactivity.Pkg04State11.goes_mute' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg04State11.goes_mute

/-- info: 'SvelteReactivity.Pkg04State11.mute_attempt' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg04State11.mute_attempt

/-- info: 'SvelteReactivity.Pkg04State11.mute_snapshot' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg04State11.mute_snapshot

/-- info: 'SvelteReactivity.Pkg04State11.kind_snapshot' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg04State11.kind_snapshot

/-- info: 'SvelteReactivity.Pkg04State11.exec_still' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg04State11.exec_still

/-- info: 'SvelteReactivity.Pkg04State11.still' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg04State11.still

/-- info: 'SvelteReactivity.Pkg04State11.keysGo_of' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg04State11.keysGo_of

/-- info: 'SvelteReactivity.Pkg04State11.keys_of' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg04State11.keys_of

/-- info: 'SvelteReactivity.Pkg04State11.Run.of_ret' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg04State11.Run.of_ret

/-- info: 'SvelteReactivity.Pkg04State11.ext_keys' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg04State11.ext_keys

/-- info: 'SvelteReactivity.Pkg04State11.open_keep' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg04State11.open_keep

/-- info: 'SvelteReactivity.Pkg04State11.fill_keep' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg04State11.fill_keep

/-- info: 'SvelteReactivity.Pkg04State11.fill_fut' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg04State11.fill_fut

/-- info: 'SvelteReactivity.Pkg04State11.list_post' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg04State11.list_post

/-- info: 'SvelteReactivity.Pkg04State11.run_attempt' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg04State11.run_attempt

/-- info: 'SvelteReactivity.Pkg04State11.sprops_post' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg04State11.sprops_post

/-- info: 'SvelteReactivity.Pkg04State11.snew_fill' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg04State11.snew_fill

/-- info: 'SvelteReactivity.Pkg04State11.serial_post' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg04State11.serial_post

/-- info: 'SvelteReactivity.Pkg04State11.structured_post' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg04State11.structured_post

/-- info: 'SvelteReactivity.Pkg04State11.SVals.mem' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg04State11.SVals.mem

/-- info: 'SvelteReactivity.Pkg04State11.SProps.mem' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg04State11.SProps.mem

/-- info: 'SvelteReactivity.Pkg04State11.ext_data' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg04State11.ext_data

/-- info: 'SvelteReactivity.Pkg04State11.un_val' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg04State11.un_val

/-- info: 'SvelteReactivity.Pkg04State11.un_fails' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg04State11.un_fails

/-- info: 'SvelteReactivity.Pkg04State11.unpack_pack' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg04State11.unpack_pack

/-- info: 'SvelteReactivity.Pkg04State11.pairs_flat' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg04State11.pairs_flat

/-- info: 'SvelteReactivity.Pkg04State11.commit_old' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg04State11.commit_old

/-- info: 'SvelteReactivity.Pkg04State11.commit_node' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg04State11.commit_node

/-- info: 'SvelteReactivity.Pkg04State11.commit_data' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg04State11.commit_data

/-- info: 'SvelteReactivity.Pkg04State11.snapshot_taken' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg04State11.snapshot_taken

/-- info: 'SvelteReactivity.Pkg04State11.Taken.root' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg04State11.Taken.root

/-- info: 'SvelteReactivity.Pkg04State11.Taken.start' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg04State11.Taken.start

/-- info: 'SvelteReactivity.Pkg04State11.Taken.node' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg04State11.Taken.node

/-- info: 'SvelteReactivity.Pkg04State11.Taken.data' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg04State11.Taken.data

/-- info: 'SvelteReactivity.Pkg04State11.Taken.old' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg04State11.Taken.old

/-- info: 'SvelteReactivity.Pkg04State11.propOf_map' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg04State11.propOf_map

/-- info: 'SvelteReactivity.Pkg04State11.Elems.keys' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg04State11.Elems.keys

/-- info: 'SvelteReactivity.Pkg04State11.Elems.at' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg04State11.Elems.at

/-- info: 'SvelteReactivity.Pkg04State11.entry_of' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg04State11.entry_of

/-- info: 'SvelteReactivity.Pkg04State11.same_copy' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg04State11.same_copy

/-- info: 'SvelteReactivity.Pkg04State11.array_copied' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg04State11.array_copied

/-- info: 'SvelteReactivity.Pkg04State11.Props.keys' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg04State11.Props.keys

/-- info: 'SvelteReactivity.Pkg04State11.Props.vals' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg04State11.Props.vals

/-- info: 'SvelteReactivity.Pkg04State11.plain_copied' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg04State11.plain_copied

/-- info: 'SvelteReactivity.Pkg04State11.cycle' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg04State11.cycle

/-- info: 'SvelteReactivity.Pkg04State11.other_of' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg04State11.other_of

/-- info: 'SvelteReactivity.Pkg04State11.map_copied' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg04State11.map_copied

/-- info: 'SvelteReactivity.Pkg04State11.set_copied' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg04State11.set_copied

/-- info: 'SvelteReactivity.Pkg04State11.date_copied' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg04State11.date_copied

/-- info: 'SvelteReactivity.Pkg04State11.rest_copied' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg04State11.rest_copied

/-- info: 'SvelteReactivity.Pkg04State11.under_copied' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg04State11.under_copied

/-- info: 'SvelteReactivity.Pkg04State11.strip_le' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg04State11.strip_le

/-- info: 'SvelteReactivity.Pkg04State11.proto_lt' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg04State11.proto_lt

/-- info: 'SvelteReactivity.Pkg04State11.up_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg04State11.up_iff

/-- info: 'SvelteReactivity.Pkg04State11.inst_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg04State11.inst_iff

/-- info: 'SvelteReactivity.Pkg04State11.map_step' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg04State11.map_step

/-- info: 'SvelteReactivity.Pkg04State11.set_step' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg04State11.set_step

/-- info: 'SvelteReactivity.Pkg04State11.step_of' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg04State11.step_of

/-- info: 'SvelteReactivity.Pkg04State11.proxy_step' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg04State11.proxy_step

/-- info: 'SvelteReactivity.Pkg04State11.proxy_step_ext' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg04State11.proxy_step_ext

/-- info: 'SvelteReactivity.Pkg04State11.kept_after' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg04State11.kept_after

/-- info: 'SvelteReactivity.Pkg04State11.reads_only' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg04State11.reads_only

/-- info: 'SvelteReactivity.Pkg04State11.plain_keys' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg04State11.plain_keys

/-- info: 'SvelteReactivity.Pkg04State11.getter_value' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg04State11.getter_value

/-- info: 'SvelteReactivity.Pkg04State11.copy_open' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg04State11.copy_open

/-- info: 'SvelteReactivity.Pkg04State11.putEntry_new' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg04State11.putEntry_new

/-- info: 'SvelteReactivity.Pkg04State11.buildMap_go' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg04State11.buildMap_go

/-- info: 'SvelteReactivity.Pkg04State11.buildMap_same' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg04State11.buildMap_same

/-- info: 'SvelteReactivity.Pkg04State11.buildSet_go' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg04State11.buildSet_go

/-- info: 'SvelteReactivity.Pkg04State11.buildSet_same' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg04State11.buildSet_same

/-- info: 'SvelteReactivity.Pkg04State11.new_map' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg04State11.new_map

/-- info: 'SvelteReactivity.Pkg04State11.new_set' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg04State11.new_set

/-- info: 'SvelteReactivity.Pkg04State11.map_same' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg04State11.map_same

/-- info: 'SvelteReactivity.Pkg04State11.set_same' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg04State11.set_same

/-- info: 'SvelteReactivity.Pkg04State11.new_date' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg04State11.new_date

/-- info: 'SvelteReactivity.Pkg04State11.new_date_ho' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg04State11.new_date_ho

/-- info: 'SvelteReactivity.Pkg04State11.new_svelte_date' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg04State11.new_svelte_date

/-- info: 'SvelteReactivity.Pkg04State11.snapshot_map' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg04State11.snapshot_map

/-- info: 'SvelteReactivity.Pkg04State11.snapshot_set' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg04State11.snapshot_set

/-- info: 'SvelteReactivity.Pkg04State11.exec_err' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg04State11.exec_err

/-- info: 'SvelteReactivity.Pkg04State11.iteration_throws' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg04State11.iteration_throws

/-- info: 'SvelteReactivity.Pkg04State11.not_a_map' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg04State11.not_a_map

/-- info: 'SvelteReactivity.Pkg04State11.not_a_set' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg04State11.not_a_set

/-- info: 'SvelteReactivity.Pkg04State11.never_copied' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg04State11.never_copied

/-- info: 'SvelteReactivity.Pkg04State11.json_steps' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg04State11.json_steps

/-- info: 'SvelteReactivity.Pkg04State11.ext_json' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg04State11.ext_json

/-- info: 'SvelteReactivity.Pkg04State11.json_has' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg04State11.json_has

/-- info: 'SvelteReactivity.Pkg04State11.json_no' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg04State11.json_no

/-- info: 'SvelteReactivity.Pkg04State11.json_copied' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg04State11.json_copied

/-- info: 'SvelteReactivity.Pkg04State11.plain_not_called' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg04State11.plain_not_called

/-- info: 'SvelteReactivity.Pkg04State11.rest_clone' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg04State11.rest_clone

/-- info: 'SvelteReactivity.Pkg04State11.target_returned' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg04State11.target_returned

/-- info: 'SvelteReactivity.Pkg04State11.target_kept' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg04State11.target_kept

/-- info: 'SvelteReactivity.Pkg04State11.SVals.scps' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg04State11.SVals.scps

/-- info: 'SvelteReactivity.Pkg04State11.SProps.keys' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg04State11.SProps.keys

/-- info: 'SvelteReactivity.Pkg04State11.SProps.vals' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg04State11.SProps.vals

/-- info: 'SvelteReactivity.Pkg04State11.pairs_map' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg04State11.pairs_map

/-- info: 'SvelteReactivity.Pkg04State11.pairs_flat_pairs' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg04State11.pairs_flat_pairs

/-- info: 'SvelteReactivity.Pkg04State11.node_out' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg04State11.node_out

/-- info: 'SvelteReactivity.Pkg04State11.cloned_obj' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg04State11.cloned_obj

/-- info: 'SvelteReactivity.Pkg04State11.other_copied' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg04State11.other_copied

/-- info: 'SvelteReactivity.Pkg04State11.instance_copied' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg04State11.instance_copied

/-- info: 'SvelteReactivity.Pkg04State11.foreign_map' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg04State11.foreign_map

/-- info: 'SvelteReactivity.Pkg04State11.foreign_set' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg04State11.foreign_set

/-- info: 'SvelteReactivity.Pkg04State11.uncloneable_kept' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg04State11.uncloneable_kept

/-- info: 'SvelteReactivity.Pkg04State11.warned' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg04State11.warned

/-- info: 'SvelteReactivity.Pkg04State11.lost_recorded' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg04State11.lost_recorded

/-- info: 'SvelteReactivity.Pkg04State11.un_fails_all' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg04State11.un_fails_all

/-- info: 'SvelteReactivity.Pkg04State11.one_warning' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg04State11.one_warning

/-- info: 'SvelteReactivity.Pkg04State11.warns_once' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg04State11.warns_once

/-- info: 'SvelteReactivity.Pkg04State11.prod_silent' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg04State11.prod_silent

/-- info: 'SvelteReactivity.Pkg04State11.ignored_silent' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg04State11.ignored_silent

/-- info: 'SvelteReactivity.Pkg04State11.rest_of_prim' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg04State11.rest_of_prim

/-- info: 'SvelteReactivity.Pkg04State11.leaf_of' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg04State11.leaf_of

/-- info: 'SvelteReactivity.Pkg04State11.leaf_prim' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg04State11.leaf_prim

/-- info: 'SvelteReactivity.Pkg04State11.leaf_undef' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg04State11.leaf_undef

/-- info: 'SvelteReactivity.Pkg04State11.leaf_sym' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg04State11.leaf_sym

/-- info: 'SvelteReactivity.Pkg04State11.leaf_func' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg04State11.leaf_func

/-- info: 'SvelteReactivity.Pkg04State11.snapshot_ret' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg04State11.snapshot_ret

/-- info: 'SvelteReactivity.Pkg04State11.leaf_snapshot' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg04State11.leaf_snapshot

/-- info: 'SvelteReactivity.Pkg04State11.prim_copied' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg04State11.prim_copied

/-- info: 'SvelteReactivity.Pkg04State11.flat_keys' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg04State11.flat_keys

/-- info: 'SvelteReactivity.Pkg04State11.flat_copied' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg04State11.flat_copied

/-- info: 'SvelteReactivity.Pkg04State11.flat_ser' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg04State11.flat_ser

/-- info: 'SvelteReactivity.Pkg04State11.instance_flat' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg04State11.instance_flat

/-- info: 'SvelteReactivity.Pkg04State11.prm_evalE' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg04State11.prm_evalE

/-- info: 'SvelteReactivity.Pkg04State11.prm_evalL' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg04State11.prm_evalL

/-- info: 'SvelteReactivity.Pkg04State11.prm_evalS' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg04State11.prm_evalS

/-- info: 'SvelteReactivity.Pkg04State11.prm_evalStm' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg04State11.prm_evalStm

/-- info: 'SvelteReactivity.Pkg04State11.mute_catch' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg04State11.mute_catch

/-- info: 'SvelteReactivity.Pkg04State11.kind_catch' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg04State11.kind_catch

/-- info: 'SvelteReactivity.Pkg04State11.kind_alloc' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg04State11.kind_alloc

/-- info: 'SvelteReactivity.Pkg04State11.stm_silent' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg04State11.stm_silent

/-- info: 'SvelteReactivity.Pkg04State11.stm_prod' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg04State11.stm_prod

/-- info: 'SvelteReactivity.Pkg04State11.evalE_keeps' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg04State11.evalE_keeps

/-- info: 'SvelteReactivity.Pkg04State11.goes_stays' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg04State11.goes_stays

/-- info: 'SvelteReactivity.Pkg04State11.goes_src' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg04State11.goes_src

/-- info: 'SvelteReactivity.Pkg04State11.tracked_mid' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg04State11.tracked_mid

/-- info: 'SvelteReactivity.Pkg04State11.InRun.start' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg04State11.InRun.start

/-- info: 'SvelteReactivity.Pkg04State11.read_tracked' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg04State11.read_tracked

/-- info: 'SvelteReactivity.Pkg04State11.propOf_key' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg04State11.propOf_key

/-- info: 'SvelteReactivity.Pkg04State11.copied_tracked' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg04State11.copied_tracked

/-- info: 'SvelteReactivity.Pkg04State11.keys_tracked' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg04State11.keys_tracked

/-- info: 'SvelteReactivity.Pkg04State11.snapshot_depends' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg04State11.snapshot_depends

/-- info: 'SvelteReactivity.Pkg04State11.effect_depends' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg04State11.effect_depends

/-- info: 'SvelteReactivity.Pkg04State11.Examples.fns_keep' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg04State11.Examples.fns_keep

/-- info: 'SvelteReactivity.Pkg04State11.Examples.prims_keep' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg04State11.Examples.prims_keep

/-- info: 'SvelteReactivity.Pkg04State11.Examples.env_kind' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg04State11.Examples.env_kind

/-- info: 'SvelteReactivity.Pkg04State11.Examples.env_mute' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg04State11.Examples.env_mute

/-- info: 'SvelteReactivity.Pkg04State11.Examples.stays_same' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg04State11.Examples.stays_same

/-- info: 'SvelteReactivity.Pkg04State11.Examples.env_stays' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg04State11.Examples.env_stays

/-- info: 'SvelteReactivity.Pkg04State11.Examples.env_src' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg04State11.Examples.env_src

/-- info: 'SvelteReactivity.Pkg04State11.Examples.env_keeps' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg04State11.Examples.env_keeps

/-- info: 'SvelteReactivity.Pkg04State11.Examples.foot_ok' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg04State11.Examples.foot_ok

/-- info: 'SvelteReactivity.Pkg04State11.Examples.normal_back' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg04State11.Examples.normal_back

/-- info: 'SvelteReactivity.Pkg04State11.Examples.heap_layered' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg04State11.Examples.heap_layered

/-- info: 'SvelteReactivity.Pkg04State11.Examples.env_C' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg04State11.Examples.env_C

/-- info: 'SvelteReactivity.Pkg04State11.Examples.types_C' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg04State11.Examples.types_C

/-- info: 'SvelteReactivity.Pkg04State11.Examples.realm_C' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg04State11.Examples.realm_C

/-- info: 'SvelteReactivity.Pkg04State11.Examples.check_taken' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg04State11.Examples.check_taken

/-- info: 'SvelteReactivity.Pkg04State11.Examples.cycle_completes' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg04State11.Examples.cycle_completes

/-- info: 'SvelteReactivity.Pkg04State11.Examples.has_json' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg04State11.Examples.has_json

/-- info: 'SvelteReactivity.Pkg04State11.Examples.no_json' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg04State11.Examples.no_json

/-- info: 'SvelteReactivity.Pkg04State11.Examples.un_10' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg04State11.Examples.un_10

/-- info: 'SvelteReactivity.Pkg04State11.list_some' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg04State11.list_some

/-- info: 'SvelteReactivity.Pkg04State11.keys_some' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg04State11.keys_some

/-- info: 'SvelteReactivity.Pkg04State11.serial_some' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg04State11.serial_some

/-- info: 'SvelteReactivity.Pkg04State11.clonable_structured' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg04State11.clonable_structured

/-- info: 'SvelteReactivity.Pkg04State11.clonable_kept' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg04State11.clonable_kept

/-- info: 'SvelteReactivity.Pkg04State11.clonable_cloned' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg04State11.clonable_cloned

/-- info: 'SvelteReactivity.Pkg04State11.instance_cloned' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg04State11.instance_cloned

/-- info: 'SvelteReactivity.Pkg04State11.clonable_silent' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg04State11.clonable_silent

/-- info: 'SvelteReactivity.Pkg04State11.todo_keep' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg04State11.todo_keep

/-- info: 'SvelteReactivity.Pkg04State11.todo_add' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg04State11.todo_add

/-- info: 'SvelteReactivity.Pkg04State11.clone_keep' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg04State11.clone_keep

/-- info: 'SvelteReactivity.Pkg04State11.idx_completes' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg04State11.idx_completes

/-- info: 'SvelteReactivity.Pkg04State11.keys_completes' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg04State11.keys_completes

/-- info: 'SvelteReactivity.Pkg04State11.clone_completes' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg04State11.clone_completes

/-- info: 'SvelteReactivity.Pkg04State11.snapshot_completes' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg04State11.snapshot_completes

/-- info: 'SvelteReactivity.Pkg04State11.done_leaf' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg04State11.done_leaf

/-- info: 'SvelteReactivity.Pkg04State11.done_prim' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg04State11.done_prim

/-- info: 'SvelteReactivity.Pkg04State11.propOf_mem' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg04State11.propOf_mem

/-- info: 'SvelteReactivity.Pkg04State11.graph_completes' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg04State11.graph_completes

/-- info: 'SvelteReactivity.Pkg04State11.not_cached' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg04State11.not_cached

/-- info: 'SvelteReactivity.Pkg04State11.clone_anew' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg04State11.clone_anew

/-- info: 'SvelteReactivity.Pkg04State11.copied_twice' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg04State11.copied_twice

/-- info: 'SvelteReactivity.Pkg04State11.Examples.graph_ok' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg04State11.Examples.graph_ok

/-- info: 'SvelteReactivity.Pkg04State11.Examples.clonable_C' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg04State11.Examples.clonable_C

/-- info: 'SvelteReactivity.Pkg04State11.date_step' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg04State11.date_step

/-- info: 'SvelteReactivity.Pkg04State11.fun_step' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg04State11.fun_step

/-- info: 'SvelteReactivity.Pkg04State11.not_a_date' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg04State11.not_a_date

/-- info: 'SvelteReactivity.Pkg04State11.date_never_copied' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg04State11.date_never_copied

/-- info: 'SvelteReactivity.Pkg04State11.nodate_copied' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg04State11.nodate_copied
