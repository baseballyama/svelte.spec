/-
  Annex D.1, state extension: axiom audit (sec-annex-d-lean-state-ext). Each `#guard_msgs` fails
  the build if a theorem of the files `StateExt*.lean` depends on anything beyond Lean's standard
  axioms (`propext`, `Classical.choice`, `Quot.sound`), for example `sorryAx`. The list covers
  every theorem of those files (structure projections and the lemmas that Lean generates are left
  out).
-/
import SvelteReactivity.StateExtMore
import SvelteReactivity.StateExtCommand
import SvelteReactivity.StateExtNested

/-- info: 'SvelteReactivity.StateExt.Prg.All.bind' does not depend on any axioms -/
#guard_msgs in #print axioms SvelteReactivity.StateExt.Prg.All.bind

/-- info: 'SvelteReactivity.StateExt.topRun_reachable' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteReactivity.StateExt.topRun_reachable

/-- info: 'SvelteReactivity.StateExt.sreach_base' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteReactivity.StateExt.sreach_base

/-- info: 'SvelteReactivity.StateExt.std_of' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteReactivity.StateExt.std_of

/-- info: 'SvelteReactivity.StateExt.sx_no_lost_updates' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteReactivity.StateExt.sx_no_lost_updates

/-- info: 'SvelteReactivity.StateExt.sx_clean_effects_current' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteReactivity.StateExt.sx_clean_effects_current

/-- info: 'SvelteReactivity.StateExt.sx_dirty_scheduled' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteReactivity.StateExt.sx_dirty_scheduled

/-- info: 'SvelteReactivity.StateExt.sx_lifecycle' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteReactivity.StateExt.sx_lifecycle

/-- info: 'SvelteReactivity.StateExt.lookup_isSome_iff' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteReactivity.StateExt.lookup_isSome_iff

/-- info: 'SvelteReactivity.StateExt.sigs_record' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteReactivity.StateExt.sigs_record

/-- info: 'SvelteReactivity.StateExt.set_src_val_eq' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteReactivity.StateExt.set_src_val_eq

/-- info: 'SvelteReactivity.StateExt.execEff_toEff' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteReactivity.StateExt.execEff_toEff

/-- info: 'SvelteReactivity.StateExt.execEff_finish' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteReactivity.StateExt.execEff_finish

/-- info: 'SvelteReactivity.StateExt.selfInval_effDeps' does not depend on any axioms -/
#guard_msgs in #print axioms SvelteReactivity.StateExt.selfInval_effDeps

/-- info: 'SvelteReactivity.StateExt.react_run_deps' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteReactivity.StateExt.react_run_deps

/-- info: 'SvelteReactivity.StateExt.Prg.exec_bind' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteReactivity.StateExt.Prg.exec_bind

/-- info: 'SvelteReactivity.StateExt.M.pure_eq' does not depend on any axioms -/
#guard_msgs in #print axioms SvelteReactivity.StateExt.M.pure_eq

/-- info: 'SvelteReactivity.StateExt.M.bind_eq' does not depend on any axioms -/
#guard_msgs in #print axioms SvelteReactivity.StateExt.M.bind_eq

/-- info: 'SvelteReactivity.StateExt.M.pure_app' does not depend on any axioms -/
#guard_msgs in #print axioms SvelteReactivity.StateExt.M.pure_app

/-- info: 'SvelteReactivity.StateExt.M.pure_app'' does not depend on any axioms -/
#guard_msgs in #print axioms SvelteReactivity.StateExt.M.pure_app'

/-- info: 'SvelteReactivity.StateExt.M.getH_app' does not depend on any axioms -/
#guard_msgs in #print axioms SvelteReactivity.StateExt.M.getH_app

/-- info: 'SvelteReactivity.StateExt.M.throw_app' does not depend on any axioms -/
#guard_msgs in #print axioms SvelteReactivity.StateExt.M.throw_app

/-- info: 'SvelteReactivity.StateExt.Prg.bind_ret' does not depend on any axioms -/
#guard_msgs in #print axioms SvelteReactivity.StateExt.Prg.bind_ret

/-- info: 'SvelteReactivity.StateExt.lset_self' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteReactivity.StateExt.lset_self

/-- info: 'SvelteReactivity.StateExt.lset_length' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteReactivity.StateExt.lset_length

/-- info: 'SvelteReactivity.StateExt.pget_src' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteReactivity.StateExt.pget_src

/-- info: 'SvelteReactivity.StateExt.pget_src_untracked' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteReactivity.StateExt.pget_src_untracked

/-- info: 'SvelteReactivity.StateExt.tHas_of_gop' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteReactivity.StateExt.tHas_of_gop

/-- info: 'SvelteReactivity.StateExt.pget_accessor' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteReactivity.StateExt.pget_accessor

/-- info: 'SvelteReactivity.StateExt.pget_nonwritable' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteReactivity.StateExt.pget_nonwritable

/-- info: 'SvelteReactivity.StateExt.pget_inherited' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteReactivity.StateExt.pget_inherited

/-- info: 'SvelteReactivity.StateExt.initOf_append_fresh' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteReactivity.StateExt.initOf_append_fresh

/-- info: 'SvelteReactivity.StateExt.pget_missing' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteReactivity.StateExt.pget_missing

/-- info: 'SvelteReactivity.StateExt.checkMutation_ok' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteReactivity.StateExt.checkMutation_ok

/-- info: 'SvelteReactivity.StateExt.checkMutation_unsafe' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteReactivity.StateExt.checkMutation_unsafe

/-- info: 'SvelteReactivity.StateExt.pset_nonwritable' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteReactivity.StateExt.pset_nonwritable

/-- info: 'SvelteReactivity.StateExt.pset_inherited_ignored' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteReactivity.StateExt.pset_inherited_ignored

/-- info: 'SvelteReactivity.StateExt.bumpV_ne' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteReactivity.StateExt.bumpV_ne

/-- info: 'SvelteReactivity.StateExt.pset_inherited_creates' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteReactivity.StateExt.pset_inherited_creates

/-- info: 'SvelteReactivity.StateExt.Mono.refl' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteReactivity.StateExt.Mono.refl

/-- info: 'SvelteReactivity.StateExt.Mono.trans' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteReactivity.StateExt.Mono.trans

/-- info: 'SvelteReactivity.StateExt.Prg.All.imp' does not depend on any axioms -/
#guard_msgs in #print axioms SvelteReactivity.StateExt.Prg.All.imp

/-- info: 'SvelteReactivity.StateExt.Good.ret' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteReactivity.StateExt.Good.ret

/-- info: 'SvelteReactivity.StateExt.Good.pure' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteReactivity.StateExt.Good.pure

/-- info: 'SvelteReactivity.StateExt.Good.pure'' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteReactivity.StateExt.Good.pure'

/-- info: 'SvelteReactivity.StateExt.Good.throw' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteReactivity.StateExt.Good.throw

/-- info: 'SvelteReactivity.StateExt.Good.bind' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteReactivity.StateExt.Good.bind

/-- info: 'SvelteReactivity.StateExt.Good.bind'' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteReactivity.StateExt.Good.bind'

/-- info: 'SvelteReactivity.StateExt.Good.getS' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteReactivity.StateExt.Good.getS

/-- info: 'SvelteReactivity.StateExt.Good.peekS' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteReactivity.StateExt.Good.peekS

/-- info: 'SvelteReactivity.StateExt.Good.setS' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteReactivity.StateExt.Good.setS

/-- info: 'SvelteReactivity.StateExt.Good.getH' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteReactivity.StateExt.Good.getH

/-- info: 'SvelteReactivity.StateExt.Good.ofH' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteReactivity.StateExt.Good.ofH

/-- info: 'SvelteReactivity.StateExt.allSrcs_mem' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteReactivity.StateExt.allSrcs_mem

/-- info: 'SvelteReactivity.StateExt.allSrcs_append' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteReactivity.StateExt.allSrcs_append

/-- info: 'SvelteReactivity.StateExt.allSrcs_lset_perm' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteReactivity.StateExt.allSrcs_lset_perm

/-- info: 'SvelteReactivity.StateExt.lset_getElem?_ne' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteReactivity.StateExt.lset_getElem?_ne

/-- info: 'SvelteReactivity.StateExt.lset_getElem?_self'' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteReactivity.StateExt.lset_getElem?_self'

/-- info: 'SvelteReactivity.StateExt.kindOf_ext' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteReactivity.StateExt.kindOf_ext

/-- info: 'SvelteReactivity.StateExt.WF.newSrc_mono' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteReactivity.StateExt.WF.newSrc_mono

/-- info: 'SvelteReactivity.StateExt.Good.newSrc' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteReactivity.StateExt.Good.newSrc

/-- info: 'SvelteReactivity.StateExt.addSource_eq' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteReactivity.StateExt.addSource_eq

/-- info: 'SvelteReactivity.StateExt.WF.addSrc' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteReactivity.StateExt.WF.addSrc

/-- info: 'SvelteReactivity.StateExt.Good.createProp' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteReactivity.StateExt.Good.createProp

/-- info: 'SvelteReactivity.StateExt.lt_of_getElem?_some' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteReactivity.StateExt.lt_of_getElem?_some

/-- info: 'SvelteReactivity.StateExt.WF.push' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteReactivity.StateExt.WF.push

/-- info: 'SvelteReactivity.StateExt.Good.proxifyO' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteReactivity.StateExt.Good.proxifyO

/-- info: 'SvelteReactivity.StateExt.Good.proxify' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteReactivity.StateExt.Good.proxify

/-- info: 'SvelteReactivity.StateExt.Prg.NoGet.bind' does not depend on any axioms -/
#guard_msgs in #print axioms SvelteReactivity.StateExt.Prg.NoGet.bind

/-- info: 'SvelteReactivity.StateExt.Prg.NoGet.tracked' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteReactivity.StateExt.Prg.NoGet.tracked

/-- info: 'SvelteReactivity.StateExt.NoGet.pure' does not depend on any axioms -/
#guard_msgs in #print axioms SvelteReactivity.StateExt.NoGet.pure

/-- info: 'SvelteReactivity.StateExt.NoGet.throw' does not depend on any axioms -/
#guard_msgs in #print axioms SvelteReactivity.StateExt.NoGet.throw

/-- info: 'SvelteReactivity.StateExt.NoGet.peekS' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteReactivity.StateExt.NoGet.peekS

/-- info: 'SvelteReactivity.StateExt.NoGet.bind' does not depend on any axioms -/
#guard_msgs in #print axioms SvelteReactivity.StateExt.NoGet.bind

/-- info: 'SvelteReactivity.StateExt.NoGet.presentKeys' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteReactivity.StateExt.NoGet.presentKeys

/-- info: 'SvelteReactivity.StateExt.NoGet.addedKeys' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteReactivity.StateExt.NoGet.addedKeys

/-- info: 'SvelteReactivity.StateExt.pownKeys_tracked' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteReactivity.StateExt.pownKeys_tracked

/-- info: 'SvelteReactivity.StateExt.toLen_obj' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteReactivity.StateExt.toLen_obj

/-- info: 'SvelteReactivity.StateExt.toLen_obj_range' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteReactivity.StateExt.toLen_obj_range

/-- info: 'SvelteReactivity.StateExt.pdefine_fixed' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteReactivity.StateExt.pdefine_fixed

/-- info: 'SvelteReactivity.StateExt.clone_map' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteReactivity.StateExt.clone_map

/-- info: 'SvelteReactivity.StateExt.clone_set' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteReactivity.StateExt.clone_set

/-- info: 'SvelteReactivity.StateExt.nested_length_owned' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteReactivity.StateExt.nested_length_owned

/-- info: 'SvelteReactivity.StateExt.nested_length_unowned' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteReactivity.StateExt.nested_length_unowned

/-! ### Freshness, the machine, writes and nested proxies (StateExtFresh, StateExtReach, StateExtWrite, StateExtNested) -/

/-- info: 'SvelteReactivity.StateExt.Fresh.next' does not depend on any axioms -/
#guard_msgs in #print axioms SvelteReactivity.StateExt.Fresh.next

/-- info: 'SvelteReactivity.StateExt.FreshOp.app' does not depend on any axioms -/
#guard_msgs in #print axioms SvelteReactivity.StateExt.FreshOp.app

/-- info: 'SvelteReactivity.StateExt.FreshOp.pure' does not depend on any axioms -/
#guard_msgs in #print axioms SvelteReactivity.StateExt.FreshOp.pure

/-- info: 'SvelteReactivity.StateExt.FreshOp.pure'' does not depend on any axioms -/
#guard_msgs in #print axioms SvelteReactivity.StateExt.FreshOp.pure'

/-- info: 'SvelteReactivity.StateExt.FreshOp.throw' does not depend on any axioms -/
#guard_msgs in #print axioms SvelteReactivity.StateExt.FreshOp.throw

/-- info: 'SvelteReactivity.StateExt.FreshOp.getH' does not depend on any axioms -/
#guard_msgs in #print axioms SvelteReactivity.StateExt.FreshOp.getH

/-- info: 'SvelteReactivity.StateExt.FreshOp.getS' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteReactivity.StateExt.FreshOp.getS

/-- info: 'SvelteReactivity.StateExt.FreshOp.peekS' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteReactivity.StateExt.FreshOp.peekS

/-- info: 'SvelteReactivity.StateExt.FreshOp.setS' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteReactivity.StateExt.FreshOp.setS

/-- info: 'SvelteReactivity.StateExt.FreshOp.newSrc' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteReactivity.StateExt.FreshOp.newSrc

/-- info: 'SvelteReactivity.StateExt.FreshOp.bind' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteReactivity.StateExt.FreshOp.bind

/-- info: 'SvelteReactivity.StateExt.FreshOp.bind'' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteReactivity.StateExt.FreshOp.bind'

/-- info: 'SvelteReactivity.StateExt.FreshOp.keep' does not depend on any axioms -/
#guard_msgs in #print axioms SvelteReactivity.StateExt.FreshOp.keep

/-- info: 'SvelteReactivity.StateExt.FreshOp.bindR' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteReactivity.StateExt.FreshOp.bindR

/-- info: 'SvelteReactivity.StateExt.FreshOp.bindR'' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteReactivity.StateExt.FreshOp.bindR'

/-- info: 'SvelteReactivity.StateExt.fresh_addSource' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteReactivity.StateExt.fresh_addSource

/-- info: 'SvelteReactivity.StateExt.fresh_createProp' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteReactivity.StateExt.fresh_createProp

/-- info: 'SvelteReactivity.StateExt.fresh_checkMutation' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteReactivity.StateExt.fresh_checkMutation

/-- info: 'SvelteReactivity.StateExt.fresh_setPrx' depends on axioms: [Quot.sound] -/
#guard_msgs in #print axioms SvelteReactivity.StateExt.fresh_setPrx

/-- info: 'SvelteReactivity.StateExt.fresh_setPrx_pure' depends on axioms: [Quot.sound] -/
#guard_msgs in #print axioms SvelteReactivity.StateExt.fresh_setPrx_pure

/-- info: 'SvelteReactivity.StateExt.fresh_mkProxyO' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteReactivity.StateExt.fresh_mkProxyO

/-- info: 'SvelteReactivity.StateExt.fresh_proxifyO' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteReactivity.StateExt.fresh_proxifyO

/-- info: 'SvelteReactivity.StateExt.fresh_proxify' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteReactivity.StateExt.fresh_proxify

/-- info: 'SvelteReactivity.StateExt.fresh_tGet' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteReactivity.StateExt.fresh_tGet

/-- info: 'SvelteReactivity.StateExt.fresh_initial' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteReactivity.StateExt.fresh_initial

/-- info: 'SvelteReactivity.StateExt.fresh_pget' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteReactivity.StateExt.fresh_pget

/-- info: 'SvelteReactivity.StateExt.fresh_toLen' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteReactivity.StateExt.fresh_toLen

/-- info: 'SvelteReactivity.StateExt.fresh_truncOne' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteReactivity.StateExt.fresh_truncOne

/-- info: 'SvelteReactivity.StateExt.fresh_truncate' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteReactivity.StateExt.fresh_truncate

/-- info: 'SvelteReactivity.StateExt.fresh_extendLen' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteReactivity.StateExt.fresh_extendLen

/-- info: 'SvelteReactivity.StateExt.fresh_bumpVersion' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteReactivity.StateExt.fresh_bumpVersion

/-- info: 'SvelteReactivity.StateExt.fresh_psetTail' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteReactivity.StateExt.fresh_psetTail

/-- info: 'SvelteReactivity.StateExt.fresh_pset' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteReactivity.StateExt.fresh_pset

/-- info: 'SvelteReactivity.StateExt.fresh_proxySet' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteReactivity.StateExt.fresh_proxySet

/-- info: 'SvelteReactivity.StateExt.fresh_phas' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteReactivity.StateExt.fresh_phas

/-- info: 'SvelteReactivity.StateExt.fresh_pgop' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteReactivity.StateExt.fresh_pgop

/-- info: 'SvelteReactivity.StateExt.fresh_pdefine' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteReactivity.StateExt.fresh_pdefine

/-- info: 'SvelteReactivity.StateExt.fresh_pdelete' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteReactivity.StateExt.fresh_pdelete

/-- info: 'SvelteReactivity.StateExt.fresh_presentKeys' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteReactivity.StateExt.fresh_presentKeys

/-- info: 'SvelteReactivity.StateExt.fresh_addedKeys' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteReactivity.StateExt.fresh_addedKeys

/-- info: 'SvelteReactivity.StateExt.fresh_pownKeys' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteReactivity.StateExt.fresh_pownKeys

/-- info: 'SvelteReactivity.StateExt.fresh_vGet' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteReactivity.StateExt.fresh_vGet

/-- info: 'SvelteReactivity.StateExt.fresh_vHas' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteReactivity.StateExt.fresh_vHas

/-- info: 'SvelteReactivity.StateExt.fresh_vSet' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteReactivity.StateExt.fresh_vSet

/-- info: 'SvelteReactivity.StateExt.fresh_vDelete' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteReactivity.StateExt.fresh_vDelete

/-- info: 'SvelteReactivity.StateExt.fresh_vOwnKeys' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteReactivity.StateExt.fresh_vOwnKeys

/-- info: 'SvelteReactivity.StateExt.fresh_vGop' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteReactivity.StateExt.fresh_vGop

/-- info: 'SvelteReactivity.StateExt.fresh_vKeys_go' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteReactivity.StateExt.fresh_vKeys_go

/-- info: 'SvelteReactivity.StateExt.fresh_vKeys' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteReactivity.StateExt.fresh_vKeys

/-- info: 'SvelteReactivity.StateExt.fresh_untrack' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteReactivity.StateExt.fresh_untrack

/-- info: 'SvelteReactivity.StateExt.fresh_allocObj' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteReactivity.StateExt.fresh_allocObj

/-- info: 'SvelteReactivity.StateExt.fresh_fillObj' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteReactivity.StateExt.fresh_fillObj

/-- info: 'SvelteReactivity.StateExt.fresh_warn' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteReactivity.StateExt.fresh_warn

/-- info: 'SvelteReactivity.StateExt.fresh_cloneIdx' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteReactivity.StateExt.fresh_cloneIdx

/-- info: 'SvelteReactivity.StateExt.fresh_cloneKeys' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteReactivity.StateExt.fresh_cloneKeys

/-- info: 'SvelteReactivity.StateExt.fresh_clone' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteReactivity.StateExt.fresh_clone

/-- info: 'SvelteReactivity.StateExt.fresh_snapshot' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteReactivity.StateExt.fresh_snapshot

/-- info: 'SvelteReactivity.StateExt.pget_missing_fresh' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteReactivity.StateExt.pget_missing_fresh

/-- info: 'SvelteReactivity.StateExt.pset_inherited_creates_fresh' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteReactivity.StateExt.pset_inherited_creates_fresh

/-- info: 'SvelteReactivity.StateExt.SrcOk.congr' does not depend on any axioms -/
#guard_msgs in #print axioms SvelteReactivity.StateExt.SrcOk.congr

/-- info: 'SvelteReactivity.StateExt.selfInval_src' does not depend on any axioms -/
#guard_msgs in #print axioms SvelteReactivity.StateExt.selfInval_src

/-- info: 'SvelteReactivity.StateExt.recheck_src' does not depend on any axioms -/
#guard_msgs in #print axioms SvelteReactivity.StateExt.recheck_src

/-- info: 'SvelteReactivity.StateExt.selfInvalIf_src' does not depend on any axioms -/
#guard_msgs in #print axioms SvelteReactivity.StateExt.selfInvalIf_src

/-- info: 'SvelteReactivity.StateExt.runEff_src' does not depend on any axioms -/
#guard_msgs in #print axioms SvelteReactivity.StateExt.runEff_src

/-- info: 'SvelteReactivity.StateExt.runEff_td' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteReactivity.StateExt.runEff_td

/-- info: 'SvelteReactivity.StateExt.ok_runEff' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteReactivity.StateExt.ok_runEff

/-- info: 'SvelteReactivity.StateExt.runTeardown_none' does not depend on any axioms -/
#guard_msgs in #print axioms SvelteReactivity.StateExt.runTeardown_none

/-- info: 'SvelteReactivity.StateExt.ok_destroyTail' does not depend on any axioms -/
#guard_msgs in #print axioms SvelteReactivity.StateExt.ok_destroyTail

/-- info: 'SvelteReactivity.StateExt.ok_destroy' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteReactivity.StateExt.ok_destroy

/-- info: 'SvelteReactivity.StateExt.ok_destroyKids' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteReactivity.StateExt.ok_destroyKids

/-- info: 'SvelteReactivity.StateExt.ok_fresh' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteReactivity.StateExt.ok_fresh

/-- info: 'SvelteReactivity.StateExt.ok_runBody' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteReactivity.StateExt.ok_runBody

/-- info: 'SvelteReactivity.StateExt.ok_boundaryUp' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteReactivity.StateExt.ok_boundaryUp

/-- info: 'SvelteReactivity.StateExt.ok_invokeBoundary' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteReactivity.StateExt.ok_invokeBoundary

/-- info: 'SvelteReactivity.StateExt.ok_handleError' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteReactivity.StateExt.ok_handleError

/-- info: 'SvelteReactivity.StateExt.ok_runEffect' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteReactivity.StateExt.ok_runEffect

/-- info: 'SvelteReactivity.StateExt.isDirtyEff_src' does not depend on any axioms -/
#guard_msgs in #print axioms SvelteReactivity.StateExt.isDirtyEff_src

/-- info: 'SvelteReactivity.StateExt.isDirtyEff_td' does not depend on any axioms -/
#guard_msgs in #print axioms SvelteReactivity.StateExt.isDirtyEff_td

/-- info: 'SvelteReactivity.StateExt.ok_visit' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteReactivity.StateExt.ok_visit

/-- info: 'SvelteReactivity.StateExt.ok_visits' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteReactivity.StateExt.ok_visits

/-- info: 'SvelteReactivity.StateExt.ok_step' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteReactivity.StateExt.ok_step

/-- info: 'SvelteReactivity.StateExt.ok_flushOk' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteReactivity.StateExt.ok_flushOk

/-- info: 'SvelteReactivity.StateExt.ok_flushDepth' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteReactivity.StateExt.ok_flushDepth

/-- info: 'SvelteReactivity.StateExt.ok_flushError' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteReactivity.StateExt.ok_flushError

/-- info: 'SvelteReactivity.StateExt.ok_destroyTop' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteReactivity.StateExt.ok_destroyTop

/-- info: 'SvelteReactivity.StateExt.ok_createTop' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteReactivity.StateExt.ok_createTop

/-- info: 'SvelteReactivity.StateExt.ok_pause' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteReactivity.StateExt.ok_pause

/-- info: 'SvelteReactivity.StateExt.ok_resumeRec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteReactivity.StateExt.ok_resumeRec

/-- info: 'SvelteReactivity.StateExt.ok_resume' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteReactivity.StateExt.ok_resume

/-- info: 'SvelteReactivity.StateExt.ok_suspend' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteReactivity.StateExt.ok_suspend

/-- info: 'SvelteReactivity.StateExt.ok_resumeOwned' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteReactivity.StateExt.ok_resumeOwned

/-- info: 'SvelteReactivity.StateExt.svEq_mem' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteReactivity.StateExt.svEq_mem

/-- info: 'SvelteReactivity.StateExt.Fresh.startRun' does not depend on any axioms -/
#guard_msgs in #print axioms SvelteReactivity.StateExt.Fresh.startRun

/-- info: 'SvelteReactivity.StateExt.Fresh.endRun' does not depend on any axioms -/
#guard_msgs in #print axioms SvelteReactivity.StateExt.Fresh.endRun

/-- info: 'SvelteReactivity.StateExt.cellFresh_finish' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteReactivity.StateExt.cellFresh_finish

/-- info: 'SvelteReactivity.StateExt.cellFresh_runEff' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteReactivity.StateExt.cellFresh_runEff

/-- info: 'SvelteReactivity.StateExt.topRun_toEff' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteReactivity.StateExt.topRun_toEff

/-- info: 'SvelteReactivity.StateExt.cellFresh_top' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteReactivity.StateExt.cellFresh_top

/-- info: 'SvelteReactivity.StateExt.preach_sreach' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteReactivity.StateExt.preach_sreach

/-- info: 'SvelteReactivity.StateExt.preach_fresh' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteReactivity.StateExt.preach_fresh

/-- info: 'SvelteReactivity.StateExt.run_fresh' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteReactivity.StateExt.run_fresh

/-- info: 'SvelteReactivity.StateExt.react_missing_dep' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteReactivity.StateExt.react_missing_dep

/-- info: 'SvelteReactivity.StateExt.Prg.Changes.bind' does not depend on any axioms -/
#guard_msgs in #print axioms SvelteReactivity.StateExt.Prg.Changes.bind

/-- info: 'SvelteReactivity.StateExt.topRun_sched_mono' depends on axioms: [Quot.sound] -/
#guard_msgs in #print axioms SvelteReactivity.StateExt.topRun_sched_mono

/-- info: 'SvelteReactivity.StateExt.topRun_changes_sched' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteReactivity.StateExt.topRun_changes_sched

/-- info: 'SvelteReactivity.StateExt.top_write_schedules' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteReactivity.StateExt.top_write_schedules

/-- info: 'SvelteReactivity.StateExt.pset_changes' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteReactivity.StateExt.pset_changes

/-- info: 'SvelteReactivity.StateExt.proxy_write_reruns' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteReactivity.StateExt.proxy_write_reruns

/-- info: 'SvelteReactivity.StateExt.initOf_append_skip' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteReactivity.StateExt.initOf_append_skip

/-- info: 'SvelteReactivity.StateExt.nested_length_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteReactivity.StateExt.nested_length_spec
