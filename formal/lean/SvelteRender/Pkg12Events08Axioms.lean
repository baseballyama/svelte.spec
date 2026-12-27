/-
  Annex D.6 (SvelteRender): axiom audit of the modules `Pkg12Events08*.lean`, in the form of
  sec-annex-d-lean-checking. Each `#guard_msgs` fails the build if a theorem depends on anything beyond
  Lean's standard axioms (`propext`, `Classical.choice`, `Quot.sound`). Every theorem of the modules is
  listed here.
-/
import SvelteRender.Pkg12Events08Examples

/-- info: 'SvelteRender.Pkg12Events08.Keep.refl' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteRender.Pkg12Events08.Keep.refl

/-- info: 'SvelteRender.Pkg12Events08.mem_listen' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg12Events08.mem_listen

/-- info: 'SvelteRender.Pkg12Events08.mem_register' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg12Events08.mem_register

/-- info: 'SvelteRender.Pkg12Events08.keep_step' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg12Events08.keep_step

/-- info: 'SvelteRender.Pkg12Events08.isRef_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg12Events08.isRef_iff

/-- info: 'SvelteRender.Pkg12Events08.op_base' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg12Events08.op_base

/-- info: 'SvelteRender.Pkg12Events08.managed_step' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg12Events08.managed_step

/-- info: 'SvelteRender.Pkg12Events08.addManaged_base' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg12Events08.addManaged_base

/-- info: 'SvelteRender.Pkg12Events08.removeRef_base' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg12Events08.removeRef_base

/-- info: 'SvelteRender.Pkg12Events08.removes_base' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg12Events08.removes_base

/-- info: 'SvelteRender.Pkg12Events08.drain_fold' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg12Events08.drain_fold

/-- info: 'SvelteRender.Pkg12Events08.drain_base' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg12Events08.drain_base

/-- info: 'SvelteRender.Pkg12Events08.Core.perm' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg12Events08.Core.perm

/-- info: 'SvelteRender.Pkg12Events08.Inv.perm' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg12Events08.Inv.perm

/-- info: 'SvelteRender.Pkg12Events08.Core.congr' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg12Events08.Core.congr

/-- info: 'SvelteRender.Pkg12Events08.Core.of_base' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg12Events08.Core.of_base

/-- info: 'SvelteRender.Pkg12Events08.Core.op' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg12Events08.Core.op

/-- info: 'SvelteRender.Pkg12Events08.Core.unique' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg12Events08.Core.unique

/-- info: 'SvelteRender.Pkg12Events08.Tab.src' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg12Events08.Tab.src

/-- info: 'SvelteRender.Pkg12Events08.Calmer.trans' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg12Events08.Calmer.trans

/-- info: 'SvelteRender.Pkg12Events08.Calmer.refl' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg12Events08.Calmer.refl

/-- info: 'SvelteRender.Pkg12Events08.delegate_size' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg12Events08.delegate_size

/-- info: 'SvelteRender.Pkg12Events08.isKey_ref' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg12Events08.isKey_ref

/-- info: 'SvelteRender.Pkg12Events08.ref_inj' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg12Events08.ref_inj

/-- info: 'SvelteRender.Pkg12Events08.applyKey_core' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg12Events08.applyKey_core

/-- info: 'SvelteRender.Pkg12Events08.applyKeys_core' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg12Events08.applyKeys_core

/-- info: 'SvelteRender.Pkg12Events08.nodup_eraseDups'' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg12Events08.nodup_eraseDups'

/-- info: 'SvelteRender.Pkg12Events08.val_none' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg12Events08.val_none

/-- info: 'SvelteRender.Pkg12Events08.applyAttrs_core' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg12Events08.applyAttrs_core

/-- info: 'SvelteRender.Pkg12Events08.Ev.refl' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg12Events08.Ev.refl

/-- info: 'SvelteRender.Pkg12Events08.Loose.back' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg12Events08.Loose.back

/-- info: 'SvelteRender.Pkg12Events08.Old.trans' does not depend on any axioms -/
#guard_msgs in #print axioms SvelteRender.Pkg12Events08.Old.trans

/-- info: 'SvelteRender.Pkg12Events08.Ev.trans' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg12Events08.Ev.trans

/-- info: 'SvelteRender.Pkg12Events08.Ev.perm' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg12Events08.Ev.perm

/-- info: 'SvelteRender.Pkg12Events08.Ev.start' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg12Events08.Ev.start

/-- info: 'SvelteRender.Pkg12Events08.Inv.tabs' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg12Events08.Inv.tabs

/-- info: 'SvelteRender.Pkg12Events08.unit_ev' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg12Events08.unit_ev

/-- info: 'SvelteRender.Pkg12Events08.newEl_core' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg12Events08.newEl_core

/-- info: 'SvelteRender.Pkg12Events08.mem_refs' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg12Events08.mem_refs

/-- info: 'SvelteRender.Pkg12Events08.tops_core' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg12Events08.tops_core

/-- info: 'SvelteRender.Pkg12Events08.destroy_ev' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg12Events08.destroy_ev

/-- info: 'SvelteRender.Pkg12Events08.buildItems_ev' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg12Events08.buildItems_ev

/-- info: 'SvelteRender.Pkg12Events08.build_ev' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg12Events08.build_ev

/-- info: 'SvelteRender.Pkg12Events08.flat_app' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteRender.Pkg12Events08.flat_app

/-- info: 'SvelteRender.Pkg12Events08.upd_ev' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg12Events08.upd_ev

/-- info: 'SvelteRender.Pkg12Events08.own_listener' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg12Events08.own_listener

/-- info: 'SvelteRender.Pkg12Events08.call_req' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg12Events08.call_req

/-- info: 'SvelteRender.Pkg12Events08.call_live' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg12Events08.call_live

/-- info: 'SvelteRender.Pkg12Events08.Good.refl' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg12Events08.Good.refl

/-- info: 'SvelteRender.Pkg12Events08.Good.trans' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg12Events08.Good.trans

/-- info: 'SvelteRender.Pkg12Events08.Ev.good' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg12Events08.Ev.good

/-- info: 'SvelteRender.Pkg12Events08.same_ev' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg12Events08.same_ev

/-- info: 'SvelteRender.Pkg12Events08.fire_good' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg12Events08.fire_good

/-- info: 'SvelteRender.Pkg12Events08.userOn_ev' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg12Events08.userOn_ev

/-- info: 'SvelteRender.Pkg12Events08.drain_ev' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg12Events08.drain_ev

/-- info: 'SvelteRender.Pkg12Events08.op_ev' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg12Events08.op_ev

/-- info: 'SvelteRender.Pkg12Events08.removeUser_ev' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg12Events08.removeUser_ev

/-- info: 'SvelteRender.Pkg12Events08.mem_fresh' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteRender.Pkg12Events08.mem_fresh

/-- info: 'SvelteRender.Pkg12Events08.userOn_size' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg12Events08.userOn_size

/-- info: 'SvelteRender.Pkg12Events08.acts_good' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg12Events08.acts_good

/-- info: 'SvelteRender.Pkg12Events08.runActs_good' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg12Events08.runActs_good

/-- info: 'SvelteRender.Pkg12Events08.updAll_ev' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg12Events08.updAll_ev

/-- info: 'SvelteRender.Pkg12Events08.flat_ranAll' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteRender.Pkg12Events08.flat_ranAll

/-- info: 'SvelteRender.Pkg12Events08.units_ranAll' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg12Events08.units_ranAll

/-- info: 'SvelteRender.Pkg12Events08.World.Good.ok'' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg12Events08.World.Good.ok'

/-- info: 'SvelteRender.Pkg12Events08.round_good' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg12Events08.round_good

/-- info: 'SvelteRender.Pkg12Events08.flush_good' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg12Events08.flush_good

/-- info: 'SvelteRender.Pkg12Events08.finishMount_good' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg12Events08.finishMount_good

/-- info: 'SvelteRender.Pkg12Events08.mountW_good' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg12Events08.mountW_good

/-- info: 'SvelteRender.Pkg12Events08.hydrateW_good' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg12Events08.hydrateW_good

/-- info: 'SvelteRender.Pkg12Events08.perm_eraseIdx' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg12Events08.perm_eraseIdx

/-- info: 'SvelteRender.Pkg12Events08.unmountW_good' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg12Events08.unmountW_good

/-- info: 'SvelteRender.Pkg12Events08.node_lt' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg12Events08.node_lt

/-- info: 'SvelteRender.Pkg12Events08.step_good' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg12Events08.step_good

/-- info: 'SvelteRender.Pkg12Events08.steps_good' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg12Events08.steps_good

/-- info: 'SvelteRender.Pkg12Events08.init_ok' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg12Events08.init_ok

/-- info: 'SvelteRender.Pkg12Events08.Reach.ok' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg12Events08.Reach.ok

/-- info: 'SvelteRender.Pkg12Events08.Reach.steps' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg12Events08.Reach.steps

/-- info: 'SvelteRender.Pkg12Events08.removes_sig' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg12Events08.removes_sig

/-- info: 'SvelteRender.Pkg12Events08.applyKeys_sig' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg12Events08.applyKeys_sig

/-- info: 'SvelteRender.Pkg12Events08.applyAttrs_sig' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg12Events08.applyAttrs_sig

/-- info: 'SvelteRender.Pkg12Events08.destroy_sig' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg12Events08.destroy_sig

/-- info: 'SvelteRender.Pkg12Events08.Fresh.append' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteRender.Pkg12Events08.Fresh.append

/-- info: 'SvelteRender.Pkg12Events08.Fresh.cons' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteRender.Pkg12Events08.Fresh.cons

/-- info: 'SvelteRender.Pkg12Events08.Fresh.nil' does not depend on any axioms -/
#guard_msgs in #print axioms SvelteRender.Pkg12Events08.Fresh.nil

/-- info: 'SvelteRender.Pkg12Events08.Fresh.item' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteRender.Pkg12Events08.Fresh.item

/-- info: 'SvelteRender.Pkg12Events08.buildItems_keys' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteRender.Pkg12Events08.buildItems_keys

/-- info: 'SvelteRender.Pkg12Events08.build_keys' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg12Events08.build_keys

/-- info: 'SvelteRender.Pkg12Events08.upd_keys' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg12Events08.upd_keys

/-- info: 'SvelteRender.Pkg12Events08.updAll_keys' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg12Events08.updAll_keys

/-- info: 'SvelteRender.Pkg12Events08.round_keys' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg12Events08.round_keys

/-- info: 'SvelteRender.Pkg12Events08.gone' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg12Events08.gone

/-- info: 'SvelteRender.Pkg12Events08.teardown_media' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg12Events08.teardown_media

/-- info: 'SvelteRender.Pkg12Events08.not_loose' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg12Events08.not_loose

/-- info: 'SvelteRender.Pkg12Events08.teardown_all' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg12Events08.teardown_all

/-- info: 'SvelteRender.Pkg12Events08.names' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg12Events08.names

/-- info: 'SvelteRender.Pkg12Events08.calls_while_live' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg12Events08.calls_while_live

/-- info: 'SvelteRender.Pkg12Events08.dispatch_live' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg12Events08.dispatch_live

/-- info: 'SvelteRender.Pkg12Events08.holds_listeners' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg12Events08.holds_listeners

/-- info: 'SvelteRender.Pkg12Events08.clean_unit' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg12Events08.clean_unit

/-- info: 'SvelteRender.Pkg12Events08.quiet_unit' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg12Events08.quiet_unit

/-- info: 'SvelteRender.Pkg12Events08.flush_quiet' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg12Events08.flush_quiet

/-- info: 'SvelteRender.Pkg12Events08.listeners_current' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg12Events08.listeners_current

/-- info: 'SvelteRender.Pkg12Events08.flush_destroys' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg12Events08.flush_destroys

/-- info: 'SvelteRender.Pkg12Events08.block_destroys' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg12Events08.block_destroys

/-- info: 'SvelteRender.Pkg12Events08.if_destroys' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg12Events08.if_destroys

/-- info: 'SvelteRender.Pkg12Events08.tag_destroys' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg12Events08.tag_destroys

/-- info: 'SvelteRender.Pkg12Events08.unmount_destroys' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg12Events08.unmount_destroys

/-- info: 'SvelteRender.Pkg12Events08.failed_mount' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg12Events08.failed_mount

/-- info: 'SvelteRender.Pkg12Events08.Examples.reach0' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg12Events08.Examples.reach0

/-- info: 'SvelteRender.Pkg12Events08.Examples.reach1' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg12Events08.Examples.reach1

/-- info: 'SvelteRender.Pkg12Events08.Examples.later' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg12Events08.Examples.later

/-- info: 'SvelteRender.Pkg12Events08.Examples.destroyed' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg12Events08.Examples.destroyed

/-- info: 'SvelteRender.Pkg12Events08.Examples.in_branch' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg12Events08.Examples.in_branch
