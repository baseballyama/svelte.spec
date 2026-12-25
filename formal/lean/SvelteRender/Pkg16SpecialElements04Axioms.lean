/-
  Annex D.6 (SvelteRender): axiom audit of the modules `Pkg16SpecialElements04*.lean`, in the form of
  sec-annex-d-lean-checking. Each `#guard_msgs` fails the build if a theorem depends on anything
  beyond Lean's standard axioms (`propext`, `Classical.choice`, `Quot.sound`). Every theorem of the
  modules is listed here.
-/
import SvelteRender.Pkg16SpecialElements04Examples

/-- info: 'SvelteRender.Pkg16SpecialElements04.fire_calls' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg16SpecialElements04.fire_calls

/-- info: 'SvelteRender.Pkg16SpecialElements04.view_cell' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg16SpecialElements04.view_cell

/-- info: 'SvelteRender.Pkg16SpecialElements04.eff_nullish' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg16SpecialElements04.eff_nullish

/-- info: 'SvelteRender.Pkg16SpecialElements04.isCellH_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg16SpecialElements04.isCellH_iff

/-- info: 'SvelteRender.Pkg16SpecialElements04.lis_of_cell' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg16SpecialElements04.lis_of_cell

/-- info: 'SvelteRender.Pkg16SpecialElements04.lis_mem' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg16SpecialElements04.lis_mem

/-- info: 'SvelteRender.Pkg16SpecialElements04.cell_inj' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg16SpecialElements04.cell_inj

/-- info: 'SvelteRender.Pkg16SpecialElements04.deleg_cell' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg16SpecialElements04.deleg_cell

/-- info: 'SvelteRender.Pkg16SpecialElements04.hlog_only' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg16SpecialElements04.hlog_only

/-- info: 'SvelteRender.Pkg16SpecialElements04.sel_node' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg16SpecialElements04.sel_node

/-- info: 'SvelteRender.Pkg16SpecialElements04.sel_path' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg16SpecialElements04.sel_path

/-- info: 'SvelteRender.Pkg16SpecialElements04.hlog_once' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg16SpecialElements04.hlog_once

/-- info: 'SvelteRender.Pkg16SpecialElements04.listener_calls' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg16SpecialElements04.listener_calls

/-- info: 'SvelteRender.Pkg16SpecialElements04.special_calls' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg16SpecialElements04.special_calls

/-- info: 'SvelteRender.Pkg16SpecialElements04.callsOf_sublist' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg16SpecialElements04.callsOf_sublist

/-- info: 'SvelteRender.Pkg16SpecialElements04.callsOf_gone' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg16SpecialElements04.callsOf_gone

/-- info: 'SvelteRender.Pkg16SpecialElements04.trace_eq' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg16SpecialElements04.trace_eq

/-- info: 'SvelteRender.Pkg16SpecialElements04.tr_append' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg16SpecialElements04.tr_append

/-- info: 'SvelteRender.Pkg16SpecialElements04.tr_self' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg16SpecialElements04.tr_self

/-- info: 'SvelteRender.Pkg16SpecialElements04.tr_other' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg16SpecialElements04.tr_other

/-- info: 'SvelteRender.Pkg16SpecialElements04.travE_none' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg16SpecialElements04.travE_none

/-- info: 'SvelteRender.Pkg16SpecialElements04.travE_state' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg16SpecialElements04.travE_state

/-- info: 'SvelteRender.Pkg16SpecialElements04.travE_at' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg16SpecialElements04.travE_at

/-- info: 'SvelteRender.Pkg16SpecialElements04.travE_reaches' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg16SpecialElements04.travE_reaches

/-- info: 'SvelteRender.Pkg16SpecialElements04.travI_none' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg16SpecialElements04.travI_none

/-- info: 'SvelteRender.Pkg16SpecialElements04.travI_state' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg16SpecialElements04.travI_state

/-- info: 'SvelteRender.Pkg16SpecialElements04.travI_reaches' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg16SpecialElements04.travI_reaches

/-- info: 'SvelteRender.Pkg16SpecialElements04.travI_length' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg16SpecialElements04.travI_length

/-- info: 'SvelteRender.Pkg16SpecialElements04.travI_at' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg16SpecialElements04.travI_at

/-- info: 'SvelteRender.Pkg16SpecialElements04.eff_some' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg16SpecialElements04.eff_some

/-- info: 'SvelteRender.Pkg16SpecialElements04.eff_mem' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg16SpecialElements04.eff_mem

/-- info: 'SvelteRender.Pkg16SpecialElements04.addEvents_body' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg16SpecialElements04.addEvents_body

/-- info: 'SvelteRender.Pkg16SpecialElements04.addHosts_effs' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg16SpecialElements04.addHosts_effs

/-- info: 'SvelteRender.Pkg16SpecialElements04.addEvents_rest' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg16SpecialElements04.addEvents_rest

/-- info: 'SvelteRender.Pkg16SpecialElements04.addHosts_rest' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg16SpecialElements04.addHosts_rest

/-- info: 'SvelteRender.Pkg16SpecialElements04.plain_step' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg16SpecialElements04.plain_step

/-- info: 'SvelteRender.Pkg16SpecialElements04.mount_insts' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg16SpecialElements04.mount_insts

/-- info: 'SvelteRender.Pkg16SpecialElements04.mount_eff_new' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg16SpecialElements04.mount_eff_new

/-- info: 'SvelteRender.Pkg16SpecialElements04.mount_eff_old' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg16SpecialElements04.mount_eff_old

/-- info: 'SvelteRender.Pkg16SpecialElements04.blockStep_same' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg16SpecialElements04.blockStep_same

/-- info: 'SvelteRender.Pkg16SpecialElements04.userStep_same' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg16SpecialElements04.userStep_same

/-- info: 'SvelteRender.Pkg16SpecialElements04.flush_eff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg16SpecialElements04.flush_eff

/-- info: 'SvelteRender.Pkg16SpecialElements04.flush_length' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg16SpecialElements04.flush_length

/-- info: 'SvelteRender.Pkg16SpecialElements04.flush_none' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg16SpecialElements04.flush_none

/-- info: 'SvelteRender.Pkg16SpecialElements04.destroy_self' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg16SpecialElements04.destroy_self

/-- info: 'SvelteRender.Pkg16SpecialElements04.destroy_other' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg16SpecialElements04.destroy_other

/-- info: 'SvelteRender.Pkg16SpecialElements04.step_length' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg16SpecialElements04.step_length

/-- info: 'SvelteRender.Pkg16SpecialElements04.step_quiet' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg16SpecialElements04.step_quiet

/-- info: 'SvelteRender.Pkg16SpecialElements04.quiet_steps' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg16SpecialElements04.quiet_steps

/-- info: 'SvelteRender.Pkg16SpecialElements04.Proto.clean' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg16SpecialElements04.Proto.clean

/-- info: 'SvelteRender.Pkg16SpecialElements04.Proto.args' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg16SpecialElements04.Proto.args

/-- info: 'SvelteRender.Pkg16SpecialElements04.Proto.followed' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg16SpecialElements04.Proto.followed

/-- info: 'SvelteRender.Pkg16SpecialElements04.EffOK.new' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg16SpecialElements04.EffOK.new

/-- info: 'SvelteRender.Pkg16SpecialElements04.EffOK.block' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg16SpecialElements04.EffOK.block

/-- info: 'SvelteRender.Pkg16SpecialElements04.EffOK.user' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg16SpecialElements04.EffOK.user

/-- info: 'SvelteRender.Pkg16SpecialElements04.EOK.step' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg16SpecialElements04.EOK.step

/-- info: 'SvelteRender.Pkg16SpecialElements04.reach_eok' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg16SpecialElements04.reach_eok

/-- info: 'SvelteRender.Pkg16SpecialElements04.Examples.reach' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg16SpecialElements04.Examples.reach

/-- info: 'SvelteRender.Pkg16SpecialElements04.Examples.body_is' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg16SpecialElements04.Examples.body_is

/-- info: 'SvelteRender.Pkg16SpecialElements04.Examples.insts_nil' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg16SpecialElements04.Examples.insts_nil

/-- info: 'SvelteRender.Pkg16SpecialElements04.Examples.os_ok' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg16SpecialElements04.Examples.os_ok

/-- info: 'SvelteRender.Pkg16SpecialElements04.Examples.on_keydown' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg16SpecialElements04.Examples.on_keydown

/-- info: 'SvelteRender.Pkg16SpecialElements04.Examples.on_mouseenter' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg16SpecialElements04.Examples.on_mouseenter

/-- info: 'SvelteRender.Pkg16SpecialElements04.Examples.free' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg16SpecialElements04.Examples.free

/-- info: 'SvelteRender.Pkg16SpecialElements04.addRootsP_specials' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg16SpecialElements04.addRootsP_specials

/-- info: 'SvelteRender.Pkg16SpecialElements04.listenLs_specials' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg16SpecialElements04.listenLs_specials

/-- info: 'SvelteRender.Pkg16SpecialElements04.register_specials' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg16SpecialElements04.register_specials

/-- info: 'SvelteRender.Pkg16SpecialElements04.setDelegated_specials' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg16SpecialElements04.setDelegated_specials

/-- info: 'SvelteRender.Pkg16SpecialElements04.addListener_specials' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg16SpecialElements04.addListener_specials

/-- info: 'SvelteRender.Pkg16SpecialElements04.addListener_other' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg16SpecialElements04.addListener_other

/-- info: 'SvelteRender.Pkg16SpecialElements04.pstep_specials' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg16SpecialElements04.pstep_specials

/-- info: 'SvelteRender.Pkg16SpecialElements04.size_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg16SpecialElements04.size_le

/-- info: 'SvelteRender.Pkg16SpecialElements04.HOK.other' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg16SpecialElements04.HOK.other

/-- info: 'SvelteRender.Pkg16SpecialElements04.HOK.special' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg16SpecialElements04.HOK.special

/-- info: 'SvelteRender.Pkg16SpecialElements04.isLis_special' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg16SpecialElements04.isLis_special

/-- info: 'SvelteRender.Pkg16SpecialElements04.isLis_lis' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg16SpecialElements04.isLis_lis

/-- info: 'SvelteRender.Pkg16SpecialElements04.HOK.remove' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg16SpecialElements04.HOK.remove

/-- info: 'SvelteRender.Pkg16SpecialElements04.HOK.removeAll' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg16SpecialElements04.HOK.removeAll

/-- info: 'SvelteRender.Pkg16SpecialElements04.size2' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg16SpecialElements04.size2

/-- info: 'SvelteRender.Pkg16SpecialElements04.host_lt' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg16SpecialElements04.host_lt

/-- info: 'SvelteRender.Pkg16SpecialElements04.eventsOf_on' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg16SpecialElements04.eventsOf_on

/-- info: 'SvelteRender.Pkg16SpecialElements04.addEvents_ok' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg16SpecialElements04.addEvents_ok

/-- info: 'SvelteRender.Pkg16SpecialElements04.addHosts_ok' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg16SpecialElements04.addHosts_ok

/-- info: 'SvelteRender.Pkg16SpecialElements04.travE_length' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg16SpecialElements04.travE_length

/-- info: 'SvelteRender.Pkg16SpecialElements04.travI_handlers' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg16SpecialElements04.travI_handlers

/-- info: 'SvelteRender.Pkg16SpecialElements04.flush_handlers' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg16SpecialElements04.flush_handlers

/-- info: 'SvelteRender.Pkg16SpecialElements04.handlers_eq' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg16SpecialElements04.handlers_eq

/-- info: 'SvelteRender.Pkg16SpecialElements04.set_handlers' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg16SpecialElements04.set_handlers

/-- info: 'SvelteRender.Pkg16SpecialElements04.mem_handlers' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg16SpecialElements04.mem_handlers

/-- info: 'SvelteRender.Pkg16SpecialElements04.inst_nodup' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg16SpecialElements04.inst_nodup

/-- info: 'SvelteRender.Pkg16SpecialElements04.WOK.init' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg16SpecialElements04.WOK.init

/-- info: 'SvelteRender.Pkg16SpecialElements04.WOK.step' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg16SpecialElements04.WOK.step

/-- info: 'SvelteRender.Pkg16SpecialElements04.steps_ok' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg16SpecialElements04.steps_ok

/-- info: 'SvelteRender.Pkg16SpecialElements04.reach_ok' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg16SpecialElements04.reach_ok

/-- info: 'SvelteRender.Pkg16SpecialElements04.Reach.steps' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg16SpecialElements04.Reach.steps

/-- info: 'SvelteRender.Pkg16SpecialElements04.addEvents_next' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg16SpecialElements04.addEvents_next

/-- info: 'SvelteRender.Pkg16SpecialElements04.addHosts_next' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg16SpecialElements04.addHosts_next

/-- info: 'SvelteRender.Pkg16SpecialElements04.step_cells' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg16SpecialElements04.step_cells

/-- info: 'SvelteRender.Pkg16SpecialElements04.step_handlers' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg16SpecialElements04.step_handlers

/-- info: 'SvelteRender.Pkg16SpecialElements04.steps_handlers' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg16SpecialElements04.steps_handlers

/-- info: 'SvelteRender.Pkg16SpecialElements04.steps_cells' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg16SpecialElements04.steps_cells

/-- info: 'SvelteRender.Pkg16SpecialElements04.gone_step' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg16SpecialElements04.gone_step

/-- info: 'SvelteRender.Pkg16SpecialElements04.gone_steps' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg16SpecialElements04.gone_steps

/-- info: 'SvelteRender.Pkg16SpecialElements04.listeners_exact' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg16SpecialElements04.listeners_exact

/-- info: 'SvelteRender.Pkg16SpecialElements04.destroy_handlers' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg16SpecialElements04.destroy_handlers

/-- info: 'SvelteRender.Pkg16SpecialElements04.steps_append' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg16SpecialElements04.steps_append

/-- info: 'SvelteRender.Pkg16SpecialElements04.mem_eventsOf' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg16SpecialElements04.mem_eventsOf

/-- info: 'SvelteRender.Pkg16SpecialElements04.attribute_listener' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg16SpecialElements04.attribute_listener

/-- info: 'SvelteRender.Pkg16SpecialElements04.attribute_called' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg16SpecialElements04.attribute_called

/-- info: 'SvelteRender.Pkg16SpecialElements04.reaches_target' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg16SpecialElements04.reaches_target

/-- info: 'SvelteRender.Pkg16SpecialElements04.reaches_bubbling' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg16SpecialElements04.reaches_bubbling

/-- info: 'SvelteRender.Pkg16SpecialElements04.capture_reaches' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg16SpecialElements04.capture_reaches

/-- info: 'SvelteRender.Pkg16SpecialElements04.not_stopped' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg16SpecialElements04.not_stopped

/-- info: 'SvelteRender.Pkg16SpecialElements04.calm_called' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg16SpecialElements04.calm_called

/-- info: 'SvelteRender.Pkg16SpecialElements04.page_size' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg16SpecialElements04.page_size

/-- info: 'SvelteRender.Pkg16SpecialElements04.on_window' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg16SpecialElements04.on_window

/-- info: 'SvelteRender.Pkg16SpecialElements04.on_document' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg16SpecialElements04.on_document

/-- info: 'SvelteRender.Pkg16SpecialElements04.on_body' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg16SpecialElements04.on_body

/-- info: 'SvelteRender.Pkg16SpecialElements04.body_non_bubbling' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg16SpecialElements04.body_non_bubbling

/-- info: 'SvelteRender.Pkg16SpecialElements04.current_handler' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg16SpecialElements04.current_handler

/-- info: 'SvelteRender.Pkg16SpecialElements04.nullish_ignored' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg16SpecialElements04.nullish_ignored

/-- info: 'SvelteRender.Pkg16SpecialElements04.window_capture_first' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg16SpecialElements04.window_capture_first

/-- info: 'SvelteRender.Pkg16SpecialElements04.attribute_removed' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg16SpecialElements04.attribute_removed

/-- info: 'SvelteRender.Pkg16SpecialElements04.mem_effsOf' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg16SpecialElements04.mem_effsOf

/-- info: 'SvelteRender.Pkg16SpecialElements04.mount_eff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg16SpecialElements04.mount_eff

/-- info: 'SvelteRender.Pkg16SpecialElements04.mount_trace' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg16SpecialElements04.mount_trace

/-- info: 'SvelteRender.Pkg16SpecialElements04.mount_lt' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg16SpecialElements04.mount_lt

/-- info: 'SvelteRender.Pkg16SpecialElements04.eff_keeps' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg16SpecialElements04.eff_keeps

/-- info: 'SvelteRender.Pkg16SpecialElements04.none_steps' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg16SpecialElements04.none_steps

/-- info: 'SvelteRender.Pkg16SpecialElements04.ran_steps' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg16SpecialElements04.ran_steps

/-- info: 'SvelteRender.Pkg16SpecialElements04.action_called' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg16SpecialElements04.action_called

/-- info: 'SvelteRender.Pkg16SpecialElements04.attachment_called' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg16SpecialElements04.attachment_called

/-- info: 'SvelteRender.Pkg16SpecialElements04.directive_cleaned' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg16SpecialElements04.directive_cleaned

/-- info: 'SvelteRender.Pkg16SpecialElements04.effsOf_binds' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg16SpecialElements04.effsOf_binds

/-- info: 'SvelteRender.Pkg16SpecialElements04.eff_lt' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg16SpecialElements04.eff_lt

/-- info: 'SvelteRender.Pkg16SpecialElements04.mount_eff_cases' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg16SpecialElements04.mount_eff_cases

/-- info: 'SvelteRender.Pkg16SpecialElements04.teardown_null' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg16SpecialElements04.teardown_null

/-- info: 'SvelteRender.Pkg16SpecialElements04.teardown_same' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg16SpecialElements04.teardown_same

/-- info: 'SvelteRender.Pkg16SpecialElements04.teardown_other' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg16SpecialElements04.teardown_other

/-- info: 'SvelteRender.Pkg16SpecialElements04.bound_step' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg16SpecialElements04.bound_step

/-- info: 'SvelteRender.Pkg16SpecialElements04.bound_flush' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg16SpecialElements04.bound_flush

/-- info: 'SvelteRender.Pkg16SpecialElements04.bound_steps' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg16SpecialElements04.bound_steps

/-- info: 'SvelteRender.Pkg16SpecialElements04.bind_this' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg16SpecialElements04.bind_this

/-- info: 'SvelteRender.Pkg16SpecialElements04.addHosts_ignores' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg16SpecialElements04.addHosts_ignores

/-- info: 'SvelteRender.Pkg16SpecialElements04.class_style_ignored' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg16SpecialElements04.class_style_ignored

/-- info: 'SvelteRender.Pkg16SpecialElements04.lowerTargetAttrs_ignores' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg16SpecialElements04.lowerTargetAttrs_ignores

/-- info: 'SvelteRender.Pkg16SpecialElements04.window_capture_handler' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg16SpecialElements04.window_capture_handler

/-- info: 'SvelteRender.Pkg16SpecialElements04.action_applied' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg16SpecialElements04.action_applied

/-- info: 'SvelteRender.Pkg16SpecialElements04.attachment_applied' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg16SpecialElements04.attachment_applied
