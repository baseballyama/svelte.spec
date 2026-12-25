/-
  Annex D.6 (SvelteRender), components: axiom audit. Each `#guard_msgs` fails the build if a
  theorem of the components model (sec-annex-d-render-components) depends on anything beyond
  Lean's standard axioms (`propext`, `Classical.choice`, `Quot.sound`), for example `sorryAx`.
  Every theorem of `SvelteRender/Components*.lean` is listed here (sec-annex-d-lean-checking).
-/
import SvelteRender.ComponentsMaps
import SvelteRender.ComponentsScript
import SvelteRender.ComponentsLaws
import SvelteRender.ComponentsFuel
import SvelteRender.ComponentsApi
import SvelteRender.ComponentsMisc
import SvelteRender.ComponentsDom

/-- info: 'SvelteRender.Comp.createMany_mem' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Comp.createMany_mem

/-- info: 'SvelteRender.Comp.createMany_nodup' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Comp.createMany_nodup

/-- info: 'SvelteRender.Comp.created_ne_user' does not depend on any axioms -/
#guard_msgs in #print axioms SvelteRender.Comp.created_ne_user

/-- info: 'SvelteRender.Comp.ctxGet_set' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Comp.ctxGet_set

/-- info: 'SvelteRender.Comp.ctxGet_set_other' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Comp.ctxGet_set_other

/-- info: 'SvelteRender.Comp.ctxGet_missing' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteRender.Comp.ctxGet_missing

/-- info: 'SvelteRender.Comp.outside_throws' does not depend on any axioms -/
#guard_msgs in #print axioms SvelteRender.Comp.outside_throws

/-- info: 'SvelteRender.Comp.contentNodes_of' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Comp.contentNodes_of

/-- info: 'SvelteRender.Comp.mount_appends' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteRender.Comp.mount_appends

/-- info: 'SvelteRender.Comp.mount_anchor' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteRender.Comp.mount_anchor

/-- info: 'SvelteRender.Comp.unmount_mount' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Comp.unmount_mount

/-- info: 'SvelteRender.Comp.unmount_keeps_other' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Comp.unmount_keeps_other

/-- info: 'SvelteRender.Comp.unmount_twice' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Comp.unmount_twice

/-- info: 'SvelteRender.Comp.loc_of_instPaths' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Comp.loc_of_instPaths

/-- info: 'SvelteRender.Comp.loc_of_instPathsL' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Comp.loc_of_instPathsL

/-- info: 'SvelteRender.Comp.loc_of_selPaths' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Comp.loc_of_selPaths

/-- info: 'SvelteRender.Comp.mem_instPathsL' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Comp.mem_instPathsL

/-- info: 'SvelteRender.Comp.mem_selPaths' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Comp.mem_selPaths

/-- info: 'SvelteRender.Comp.instPaths_of_loc' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Comp.instPaths_of_loc

/-- info: 'SvelteRender.Comp.instPaths_loc' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Comp.instPaths_loc

/-- info: 'SvelteRender.Comp.instPaths_pre' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Comp.instPaths_pre

/-- info: 'SvelteRender.Comp.instPathsL_pre' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Comp.instPathsL_pre

/-- info: 'SvelteRender.Comp.selPaths_pre' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Comp.selPaths_pre

/-- info: 'SvelteRender.Comp.instPaths_doc' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Comp.instPaths_doc

/-- info: 'SvelteRender.Comp.instPathsL_doc' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Comp.instPathsL_doc

/-- info: 'SvelteRender.Comp.selPaths_doc' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Comp.selPaths_doc

/-- info: 'SvelteRender.Comp.inst_users_dom' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Comp.inst_users_dom

/-- info: 'SvelteRender.Comp.instL_users_dom' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Comp.instL_users_dom

/-- info: 'SvelteRender.Comp.instSel_users_dom' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Comp.instSel_users_dom

/-- info: 'SvelteRender.Comp.reach_users_dom' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Comp.reach_users_dom

/-- info: 'SvelteRender.Le.refl' does not depend on any axioms -/
#guard_msgs in #print axioms SvelteRender.Le.refl

/-- info: 'SvelteRender.Le.model' does not depend on any axioms -/
#guard_msgs in #print axioms SvelteRender.Le.model

/-- info: 'SvelteRender.Le.trans' does not depend on any axioms -/
#guard_msgs in #print axioms SvelteRender.Le.trans

/-- info: 'SvelteRender.Le.bind' does not depend on any axioms -/
#guard_msgs in #print axioms SvelteRender.Le.bind

/-- info: 'SvelteRender.Le.bind_same' does not depend on any axioms -/
#guard_msgs in #print axioms SvelteRender.Le.bind_same

/-- info: 'SvelteRender.Le.ite' does not depend on any axioms -/
#guard_msgs in #print axioms SvelteRender.Le.ite

/-- info: 'SvelteRender.Le.eq_of_ok' does not depend on any axioms -/
#guard_msgs in #print axioms SvelteRender.Le.eq_of_ok

/-- info: 'SvelteRender.mapR_le' does not depend on any axioms -/
#guard_msgs in #print axioms SvelteRender.mapR_le

/-- info: 'SvelteRender.rList_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.rList_le

/-- info: 'SvelteRender.rNode_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.rNode_le

/-- info: 'SvelteRender.render_le_succ' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.render_le_succ

/-- info: 'SvelteRender.render_mono' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.render_mono

/-- info: 'SvelteRender.render_stable' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.render_stable

/-- info: 'SvelteRender.render_unique' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.render_unique

/-- info: 'SvelteRender.renderLim_unique' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.renderLim_unique

/-- info: 'SvelteRender.mount_view_stable' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.mount_view_stable

/-- info: 'SvelteRender.Comp.inst_paths' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Comp.inst_paths

/-- info: 'SvelteRender.Comp.instL_paths' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Comp.instL_paths

/-- info: 'SvelteRender.Comp.instSel_paths' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Comp.instSel_paths

/-- info: 'SvelteRender.Comp.inst_pre' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Comp.inst_pre

/-- info: 'SvelteRender.Comp.instL_pre' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Comp.instL_pre

/-- info: 'SvelteRender.Comp.instSel_pre' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Comp.instSel_pre

/-- info: 'SvelteRender.Comp.inst_post' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Comp.inst_post

/-- info: 'SvelteRender.Comp.instL_post' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Comp.instL_post

/-- info: 'SvelteRender.Comp.instSel_post' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Comp.instSel_post

/-- info: 'SvelteRender.Comp.inst_read' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Comp.inst_read

/-- info: 'SvelteRender.Comp.instL_read' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Comp.instL_read

/-- info: 'SvelteRender.Comp.instSel_read' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Comp.instSel_read

/-- info: 'SvelteRender.Comp.loc_pre' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteRender.Comp.loc_pre

/-- info: 'SvelteRender.Comp.loc_unique' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Comp.loc_unique

/-- info: 'SvelteRender.Comp.inst_events_inherit' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteRender.Comp.inst_events_inherit

/-- info: 'SvelteRender.Comp.instL_events_inherit' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteRender.Comp.instL_events_inherit

/-- info: 'SvelteRender.Comp.instSel_events_inherit' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteRender.Comp.instSel_events_inherit

/-- info: 'SvelteRender.Comp.inst_no_run' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Comp.inst_no_run

/-- info: 'SvelteRender.Comp.instL_no_run' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Comp.instL_no_run

/-- info: 'SvelteRender.Comp.instSel_no_run' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Comp.instSel_no_run

/-- info: 'SvelteRender.Comp.inst_erase' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteRender.Comp.inst_erase

/-- info: 'SvelteRender.Comp.instL_erase' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteRender.Comp.instL_erase

/-- info: 'SvelteRender.Comp.instSel_erase' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteRender.Comp.instSel_erase

/-- info: 'SvelteRender.Comp.updE_erase' does not depend on any axioms -/
#guard_msgs in #print axioms SvelteRender.Comp.updE_erase

/-- info: 'SvelteRender.Comp.updL_erase' does not depend on any axioms -/
#guard_msgs in #print axioms SvelteRender.Comp.updL_erase

/-- info: 'SvelteRender.Comp.flushE_erase' does not depend on any axioms -/
#guard_msgs in #print axioms SvelteRender.Comp.flushE_erase

/-- info: 'SvelteRender.Comp.flushL_erase' does not depend on any axioms -/
#guard_msgs in #print axioms SvelteRender.Comp.flushL_erase

/-- info: 'SvelteRender.Comp.runScript_upd' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteRender.Comp.runScript_upd

/-- info: 'SvelteRender.Comp.inst_upd' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteRender.Comp.inst_upd

/-- info: 'SvelteRender.Comp.instL_upd' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteRender.Comp.instL_upd

/-- info: 'SvelteRender.Comp.instSel_upd' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteRender.Comp.instSel_upd

/-- info: 'SvelteRender.Comp.flushE_events' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteRender.Comp.flushE_events

/-- info: 'SvelteRender.Comp.flushL_events' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteRender.Comp.flushL_events

/-- info: 'SvelteRender.Comp.flushE_users' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteRender.Comp.flushE_users

/-- info: 'SvelteRender.Comp.flushL_users' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteRender.Comp.flushL_users

/-- info: 'SvelteRender.Comp.eraseE_users' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteRender.Comp.eraseE_users

/-- info: 'SvelteRender.Comp.eraseL_users' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteRender.Comp.eraseL_users

/-- info: 'SvelteRender.Comp.tdE_users' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteRender.Comp.tdE_users

/-- info: 'SvelteRender.Comp.tdL_users' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteRender.Comp.tdL_users

/-- info: 'SvelteRender.Comp.flushE_ran' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Comp.flushE_ran

/-- info: 'SvelteRender.Comp.flushL_ran' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Comp.flushL_ran

/-- info: 'SvelteRender.Comp.updE_ok' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteRender.Comp.updE_ok

/-- info: 'SvelteRender.Comp.updL_ok' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteRender.Comp.updL_ok

/-- info: 'SvelteRender.Comp.keysOkE_erase' does not depend on any axioms -/
#guard_msgs in #print axioms SvelteRender.Comp.keysOkE_erase

/-- info: 'SvelteRender.Comp.keysOkL_erase' does not depend on any axioms -/
#guard_msgs in #print axioms SvelteRender.Comp.keysOkL_erase

/-- info: 'SvelteRender.Comp.runScript_ok' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteRender.Comp.runScript_ok

/-- info: 'SvelteRender.Comp.keysOkL_append' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteRender.Comp.keysOkL_append

/-- info: 'SvelteRender.Comp.inst_ok' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteRender.Comp.inst_ok

/-- info: 'SvelteRender.Comp.instL_ok' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteRender.Comp.instL_ok

/-- info: 'SvelteRender.Comp.instSel_ok' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteRender.Comp.instSel_ok

/-- info: 'SvelteRender.Comp.reach_shape' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteRender.Comp.reach_shape

/-- info: 'SvelteRender.Comp.reach_ran' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Comp.reach_ran

/-- info: 'SvelteRender.Comp.users_of_shape' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Comp.users_of_shape

/-- info: 'SvelteRender.Comp.reach_users' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Comp.reach_users

/-- info: 'SvelteRender.Comp.mount_runs' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Comp.mount_runs

/-- info: 'SvelteRender.Comp.mount_runs_order' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Comp.mount_runs_order

/-- info: 'SvelteRender.Comp.mount_init_order' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Comp.mount_init_order

/-- info: 'SvelteRender.Comp.flush_once' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Comp.flush_once

/-- info: 'SvelteRender.Comp.unmount_spec' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Comp.unmount_spec

/-- info: 'SvelteRender.Comp.unmount_before_flush' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Comp.unmount_before_flush

/-- info: 'SvelteRender.Comp.unmount_order' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Comp.unmount_order

/-- info: 'SvelteRender.Comp.step_same' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Comp.step_same

/-- info: 'SvelteRender.Comp.step_runs_order' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Comp.step_runs_order

/-- info: 'SvelteRender.Comp.slot_same' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteRender.Comp.slot_same

/-- info: 'SvelteRender.Comp.slot_switch' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Comp.slot_switch

/-- info: 'SvelteRender.Comp.mount_read' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Comp.mount_read

/-- info: 'SvelteRender.Comp.mount_option_isolation' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteRender.Comp.mount_option_isolation

/-- info: 'SvelteRender.Comp.mount_context_parent' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteRender.Comp.mount_context_parent

/-- info: 'SvelteRender.Comp.getContextMap_literal_leaks' does not depend on any axioms -/
#guard_msgs in #print axioms SvelteRender.Comp.getContextMap_literal_leaks

/-- info: 'SvelteRender.Comp.cget_cset' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Comp.cget_cset

/-- info: 'SvelteRender.Comp.ckeys_cset' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Comp.ckeys_cset

/-- info: 'SvelteRender.Comp.applySets_append' does not depend on any axioms -/
#guard_msgs in #print axioms SvelteRender.Comp.applySets_append

/-- info: 'SvelteRender.Comp.cget_applySets' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Comp.cget_applySets

/-- info: 'SvelteRender.Comp.cget_nearest' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Comp.cget_nearest

/-- info: 'SvelteRender.Comp.lastSet_none_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Comp.lastSet_none_iff

/-- info: 'SvelteRender.Comp.cget_applySets_unset' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Comp.cget_applySets_unset

/-- info: 'SvelteRender.Comp.has_applySets' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Comp.has_applySets

/-- info: 'SvelteRender.Comp.ckeys_applySets' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Comp.ckeys_applySets

/-- info: 'SvelteRender.Comp.addKeys_prefix' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Comp.addKeys_prefix

/-- info: 'SvelteRender.Comp.bound_write' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteRender.Comp.bound_write

/-- info: 'SvelteRender.Comp.bound_pass' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteRender.Comp.bound_pass

/-- info: 'SvelteRender.Comp.unbound_write' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteRender.Comp.unbound_write

/-- info: 'SvelteRender.Comp.unbound_parent_wins' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteRender.Comp.unbound_parent_wins

/-- info: 'SvelteRender.Comp.unbound_fallback' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteRender.Comp.unbound_fallback

/-- info: 'SvelteRender.Comp.bind_undefined' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteRender.Comp.bind_undefined

/-- info: 'SvelteRender.Comp.not_bindable_local' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteRender.Comp.not_bindable_local

/-- info: 'SvelteRender.Comp.raw_run' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteRender.Comp.raw_run

/-- info: 'SvelteRender.Comp.debug_first' does not depend on any axioms -/
#guard_msgs in #print axioms SvelteRender.Comp.debug_first

/-- info: 'SvelteRender.Comp.debug_rerun' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteRender.Comp.debug_rerun

/-- info: 'SvelteRender.Comp.debug_count' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteRender.Comp.debug_count

/-- info: 'SvelteRender.Comp.debug_equal_relog' does not depend on any axioms -/
#guard_msgs in #print axioms SvelteRender.Comp.debug_equal_relog

/-- info: 'SvelteRender.Comp.decl_tdz' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Comp.decl_tdz

/-- info: 'SvelteRender.Comp.decl_order' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Comp.decl_order

/-- info: 'SvelteRender.Comp.handle_order' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteRender.Comp.handle_order

/-- info: 'SvelteRender.Comp.handle_not_able' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteRender.Comp.handle_not_able

/-- info: 'SvelteRender.Comp.handle_transform_throws' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteRender.Comp.handle_transform_throws

/-- info: 'SvelteRender.Comp.handle_onerror_throws' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteRender.Comp.handle_onerror_throws

/-- info: 'SvelteRender.Comp.handle_failed_falsy' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteRender.Comp.handle_failed_falsy

/-- info: 'SvelteRender.Comp.handle_reset_sync' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteRender.Comp.handle_reset_sync

/-- info: 'SvelteRender.Comp.reset_creates' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Comp.reset_creates

/-- info: 'SvelteRender.Comp.reset_twice' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Comp.reset_twice

/-- info: 'SvelteRender.Comp.reset_destroyed' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Comp.reset_destroyed

/-- info: 'SvelteRender.Comp.reset_after_onerror_throws' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Comp.reset_after_onerror_throws

/-- info: 'SvelteRender.Comp.hydrate_failed' does not depend on any axioms -/
#guard_msgs in #print axioms SvelteRender.Comp.hydrate_failed

/-- info: 'SvelteRender.Comp.hoisted' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteRender.Comp.hoisted

/-- info: 'SvelteRender.Comp.lastTitle_append' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteRender.Comp.lastTitle_append

/-- info: 'SvelteRender.Comp.rest_eq' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteRender.Comp.rest_eq

/-- info: 'SvelteRender.Comp.hoist_comp' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteRender.Comp.hoist_comp

/-- info: 'SvelteRender.Comp.headAfter_eq' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteRender.Comp.headAfter_eq

/-- info: 'SvelteRender.Comp.ownHeadsL_flatten' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteRender.Comp.ownHeadsL_flatten

/-- info: 'SvelteRender.Comp.instHeads_flatten' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteRender.Comp.instHeads_flatten

/-- info: 'SvelteRender.Comp.instHeadsL_flatten' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteRender.Comp.instHeadsL_flatten

/-- info: 'SvelteRender.Comp.head_after_mount' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteRender.Comp.head_after_mount

/-- info: 'SvelteRender.Comp.inherit_cons' does not depend on any axioms -/
#guard_msgs in #print axioms SvelteRender.Comp.inherit_cons

/-- info: 'SvelteRender.Comp.setsOf_cons' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteRender.Comp.setsOf_cons

/-- info: 'SvelteRender.Comp.usersL_append' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteRender.Comp.usersL_append

/-- info: 'SvelteRender.Comp.tdL_append' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteRender.Comp.tdL_append

/-- info: 'SvelteRender.Comp.eraseL_append' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteRender.Comp.eraseL_append

/-- info: 'SvelteRender.Comp.updL_append' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteRender.Comp.updL_append

/-- info: 'SvelteRender.Comp.flushL_append' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteRender.Comp.flushL_append

/-- info: 'SvelteRender.Comp.stepStmt_map' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteRender.Comp.stepStmt_map

/-- info: 'SvelteRender.Comp.stepStmt_ev' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Comp.stepStmt_ev

/-- info: 'SvelteRender.Comp.stepStmt_ev_len' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Comp.stepStmt_ev_len

/-- info: 'SvelteRender.Comp.stepStmt_users' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Comp.stepStmt_users

/-- info: 'SvelteRender.Comp.stepStmt_users_len' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Comp.stepStmt_users_len

/-- info: 'SvelteRender.Comp.stepStmt_read' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Comp.stepStmt_read

/-- info: 'SvelteRender.Comp.stepStmt_erase' does not depend on any axioms -/
#guard_msgs in #print axioms SvelteRender.Comp.stepStmt_erase

/-- info: 'SvelteRender.Comp.runScript_map' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteRender.Comp.runScript_map

/-- info: 'SvelteRender.Comp.runScript_read' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Comp.runScript_read

/-- info: 'SvelteRender.Comp.runScript_pos' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Comp.runScript_pos

/-- info: 'SvelteRender.Comp.runScript_pw' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Comp.runScript_pw

/-- info: 'SvelteRender.Comp.runScript_users' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Comp.runScript_users

/-- info: 'SvelteRender.Comp.runScript_users_pw' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Comp.runScript_users_pw

/-- info: 'SvelteRender.Comp.runScript_erase' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteRender.Comp.runScript_erase

/-- info: 'SvelteRender.Comp.runScript_no_run' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Comp.runScript_no_run
