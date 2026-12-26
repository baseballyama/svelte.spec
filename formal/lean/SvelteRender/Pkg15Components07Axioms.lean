/-
  Annex D.6 (SvelteRender): axiom audit of the package 15-components-07, in the form of
  sec-annex-d-lean-checking. Each `#guard_msgs` fails the build if a theorem depends on anything
  beyond Lean's standard axioms (`propext`, `Classical.choice`, `Quot.sound`). Every theorem of
  `Pkg15Components07*.lean` is listed here, in file order.
-/
import SvelteRender.Pkg15Components07Command
import SvelteRender.Pkg15Components07Examples

/-- info: 'SvelteRender.Pkg15Components07.maps_init' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg15Components07.maps_init

/-- info: 'SvelteRender.Pkg15Components07.mapOf_eq' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg15Components07.mapOf_eq

/-- info: 'SvelteRender.Pkg15Components07.mapOf_out' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg15Components07.mapOf_out

/-- info: 'SvelteRender.Pkg15Components07.mapOf_touch' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg15Components07.mapOf_touch

/-- info: 'SvelteRender.Pkg15Components07.mapOf_other' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg15Components07.mapOf_other

/-- info: 'SvelteRender.Pkg15Components07.maps_cur' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg15Components07.maps_cur

/-- info: 'SvelteRender.Pkg15Components07.settled_congr' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg15Components07.settled_congr

/-- info: 'SvelteRender.Pkg15Components07.given_setMap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg15Components07.given_setMap

/-- info: 'SvelteRender.Pkg15Components07.touch_none' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg15Components07.touch_none

/-- info: 'SvelteRender.Pkg15Components07.some_setMap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg15Components07.some_setMap

/-- info: 'SvelteRender.Pkg15Components07.touch_len' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg15Components07.touch_len

/-- info: 'SvelteRender.Pkg15Components07.touch_some' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg15Components07.touch_some

/-- info: 'SvelteRender.Pkg15Components07.touch_le' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg15Components07.touch_le

/-- info: 'SvelteRender.Pkg15Components07.own_setMap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg15Components07.own_setMap

/-- info: 'SvelteRender.Pkg15Components07.maps_touch' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg15Components07.maps_touch

/-- info: 'SvelteRender.Pkg15Components07.visible_own' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg15Components07.visible_own

/-- info: 'SvelteRender.Pkg15Components07.visible_none' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg15Components07.visible_none

/-- info: 'SvelteRender.Pkg15Components07.maps_set_some' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg15Components07.maps_set_some

/-- info: 'SvelteRender.Pkg15Components07.maps_set' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg15Components07.maps_set

/-- info: 'SvelteRender.Pkg15Components07.maps_push' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg15Components07.maps_push

/-- info: 'SvelteRender.Pkg15Components07.get_closed' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg15Components07.get_closed

/-- info: 'SvelteRender.Pkg15Components07.has_closed' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg15Components07.has_closed

/-- info: 'SvelteRender.Pkg15Components07.all_closed' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg15Components07.all_closed

/-- info: 'SvelteRender.Pkg15Components07.set_closed' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg15Components07.set_closed

/-- info: 'SvelteRender.Pkg15Components07.cget_mapOf' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg15Components07.cget_mapOf

/-- info: 'SvelteRender.Pkg15Components07.inv_init' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg15Components07.inv_init

/-- info: 'SvelteRender.Pkg15Components07.ext_refl' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg15Components07.ext_refl

/-- info: 'SvelteRender.Pkg15Components07.ext_trans' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg15Components07.ext_trans

/-- info: 'SvelteRender.Pkg15Components07.ext_append' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg15Components07.ext_append

/-- info: 'SvelteRender.Pkg15Components07.ext_modify' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg15Components07.ext_modify

/-- info: 'SvelteRender.Pkg15Components07.ext_map' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg15Components07.ext_map

/-- info: 'SvelteRender.Pkg15Components07.detach_fixed' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg15Components07.detach_fixed

/-- info: 'SvelteRender.Pkg15Components07.rok_mono' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg15Components07.rok_mono

/-- info: 'SvelteRender.Pkg15Components07.rok_modify' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg15Components07.rok_modify

/-- info: 'SvelteRender.Pkg15Components07.rok_detach' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg15Components07.rok_detach

/-- info: 'SvelteRender.Pkg15Components07.frames_quiet' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg15Components07.frames_quiet

/-- info: 'SvelteRender.Pkg15Components07.inits_quiet' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg15Components07.inits_quiet

/-- info: 'SvelteRender.Pkg15Components07.code_quiet' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg15Components07.code_quiet

/-- info: 'SvelteRender.Pkg15Components07.code_quiet_cons' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg15Components07.code_quiet_cons

/-- info: 'SvelteRender.Pkg15Components07.code_stmt' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg15Components07.code_stmt

/-- info: 'SvelteRender.Pkg15Components07.code_stmts' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg15Components07.code_stmts

/-- info: 'SvelteRender.Pkg15Components07.code_bodies' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg15Components07.code_bodies

/-- info: 'SvelteRender.Pkg15Components07.frames_ext' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg15Components07.frames_ext

/-- info: 'SvelteRender.Pkg15Components07.code_ext' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg15Components07.code_ext

/-- info: 'SvelteRender.Pkg15Components07.inits_lt' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg15Components07.inits_lt

/-- info: 'SvelteRender.Pkg15Components07.cur_lt' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg15Components07.cur_lt

/-- info: 'SvelteRender.Pkg15Components07.get_append_some' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg15Components07.get_append_some

/-- info: 'SvelteRender.Pkg15Components07.frames_grow' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg15Components07.frames_grow

/-- info: 'SvelteRender.Pkg15Components07.unfinished_grow' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg15Components07.unfinished_grow

/-- info: 'SvelteRender.Pkg15Components07.desc_grow' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg15Components07.desc_grow

/-- info: 'SvelteRender.Pkg15Components07.code_init' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg15Components07.code_init

/-- info: 'SvelteRender.Pkg15Components07.code_root' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg15Components07.code_root

/-- info: 'SvelteRender.Pkg15Components07.code_done' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg15Components07.code_done

/-- info: 'SvelteRender.Pkg15Components07.moves_refl' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg15Components07.moves_refl

/-- info: 'SvelteRender.Pkg15Components07.moves_touch' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg15Components07.moves_touch

/-- info: 'SvelteRender.Pkg15Components07.query_moves' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg15Components07.query_moves

/-- info: 'SvelteRender.Pkg15Components07.setContext_closed' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg15Components07.setContext_closed

/-- info: 'SvelteRender.Pkg15Components07.set_moves' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg15Components07.set_moves

/-- info: 'SvelteRender.Pkg15Components07.core_moves' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg15Components07.core_moves

/-- info: 'SvelteRender.Pkg15Components07.core_cur' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg15Components07.core_cur

/-- info: 'SvelteRender.Pkg15Components07.core_rs' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg15Components07.core_rs

/-- info: 'SvelteRender.Pkg15Components07.core_defs' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg15Components07.core_defs

/-- info: 'SvelteRender.Pkg15Components07.core_legs' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg15Components07.core_legs

/-- info: 'SvelteRender.Pkg15Components07.core_ini' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg15Components07.core_ini

/-- info: 'SvelteRender.Pkg15Components07.core_wait' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg15Components07.core_wait

/-- info: 'SvelteRender.Pkg15Components07.core_hand' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg15Components07.core_hand

/-- info: 'SvelteRender.Pkg15Components07.core_enter' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg15Components07.core_enter

/-- info: 'SvelteRender.Pkg15Components07.inv_of' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg15Components07.inv_of

/-- info: 'SvelteRender.Pkg15Components07.Inv.lt' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg15Components07.Inv.lt

/-- info: 'SvelteRender.Pkg15Components07.hostOk_none' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg15Components07.hostOk_none

/-- info: 'SvelteRender.Pkg15Components07.rs_append' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg15Components07.rs_append

/-- info: 'SvelteRender.Pkg15Components07.new_ok' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg15Components07.new_ok

/-- info: 'SvelteRender.Pkg15Components07.addDep_fixed' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg15Components07.addDep_fixed

/-- info: 'SvelteRender.Pkg15Components07.addDep_ok' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg15Components07.addDep_ok

/-- info: 'SvelteRender.Pkg15Components07.addDep_rs' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg15Components07.addDep_rs

/-- info: 'SvelteRender.Pkg15Components07.userEffect_keeps' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg15Components07.userEffect_keeps

/-- info: 'SvelteRender.Pkg15Components07.lifecycle_keeps' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg15Components07.lifecycle_keeps

/-- info: 'SvelteRender.Pkg15Components07.inv_keeps' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg15Components07.inv_keeps

/-- info: 'SvelteRender.Pkg15Components07.quiet_kill' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg15Components07.quiet_kill

/-- info: 'SvelteRender.Pkg15Components07.quiet_refresh' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg15Components07.quiet_refresh

/-- info: 'SvelteRender.Pkg15Components07.quiet_begin' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg15Components07.quiet_begin

/-- info: 'SvelteRender.Pkg15Components07.inv_exec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg15Components07.inv_exec

/-- info: 'SvelteRender.Pkg15Components07.callbacks_ok' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg15Components07.callbacks_ok

/-- info: 'SvelteRender.Pkg15Components07.inv_legacyInit' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg15Components07.inv_legacyInit

/-- info: 'SvelteRender.Pkg15Components07.due_ok' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg15Components07.due_ok

/-- info: 'SvelteRender.Pkg15Components07.inv_endInit' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg15Components07.inv_endInit

/-- info: 'SvelteRender.Pkg15Components07.inv_step' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg15Components07.inv_step

/-- info: 'SvelteRender.Pkg15Components07.inv_event' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg15Components07.inv_event

/-- info: 'SvelteRender.Pkg15Components07.inv_reach' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg15Components07.inv_reach

/-- info: 'SvelteRender.Pkg15Components07.recExt_refl' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg15Components07.recExt_refl

/-- info: 'SvelteRender.Pkg15Components07.recExt_of' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg15Components07.recExt_of

/-- info: 'SvelteRender.Pkg15Components07.recExt_append' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg15Components07.recExt_append

/-- info: 'SvelteRender.Pkg15Components07.pre_refl' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg15Components07.pre_refl

/-- info: 'SvelteRender.Pkg15Components07.pre_append' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg15Components07.pre_append

/-- info: 'SvelteRender.Pkg15Components07.grow_refl' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg15Components07.grow_refl

/-- info: 'SvelteRender.Pkg15Components07.grow_trans' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg15Components07.grow_trans

/-- info: 'SvelteRender.Pkg15Components07.news_len' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg15Components07.news_len

/-- info: 'SvelteRender.Pkg15Components07.news_append' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg15Components07.news_append

/-- info: 'SvelteRender.Pkg15Components07.addDep_len' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg15Components07.addDep_len

/-- info: 'SvelteRender.Pkg15Components07.made_same' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg15Components07.made_same

/-- info: 'SvelteRender.Pkg15Components07.made_rs' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg15Components07.made_rs

/-- info: 'SvelteRender.Pkg15Components07.userEffect_made' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg15Components07.userEffect_made

/-- info: 'SvelteRender.Pkg15Components07.lifecycle_made' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg15Components07.lifecycle_made

/-- info: 'SvelteRender.Pkg15Components07.made_exec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg15Components07.made_exec

/-- info: 'SvelteRender.Pkg15Components07.set_true' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg15Components07.set_true

/-- info: 'SvelteRender.Pkg15Components07.made_step' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg15Components07.made_step

/-- info: 'SvelteRender.Pkg15Components07.grow_event' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg15Components07.grow_event

/-- info: 'SvelteRender.Pkg15Components07.Later.reach' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg15Components07.Later.reach

/-- info: 'SvelteRender.Pkg15Components07.grow_later' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg15Components07.grow_later

/-- info: 'SvelteRender.Pkg15Components07.settle_reach' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg15Components07.settle_reach

/-- info: 'SvelteRender.Pkg15Components07.play_reach' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg15Components07.play_reach

/-- info: 'SvelteRender.Pkg15Components07.frames_act' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg15Components07.frames_act

/-- info: 'SvelteRender.Pkg15Components07.current' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg15Components07.current

/-- info: 'SvelteRender.Pkg15Components07.running' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg15Components07.running

/-- info: 'SvelteRender.Pkg15Components07.frames_plain' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg15Components07.frames_plain

/-- info: 'SvelteRender.Pkg15Components07.running_plain' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg15Components07.running_plain

/-- info: 'SvelteRender.Pkg15Components07.initialized' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg15Components07.initialized

/-- info: 'SvelteRender.Pkg15Components07.ctx_later' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg15Components07.ctx_later

/-- info: 'SvelteRender.Pkg15Components07.stmt_code' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg15Components07.stmt_code

/-- info: 'SvelteRender.Pkg15Components07.effect_active' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg15Components07.effect_active

/-- info: 'SvelteRender.Pkg15Components07.query_reads' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg15Components07.query_reads

/-- info: 'SvelteRender.Pkg15Components07.reaction_context' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg15Components07.reaction_context

/-- info: 'SvelteRender.Pkg15Components07.in_reaction' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg15Components07.in_reaction

/-- info: 'SvelteRender.Pkg15Components07.in_reaction_map' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg15Components07.in_reaction_map

/-- info: 'SvelteRender.Pkg15Components07.render_snippet' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg15Components07.render_snippet

/-- info: 'SvelteRender.Pkg15Components07.snippet_content' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg15Components07.snippet_content

/-- info: 'SvelteRender.Pkg15Components07.snippet_read' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg15Components07.snippet_read

/-- info: 'SvelteRender.Pkg15Components07.snippet_expression' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg15Components07.snippet_expression

/-- info: 'SvelteRender.Pkg15Components07.isInit_eq' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg15Components07.isInit_eq

/-- info: 'SvelteRender.Pkg15Components07.set_async' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg15Components07.set_async

/-- info: 'SvelteRender.Pkg15Components07.set_after_init' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg15Components07.set_after_init

/-- info: 'SvelteRender.Pkg15Components07.set_during_init' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg15Components07.set_during_init

/-- info: 'SvelteRender.Pkg15Components07.set_outside' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg15Components07.set_outside

/-- info: 'SvelteRender.Pkg15Components07.set_sync' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg15Components07.set_sync

/-- info: 'SvelteRender.Pkg15Components07.lifecycle_outside' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg15Components07.lifecycle_outside

/-- info: 'SvelteRender.Pkg15Components07.lifecycle_inside' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg15Components07.lifecycle_inside

/-- info: 'SvelteRender.Pkg15Components07.act_stmts' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg15Components07.act_stmts

/-- info: 'SvelteRender.Pkg15Components07.call_act' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg15Components07.call_act

/-- info: 'SvelteRender.Pkg15Components07.handler_act' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg15Components07.handler_act

/-- info: 'SvelteRender.Pkg15Components07.mode_later' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg15Components07.mode_later

/-- info: 'SvelteRender.Pkg15Components07.legacy_only' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg15Components07.legacy_only

/-- info: 'SvelteRender.Pkg15Components07.legacy_only_init' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg15Components07.legacy_only_init

/-- info: 'SvelteRender.Pkg15Components07.legacy_registers' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg15Components07.legacy_registers

/-- info: 'SvelteRender.Pkg15Components07.server_nothing' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg15Components07.server_nothing

/-- info: 'SvelteRender.Pkg15Components07.bare_modify' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg15Components07.bare_modify

/-- info: 'SvelteRender.Pkg15Components07.bare_dep' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg15Components07.bare_dep

/-- info: 'SvelteRender.Pkg15Components07.bare_exec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg15Components07.bare_exec

/-- info: 'SvelteRender.Pkg15Components07.bare_step' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg15Components07.bare_step

/-- info: 'SvelteRender.Pkg15Components07.server_no_effects' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg15Components07.server_no_effects

/-- info: 'SvelteRender.Pkg15Components07.mounted_grow' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg15Components07.mounted_grow

/-- info: 'SvelteRender.Pkg15Components07.mem_inits' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg15Components07.mem_inits

/-- info: 'SvelteRender.Pkg15Components07.open_false' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg15Components07.open_false

/-- info: 'SvelteRender.Pkg15Components07.frames_home' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg15Components07.frames_home

/-- info: 'SvelteRender.Pkg15Components07.mem_step' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg15Components07.mem_step

/-- info: 'SvelteRender.Pkg15Components07.userEffect_waits' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg15Components07.userEffect_waits

/-- info: 'SvelteRender.Pkg15Components07.lifecycle_waits' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg15Components07.lifecycle_waits

/-- info: 'SvelteRender.Pkg15Components07.addDep_waits' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg15Components07.addDep_waits

/-- info: 'SvelteRender.Pkg15Components07.waits_exec' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg15Components07.waits_exec

/-- info: 'SvelteRender.Pkg15Components07.mem_callbacks' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg15Components07.mem_callbacks

/-- info: 'SvelteRender.Pkg15Components07.waits_step' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg15Components07.waits_step

/-- info: 'SvelteRender.Pkg15Components07.act_open' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg15Components07.act_open

/-- info: 'SvelteRender.Pkg15Components07.open_step' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg15Components07.open_step

/-- info: 'SvelteRender.Pkg15Components07.waits_later' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg15Components07.waits_later

/-- info: 'SvelteRender.Pkg15Components07.hook_waits' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg15Components07.hook_waits

/-- info: 'SvelteRender.Pkg15Components07.during_init' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg15Components07.during_init

/-- info: 'SvelteRender.Pkg15Components07.during_init_anywhere' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg15Components07.during_init_anywhere

/-- info: 'SvelteRender.Pkg15Components07.hook_in_reaction' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg15Components07.hook_in_reaction

/-- info: 'SvelteRender.Pkg15Components07.effect_context' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg15Components07.effect_context

/-- info: 'SvelteRender.Pkg15Components07.derived_context' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg15Components07.derived_context

/-- info: 'SvelteRender.Pkg15Components07.reaction_reads' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg15Components07.reaction_reads

/-- info: 'SvelteRender.Pkg15Components07.hook_runs' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg15Components07.hook_runs

/-- info: 'SvelteRender.Pkg15Components07.teardown_registered' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg15Components07.teardown_registered

/-- info: 'SvelteRender.Pkg15Components07.destroyed_with' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg15Components07.destroyed_with

/-- info: 'SvelteRender.Pkg15Components07.tears_run' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg15Components07.tears_run

/-- info: 'SvelteRender.Pkg15Components07.chain_split' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg15Components07.chain_split

/-- info: 'SvelteRender.Pkg15Components07.settled_sub' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg15Components07.settled_sub

/-- info: 'SvelteRender.Pkg15Components07.chain_later' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg15Components07.chain_later

/-- info: 'SvelteRender.Pkg15Components07.chain_child' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg15Components07.chain_child

/-- info: 'SvelteRender.Pkg15Components07.mount_root' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg15Components07.mount_root

/-- info: 'SvelteRender.Pkg15Components07.mount_inherits' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg15Components07.mount_inherits

/-- info: 'SvelteRender.Pkg15Components07.mount_context_parent' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg15Components07.mount_context_parent

/-- info: 'SvelteRender.Pkg15Components07.next_later' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg15Components07.next_later

/-- info: 'SvelteRender.Pkg15Components07.next_reach' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg15Components07.next_reach

/-- info: 'SvelteRender.Pkg15Components07.s1_reach' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg15Components07.s1_reach

/-- info: 'SvelteRender.Pkg15Components07.s3_later' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg15Components07.s3_later
