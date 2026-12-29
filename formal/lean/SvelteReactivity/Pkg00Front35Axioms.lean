/-
  Annex D.1, package 00-front-35: axiom audit. Each `#guard_msgs` fails the build if a theorem depends on anything beyond Lean's standard axioms (`propext`, `Classical.choice`,
  `Quot.sound`), for example `sorryAx`. The checks of `Pkg00Front35Examples.lean` are imported so that they are built.
-/
import SvelteReactivity.Pkg00Front35Examples

/-- info: 'SvelteReactivity.Pkg00Front35.con_closed' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg00Front35.con_closed

/-- info: 'SvelteReactivity.Pkg00Front35.reach_trans' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg00Front35.reach_trans

/-- info: 'SvelteReactivity.Pkg00Front35.mem_own' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg00Front35.mem_own

/-- info: 'SvelteReactivity.Pkg00Front35.con_sound' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg00Front35.con_sound

/-- info: 'SvelteReactivity.Pkg00Front35.needs_mem' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg00Front35.needs_mem

/-- info: 'SvelteReactivity.Pkg00Front35.sync_mem' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg00Front35.sync_mem

/-- info: 'SvelteReactivity.Pkg00Front35.sync_split' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg00Front35.sync_split

/-- info: 'SvelteReactivity.Pkg00Front35.walk_way' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg00Front35.walk_way

/-- info: 'SvelteReactivity.Pkg00Front35.walk_mono' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg00Front35.walk_mono

/-- info: 'SvelteReactivity.Pkg00Front35.way_last' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg00Front35.way_last

/-- info: 'SvelteReactivity.Pkg00Front35.filter_lt' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg00Front35.filter_lt

/-- info: 'SvelteReactivity.Pkg00Front35.walk_all' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg00Front35.walk_all

/-- info: 'SvelteReactivity.Pkg00Front35.eager_way' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg00Front35.eager_way

/-- info: 'SvelteReactivity.Pkg00Front35.eager_nodup' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg00Front35.eager_nodup

/-- info: 'SvelteReactivity.Pkg00Front35.needsL_mem' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg00Front35.needsL_mem

/-- info: 'SvelteReactivity.Pkg00Front35.eager_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg00Front35.eager_iff

/-- info: 'SvelteReactivity.Pkg00Front35.dec_stick' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg00Front35.dec_stick

/-- info: 'SvelteReactivity.Pkg00Front35.dec_ok' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg00Front35.dec_ok

/-- info: 'SvelteReactivity.Pkg00Front35.fresh_ok' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg00Front35.fresh_ok

/-- info: 'SvelteReactivity.Pkg00Front35.fresh_mono' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg00Front35.fresh_mono

/-- info: 'SvelteReactivity.Pkg00Front35.fresh_all' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg00Front35.fresh_all

/-- info: 'SvelteReactivity.Pkg00Front35.fresh_deep' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg00Front35.fresh_deep

/-- info: 'SvelteReactivity.Pkg00Front35.fresh_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg00Front35.fresh_iff

/-- info: 'SvelteReactivity.Pkg00Front35.self_none' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg00Front35.self_none

/-- info: 'SvelteReactivity.Pkg00Front35.self_calm' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg00Front35.self_calm

/-- info: 'SvelteReactivity.Pkg00Front35.self_dirty' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg00Front35.self_dirty

/-- info: 'SvelteReactivity.Pkg00Front35.fx_step' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg00Front35.fx_step

/-- info: 'SvelteReactivity.Pkg00Front35.fx_mark' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg00Front35.fx_mark

/-- info: 'SvelteReactivity.Pkg00Front35.fx_next' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg00Front35.fx_next

/-- info: 'SvelteReactivity.Pkg00Front35.acts_known' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg00Front35.acts_known

/-- info: 'SvelteReactivity.Pkg00Front35.run_stick' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg00Front35.run_stick

/-- info: 'SvelteReactivity.Pkg00Front35.unstuck' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg00Front35.unstuck

/-- info: 'SvelteReactivity.Pkg00Front35.rerun_ok' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg00Front35.rerun_ok

/-- info: 'SvelteReactivity.Pkg00Front35.visit_stick' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg00Front35.visit_stick

/-- info: 'SvelteReactivity.Pkg00Front35.visit_ok' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg00Front35.visit_ok

/-- info: 'SvelteReactivity.Pkg00Front35.visit_shape' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg00Front35.visit_shape

/-- info: 'SvelteReactivity.Pkg00Front35.PrOk.of' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg00Front35.PrOk.of

/-- info: 'SvelteReactivity.Pkg00Front35.trav_stick' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg00Front35.trav_stick

/-- info: 'SvelteReactivity.Pkg00Front35.trav_shape' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg00Front35.trav_shape

/-- info: 'SvelteReactivity.Pkg00Front35.trav_ok' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg00Front35.trav_ok

/-- info: 'SvelteReactivity.Pkg00Front35.Keeps.refl' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg00Front35.Keeps.refl

/-- info: 'SvelteReactivity.Pkg00Front35.Keeps.trans' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg00Front35.Keeps.trans

/-- info: 'SvelteReactivity.Pkg00Front35.Inv.step' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg00Front35.Inv.step

/-- info: 'SvelteReactivity.Pkg00Front35.shape_set' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg00Front35.shape_set

/-- info: 'SvelteReactivity.Pkg00Front35.shape_mark' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg00Front35.shape_mark

/-- info: 'SvelteReactivity.Pkg00Front35.mark_pr' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg00Front35.mark_pr

/-- info: 'SvelteReactivity.Pkg00Front35.sync_keeps' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg00Front35.sync_keeps

/-- info: 'SvelteReactivity.Pkg00Front35.eager_keeps' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg00Front35.eager_keeps

/-- info: 'SvelteReactivity.Pkg00Front35.turn_keeps' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg00Front35.turn_keeps

/-- info: 'SvelteReactivity.Pkg00Front35.turns_keeps' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg00Front35.turns_keeps

/-- info: 'SvelteReactivity.Pkg00Front35.shape_next' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg00Front35.shape_next

/-- info: 'SvelteReactivity.Pkg00Front35.batch_keeps' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg00Front35.batch_keeps

/-- info: 'SvelteReactivity.Pkg00Front35.flush_ok' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg00Front35.flush_ok

/-- info: 'SvelteReactivity.Pkg00Front35.act_ok' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg00Front35.act_ok

/-- info: 'SvelteReactivity.Pkg00Front35.mount_ok' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg00Front35.mount_ok

/-- info: 'SvelteReactivity.Pkg00Front35.steps_ok' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg00Front35.steps_ok

/-- info: 'SvelteReactivity.Pkg00Front35.quiet_shows' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg00Front35.quiet_shows

/-- info: 'SvelteReactivity.Pkg00Front35.net_shows' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg00Front35.net_shows

/-- info: 'SvelteReactivity.Pkg00Front35.turn_eager' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg00Front35.turn_eager

/-- info: 'SvelteReactivity.Pkg00Front35.run_from' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg00Front35.run_from

/-- info: 'SvelteReactivity.Pkg00Front35.wf_from' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg00Front35.wf_from

/-- info: 'SvelteReactivity.Pkg00Front35.from_shows' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg00Front35.from_shows

/-- info: 'SvelteReactivity.Pkg00Front35.alarm_none' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg00Front35.alarm_none

/-- info: 'SvelteReactivity.Pkg00Front35.alarm_some' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg00Front35.alarm_some

/-- info: 'SvelteReactivity.Pkg00Front35.calm_ret' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg00Front35.calm_ret

/-- info: 'SvelteReactivity.Pkg00Front35.acts_ret' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg00Front35.acts_ret

/-- info: 'SvelteReactivity.Pkg00Front35.parts_ok' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg00Front35.parts_ok

/-- info: 'SvelteReactivity.Pkg00Front35.js_shows' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg00Front35.js_shows

/-- info: 'SvelteReactivity.Pkg00Front35.script_wf' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg00Front35.script_wf

/-- info: 'SvelteReactivity.Pkg00Front35.js_from' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg00Front35.js_from

/-- info: 'SvelteReactivity.Pkg00Front35.Examples.get_calm' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg00Front35.Examples.get_calm

/-- info: 'SvelteReactivity.Pkg00Front35.Examples.wf' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg00Front35.Examples.wf

/-- info: 'SvelteReactivity.Pkg00Front35.Examples.set_acts' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg00Front35.Examples.set_acts

/-- info: 'SvelteReactivity.Pkg00Front35.Examples.pr' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg00Front35.Examples.pr

/-- info: 'SvelteReactivity.Pkg00Front35.Examples.ha' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg00Front35.Examples.ha

/-- info: 'SvelteReactivity.Pkg00Front35.Examples.ends' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg00Front35.Examples.ends

/-- info: 'SvelteReactivity.Pkg00Front35.Examples.js_wf' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg00Front35.Examples.js_wf

/-- info: 'SvelteReactivity.Pkg00Front35.Now.step' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg00Front35.Now.step

/-- info: 'SvelteReactivity.Pkg00Front35.Now.means' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg00Front35.Now.means

/-- info: 'SvelteReactivity.Pkg00Front35.rerun_now' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg00Front35.rerun_now

/-- info: 'SvelteReactivity.Pkg00Front35.shape_get' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg00Front35.shape_get

/-- info: 'SvelteReactivity.Pkg00Front35.sync_fx' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg00Front35.sync_fx

/-- info: 'SvelteReactivity.Pkg00Front35.sync_S' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg00Front35.sync_S

/-- info: 'SvelteReactivity.Pkg00Front35.eagers_cons' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg00Front35.eagers_cons

/-- info: 'SvelteReactivity.Pkg00Front35.one_keeps' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg00Front35.one_keeps

/-- info: 'SvelteReactivity.Pkg00Front35.one_rest' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg00Front35.one_rest

/-- info: 'SvelteReactivity.Pkg00Front35.eagers_rest' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg00Front35.eagers_rest

/-- info: 'SvelteReactivity.Pkg00Front35.one_now' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg00Front35.one_now

/-- info: 'SvelteReactivity.Pkg00Front35.eagers_now' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg00Front35.eagers_now

/-- info: 'SvelteReactivity.Pkg00Front35.mark_same' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg00Front35.mark_same

/-- info: 'SvelteReactivity.Pkg00Front35.turn_now' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg00Front35.turn_now

/-- info: 'SvelteReactivity.Pkg00Front35.due_mark' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg00Front35.due_mark

/-- info: 'SvelteReactivity.Pkg00Front35.due_next' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg00Front35.due_next

/-- info: 'SvelteReactivity.Pkg00Front35.due_dec' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg00Front35.due_dec

/-- info: 'SvelteReactivity.Pkg00Front35.due_visit' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg00Front35.due_visit

/-- info: 'SvelteReactivity.Pkg00Front35.due_trav' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg00Front35.due_trav

/-- info: 'SvelteReactivity.Pkg00Front35.due_eagers' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg00Front35.due_eagers

/-- info: 'SvelteReactivity.Pkg00Front35.due_turn' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg00Front35.due_turn

/-- info: 'SvelteReactivity.Pkg00Front35.due_batch' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg00Front35.due_batch

/-- info: 'SvelteReactivity.Pkg00Front35.due_flush' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg00Front35.due_flush

/-- info: 'SvelteReactivity.Pkg00Front35.due_steps' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg00Front35.due_steps

/-- info: 'SvelteReactivity.Pkg00Front35.due_net' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg00Front35.due_net

/-- info: 'SvelteReactivity.Pkg00Front35.net_inv' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg00Front35.net_inv

/-- info: 'SvelteReactivity.Pkg00Front35.net_effects' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg00Front35.net_effects

/-- info: 'SvelteReactivity.Pkg00Front35.parts_uniq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg00Front35.parts_uniq

/-- info: 'SvelteReactivity.Pkg00Front35.js_effects' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg00Front35.js_effects

/-- info: 'SvelteReactivity.Pkg00Front35.Examples.uniq' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg00Front35.Examples.uniq
