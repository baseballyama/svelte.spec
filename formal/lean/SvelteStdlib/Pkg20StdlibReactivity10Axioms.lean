/-
  Annex D.10 (SvelteStdlib), work package 20-stdlib-reactivity-10: the axioms that the theorems use.
-/
import SvelteStdlib.Pkg20StdlibReactivity10Examples

/-- info: 'SvelteStdlib.Pkg20StdlibReactivity10.lastFor_append' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStdlib.Pkg20StdlibReactivity10.lastFor_append

/-- info: 'SvelteStdlib.Pkg20StdlibReactivity10.lastFor_none' does not depend on any axioms -/
#guard_msgs in #print axioms SvelteStdlib.Pkg20StdlibReactivity10.lastFor_none

/-- info: 'SvelteStdlib.Pkg20StdlibReactivity10.mem_of_lastRecv' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteStdlib.Pkg20StdlibReactivity10.mem_of_lastRecv

/-- info: 'SvelteStdlib.Pkg20StdlibReactivity10.queue_frame' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteStdlib.Pkg20StdlibReactivity10.queue_frame

/-- info: 'SvelteStdlib.Pkg20StdlibReactivity10.queue_clear' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteStdlib.Pkg20StdlibReactivity10.queue_clear

/-- info: 'SvelteStdlib.Pkg20StdlibReactivity10.queue_publish' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStdlib.Pkg20StdlibReactivity10.queue_publish

/-- info: 'SvelteStdlib.Pkg20StdlibReactivity10.queue_take' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteStdlib.Pkg20StdlibReactivity10.queue_take

/-- info: 'SvelteStdlib.Pkg20StdlibReactivity10.messy_join' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteStdlib.Pkg20StdlibReactivity10.messy_join

/-- info: 'SvelteStdlib.Pkg20StdlibReactivity10.missed_join' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteStdlib.Pkg20StdlibReactivity10.missed_join

/-- info: 'SvelteStdlib.Pkg20StdlibReactivity10.heard' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteStdlib.Pkg20StdlibReactivity10.heard

/-- info: 'SvelteStdlib.Pkg20StdlibReactivity10.queue_join' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStdlib.Pkg20StdlibReactivity10.queue_join

/-- info: 'SvelteStdlib.Pkg20StdlibReactivity10.queue_begin' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStdlib.Pkg20StdlibReactivity10.queue_begin

/-- info: 'SvelteStdlib.Pkg20StdlibReactivity10.snoc_ind' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteStdlib.Pkg20StdlibReactivity10.snoc_ind

/-- info: 'SvelteStdlib.Pkg20StdlibReactivity10.value_origin' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteStdlib.Pkg20StdlibReactivity10.value_origin

/-- info: 'SvelteStdlib.Pkg20StdlibReactivity10.legal_pends' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteStdlib.Pkg20StdlibReactivity10.legal_pends

/-- info: 'SvelteStdlib.Pkg20StdlibReactivity10.allowed_recv' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteStdlib.Pkg20StdlibReactivity10.allowed_recv

/-- info: 'SvelteStdlib.Pkg20StdlibReactivity10.Inv.value' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteStdlib.Pkg20StdlibReactivity10.Inv.value

/-- info: 'SvelteStdlib.Pkg20StdlibReactivity10.legal_reach' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteStdlib.Pkg20StdlibReactivity10.legal_reach

/-- info: 'SvelteStdlib.Pkg20StdlibReactivity10.legal_join' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteStdlib.Pkg20StdlibReactivity10.legal_join

/-- info: 'SvelteStdlib.Pkg20StdlibReactivity10.plain' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteStdlib.Pkg20StdlibReactivity10.plain

/-- info: 'SvelteStdlib.Pkg20StdlibReactivity10.Change.inv' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStdlib.Pkg20StdlibReactivity10.Change.inv

/-- info: 'SvelteStdlib.Pkg20StdlibReactivity10.Frame.refl' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteStdlib.Pkg20StdlibReactivity10.Frame.refl

/-- info: 'SvelteStdlib.Pkg20StdlibReactivity10.Frame.trans' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteStdlib.Pkg20StdlibReactivity10.Frame.trans

/-- info: 'SvelteStdlib.Pkg20StdlibReactivity10.frame_same' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteStdlib.Pkg20StdlibReactivity10.frame_same

/-- info: 'SvelteStdlib.Pkg20StdlibReactivity10.reach_facts' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteStdlib.Pkg20StdlibReactivity10.reach_facts

/-- info: 'SvelteStdlib.Pkg20StdlibReactivity10.Change.frame' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStdlib.Pkg20StdlibReactivity10.Change.frame

/-- info: 'SvelteStdlib.Pkg20StdlibReactivity10.Steps.one' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStdlib.Pkg20StdlibReactivity10.Steps.one

/-- info: 'SvelteStdlib.Pkg20StdlibReactivity10.Steps.trans' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStdlib.Pkg20StdlibReactivity10.Steps.trans

/-- info: 'SvelteStdlib.Pkg20StdlibReactivity10.Change.mono' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStdlib.Pkg20StdlibReactivity10.Change.mono

/-- info: 'SvelteStdlib.Pkg20StdlibReactivity10.Steps.mono' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStdlib.Pkg20StdlibReactivity10.Steps.mono

/-- info: 'SvelteStdlib.Pkg20StdlibReactivity10.Steps.inv' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStdlib.Pkg20StdlibReactivity10.Steps.inv

/-- info: 'SvelteStdlib.Pkg20StdlibReactivity10.Steps.frame' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStdlib.Pkg20StdlibReactivity10.Steps.frame

/-- info: 'SvelteStdlib.Pkg20StdlibReactivity10.andThen_some' does not depend on any axioms -/
#guard_msgs in #print axioms SvelteStdlib.Pkg20StdlibReactivity10.andThen_some

/-- info: 'SvelteStdlib.Pkg20StdlibReactivity10.finish_some' does not depend on any axioms -/
#guard_msgs in #print axioms SvelteStdlib.Pkg20StdlibReactivity10.finish_some

/-- info: 'SvelteStdlib.Pkg20StdlibReactivity10.run_mono' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStdlib.Pkg20StdlibReactivity10.run_mono

/-- info: 'SvelteStdlib.Pkg20StdlibReactivity10.run_det' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStdlib.Pkg20StdlibReactivity10.run_det

/-- info: 'SvelteStdlib.Pkg20StdlibReactivity10.last_note' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteStdlib.Pkg20StdlibReactivity10.last_note

/-- info: 'SvelteStdlib.Pkg20StdlibReactivity10.deps_frame' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteStdlib.Pkg20StdlibReactivity10.deps_frame

/-- info: 'SvelteStdlib.Pkg20StdlibReactivity10.Frame.mem' does not depend on any axioms -/
#guard_msgs in #print axioms SvelteStdlib.Pkg20StdlibReactivity10.Frame.mem

/-- info: 'SvelteStdlib.Pkg20StdlibReactivity10.run_steps' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStdlib.Pkg20StdlibReactivity10.run_steps

/-- info: 'SvelteStdlib.Pkg20StdlibReactivity10.init_inv' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteStdlib.Pkg20StdlibReactivity10.init_inv

/-- info: 'SvelteStdlib.Pkg20StdlibReactivity10.Reach.inv' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStdlib.Pkg20StdlibReactivity10.Reach.inv

/-- info: 'SvelteStdlib.Pkg20StdlibReactivity10.main_reach' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStdlib.Pkg20StdlibReactivity10.main_reach

/-- info: 'SvelteStdlib.Pkg20StdlibReactivity10.Extra.nodup' does not depend on any axioms -/
#guard_msgs in #print axioms SvelteStdlib.Pkg20StdlibReactivity10.Extra.nodup

/-- info: 'SvelteStdlib.Pkg20StdlibReactivity10.extra_same' does not depend on any axioms -/
#guard_msgs in #print axioms SvelteStdlib.Pkg20StdlibReactivity10.extra_same

/-- info: 'SvelteStdlib.Pkg20StdlibReactivity10.reach_over' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteStdlib.Pkg20StdlibReactivity10.reach_over

/-- info: 'SvelteStdlib.Pkg20StdlibReactivity10.extra_join' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteStdlib.Pkg20StdlibReactivity10.extra_join

/-- info: 'SvelteStdlib.Pkg20StdlibReactivity10.extra_reach' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteStdlib.Pkg20StdlibReactivity10.extra_reach

/-- info: 'SvelteStdlib.Pkg20StdlibReactivity10.Change.extra' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStdlib.Pkg20StdlibReactivity10.Change.extra

/-- info: 'SvelteStdlib.Pkg20StdlibReactivity10.Steps.extra' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStdlib.Pkg20StdlibReactivity10.Steps.extra

/-- info: 'SvelteStdlib.Pkg20StdlibReactivity10.Reach.extra' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStdlib.Pkg20StdlibReactivity10.Reach.extra

/-- info: 'SvelteStdlib.Pkg20StdlibReactivity10.Change.log' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStdlib.Pkg20StdlibReactivity10.Change.log

/-- info: 'SvelteStdlib.Pkg20StdlibReactivity10.before_fn' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStdlib.Pkg20StdlibReactivity10.before_fn

/-- info: 'SvelteStdlib.Pkg20StdlibReactivity10.Checked.sync_mem' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteStdlib.Pkg20StdlibReactivity10.Checked.sync_mem

/-- info: 'SvelteStdlib.Pkg20StdlibReactivity10.synced' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStdlib.Pkg20StdlibReactivity10.synced

/-- info: 'SvelteStdlib.Pkg20StdlibReactivity10.made_single' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteStdlib.Pkg20StdlibReactivity10.made_single

/-- info: 'SvelteStdlib.Pkg20StdlibReactivity10.made_once' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteStdlib.Pkg20StdlibReactivity10.made_once

/-- info: 'SvelteStdlib.Pkg20StdlibReactivity10.opened_before' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStdlib.Pkg20StdlibReactivity10.opened_before

/-- info: 'SvelteStdlib.Pkg20StdlibReactivity10.fn_values' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStdlib.Pkg20StdlibReactivity10.fn_values

/-- info: 'SvelteStdlib.Pkg20StdlibReactivity10.Later.refl' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteStdlib.Pkg20StdlibReactivity10.Later.refl

/-- info: 'SvelteStdlib.Pkg20StdlibReactivity10.Later.trans' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteStdlib.Pkg20StdlibReactivity10.Later.trans

/-- info: 'SvelteStdlib.Pkg20StdlibReactivity10.Later.note' does not depend on any axioms -/
#guard_msgs in #print axioms SvelteStdlib.Pkg20StdlibReactivity10.Later.note

/-- info: 'SvelteStdlib.Pkg20StdlibReactivity10.later_reach' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteStdlib.Pkg20StdlibReactivity10.later_reach

/-- info: 'SvelteStdlib.Pkg20StdlibReactivity10.later_leave' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStdlib.Pkg20StdlibReactivity10.later_leave

/-- info: 'SvelteStdlib.Pkg20StdlibReactivity10.run_later' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStdlib.Pkg20StdlibReactivity10.run_later

/-- info: 'SvelteStdlib.Pkg20StdlibReactivity10.call_log' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStdlib.Pkg20StdlibReactivity10.call_log

/-- info: 'SvelteStdlib.Pkg20StdlibReactivity10.opened_uniq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStdlib.Pkg20StdlibReactivity10.opened_uniq

/-- info: 'SvelteStdlib.Pkg20StdlibReactivity10.made_uniq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStdlib.Pkg20StdlibReactivity10.made_uniq

/-- info: 'SvelteStdlib.Pkg20StdlibReactivity10.single' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStdlib.Pkg20StdlibReactivity10.single

/-- info: 'SvelteStdlib.Pkg20StdlibReactivity10.array' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStdlib.Pkg20StdlibReactivity10.array

/-- info: 'SvelteStdlib.Pkg20StdlibReactivity10.falsy' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteStdlib.Pkg20StdlibReactivity10.falsy

/-- info: 'SvelteStdlib.Pkg20StdlibReactivity10.derive_kind' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteStdlib.Pkg20StdlibReactivity10.derive_kind

/-- info: 'SvelteStdlib.Pkg20StdlibReactivity10.length_eq' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteStdlib.Pkg20StdlibReactivity10.length_eq

/-- info: 'SvelteStdlib.Pkg20StdlibReactivity10.array_empty' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteStdlib.Pkg20StdlibReactivity10.array_empty

/-- info: 'SvelteStdlib.Pkg20StdlibReactivity10.sync_run' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStdlib.Pkg20StdlibReactivity10.sync_run

/-- info: 'SvelteStdlib.Pkg20StdlibReactivity10.set_run' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStdlib.Pkg20StdlibReactivity10.set_run

/-- info: 'SvelteStdlib.Pkg20StdlibReactivity10.auto' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStdlib.Pkg20StdlibReactivity10.auto

/-- info: 'SvelteStdlib.Pkg20StdlibReactivity10.valueAt_append' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteStdlib.Pkg20StdlibReactivity10.valueAt_append

/-- info: 'SvelteStdlib.Pkg20StdlibReactivity10.value_made' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteStdlib.Pkg20StdlibReactivity10.value_made

/-- info: 'SvelteStdlib.Pkg20StdlibReactivity10.manual_wrote' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStdlib.Pkg20StdlibReactivity10.manual_wrote

/-- info: 'SvelteStdlib.Pkg20StdlibReactivity10.manual' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStdlib.Pkg20StdlibReactivity10.manual

/-- info: 'SvelteStdlib.Pkg20StdlibReactivity10.lazy_subscribe' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStdlib.Pkg20StdlibReactivity10.lazy_subscribe

/-- info: 'SvelteStdlib.Pkg20StdlibReactivity10.lazy_call' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStdlib.Pkg20StdlibReactivity10.lazy_call

/-- info: 'SvelteStdlib.Pkg20StdlibReactivity10.lazy_unsubscribe' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStdlib.Pkg20StdlibReactivity10.lazy_unsubscribe

/-- info: 'SvelteStdlib.Pkg20StdlibReactivity10.lazy_idle' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStdlib.Pkg20StdlibReactivity10.lazy_idle

/-- info: 'SvelteStdlib.Pkg20StdlibReactivity10.stopped' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStdlib.Pkg20StdlibReactivity10.stopped

/-- info: 'SvelteStdlib.Pkg20StdlibReactivity10.stopped_call' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStdlib.Pkg20StdlibReactivity10.stopped_call

/-- info: 'SvelteStdlib.Pkg20StdlibReactivity10.glitch_free' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStdlib.Pkg20StdlibReactivity10.glitch_free

/-- info: 'SvelteStdlib.Pkg20StdlibReactivity10.Waits.refl' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteStdlib.Pkg20StdlibReactivity10.Waits.refl

/-- info: 'SvelteStdlib.Pkg20StdlibReactivity10.Waits.trans' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteStdlib.Pkg20StdlibReactivity10.Waits.trans

/-- info: 'SvelteStdlib.Pkg20StdlibReactivity10.waits_reach' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteStdlib.Pkg20StdlibReactivity10.waits_reach

/-- info: 'SvelteStdlib.Pkg20StdlibReactivity10.run_waits' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStdlib.Pkg20StdlibReactivity10.run_waits

/-- info: 'SvelteStdlib.Pkg20StdlibReactivity10.reentrant_write' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStdlib.Pkg20StdlibReactivity10.reentrant_write

/-- info: 'SvelteStdlib.Pkg20StdlibReactivity10.reentrant_queue' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStdlib.Pkg20StdlibReactivity10.reentrant_queue

/-- info: 'SvelteStdlib.Pkg20StdlibReactivity10.restart' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStdlib.Pkg20StdlibReactivity10.restart

/-- info: 'SvelteStdlib.Pkg20StdlibReactivity10.fnCalls_append' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteStdlib.Pkg20StdlibReactivity10.fnCalls_append

/-- info: 'SvelteStdlib.Pkg20StdlibReactivity10.app_app' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteStdlib.Pkg20StdlibReactivity10.app_app

/-- info: 'SvelteStdlib.Pkg20StdlibReactivity10.mute_run' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStdlib.Pkg20StdlibReactivity10.mute_run

/-- info: 'SvelteStdlib.Pkg20StdlibReactivity10.Same.refl' does not depend on any axioms -/
#guard_msgs in #print axioms SvelteStdlib.Pkg20StdlibReactivity10.Same.refl

/-- info: 'SvelteStdlib.Pkg20StdlibReactivity10.Same.trans' does not depend on any axioms -/
#guard_msgs in #print axioms SvelteStdlib.Pkg20StdlibReactivity10.Same.trans

/-- info: 'SvelteStdlib.Pkg20StdlibReactivity10.Same.deps' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteStdlib.Pkg20StdlibReactivity10.Same.deps

/-- info: 'SvelteStdlib.Pkg20StdlibReactivity10.rest_cons' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteStdlib.Pkg20StdlibReactivity10.rest_cons

/-- info: 'SvelteStdlib.Pkg20StdlibReactivity10.Quiet.same' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteStdlib.Pkg20StdlibReactivity10.Quiet.same

/-- info: 'SvelteStdlib.Pkg20StdlibReactivity10.one_run' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStdlib.Pkg20StdlibReactivity10.one_run

/-- info: 'SvelteStdlib.Pkg20StdlibReactivity10.Iter.app' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteStdlib.Pkg20StdlibReactivity10.Iter.app

/-- info: 'SvelteStdlib.Pkg20StdlibReactivity10.Iter.cleanup' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteStdlib.Pkg20StdlibReactivity10.Iter.cleanup

/-- info: 'SvelteStdlib.Pkg20StdlibReactivity10.iter' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStdlib.Pkg20StdlibReactivity10.iter

/-- info: 'SvelteStdlib.Pkg20StdlibReactivity10.drain_ind' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStdlib.Pkg20StdlibReactivity10.drain_ind

/-- info: 'SvelteStdlib.Pkg20StdlibReactivity10.Running.store' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteStdlib.Pkg20StdlibReactivity10.Running.store

/-- info: 'SvelteStdlib.Pkg20StdlibReactivity10.Running.recs' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteStdlib.Pkg20StdlibReactivity10.Running.recs

/-- info: 'SvelteStdlib.Pkg20StdlibReactivity10.count_new' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStdlib.Pkg20StdlibReactivity10.count_new

/-- info: 'SvelteStdlib.Pkg20StdlibReactivity10.count_tail' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStdlib.Pkg20StdlibReactivity10.count_tail

/-- info: 'SvelteStdlib.Pkg20StdlibReactivity10.count_app' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStdlib.Pkg20StdlibReactivity10.count_app

/-- info: 'SvelteStdlib.Pkg20StdlibReactivity10.Parts.skipA' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStdlib.Pkg20StdlibReactivity10.Parts.skipA

/-- info: 'SvelteStdlib.Pkg20StdlibReactivity10.Parts.skipB' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStdlib.Pkg20StdlibReactivity10.Parts.skipB

/-- info: 'SvelteStdlib.Pkg20StdlibReactivity10.Parts.write' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStdlib.Pkg20StdlibReactivity10.Parts.write

/-- info: 'SvelteStdlib.Pkg20StdlibReactivity10.Parts.dep' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStdlib.Pkg20StdlibReactivity10.Parts.dep

/-- info: 'SvelteStdlib.Pkg20StdlibReactivity10.Parts.take' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStdlib.Pkg20StdlibReactivity10.Parts.take

/-- info: 'SvelteStdlib.Pkg20StdlibReactivity10.Aside.per' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteStdlib.Pkg20StdlibReactivity10.Aside.per

/-- info: 'SvelteStdlib.Pkg20StdlibReactivity10.Aside.same' does not depend on any axioms -/
#guard_msgs in #print axioms SvelteStdlib.Pkg20StdlibReactivity10.Aside.same

/-- info: 'SvelteStdlib.Pkg20StdlibReactivity10.Diamond.kinds' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStdlib.Pkg20StdlibReactivity10.Diamond.kinds

/-- info: 'SvelteStdlib.Pkg20StdlibReactivity10.Diamond.step' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStdlib.Pkg20StdlibReactivity10.Diamond.step

/-- info: 'SvelteStdlib.Pkg20StdlibReactivity10.Settled.same' does not depend on any axioms -/
#guard_msgs in #print axioms SvelteStdlib.Pkg20StdlibReactivity10.Settled.same

/-- info: 'SvelteStdlib.Pkg20StdlibReactivity10.set_ind' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStdlib.Pkg20StdlibReactivity10.set_ind

/-- info: 'SvelteStdlib.Pkg20StdlibReactivity10.once' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStdlib.Pkg20StdlibReactivity10.once

/-- info: 'SvelteStdlib.Pkg20StdlibReactivity10.in_order' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStdlib.Pkg20StdlibReactivity10.in_order

/-- info: 'SvelteStdlib.Pkg20StdlibReactivity10.Long.same' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteStdlib.Pkg20StdlibReactivity10.Long.same

/-- info: 'SvelteStdlib.Pkg20StdlibReactivity10.Phase.step' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStdlib.Pkg20StdlibReactivity10.Phase.step

/-- info: 'SvelteStdlib.Pkg20StdlibReactivity10.twice' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStdlib.Pkg20StdlibReactivity10.twice

/-- info: 'SvelteStdlib.Pkg20StdlibReactivity10.Examples.after_reach' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStdlib.Pkg20StdlibReactivity10.Examples.after_reach

/-- info: 'SvelteStdlib.Pkg20StdlibReactivity10.Examples.mute' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteStdlib.Pkg20StdlibReactivity10.Examples.mute

/-- info: 'SvelteStdlib.Pkg20StdlibReactivity10.Examples.missed_ok' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteStdlib.Pkg20StdlibReactivity10.Examples.missed_ok

/-- info: 'SvelteStdlib.Pkg20StdlibReactivity10.Examples.check_ok' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStdlib.Pkg20StdlibReactivity10.Examples.check_ok

/-- info: 'SvelteStdlib.Pkg20StdlibReactivity10.Examples.res_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStdlib.Pkg20StdlibReactivity10.Examples.res_eq

/-- info: 'SvelteStdlib.Pkg20StdlibReactivity10.Examples.running' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteStdlib.Pkg20StdlibReactivity10.Examples.running

/-- info: 'SvelteStdlib.Pkg20StdlibReactivity10.Examples.mute_one' does not depend on any axioms -/
#guard_msgs in #print axioms SvelteStdlib.Pkg20StdlibReactivity10.Examples.mute_one

/-- info: 'SvelteStdlib.Pkg20StdlibReactivity10.Examples.one_set' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteStdlib.Pkg20StdlibReactivity10.Examples.one_set

/-- info: 'SvelteStdlib.Pkg20StdlibReactivity10.Examples.root' does not depend on any axioms -/
#guard_msgs in #print axioms SvelteStdlib.Pkg20StdlibReactivity10.Examples.root

/-- info: 'SvelteStdlib.Pkg20StdlibReactivity10.Examples.direct' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteStdlib.Pkg20StdlibReactivity10.Examples.direct

/-- info: 'SvelteStdlib.Pkg20StdlibReactivity10.Examples.once_example' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStdlib.Pkg20StdlibReactivity10.Examples.once_example

/-- info: 'SvelteStdlib.Pkg20StdlibReactivity10.Examples.once_mixed_example' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in #print axioms SvelteStdlib.Pkg20StdlibReactivity10.Examples.once_mixed_example

/-- info: 'SvelteStdlib.Pkg20StdlibReactivity10.Examples.twice_example' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStdlib.Pkg20StdlibReactivity10.Examples.twice_example

/-- info: 'SvelteStdlib.Pkg20StdlibReactivity10.Examples.once_after_example' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in #print axioms SvelteStdlib.Pkg20StdlibReactivity10.Examples.once_after_example

/-- info: 'SvelteStdlib.Pkg20StdlibReactivity10.Examples.reentrant_example' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in #print axioms SvelteStdlib.Pkg20StdlibReactivity10.Examples.reentrant_example

/-- info: 'SvelteStdlib.Pkg20StdlibReactivity10.Examples.queued_reach' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStdlib.Pkg20StdlibReactivity10.Examples.queued_reach

/-- info: 'SvelteStdlib.Pkg20StdlibReactivity10.Examples.in_order_example' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in #print axioms SvelteStdlib.Pkg20StdlibReactivity10.Examples.in_order_example

/-- info: 'SvelteStdlib.Pkg20StdlibReactivity10.Examples.reach_run' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStdlib.Pkg20StdlibReactivity10.Examples.reach_run

/-- info: 'SvelteStdlib.Pkg20StdlibReactivity10.Examples.stopped_example' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in #print axioms SvelteStdlib.Pkg20StdlibReactivity10.Examples.stopped_example

/-- info: 'SvelteStdlib.Pkg20StdlibReactivity10.Examples.restart_example' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in #print axioms SvelteStdlib.Pkg20StdlibReactivity10.Examples.restart_example

/-- info: 'SvelteStdlib.Pkg20StdlibReactivity10.Examples.cleanup_example' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in #print axioms SvelteStdlib.Pkg20StdlibReactivity10.Examples.cleanup_example
