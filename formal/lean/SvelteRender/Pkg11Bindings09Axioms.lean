/-
  Annex D.6 (SvelteRender), work package 11-bindings-09: the axioms that each theorem of the package depends on.
  The build fails when one depends on another axiom.
-/
import SvelteRender.Pkg11Bindings09Examples

namespace SvelteRender.Pkg11Bindings09

/-- info: 'SvelteRender.Pkg11Bindings09.lastOf_append' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms lastOf_append

/-- info: 'SvelteRender.Pkg11Bindings09.lastOf_nil' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in #print axioms lastOf_nil

/-- info: 'SvelteRender.Pkg11Bindings09.lastOf_cons' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms lastOf_cons

/-- info: 'SvelteRender.Pkg11Bindings09.Does.trans' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Does.trans

/-- info: 'SvelteRender.Pkg11Bindings09.Does.refl' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms Does.refl

/-- info: 'SvelteRender.Pkg11Bindings09.handler_does' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms handler_does

/-- info: 'SvelteRender.Pkg11Bindings09.runEffect_does' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms runEffect_does

/-- info: 'SvelteRender.Pkg11Bindings09.runOnce_does' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms runOnce_does

/-- info: 'SvelteRender.Pkg11Bindings09.inserting_does' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms inserting_does

/-- info: 'SvelteRender.Pkg11Bindings09.pass_eq' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms pass_eq

/-- info: 'SvelteRender.Pkg11Bindings09.pass_induct' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms pass_induct

/-- info: 'SvelteRender.Pkg11Bindings09.pass_does' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms pass_does

/-- info: 'SvelteRender.Pkg11Bindings09.step_replay' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms step_replay

/-- info: 'SvelteRender.Pkg11Bindings09.run_induct' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms run_induct

/-- info: 'SvelteRender.Pkg11Bindings09.run_snoc' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms run_snoc

/-- info: 'SvelteRender.Pkg11Bindings09.handler_ctl' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in #print axioms handler_ctl

/-- info: 'SvelteRender.Pkg11Bindings09.runEffect_ctl' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms runEffect_ctl

/-- info: 'SvelteRender.Pkg11Bindings09.pass_ctl' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms pass_ctl

/-- info: 'SvelteRender.Pkg11Bindings09.setup_ctl' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms setup_ctl

/-- info: 'SvelteRender.Pkg11Bindings09.handler_raf' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms handler_raf

/-- info: 'SvelteRender.Pkg11Bindings09.step_ctl' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms step_ctl

/-- info: 'SvelteRender.Pkg11Bindings09.run_ctl' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms run_ctl

/-- info: 'SvelteRender.Pkg11Bindings09.assign_hist' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms assign_hist

/-- info: 'SvelteRender.Pkg11Bindings09.handler_hist' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms handler_hist

/-- info: 'SvelteRender.Pkg11Bindings09.runEffect_hist' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms runEffect_hist

/-- info: 'SvelteRender.Pkg11Bindings09.inserting_hist' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms inserting_hist

/-- info: 'SvelteRender.Pkg11Bindings09.runOnce_hist' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms runOnce_hist

/-- info: 'SvelteRender.Pkg11Bindings09.pass_hist' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms pass_hist

/-- info: 'SvelteRender.Pkg11Bindings09.setup_hist' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms setup_hist

/-- info: 'SvelteRender.Pkg11Bindings09.step_hist' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms step_hist

/-- info: 'SvelteRender.Pkg11Bindings09.run_hist' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms run_hist

/-- info: 'SvelteRender.Pkg11Bindings09.Reached.ctl' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Reached.ctl

/-- info: 'SvelteRender.Pkg11Bindings09.Reached.hist' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Reached.hist

/-- info: 'SvelteRender.Pkg11Bindings09.Reached.snoc' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Reached.snoc

/-- info: 'SvelteRender.Pkg11Bindings09.Reached.induct' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Reached.induct

/-- info: 'SvelteRender.Pkg11Bindings09.plays_run' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms plays_run

/-- info: 'SvelteRender.Pkg11Bindings09.runEffect_idle' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms runEffect_idle

/-- info: 'SvelteRender.Pkg11Bindings09.runEffect_due' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms runEffect_due

/-- info: 'SvelteRender.Pkg11Bindings09.inserting_eq' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms inserting_eq

/-- info: 'SvelteRender.Pkg11Bindings09.inserting_idle' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms inserting_idle

/-- info: 'SvelteRender.Pkg11Bindings09.runOnce_idle' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms runOnce_idle

/-- info: 'SvelteRender.Pkg11Bindings09.pass_idle' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms pass_idle

/-- info: 'SvelteRender.Pkg11Bindings09.flush_render' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms flush_render

/-- info: 'SvelteRender.Pkg11Bindings09.flush_none' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms flush_none

/-- info: 'SvelteRender.Pkg11Bindings09.Reached.plays' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Reached.plays

/-- info: 'SvelteRender.Pkg11Bindings09.Reached.noFrame' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Reached.noFrame

/-- info: 'SvelteRender.Pkg11Bindings09.insert_list' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms insert_list

/-- info: 'SvelteRender.Pkg11Bindings09.twoWay_put' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms twoWay_put

/-- info: 'SvelteRender.Pkg11Bindings09.twoWay_on' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms twoWay_on

/-- info: 'SvelteRender.Pkg11Bindings09.bind_open' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms bind_open

/-- info: 'SvelteRender.Pkg11Bindings09.bind_indeterminate' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms bind_indeterminate

/-- info: 'SvelteRender.Pkg11Bindings09.sets_append' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms sets_append

/-- info: 'SvelteRender.Pkg11Bindings09.passive_step' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms passive_step

/-- info: 'SvelteRender.Pkg11Bindings09.assigns_after' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms assigns_after

/-- info: 'SvelteRender.Pkg11Bindings09.read_after' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms read_after

/-- info: 'SvelteRender.Pkg11Bindings09.ranges_after' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms ranges_after

/-- info: 'SvelteRender.Pkg11Bindings09.natural_size' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms natural_size

/-- info: 'SvelteRender.Pkg11Bindings09.media_table' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms media_table

/-- info: 'SvelteRender.Pkg11Bindings09.pushRanges_length' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms pushRanges_length

/-- info: 'SvelteRender.Pkg11Bindings09.pushRanges_get' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms pushRanges_get

/-- info: 'SvelteRender.Pkg11Bindings09.toArray_spec' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms toArray_spec

/-- info: 'SvelteRender.Pkg11Bindings09.someDiffers_iff' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms someDiffers_iff

/-- info: 'SvelteRender.Pkg11Bindings09.differs_iff' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms differs_iff

/-- info: 'SvelteRender.Pkg11Bindings09.buffered_after' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms buffered_after

/-- info: 'SvelteRender.Pkg11Bindings09.time_ranges' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms time_ranges

/-- info: 'SvelteRender.Pkg11Bindings09.timeActs' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms timeActs

/-- info: 'SvelteRender.Pkg11Bindings09.time_handler' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms time_handler

/-- info: 'SvelteRender.Pkg11Bindings09.current_time' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms current_time

/-- info: 'SvelteRender.Pkg11Bindings09.Agree.same' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in #print axioms Agree.same

/-- info: 'SvelteRender.Pkg11Bindings09.Agree.assign' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms Agree.assign

/-- info: 'SvelteRender.Pkg11Bindings09.Reached.agree' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Reached.agree

/-- info: 'SvelteRender.Pkg11Bindings09.current_time_tracks' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms current_time_tracks

/-- info: 'SvelteRender.Pkg11Bindings09.Reached.first' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Reached.first

/-- info: 'SvelteRender.Pkg11Bindings09.flush_paused' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms flush_paused

/-- info: 'SvelteRender.Pkg11Bindings09.bind_paused' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms bind_paused

/-- info: 'SvelteRender.Pkg11Bindings09.paused_tracks' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms paused_tracks

/-- info: 'SvelteRender.Pkg11Bindings09.rateActs' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms rateActs

/-- info: 'SvelteRender.Pkg11Bindings09.rate_effect' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms rate_effect

/-- info: 'SvelteRender.Pkg11Bindings09.rate_waits' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms rate_waits

/-- info: 'SvelteRender.Pkg11Bindings09.playback_rate' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms playback_rate

/-- info: 'SvelteRender.Pkg11Bindings09.rate_after_mount' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms rate_after_mount

/-- info: 'SvelteRender.Pkg11Bindings09.element_size' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms element_size

/-- info: 'SvelteRender.Pkg11Bindings09.resize_observer' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms resize_observer

/-- info: 'SvelteRender.Pkg11Bindings09.unobserve' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms unobserve

/-- info: 'SvelteRender.Pkg11Bindings09.Cmd.sys_tracks' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Cmd.sys_tracks

/-- info: 'SvelteRender.Pkg11Bindings09.Cmd.sys_lawful' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Cmd.sys_lawful

/-- info: 'SvelteRender.Pkg11Bindings09.runs_append' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms runs_append

/-- info: 'SvelteRender.Pkg11Bindings09.runs_set' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms runs_set

/-- info: 'SvelteRender.Pkg11Bindings09.handler_quiet' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms handler_quiet

/-- info: 'SvelteRender.Pkg11Bindings09.runEffect_done' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms runEffect_done

/-- info: 'SvelteRender.Pkg11Bindings09.flush_done' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms flush_done

/-- info: 'SvelteRender.Pkg11Bindings09.step_idle' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms step_idle

/-- info: 'SvelteRender.Pkg11Bindings09.runs_only_on_change' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms runs_only_on_change

/-- info: 'SvelteRender.Pkg11Bindings09.with_effect' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms with_effect

/-- info: 'SvelteRender.Pkg11Bindings09.flush_writes' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms flush_writes

/-- info: 'SvelteRender.Pkg11Bindings09.listeners_stay' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms listeners_stay

/-- info: 'SvelteRender.Pkg11Bindings09.silent_after_destroy' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms silent_after_destroy

end SvelteRender.Pkg11Bindings09
