/-
  Annex D.12 (SvelteElements), package "19-custom-elements-06": axiom audit of the files
  `SvelteElements/Pkg19CustomElements06*.lean`. Each `#guard_msgs` fails the build if a theorem
  depends on anything beyond the standard axioms (`propext`, `Classical.choice`, `Quot.sound`). Every
  theorem of these files is listed here (sec-annex-d-lean-checking).
-/
import SvelteElements.Pkg19CustomElements06Life
import SvelteElements.Pkg19CustomElements06Later
import SvelteElements.Pkg19CustomElements06Css
import SvelteElements.Pkg19CustomElements06Examples

/-- info: 'SvelteElements.Pkg19CustomElements06.Grow.refl' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteElements.Pkg19CustomElements06.Grow.refl

/-- info: 'SvelteElements.Pkg19CustomElements06.Grow.trans' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteElements.Pkg19CustomElements06.Grow.trans

/-- info: 'SvelteElements.Pkg19CustomElements06.Grow.of_eq' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteElements.Pkg19CustomElements06.Grow.of_eq

/-- info: 'SvelteElements.Pkg19CustomElements06.map_modify_keep' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteElements.Pkg19CustomElements06.map_modify_keep

/-- info: 'SvelteElements.Pkg19CustomElements06.Grow.setRun' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteElements.Pkg19CustomElements06.Grow.setRun

/-- info: 'SvelteElements.Pkg19CustomElements06.Grow.setMgr' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteElements.Pkg19CustomElements06.Grow.setMgr

/-- info: 'SvelteElements.Pkg19CustomElements06.Grow.fold' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteElements.Pkg19CustomElements06.Grow.fold

/-- info: 'SvelteElements.Pkg19CustomElements06.Grow.foldP' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteElements.Pkg19CustomElements06.Grow.foldP

/-- info: 'SvelteElements.Pkg19CustomElements06.Grow.ite' does not depend on any axioms -/
#guard_msgs in #print axioms SvelteElements.Pkg19CustomElements06.Grow.ite

/-- info: 'SvelteElements.Pkg19CustomElements06.Grow.log' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteElements.Pkg19CustomElements06.Grow.log

/-- info: 'SvelteElements.Pkg19CustomElements06.Grow.abortRun' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteElements.Pkg19CustomElements06.Grow.abortRun

/-- info: 'SvelteElements.Pkg19CustomElements06.Grow.abortOpt' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteElements.Pkg19CustomElements06.Grow.abortOpt

/-- info: 'SvelteElements.Pkg19CustomElements06.Grow.decr' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteElements.Pkg19CustomElements06.Grow.decr

/-- info: 'SvelteElements.Pkg19CustomElements06.Grow.finishRun' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteElements.Pkg19CustomElements06.Grow.finishRun

/-- info: 'SvelteElements.Pkg19CustomElements06.Grow.startRun' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteElements.Pkg19CustomElements06.Grow.startRun

/-- info: 'SvelteElements.Pkg19CustomElements06.Grow.getConfig' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteElements.Pkg19CustomElements06.Grow.getConfig

/-- info: 'SvelteElements.Pkg19CustomElements06.runTransition_sig' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteElements.Pkg19CustomElements06.runTransition_sig

/-- info: 'SvelteElements.Pkg19CustomElements06.Grow.runTransition' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteElements.Pkg19CustomElements06.Grow.runTransition

/-- info: 'SvelteElements.Pkg19CustomElements06.Grow.transitionIn' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteElements.Pkg19CustomElements06.Grow.transitionIn

/-- info: 'SvelteElements.Pkg19CustomElements06.Grow.transitionOut' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteElements.Pkg19CustomElements06.Grow.transitionOut

/-- info: 'SvelteElements.Pkg19CustomElements06.Grow.intros' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteElements.Pkg19CustomElements06.Grow.intros

/-- info: 'SvelteElements.Pkg19CustomElements06.Grow.destroyEl' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteElements.Pkg19CustomElements06.Grow.destroyEl

/-- info: 'SvelteElements.Pkg19CustomElements06.Grow.destroyL' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteElements.Pkg19CustomElements06.Grow.destroyL

/-- info: 'SvelteElements.Pkg19CustomElements06.Grow.destroyU' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteElements.Pkg19CustomElements06.Grow.destroyU

/-- info: 'SvelteElements.Pkg19CustomElements06.Grow.pauseUnit' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteElements.Pkg19CustomElements06.Grow.pauseUnit

/-- info: 'SvelteElements.Pkg19CustomElements06.Grow.resumeUnit' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteElements.Pkg19CustomElements06.Grow.resumeUnit

/-- info: 'SvelteElements.Pkg19CustomElements06.Grow.slotUpd' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteElements.Pkg19CustomElements06.Grow.slotUpd

/-- info: 'SvelteElements.Pkg19CustomElements06.Grow.applyAnimation' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteElements.Pkg19CustomElements06.Grow.applyAnimation

/-- info: 'SvelteElements.Pkg19CustomElements06.Grow.eachUpd' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteElements.Pkg19CustomElements06.Grow.eachUpd

/-- info: 'SvelteElements.Pkg19CustomElements06.Frame.refl' does not depend on any axioms -/
#guard_msgs in #print axioms SvelteElements.Pkg19CustomElements06.Frame.refl

/-- info: 'SvelteElements.Pkg19CustomElements06.Frame.trans' does not depend on any axioms -/
#guard_msgs in #print axioms SvelteElements.Pkg19CustomElements06.Frame.trans

/-- info: 'SvelteElements.Pkg19CustomElements06.frame_writeB' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteElements.Pkg19CustomElements06.frame_writeB

/-- info: 'SvelteElements.Pkg19CustomElements06.frame_attr' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteElements.Pkg19CustomElements06.frame_attr

/-- info: 'SvelteElements.Pkg19CustomElements06.frame_ceflush' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteElements.Pkg19CustomElements06.frame_ceflush

/-- info: 'SvelteElements.Pkg19CustomElements06.frame_flush' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteElements.Pkg19CustomElements06.frame_flush

/-- info: 'SvelteElements.Pkg19CustomElements06.frame_flushSync' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteElements.Pkg19CustomElements06.frame_flushSync

/-- info: 'SvelteElements.Pkg19CustomElements06.frame_setProp' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteElements.Pkg19CustomElements06.frame_setProp

/-- info: 'SvelteElements.Pkg19CustomElements06.frame_assign' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteElements.Pkg19CustomElements06.frame_assign

/-- info: 'SvelteElements.Pkg19CustomElements06.frame_read' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteElements.Pkg19CustomElements06.frame_read

/-- info: 'SvelteElements.Pkg19CustomElements06.frame_schedule' does not depend on any axioms -/
#guard_msgs in #print axioms SvelteElements.Pkg19CustomElements06.frame_schedule

/-- info: 'SvelteElements.Pkg19CustomElements06.Stage.reach' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteElements.Pkg19CustomElements06.Stage.reach

/-- info: 'SvelteElements.Pkg19CustomElements06.Inv.new' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteElements.Pkg19CustomElements06.Inv.new

/-- info: 'SvelteElements.Pkg19CustomElements06.Inv.live_inst' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteElements.Pkg19CustomElements06.Inv.live_inst

/-- info: 'SvelteElements.Pkg19CustomElements06.Inv.hasRoot' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteElements.Pkg19CustomElements06.Inv.hasRoot

/-- info: 'SvelteElements.Pkg19CustomElements06.Inv.props' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteElements.Pkg19CustomElements06.Inv.props

/-- info: 'SvelteElements.Pkg19CustomElements06.Inv.kids' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteElements.Pkg19CustomElements06.Inv.kids

/-- info: 'SvelteElements.Pkg19CustomElements06.Inv.liveMap' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteElements.Pkg19CustomElements06.Inv.liveMap

/-- info: 'SvelteElements.Pkg19CustomElements06.inv_flushLive' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteElements.Pkg19CustomElements06.inv_flushLive

/-- info: 'SvelteElements.Pkg19CustomElements06.inv_andFlush' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteElements.Pkg19CustomElements06.inv_andFlush

/-- info: 'SvelteElements.Pkg19CustomElements06.inv_touch' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteElements.Pkg19CustomElements06.inv_touch

/-- info: 'SvelteElements.Pkg19CustomElements06.insts_append' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteElements.Pkg19CustomElements06.insts_append

/-- info: 'SvelteElements.Pkg19CustomElements06.insts_eraseLight' does not depend on any axioms -/
#guard_msgs in #print axioms SvelteElements.Pkg19CustomElements06.insts_eraseLight

/-- info: 'SvelteElements.Pkg19CustomElements06.insts_removed' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteElements.Pkg19CustomElements06.insts_removed

/-- info: 'SvelteElements.Pkg19CustomElements06.createE_cases' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteElements.Pkg19CustomElements06.createE_cases

/-- info: 'SvelteElements.Pkg19CustomElements06.createE_noop' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteElements.Pkg19CustomElements06.createE_noop

/-- info: 'SvelteElements.Pkg19CustomElements06.dataStep_frame' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteElements.Pkg19CustomElements06.dataStep_frame

/-- info: 'SvelteElements.Pkg19CustomElements06.evalBody_ok' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteElements.Pkg19CustomElements06.evalBody_ok

/-- info: 'SvelteElements.Pkg19CustomElements06.inv_create' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteElements.Pkg19CustomElements06.inv_create

/-- info: 'SvelteElements.Pkg19CustomElements06.inv_destroy' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteElements.Pkg19CustomElements06.inv_destroy

/-- info: 'SvelteElements.Pkg19CustomElements06.inv_step' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteElements.Pkg19CustomElements06.inv_step

/-- info: 'SvelteElements.Pkg19CustomElements06.inv_run' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteElements.Pkg19CustomElements06.inv_run

/-- info: 'SvelteElements.Pkg19CustomElements06.inv_reached' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteElements.Pkg19CustomElements06.inv_reached

/-- info: 'SvelteElements.Pkg19CustomElements06.runE_append' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteElements.Pkg19CustomElements06.runE_append

/-- info: 'SvelteElements.Pkg19CustomElements06.Reached.step' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteElements.Pkg19CustomElements06.Reached.step

/-- info: 'SvelteElements.Pkg19CustomElements06.kids_lights' does not depend on any axioms -/
#guard_msgs in #print axioms SvelteElements.Pkg19CustomElements06.kids_lights

/-- info: 'SvelteElements.Pkg19CustomElements06.expand_lights' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteElements.Pkg19CustomElements06.expand_lights

/-- info: 'SvelteElements.Pkg19CustomElements06.create_made' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteElements.Pkg19CustomElements06.create_made

/-- info: 'SvelteElements.Pkg19CustomElements06.create_target' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteElements.Pkg19CustomElements06.create_target

/-- info: 'SvelteElements.Pkg19CustomElements06.events_from' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteElements.Pkg19CustomElements06.events_from

/-- info: 'SvelteElements.Pkg19CustomElements06.unmount_log' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteElements.Pkg19CustomElements06.unmount_log

/-- info: 'SvelteElements.Pkg19CustomElements06.machine_reads' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteElements.Pkg19CustomElements06.machine_reads

/-- info: 'SvelteElements.Pkg19CustomElements06.reads_from_empty' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteElements.Pkg19CustomElements06.reads_from_empty

/-- info: 'SvelteElements.Pkg19CustomElements06.setsOf_take' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteElements.Pkg19CustomElements06.setsOf_take

/-- info: 'SvelteElements.Pkg19CustomElements06.outer_invisible' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteElements.Pkg19CustomElements06.outer_invisible

/-- info: 'SvelteElements.Pkg19CustomElements06.mount_log' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteElements.Pkg19CustomElements06.mount_log

/-- info: 'SvelteElements.Pkg19CustomElements06.mount_no_effect' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteElements.Pkg19CustomElements06.mount_no_effect

/-- info: 'SvelteElements.Pkg19CustomElements06.create_no_flush' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteElements.Pkg19CustomElements06.create_no_flush

/-- info: 'SvelteElements.Pkg19CustomElements06.runs_need_flush' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteElements.Pkg19CustomElements06.runs_need_flush

/-- info: 'SvelteElements.Pkg19CustomElements06.machine_first_flush' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteElements.Pkg19CustomElements06.machine_first_flush

/-- info: 'SvelteElements.Pkg19CustomElements06.first_flush' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteElements.Pkg19CustomElements06.first_flush

/-- info: 'SvelteElements.Pkg19CustomElements06.flush_ops' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteElements.Pkg19CustomElements06.flush_ops

/-- info: 'SvelteElements.Pkg19CustomElements06.record_host' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteElements.Pkg19CustomElements06.record_host

/-- info: 'SvelteElements.Pkg19CustomElements06.host_value' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteElements.Pkg19CustomElements06.host_value

/-- info: 'SvelteElements.Pkg19CustomElements06.adopt_congr' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteElements.Pkg19CustomElements06.adopt_congr

/-- info: 'SvelteElements.Pkg19CustomElements06.dataStep_congr' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteElements.Pkg19CustomElements06.dataStep_congr

/-- info: 'SvelteElements.Pkg19CustomElements06.dataStep_congr_ex' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteElements.Pkg19CustomElements06.dataStep_congr_ex

/-- info: 'SvelteElements.Pkg19CustomElements06.creation_error' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteElements.Pkg19CustomElements06.creation_error

/-- info: 'SvelteElements.Pkg19CustomElements06.connect_returns' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteElements.Pkg19CustomElements06.connect_returns

/-- info: 'SvelteElements.Pkg19CustomElements06.retry' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteElements.Pkg19CustomElements06.retry

/-- info: 'SvelteElements.Pkg19CustomElements06.Stage.unmounts' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteElements.Pkg19CustomElements06.Stage.unmounts

/-- info: 'SvelteElements.Pkg19CustomElements06.lights_filter' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteElements.Pkg19CustomElements06.lights_filter

/-- info: 'SvelteElements.Pkg19CustomElements06.destroy_removes' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteElements.Pkg19CustomElements06.destroy_removes

/-- info: 'SvelteElements.Pkg19CustomElements06.destroy_after_flush' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteElements.Pkg19CustomElements06.destroy_after_flush

/-- info: 'SvelteElements.Pkg19CustomElements06.disconnect_destroys' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteElements.Pkg19CustomElements06.disconnect_destroys

/-- info: 'SvelteElements.Pkg19CustomElements06.getAttr_map_val' does not depend on any axioms -/
#guard_msgs in #print axioms SvelteElements.Pkg19CustomElements06.getAttr_map_val

/-- info: 'SvelteElements.Pkg19CustomElements06.record_get' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteElements.Pkg19CustomElements06.record_get

/-- info: 'SvelteElements.Pkg19CustomElements06.mem_names' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteElements.Pkg19CustomElements06.mem_names

/-- info: 'SvelteElements.Pkg19CustomElements06.sees' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteElements.Pkg19CustomElements06.sees

/-- info: 'SvelteElements.Pkg19CustomElements06.rest_sees' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteElements.Pkg19CustomElements06.rest_sees

/-- info: 'SvelteElements.Pkg19CustomElements06.identifier_sees' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteElements.Pkg19CustomElements06.identifier_sees

/-- info: 'SvelteElements.Pkg19CustomElements06.dollar_props_sees' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteElements.Pkg19CustomElements06.dollar_props_sees

/-- info: 'SvelteElements.Pkg19CustomElements06.dollar_rest_sees' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteElements.Pkg19CustomElements06.dollar_rest_sees

/-- info: 'SvelteElements.Pkg19CustomElements06.initialDataL_keys' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteElements.Pkg19CustomElements06.initialDataL_keys

/-- info: 'SvelteElements.Pkg19CustomElements06.adopt_keys' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteElements.Pkg19CustomElements06.adopt_keys

/-- info: 'SvelteElements.Pkg19CustomElements06.create_props' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteElements.Pkg19CustomElements06.create_props

/-- info: 'SvelteElements.Pkg19CustomElements06.childrenOf_slot' does not depend on any axioms -/
#guard_msgs in #print axioms SvelteElements.Pkg19CustomElements06.childrenOf_slot

/-- info: 'SvelteElements.Pkg19CustomElements06.slotsStep_data' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteElements.Pkg19CustomElements06.slotsStep_data

/-- info: 'SvelteElements.Pkg19CustomElements06.created_keys' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteElements.Pkg19CustomElements06.created_keys

/-- info: 'SvelteElements.Pkg19CustomElements06.slot_reaches' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteElements.Pkg19CustomElements06.slot_reaches

/-- info: 'SvelteElements.Pkg19CustomElements06.children_passed' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteElements.Pkg19CustomElements06.children_passed

/-- info: 'SvelteElements.Pkg19CustomElements06.children_kept' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteElements.Pkg19CustomElements06.children_kept

/-- info: 'SvelteElements.Pkg19CustomElements06.children_rendered' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteElements.Pkg19CustomElements06.children_rendered

/-- info: 'SvelteElements.Pkg19CustomElements06.children_not_provided' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteElements.Pkg19CustomElements06.children_not_provided

/-- info: 'SvelteElements.Pkg19CustomElements06.children_truthy_kept' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteElements.Pkg19CustomElements06.children_truthy_kept

/-- info: 'SvelteElements.Pkg19CustomElements06.children_stored' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteElements.Pkg19CustomElements06.children_stored

/-- info: 'SvelteElements.Pkg19CustomElements06.HasSnippet.congr' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteElements.Pkg19CustomElements06.HasSnippet.congr

/-- info: 'SvelteElements.Pkg19CustomElements06.HasSnippet.flush' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteElements.Pkg19CustomElements06.HasSnippet.flush

/-- info: 'SvelteElements.Pkg19CustomElements06.HasSnippet.flushLive' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteElements.Pkg19CustomElements06.HasSnippet.flushLive

/-- info: 'SvelteElements.Pkg19CustomElements06.schedule_same' does not depend on any axioms -/
#guard_msgs in #print axioms SvelteElements.Pkg19CustomElements06.schedule_same

/-- info: 'SvelteElements.Pkg19CustomElements06.HasSnippet.touch' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteElements.Pkg19CustomElements06.HasSnippet.touch

/-- info: 'SvelteElements.Pkg19CustomElements06.HasSnippet.create' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteElements.Pkg19CustomElements06.HasSnippet.create

/-- info: 'SvelteElements.Pkg19CustomElements06.HasSnippet.step' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteElements.Pkg19CustomElements06.HasSnippet.step

/-- info: 'SvelteElements.Pkg19CustomElements06.children_later' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteElements.Pkg19CustomElements06.children_later

/-- info: 'SvelteElements.Pkg19CustomElements06.Grow.newEl' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteElements.Pkg19CustomElements06.Grow.newEl

/-- info: 'SvelteElements.Pkg19CustomElements06.Grow.newMgrs' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteElements.Pkg19CustomElements06.Grow.newMgrs

/-- info: 'SvelteElements.Pkg19CustomElements06.Grow.instL' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteElements.Pkg19CustomElements06.Grow.instL

/-- info: 'SvelteElements.Pkg19CustomElements06.Grow.sweepL' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteElements.Pkg19CustomElements06.Grow.sweepL

/-- info: 'SvelteElements.Pkg19CustomElements06.Grow.sweepU' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteElements.Pkg19CustomElements06.Grow.sweepU

/-- info: 'SvelteElements.Pkg19CustomElements06.Grow.sweep' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteElements.Pkg19CustomElements06.Grow.sweep

/-- info: 'SvelteElements.Pkg19CustomElements06.Grow.settle' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteElements.Pkg19CustomElements06.Grow.settle

/-- info: 'SvelteElements.Pkg19CustomElements06.Grow.finish' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteElements.Pkg19CustomElements06.Grow.finish

/-- info: 'SvelteElements.Pkg19CustomElements06.Grow.units' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteElements.Pkg19CustomElements06.Grow.units

/-- info: 'SvelteElements.Pkg19CustomElements06.Grow.reIe' does not depend on any axioms -/
#guard_msgs in #print axioms SvelteElements.Pkg19CustomElements06.Grow.reIe

/-- info: 'SvelteElements.Pkg19CustomElements06.Grow.updL' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteElements.Pkg19CustomElements06.Grow.updL

/-- info: 'SvelteElements.Pkg19CustomElements06.Grow.updAll' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteElements.Pkg19CustomElements06.Grow.updAll

/-- info: 'SvelteElements.Pkg19CustomElements06.Grow.finTree' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteElements.Pkg19CustomElements06.Grow.finTree

/-- info: 'SvelteElements.Pkg19CustomElements06.flush_eq' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteElements.Pkg19CustomElements06.flush_eq

/-- info: 'SvelteElements.Pkg19CustomElements06.newMgrs_quiet' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteElements.Pkg19CustomElements06.newMgrs_quiet

/-- info: 'SvelteElements.Pkg19CustomElements06.newEl_quiet' does not depend on any axioms -/
#guard_msgs in #print axioms SvelteElements.Pkg19CustomElements06.newEl_quiet

/-- info: 'SvelteElements.Pkg19CustomElements06.instL_quiet' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteElements.Pkg19CustomElements06.instL_quiet

/-- info: 'SvelteElements.Pkg19CustomElements06.sweepL_none' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteElements.Pkg19CustomElements06.sweepL_none

/-- info: 'SvelteElements.Pkg19CustomElements06.sweepU_none' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteElements.Pkg19CustomElements06.sweepU_none

/-- info: 'SvelteElements.Pkg19CustomElements06.finish_quiet' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteElements.Pkg19CustomElements06.finish_quiet

/-- info: 'SvelteElements.Pkg19CustomElements06.mount_quiet' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteElements.Pkg19CustomElements06.mount_quiet

/-- info: 'SvelteElements.Pkg19CustomElements06.mount_no_intro' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteElements.Pkg19CustomElements06.mount_no_intro

/-- info: 'SvelteElements.Pkg19CustomElements06.prefix_get' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteElements.Pkg19CustomElements06.prefix_get

/-- info: 'SvelteElements.Pkg19CustomElements06.nameOf_grow' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteElements.Pkg19CustomElements06.nameOf_grow

/-- info: 'SvelteElements.Pkg19CustomElements06.var_of_env' depends on axioms: [Quot.sound] -/
#guard_msgs in #print axioms SvelteElements.Pkg19CustomElements06.var_of_env

/-- info: 'SvelteElements.Pkg19CustomElements06.Grow.mlen' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteElements.Pkg19CustomElements06.Grow.mlen

/-- info: 'SvelteElements.Pkg19CustomElements06.names_grow' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteElements.Pkg19CustomElements06.names_grow

/-- info: 'SvelteElements.Pkg19CustomElements06.Sel.nil' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteElements.Pkg19CustomElements06.Sel.nil

/-- info: 'SvelteElements.Pkg19CustomElements06.Sel.append' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteElements.Pkg19CustomElements06.Sel.append

/-- info: 'SvelteElements.Pkg19CustomElements06.range_filter_map' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteElements.Pkg19CustomElements06.range_filter_map

/-- info: 'SvelteElements.Pkg19CustomElements06.newMgrs_sel' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteElements.Pkg19CustomElements06.newMgrs_sel

/-- info: 'SvelteElements.Pkg19CustomElements06.instL_due' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteElements.Pkg19CustomElements06.instL_due

/-- info: 'SvelteElements.Pkg19CustomElements06.Intro.grow' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteElements.Pkg19CustomElements06.Intro.grow

/-- info: 'SvelteElements.Pkg19CustomElements06.transitionIn_run' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteElements.Pkg19CustomElements06.transitionIn_run

/-- info: 'SvelteElements.Pkg19CustomElements06.intros_run' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteElements.Pkg19CustomElements06.intros_run

/-- info: 'SvelteElements.Pkg19CustomElements06.IntrosRun.grow' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteElements.Pkg19CustomElements06.IntrosRun.grow

/-- info: 'SvelteElements.Pkg19CustomElements06.due_isIn' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteElements.Pkg19CustomElements06.due_isIn

/-- info: 'SvelteElements.Pkg19CustomElements06.created_intros' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteElements.Pkg19CustomElements06.created_intros

/-- info: 'SvelteElements.Pkg19CustomElements06.slotUpd_create' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteElements.Pkg19CustomElements06.slotUpd_create

/-- info: 'SvelteElements.Pkg19CustomElements06.updL_cons' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteElements.Pkg19CustomElements06.updL_cons

/-- info: 'SvelteElements.Pkg19CustomElements06.updL_intros' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteElements.Pkg19CustomElements06.updL_intros

/-- info: 'SvelteElements.Pkg19CustomElements06.later_intros' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteElements.Pkg19CustomElements06.later_intros

/-- info: 'SvelteElements.Pkg19CustomElements06.instL_hidden' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteElements.Pkg19CustomElements06.instL_hidden

/-- info: 'SvelteElements.Pkg19CustomElements06.no_intro_then_intros' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteElements.Pkg19CustomElements06.no_intro_then_intros

/-- info: 'SvelteElements.Pkg19CustomElements06.hidden_creates' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteElements.Pkg19CustomElements06.hidden_creates

/-- info: 'SvelteElements.Pkg19CustomElements06.foldP_at' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteElements.Pkg19CustomElements06.foldP_at

/-- info: 'SvelteElements.Pkg19CustomElements06.foldl_out' does not depend on any axioms -/
#guard_msgs in #print axioms SvelteElements.Pkg19CustomElements06.foldl_out

/-- info: 'SvelteElements.Pkg19CustomElements06.foldl_out_at' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteElements.Pkg19CustomElements06.foldl_out_at

/-- info: 'SvelteElements.Pkg19CustomElements06.slotUpd_in' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteElements.Pkg19CustomElements06.slotUpd_in

/-- info: 'SvelteElements.Pkg19CustomElements06.itemStep_grow' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteElements.Pkg19CustomElements06.itemStep_grow

/-- info: 'SvelteElements.Pkg19CustomElements06.newStep_grow' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteElements.Pkg19CustomElements06.newStep_grow

/-- info: 'SvelteElements.Pkg19CustomElements06.pauseUnit_key' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteElements.Pkg19CustomElements06.pauseUnit_key

/-- info: 'SvelteElements.Pkg19CustomElements06.resumeUnit_key' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteElements.Pkg19CustomElements06.resumeUnit_key

/-- info: 'SvelteElements.Pkg19CustomElements06.withKids_key' does not depend on any axioms -/
#guard_msgs in #print axioms SvelteElements.Pkg19CustomElements06.withKids_key

/-- info: 'SvelteElements.Pkg19CustomElements06.itemStep_keys' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteElements.Pkg19CustomElements06.itemStep_keys

/-- info: 'SvelteElements.Pkg19CustomElements06.eachUpd_shape' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteElements.Pkg19CustomElements06.eachUpd_shape

/-- info: 'SvelteElements.Pkg19CustomElements06.eachUpd_in' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteElements.Pkg19CustomElements06.eachUpd_in

/-- info: 'SvelteElements.Pkg19CustomElements06.newStep_at' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteElements.Pkg19CustomElements06.newStep_at

/-- info: 'SvelteElements.Pkg19CustomElements06.eachUpd_new' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteElements.Pkg19CustomElements06.eachUpd_new

/-- info: 'SvelteElements.Pkg19CustomElements06.IntrosRun.base' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteElements.Pkg19CustomElements06.IntrosRun.base

/-- info: 'SvelteElements.Pkg19CustomElements06.sel_intros' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteElements.Pkg19CustomElements06.sel_intros

/-- info: 'SvelteElements.Pkg19CustomElements06.not_failed' does not depend on any axioms -/
#guard_msgs in #print axioms SvelteElements.Pkg19CustomElements06.not_failed

/-- info: 'SvelteElements.Pkg19CustomElements06.created_between' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteElements.Pkg19CustomElements06.created_between

/-- info: 'SvelteElements.Pkg19CustomElements06.creates_run' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteElements.Pkg19CustomElements06.creates_run

/-- info: 'SvelteElements.Pkg19CustomElements06.flush_intros' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteElements.Pkg19CustomElements06.flush_intros

/-- info: 'SvelteElements.Pkg19CustomElements06.Same.trans' does not depend on any axioms -/
#guard_msgs in #print axioms SvelteElements.Pkg19CustomElements06.Same.trans

/-- info: 'SvelteElements.Pkg19CustomElements06.Same.ite' does not depend on any axioms -/
#guard_msgs in #print axioms SvelteElements.Pkg19CustomElements06.Same.ite

/-- info: 'SvelteElements.Pkg19CustomElements06.Same.setRun' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteElements.Pkg19CustomElements06.Same.setRun

/-- info: 'SvelteElements.Pkg19CustomElements06.Same.abortRun' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteElements.Pkg19CustomElements06.Same.abortRun

/-- info: 'SvelteElements.Pkg19CustomElements06.Same.abortOpt' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteElements.Pkg19CustomElements06.Same.abortOpt

/-- info: 'SvelteElements.Pkg19CustomElements06.Same.decr' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteElements.Pkg19CustomElements06.Same.decr

/-- info: 'SvelteElements.Pkg19CustomElements06.Same.finishRun' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteElements.Pkg19CustomElements06.Same.finishRun

/-- info: 'SvelteElements.Pkg19CustomElements06.Same.startRun' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteElements.Pkg19CustomElements06.Same.startRun

/-- info: 'SvelteElements.Pkg19CustomElements06.Same.getConfig' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteElements.Pkg19CustomElements06.Same.getConfig

/-- info: 'SvelteElements.Pkg19CustomElements06.runTransition_one' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteElements.Pkg19CustomElements06.runTransition_one

/-- info: 'SvelteElements.Pkg19CustomElements06.transitionIn_only' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteElements.Pkg19CustomElements06.transitionIn_only

/-- info: 'SvelteElements.Pkg19CustomElements06.intros_only' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteElements.Pkg19CustomElements06.intros_only

/-- info: 'SvelteElements.Pkg19CustomElements06.Same.foldP' does not depend on any axioms -/
#guard_msgs in #print axioms SvelteElements.Pkg19CustomElements06.Same.foldP

/-- info: 'SvelteElements.Pkg19CustomElements06.Same.instL' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteElements.Pkg19CustomElements06.Same.instL

/-- info: 'SvelteElements.Pkg19CustomElements06.created_only' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteElements.Pkg19CustomElements06.created_only

/-- info: 'SvelteElements.Pkg19CustomElements06.created_motion' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteElements.Pkg19CustomElements06.created_motion

/-- info: 'SvelteElements.Pkg19CustomElements06.hosted_no_intro' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteElements.Pkg19CustomElements06.hosted_no_intro

/-- info: 'SvelteElements.Pkg19CustomElements06.run_writes' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteElements.Pkg19CustomElements06.run_writes

/-- info: 'SvelteElements.Pkg19CustomElements06.hosted_then_intros' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteElements.Pkg19CustomElements06.hosted_then_intros

/-- info: 'SvelteElements.Pkg19CustomElements06.hosted_flush_intros' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteElements.Pkg19CustomElements06.hosted_flush_intros

/-- info: 'SvelteElements.Pkg19CustomElements06.Css.rootOf_shadow' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteElements.Pkg19CustomElements06.Css.rootOf_shadow

/-- info: 'SvelteElements.Pkg19CustomElements06.Css.rootOf_document' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteElements.Pkg19CustomElements06.Css.rootOf_document

/-- info: 'SvelteElements.Pkg19CustomElements06.Css.compiled_eq' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteElements.Pkg19CustomElements06.Css.compiled_eq

/-- info: 'SvelteElements.Pkg19CustomElements06.Css.compiled_fun' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteElements.Pkg19CustomElements06.Css.compiled_fun

/-- info: 'SvelteElements.Pkg19CustomElements06.Css.ok_append' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteElements.Pkg19CustomElements06.Css.ok_append

/-- info: 'SvelteElements.Pkg19CustomElements06.Css.ok_fold' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteElements.Pkg19CustomElements06.Css.ok_fold

/-- info: 'SvelteElements.Pkg19CustomElements06.Css.ok_run' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteElements.Pkg19CustomElements06.Css.ok_run

/-- info: 'SvelteElements.Pkg19CustomElements06.Css.css_added' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteElements.Pkg19CustomElements06.Css.css_added

/-- info: 'SvelteElements.Pkg19CustomElements06.Css.css_only' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteElements.Pkg19CustomElements06.Css.css_only

/-- info: 'SvelteElements.Pkg19CustomElements06.Css.css_once' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteElements.Pkg19CustomElements06.Css.css_once

/-- info: 'SvelteElements.Pkg19CustomElements06.Css.css_option_irrelevant' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in #print axioms SvelteElements.Pkg19CustomElements06.Css.css_option_irrelevant

/-- info: 'SvelteElements.Pkg19CustomElements06.Examples.reached_of' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteElements.Pkg19CustomElements06.Examples.reached_of

/-- info: 'SvelteElements.Pkg19CustomElements06.Examples.provided_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteElements.Pkg19CustomElements06.Examples.provided_iff

/-- info: 'SvelteElements.Pkg19CustomElements06.Examples.not_sets' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteElements.Pkg19CustomElements06.Examples.not_sets
