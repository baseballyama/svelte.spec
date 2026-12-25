/-
  Annex D.6 (SvelteRender): axiom audit of the package 01-source-text-05, in the form of
  sec-annex-d-lean-checking. Each `#guard_msgs` fails the build if a theorem depends on anything beyond
  Lean's standard axioms (`propext`, `Classical.choice`, `Quot.sound`). Every theorem of the modules
  `Pkg01SourceText05*.lean` is listed here, in file order.
-/
import SvelteRender.Pkg01SourceText05Theorems
import SvelteRender.Pkg01SourceText05Examples

/-- info: 'SvelteRender.Pkg01SourceText05.Cmd.worlds_last' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg01SourceText05.Cmd.worlds_last

/-- info: 'SvelteRender.Pkg01SourceText05.Calm.init' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg01SourceText05.Calm.init

/-- info: 'SvelteRender.Pkg01SourceText05.Calm.set' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg01SourceText05.Calm.set

/-- info: 'SvelteRender.Pkg01SourceText05.Calm.get' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg01SourceText05.Calm.get

/-- info: 'SvelteRender.Pkg01SourceText05.destroyTop_flat' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg01SourceText05.destroyTop_flat

/-- info: 'SvelteRender.Pkg01SourceText05.destroyAll' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg01SourceText05.destroyAll

/-- info: 'SvelteRender.Pkg01SourceText05.createTop_new' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg01SourceText05.createTop_new

/-- info: 'SvelteRender.Pkg01SourceText05.noWrite' does not depend on any axioms -/
#guard_msgs in #print axioms SvelteRender.Pkg01SourceText05.noWrite

/-- info: 'SvelteRender.Pkg01SourceText05.flush_runs' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg01SourceText05.flush_runs

/-- info: 'SvelteRender.Pkg01SourceText05.flush_done' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg01SourceText05.flush_done

/-- info: 'SvelteRender.Pkg01SourceText05.deps_current' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg01SourceText05.deps_current

/-- info: 'SvelteRender.Pkg01SourceText05.rerun' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg01SourceText05.rerun

/-- info: 'SvelteRender.Pkg01SourceText05.ran_now' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg01SourceText05.ran_now

/-- info: 'SvelteRender.Pkg01SourceText05.output_current' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg01SourceText05.output_current

/-- info: 'SvelteRender.Pkg01SourceText05.Gets.trans' does not depend on any axioms -/
#guard_msgs in #print axioms SvelteRender.Pkg01SourceText05.Gets.trans

/-- info: 'SvelteRender.Pkg01SourceText05.Gets.keep' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg01SourceText05.Gets.keep

/-- info: 'SvelteRender.Pkg01SourceText05.set_val' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg01SourceText05.set_val

/-- info: 'SvelteRender.Pkg01SourceText05.toProg_below' does not depend on any axioms -/
#guard_msgs in #print axioms SvelteRender.Pkg01SourceText05.toProg_below

/-- info: 'SvelteRender.Pkg01SourceText05.blocks' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg01SourceText05.blocks

/-- info: 'SvelteRender.Pkg01SourceText05.locate_spec' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg01SourceText05.locate_spec

/-- info: 'SvelteRender.Pkg01SourceText05.locate_lt' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg01SourceText05.locate_lt

/-- info: 'SvelteRender.Pkg01SourceText05.le_sum' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg01SourceText05.le_sum

/-- info: 'SvelteRender.Pkg01SourceText05.size_lt' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg01SourceText05.size_lt

/-- info: 'SvelteRender.Pkg01SourceText05.items_lt' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg01SourceText05.items_lt

/-- info: 'SvelteRender.Pkg01SourceText05.code_inj' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg01SourceText05.code_inj

/-- info: 'SvelteRender.Pkg01SourceText05.div_mod_inj' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg01SourceText05.div_mod_inj

/-- info: 'SvelteRender.Pkg01SourceText05.cell_inj' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg01SourceText05.cell_inj

/-- info: 'SvelteRender.Pkg01SourceText05.cell_prop' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg01SourceText05.cell_prop

/-- info: 'SvelteRender.Pkg01SourceText05.propCell_inj' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg01SourceText05.propCell_inj

/-- info: 'SvelteRender.Pkg01SourceText05.getAll_gets' does not depend on any axioms -/
#guard_msgs in #print axioms SvelteRender.Pkg01SourceText05.getAll_gets

/-- info: 'SvelteRender.Pkg01SourceText05.getAll_val' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg01SourceText05.getAll_val

/-- info: 'SvelteRender.Pkg01SourceText05.eval_val' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg01SourceText05.eval_val

/-- info: 'SvelteRender.Pkg01SourceText05.Steps.refl' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg01SourceText05.Steps.refl

/-- info: 'SvelteRender.Pkg01SourceText05.Steps.trans' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg01SourceText05.Steps.trans

/-- info: 'SvelteRender.Pkg01SourceText05.Steps.mono' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg01SourceText05.Steps.mono

/-- info: 'SvelteRender.Pkg01SourceText05.Steps.calm' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg01SourceText05.Steps.calm

/-- info: 'SvelteRender.Pkg01SourceText05.eval_steps' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg01SourceText05.eval_steps

/-- info: 'SvelteRender.Pkg01SourceText05.put_val' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg01SourceText05.put_val

/-- info: 'SvelteRender.Pkg01SourceText05.put_steps' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg01SourceText05.put_steps

/-- info: 'SvelteRender.Pkg01SourceText05.alloc_steps' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg01SourceText05.alloc_steps

/-- info: 'SvelteRender.Pkg01SourceText05.log_steps' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg01SourceText05.log_steps

/-- info: 'SvelteRender.Pkg01SourceText05.proxify_steps' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg01SourceText05.proxify_steps

/-- info: 'SvelteRender.Pkg01SourceText05.proxifyProps_steps' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg01SourceText05.proxifyProps_steps

/-- info: 'SvelteRender.Pkg01SourceText05.Fresh.asg' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteRender.Pkg01SourceText05.Fresh.asg

/-- info: 'SvelteRender.Pkg01SourceText05.build_steps' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg01SourceText05.build_steps

/-- info: 'SvelteRender.Pkg01SourceText05.buildProps_steps' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg01SourceText05.buildProps_steps

/-- info: 'SvelteRender.Pkg01SourceText05.store_steps' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg01SourceText05.store_steps

/-- info: 'SvelteRender.Pkg01SourceText05.assign_steps' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg01SourceText05.assign_steps

/-- info: 'SvelteRender.Pkg01SourceText05.OfBnd.asg' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteRender.Pkg01SourceText05.OfBnd.asg

/-- info: 'SvelteRender.Pkg01SourceText05.assign_asg' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg01SourceText05.assign_asg

/-- info: 'SvelteRender.Pkg01SourceText05.setState_assign' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg01SourceText05.setState_assign

/-- info: 'SvelteRender.Pkg01SourceText05.isState_locate' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteRender.Pkg01SourceText05.isState_locate

/-- info: 'SvelteRender.Pkg01SourceText05.lookup_some_mem' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg01SourceText05.lookup_some_mem

/-- info: 'SvelteRender.Pkg01SourceText05.setExport_steps' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg01SourceText05.setExport_steps

/-- info: 'SvelteRender.Pkg01SourceText05.setMember_steps' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg01SourceText05.setMember_steps

/-- info: 'SvelteRender.Pkg01SourceText05.runAct_steps' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg01SourceText05.runAct_steps

/-- info: 'SvelteRender.Pkg01SourceText05.foldl_steps' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg01SourceText05.foldl_steps

/-- info: 'SvelteRender.Pkg01SourceText05.callFn_steps' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg01SourceText05.callFn_steps

/-- info: 'SvelteRender.Pkg01SourceText05.buildArgs_steps' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg01SourceText05.buildArgs_steps

/-- info: 'SvelteRender.Pkg01SourceText05.runStmt_steps' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg01SourceText05.runStmt_steps

/-- info: 'SvelteRender.Pkg01SourceText05.callFn_own' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg01SourceText05.callFn_own

/-- info: 'SvelteRender.Pkg01SourceText05.itemsOf_append' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteRender.Pkg01SourceText05.itemsOf_append

/-- info: 'SvelteRender.Pkg01SourceText05.itemsOf_logs' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg01SourceText05.itemsOf_logs

/-- info: 'SvelteRender.Pkg01SourceText05.itemsOf_outs' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg01SourceText05.itemsOf_outs

/-- info: 'SvelteRender.Pkg01SourceText05.itemsOf_prefix' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteRender.Pkg01SourceText05.itemsOf_prefix

/-- info: 'SvelteRender.Pkg01SourceText05.split_append' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg01SourceText05.split_append

/-- info: 'SvelteRender.Pkg01SourceText05.runItem_steps' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg01SourceText05.runItem_steps

/-- info: 'SvelteRender.Pkg01SourceText05.runItem_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg01SourceText05.runItem_spec

/-- info: 'SvelteRender.Pkg01SourceText05.runItems_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg01SourceText05.runItems_spec

/-- info: 'SvelteRender.Pkg01SourceText05.runItems_append' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg01SourceText05.runItems_append

/-- info: 'SvelteRender.Pkg01SourceText05.Leads.trans' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteRender.Pkg01SourceText05.Leads.trans

/-- info: 'SvelteRender.Pkg01SourceText05.Mods.refl' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg01SourceText05.Mods.refl

/-- info: 'SvelteRender.Pkg01SourceText05.Mods.trans' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg01SourceText05.Mods.trans

/-- info: 'SvelteRender.Pkg01SourceText05.foldl_mods' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg01SourceText05.foldl_mods

/-- info: 'SvelteRender.Pkg01SourceText05.evalModule_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg01SourceText05.evalModule_spec

/-- info: 'SvelteRender.Pkg01SourceText05.left_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg01SourceText05.left_le

/-- info: 'SvelteRender.Pkg01SourceText05.left_lt' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg01SourceText05.left_lt

/-- info: 'SvelteRender.Pkg01SourceText05.requests_out' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteRender.Pkg01SourceText05.requests_out

/-- info: 'SvelteRender.Pkg01SourceText05.Mods.done' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg01SourceText05.Mods.done

/-- info: 'SvelteRender.Pkg01SourceText05.evalModule_order' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg01SourceText05.evalModule_order

/-- info: 'SvelteRender.Pkg01SourceText05.owner_lt' does not depend on any axioms -/
#guard_msgs in #print axioms SvelteRender.Pkg01SourceText05.owner_lt

/-- info: 'SvelteRender.Pkg01SourceText05.owner_mod' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg01SourceText05.owner_mod

/-- info: 'SvelteRender.Pkg01SourceText05.owner_inj' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg01SourceText05.owner_inj

/-- info: 'SvelteRender.Pkg01SourceText05.effects_lt' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg01SourceText05.effects_lt

/-- info: 'SvelteRender.Pkg01SourceText05.effNo_div' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg01SourceText05.effNo_div

/-- info: 'SvelteRender.Pkg01SourceText05.effNo_self' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteRender.Pkg01SourceText05.effNo_self

/-- info: 'SvelteRender.Pkg01SourceText05.effNo_lt' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg01SourceText05.effNo_lt

/-- info: 'SvelteRender.Pkg01SourceText05.Live.of_eq' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteRender.Pkg01SourceText05.Live.of_eq

/-- info: 'SvelteRender.Pkg01SourceText05.Alive.of_eq' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteRender.Pkg01SourceText05.Alive.of_eq

/-- info: 'SvelteRender.Pkg01SourceText05.Good.finished' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg01SourceText05.Good.finished

/-- info: 'SvelteRender.Pkg01SourceText05.Later.refl' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteRender.Pkg01SourceText05.Later.refl

/-- info: 'SvelteRender.Pkg01SourceText05.Later.trans' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteRender.Pkg01SourceText05.Later.trans

/-- info: 'SvelteRender.Pkg01SourceText05.Steps.later' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg01SourceText05.Steps.later

/-- info: 'SvelteRender.Pkg01SourceText05.ScriptFirst.append' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg01SourceText05.ScriptFirst.append

/-- info: 'SvelteRender.Pkg01SourceText05.Order.logs' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg01SourceText05.Order.logs

/-- info: 'SvelteRender.Pkg01SourceText05.Outputs.gets' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg01SourceText05.Outputs.gets

/-- info: 'SvelteRender.Pkg01SourceText05.Good.steps' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg01SourceText05.Good.steps

/-- info: 'SvelteRender.Pkg01SourceText05.mem_runsOf' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg01SourceText05.mem_runsOf

/-- info: 'SvelteRender.Pkg01SourceText05.flush_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg01SourceText05.flush_spec

/-- info: 'SvelteRender.Pkg01SourceText05.Good.flush' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg01SourceText05.Good.flush

/-- info: 'SvelteRender.Pkg01SourceText05.create_all' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg01SourceText05.create_all

/-- info: 'SvelteRender.Pkg01SourceText05.mem_modEffNos' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg01SourceText05.mem_modEffNos

/-- info: 'SvelteRender.Pkg01SourceText05.mem_newMods' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg01SourceText05.mem_newMods

/-- info: 'SvelteRender.Pkg01SourceText05.Good.load' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg01SourceText05.Good.load

/-- info: 'SvelteRender.Pkg01SourceText05.outs_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg01SourceText05.outs_spec

/-- info: 'SvelteRender.Pkg01SourceText05.instantiate_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg01SourceText05.instantiate_spec

/-- info: 'SvelteRender.Pkg01SourceText05.Good.evalStep' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg01SourceText05.Good.evalStep

/-- info: 'SvelteRender.Pkg01SourceText05.canCreate_iff' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteRender.Pkg01SourceText05.canCreate_iff

/-- info: 'SvelteRender.Pkg01SourceText05.perform_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg01SourceText05.perform_spec

/-- info: 'SvelteRender.Pkg01SourceText05.good_boot' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg01SourceText05.good_boot

/-- info: 'SvelteRender.Pkg01SourceText05.good_ops' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg01SourceText05.good_ops

/-- info: 'SvelteRender.Pkg01SourceText05.good_run' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg01SourceText05.good_run

/-- info: 'SvelteRender.Pkg01SourceText05.localEntry_name' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg01SourceText05.localEntry_name

/-- info: 'SvelteRender.Pkg01SourceText05.entries_names' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg01SourceText05.entries_names

/-- info: 'SvelteRender.Pkg01SourceText05.record_names' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg01SourceText05.record_names

/-- info: 'SvelteRender.Pkg01SourceText05.mem_record' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg01SourceText05.mem_record

/-- info: 'SvelteRender.Pkg01SourceText05.exports_of_via' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg01SourceText05.exports_of_via

/-- info: 'SvelteRender.Pkg01SourceText05.via_of_exports' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg01SourceText05.via_of_exports

/-- info: 'SvelteRender.Pkg01SourceText05.mem_stars' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteRender.Pkg01SourceText05.mem_stars

/-- info: 'SvelteRender.Pkg01SourceText05.direct_none' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg01SourceText05.direct_none

/-- info: 'SvelteRender.Pkg01SourceText05.direct_mem' does not depend on any axioms -/
#guard_msgs in #print axioms SvelteRender.Pkg01SourceText05.direct_mem

/-- info: 'SvelteRender.Pkg01SourceText05.entry_unique' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg01SourceText05.entry_unique

/-- info: 'SvelteRender.Pkg01SourceText05.Res.Means.congr' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg01SourceText05.Res.Means.congr

/-- info: 'SvelteRender.Pkg01SourceText05.joinStar_means' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg01SourceText05.joinStar_means

/-- info: 'SvelteRender.Pkg01SourceText05.foldl_means' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg01SourceText05.foldl_means

/-- info: 'SvelteRender.Pkg01SourceText05.resolve_means' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg01SourceText05.resolve_means

/-- info: 'SvelteRender.Pkg01SourceText05.Via.succ' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg01SourceText05.Via.succ

/-- info: 'SvelteRender.Pkg01SourceText05.Via.le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg01SourceText05.Via.le

/-- info: 'SvelteRender.Pkg01SourceText05.flatMap_length_le' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg01SourceText05.flatMap_length_le

/-- info: 'SvelteRender.Pkg01SourceText05.imported_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg01SourceText05.imported_le

/-- info: 'SvelteRender.Pkg01SourceText05.places_length' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg01SourceText05.places_length

/-- info: 'SvelteRender.Pkg01SourceText05.record_lt' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg01SourceText05.record_lt

/-- info: 'SvelteRender.Pkg01SourceText05.mem_imported' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg01SourceText05.mem_imported

/-- info: 'SvelteRender.Pkg01SourceText05.shortest' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg01SourceText05.shortest

/-- info: 'SvelteRender.Pkg01SourceText05.via_depth' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg01SourceText05.via_depth

/-- info: 'SvelteRender.Pkg01SourceText05.exports_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg01SourceText05.exports_iff

/-- info: 'SvelteRender.Pkg01SourceText05.resolve_found' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg01SourceText05.resolve_found

/-- info: 'SvelteRender.Pkg01SourceText05.mem_addNames' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteRender.Pkg01SourceText05.mem_addNames

/-- info: 'SvelteRender.Pkg01SourceText05.mem_foldl_addNames' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteRender.Pkg01SourceText05.mem_foldl_addNames

/-- info: 'SvelteRender.Pkg01SourceText05.mem_exportedNames' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg01SourceText05.mem_exportedNames

/-- info: 'SvelteRender.Pkg01SourceText05.nsBnd_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg01SourceText05.nsBnd_iff

/-- info: 'SvelteRender.Pkg01SourceText05.mem_nsKeys' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg01SourceText05.mem_nsKeys

/-- info: 'SvelteRender.Pkg01SourceText05.exports_scope' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg01SourceText05.exports_scope

/-- info: 'SvelteRender.Pkg01SourceText05.cur_var' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg01SourceText05.cur_var

/-- info: 'SvelteRender.Pkg01SourceText05.cur_fn' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg01SourceText05.cur_fn

/-- info: 'SvelteRender.Pkg01SourceText05.toProg_eval' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteRender.Pkg01SourceText05.toProg_eval

/-- info: 'SvelteRender.Pkg01SourceText05.derFn_der' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg01SourceText05.derFn_der

/-- info: 'SvelteRender.Pkg01SourceText05.cur_derived' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg01SourceText05.cur_derived

/-- info: 'SvelteRender.Pkg01SourceText05.now_var' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg01SourceText05.now_var

/-- info: 'SvelteRender.Pkg01SourceText05.now_mem' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg01SourceText05.now_mem

/-- info: 'SvelteRender.Pkg01SourceText05.reads_bind' does not depend on any axioms -/
#guard_msgs in #print axioms SvelteRender.Pkg01SourceText05.reads_bind

/-- info: 'SvelteRender.Pkg01SourceText05.mirror_prim' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteRender.Pkg01SourceText05.mirror_prim

/-- info: 'SvelteRender.Pkg01SourceText05.proxify_prim' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg01SourceText05.proxify_prim

/-- info: 'SvelteRender.Pkg01SourceText05.proxify_mirror' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg01SourceText05.proxify_mirror

/-- info: 'SvelteRender.Pkg01SourceText05.proxifyProps_mirror' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg01SourceText05.proxifyProps_mirror

/-- info: 'SvelteRender.Pkg01SourceText05.assign_cur' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg01SourceText05.assign_cur

/-- info: 'SvelteRender.Pkg01SourceText05.setState_cur' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg01SourceText05.setState_cur

/-- info: 'SvelteRender.Pkg01SourceText05.assign_other' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg01SourceText05.assign_other

/-- info: 'SvelteRender.Pkg01SourceText05.runAct_set' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg01SourceText05.runAct_set

/-- info: 'SvelteRender.Pkg01SourceText05.not_asg' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg01SourceText05.not_asg

/-- info: 'SvelteRender.Pkg01SourceText05.flush_shows' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg01SourceText05.flush_shows

/-- info: 'SvelteRender.Pkg01SourceText05.tracked' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg01SourceText05.tracked

/-- info: 'SvelteRender.Pkg01SourceText05.module_script_once' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg01SourceText05.module_script_once

/-- info: 'SvelteRender.Pkg01SourceText05.module_dependencies_first' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg01SourceText05.module_dependencies_first

/-- info: 'SvelteRender.Pkg01SourceText05.instance_script_once' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg01SourceText05.instance_script_once

/-- info: 'SvelteRender.Pkg01SourceText05.instance_script_at_creation' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg01SourceText05.instance_script_at_creation

/-- info: 'SvelteRender.Pkg01SourceText05.module_bindings_shared' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg01SourceText05.module_bindings_shared

/-- info: 'SvelteRender.Pkg01SourceText05.Visit.det' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteRender.Pkg01SourceText05.Visit.det

/-- info: 'SvelteRender.Pkg01SourceText05.Visit.cons' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteRender.Pkg01SourceText05.Visit.cons

/-- info: 'SvelteRender.Pkg01SourceText05.modItems_append' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteRender.Pkg01SourceText05.modItems_append

/-- info: 'SvelteRender.Pkg01SourceText05.modItems_one' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteRender.Pkg01SourceText05.modItems_one

/-- info: 'SvelteRender.Pkg01SourceText05.evalModule_visit' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg01SourceText05.evalModule_visit

/-- info: 'SvelteRender.Pkg01SourceText05.module_order' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg01SourceText05.module_order

/-- info: 'SvelteRender.Pkg01SourceText05.start_order' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg01SourceText05.start_order

/-- info: 'SvelteRender.Pkg01SourceText05.module_effects' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg01SourceText05.module_effects

/-- info: 'SvelteRender.Pkg01SourceText05.import_denotes' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg01SourceText05.import_denotes

/-- info: 'SvelteRender.Pkg01SourceText05.default_is_component' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg01SourceText05.default_is_component

/-- info: 'SvelteRender.Pkg01SourceText05.default_same' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg01SourceText05.default_same

/-- info: 'SvelteRender.Pkg01SourceText05.mount_creates' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg01SourceText05.mount_creates

/-- info: 'SvelteRender.Pkg01SourceText05.mount_shows' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg01SourceText05.mount_shows

/-- info: 'SvelteRender.Pkg01SourceText05.render_creates' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg01SourceText05.render_creates

/-- info: 'SvelteRender.Pkg01SourceText05.named_exports' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg01SourceText05.named_exports

/-- info: 'SvelteRender.Pkg01SourceText05.no_named_exports' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg01SourceText05.no_named_exports

/-- info: 'SvelteRender.Pkg01SourceText05.lookup_mem' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg01SourceText05.lookup_mem

/-- info: 'SvelteRender.Pkg01SourceText05.exportBnd_of_mem' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg01SourceText05.exportBnd_of_mem

/-- info: 'SvelteRender.Pkg01SourceText05.exp_read' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg01SourceText05.exp_read

/-- info: 'SvelteRender.Pkg01SourceText05.export_value' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg01SourceText05.export_value

/-- info: 'SvelteRender.Pkg01SourceText05.read_sig' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteRender.Pkg01SourceText05.read_sig

/-- info: 'SvelteRender.Pkg01SourceText05.export_tracked' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg01SourceText05.export_tracked

/-- info: 'SvelteRender.Pkg01SourceText05.export_function' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg01SourceText05.export_function

/-- info: 'SvelteRender.Pkg01SourceText05.bnd_own' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg01SourceText05.bnd_own

/-- info: 'SvelteRender.Pkg01SourceText05.function_own_instance' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg01SourceText05.function_own_instance

/-- info: 'SvelteRender.Pkg01SourceText05.export_const' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg01SourceText05.export_const

/-- info: 'SvelteRender.Pkg01SourceText05.ownBnd_bnd' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg01SourceText05.ownBnd_bnd

/-- info: 'SvelteRender.Pkg01SourceText05.export_assign' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg01SourceText05.export_assign

/-- info: 'SvelteRender.Pkg01SourceText05.export_assign_updates' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg01SourceText05.export_assign_updates

/-- info: 'SvelteRender.Pkg01SourceText05.export_module_binding' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg01SourceText05.export_module_binding

/-- info: 'SvelteRender.Pkg01SourceText05.mem_instanceExports' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg01SourceText05.mem_instanceExports

/-- info: 'SvelteRender.Pkg01SourceText05.module_exports_not_instance' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg01SourceText05.module_exports_not_instance

/-- info: 'SvelteRender.Pkg01SourceText05.not_exposed' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteRender.Pkg01SourceText05.not_exposed

/-- info: 'SvelteRender.Pkg01SourceText05.module_state_single' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg01SourceText05.module_state_single

/-- info: 'SvelteRender.Pkg01SourceText05.proxy_write' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg01SourceText05.proxy_write

/-- info: 'SvelteRender.Pkg01SourceText05.module_state_shared' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg01SourceText05.module_state_shared

/-- info: 'SvelteRender.Pkg01SourceText05.Examples.unique' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteRender.Pkg01SourceText05.Examples.unique

/-- info: 'SvelteRender.Pkg01SourceText05.Examples.total_exported' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg01SourceText05.Examples.total_exported

/-- info: 'SvelteRender.Pkg01SourceText05.Examples.total_kept' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteRender.Pkg01SourceText05.Examples.total_kept
