/-
  Annex D.6 (SvelteRender): axiom audit of the package 15-components-03, in the form of
  sec-annex-d-lean-checking. Each `#guard_msgs` fails the build if a theorem depends on anything
  beyond Lean's standard axioms (`propext`, `Classical.choice`, `Quot.sound`). Every theorem of
  `Pkg15Components03Reads.lean`,
  `Pkg15Components03.lean`,
  `Pkg15Components03Machine.lean`,
  `Pkg15Components03Fragments.lean`,
  `Pkg15Components03Command.lean`,
  `Pkg15Components03Examples.lean`
  is listed here, in file order.
-/

import SvelteRender.Pkg15Components03Reads
import SvelteRender.Pkg15Components03
import SvelteRender.Pkg15Components03Machine
import SvelteRender.Pkg15Components03Fragments
import SvelteRender.Pkg15Components03Command
import SvelteRender.Pkg15Components03Examples

/-- info: 'SvelteRender.Pkg15Components03.RP.run_bind' does not depend on any axioms -/
#guard_msgs in #print axioms SvelteRender.Pkg15Components03.RP.run_bind

/-- info: 'SvelteRender.Pkg15Components03.RP.run_congr' does not depend on any axioms -/
#guard_msgs in #print axioms SvelteRender.Pkg15Components03.RP.run_congr

/-- info: 'SvelteRender.Pkg15Components03.exec_frame' depends on axioms: [Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg15Components03.exec_frame

/-- info: 'SvelteRender.Pkg15Components03.exec_records' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg15Components03.exec_records

/-- info: 'SvelteRender.Pkg15Components03.Kept.same' does not depend on any axioms -/
#guard_msgs in #print axioms SvelteRender.Pkg15Components03.Kept.same

/-- info: 'SvelteRender.Pkg15Components03.sched_only' depends on axioms: [Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg15Components03.sched_only

/-- info: 'SvelteRender.Pkg15Components03.runEffect_kept' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg15Components03.runEffect_kept

/-- info: 'SvelteRender.Pkg15Components03.visit_kept' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg15Components03.visit_kept

/-- info: 'SvelteRender.Pkg15Components03.foldl_visit_kept' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg15Components03.foldl_visit_kept

/-- info: 'SvelteRender.Pkg15Components03.KeptX.same' does not depend on any axioms -/
#guard_msgs in #print axioms SvelteRender.Pkg15Components03.KeptX.same

/-- info: 'SvelteRender.Pkg15Components03.step_kept' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg15Components03.step_kept

/-- info: 'SvelteRender.Pkg15Components03.Calm.init' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg15Components03.Calm.init

/-- info: 'SvelteRender.Pkg15Components03.Calm.set' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg15Components03.Calm.set

/-- info: 'SvelteRender.Pkg15Components03.flush_runs' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg15Components03.flush_runs

/-- info: 'SvelteRender.Pkg15Components03.deps_current' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg15Components03.deps_current

/-- info: 'SvelteRender.Pkg15Components03.rerun' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg15Components03.rerun

/-- info: 'SvelteRender.Pkg15Components03.ran_now' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg15Components03.ran_now

/-- info: 'SvelteRender.Pkg15Components03.output_current' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg15Components03.output_current

/-- info: 'SvelteRender.Pkg15Components03.PM.out_bind' does not depend on any axioms -/
#guard_msgs in #print axioms SvelteRender.Pkg15Components03.PM.out_bind

/-- info: 'SvelteRender.Pkg15Components03.PM.out_pure' does not depend on any axioms -/
#guard_msgs in #print axioms SvelteRender.Pkg15Components03.PM.out_pure

/-- info: 'SvelteRender.Pkg15Components03.Cell.out_get' does not depend on any axioms -/
#guard_msgs in #print axioms SvelteRender.Pkg15Components03.Cell.out_get

/-- info: 'SvelteRender.Pkg15Components03.value_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg15Components03.value_eq

/-- info: 'SvelteRender.Pkg15Components03.scopeOf_find' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg15Components03.scopeOf_find

/-- info: 'SvelteRender.Pkg15Components03.root_bound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg15Components03.root_bound

/-- info: 'SvelteRender.Pkg15Components03.root_free' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg15Components03.root_free

/-- info: 'SvelteRender.Pkg15Components03.getPath_iff' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteRender.Pkg15Components03.getPath_iff

/-- info: 'SvelteRender.Pkg15Components03.capitalized' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg15Components03.capitalized

/-- info: 'SvelteRender.Pkg15Components03.dotted' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg15Components03.dotted

/-- info: 'SvelteRender.Pkg15Components03.unresolved_global' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg15Components03.unresolved_global

/-- info: 'SvelteRender.Pkg15Components03.unresolved_throws' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg15Components03.unresolved_throws

/-- info: 'SvelteRender.Pkg15Components03.flush_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg15Components03.flush_eq

/-- info: 'SvelteRender.Pkg15Components03.static_never_switches' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg15Components03.static_never_switches

/-- info: 'SvelteRender.Pkg15Components03.legacy_never_switches' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg15Components03.legacy_never_switches

/-- info: 'SvelteRender.Pkg15Components03.let_never_switches' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg15Components03.let_never_switches

/-- info: 'SvelteRender.Pkg15Components03.static_component' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg15Components03.static_component

/-- info: 'SvelteRender.Pkg15Components03.graph_blocks' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg15Components03.graph_blocks

/-- info: 'SvelteRender.Pkg15Components03.blockProg_dyn' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg15Components03.blockProg_dyn

/-- info: 'SvelteRender.Pkg15Components03.switch_shows' depends on axioms: [Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg15Components03.switch_shows

/-- info: 'SvelteRender.Pkg15Components03.ranIn_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg15Components03.ranIn_iff

/-- info: 'SvelteRender.Pkg15Components03.flush_good' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg15Components03.flush_good

/-- info: 'SvelteRender.Pkg15Components03.mount_good' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg15Components03.mount_good

/-- info: 'SvelteRender.Pkg15Components03.perform_good' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg15Components03.perform_good

/-- info: 'SvelteRender.Pkg15Components03.performAll_good' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg15Components03.performAll_good

/-- info: 'SvelteRender.Pkg15Components03.dynamic_follows' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg15Components03.dynamic_follows

/-- info: 'SvelteRender.Pkg15Components03.dynamic_reevaluates' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg15Components03.dynamic_reevaluates

/-- info: 'SvelteRender.Pkg15Components03.dynamic_binding' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg15Components03.dynamic_binding

/-- info: 'SvelteRender.Pkg15Components03.RP.AllOk.noWrite' does not depend on any axioms -/
#guard_msgs in #print axioms SvelteRender.Pkg15Components03.RP.AllOk.noWrite

/-- info: 'SvelteRender.Pkg15Components03.RP.AllOk.run_ok' does not depend on any axioms -/
#guard_msgs in #print axioms SvelteRender.Pkg15Components03.RP.AllOk.run_ok

/-- info: 'SvelteRender.Pkg15Components03.expr_allOk' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg15Components03.expr_allOk

/-- info: 'SvelteRender.Pkg15Components03.flush_completes_calm' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg15Components03.flush_completes_calm

/-- info: 'SvelteRender.Pkg15Components03.flush_completes' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg15Components03.flush_completes

/-- info: 'SvelteRender.Pkg15Components03.set_val' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg15Components03.set_val

/-- info: 'SvelteRender.Pkg15Components03.flush_src' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg15Components03.flush_src

/-- info: 'SvelteRender.Pkg15Components03.mount_src' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg15Components03.mount_src

/-- info: 'SvelteRender.Pkg15Components03.trueVal_vals' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg15Components03.trueVal_vals

/-- info: 'SvelteRender.Pkg15Components03.Frag.map_ok' does not depend on any axioms -/
#guard_msgs in #print axioms SvelteRender.Pkg15Components03.Frag.map_ok

/-- info: 'SvelteRender.Pkg15Components03.Frag.render_cases' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg15Components03.Frag.render_cases

/-- info: 'SvelteRender.Pkg15Components03.Frag.keeps_live' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg15Components03.Frag.keeps_live

/-- info: 'SvelteRender.Pkg15Components03.Frag.mount_shows' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg15Components03.Frag.mount_shows

/-- info: 'SvelteRender.Pkg15Components03.Frag.render_inv' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg15Components03.Frag.render_inv

/-- info: 'SvelteRender.Pkg15Components03.Frag.perform_inv' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg15Components03.Frag.perform_inv

/-- info: 'SvelteRender.Pkg15Components03.Frag.performAll_inv' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg15Components03.Frag.performAll_inv

/-- info: 'SvelteRender.Pkg15Components03.Frag.reached_inv' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg15Components03.Frag.reached_inv

/-- info: 'SvelteRender.Pkg15Components03.Frag.static_at_instantiation' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg15Components03.Frag.static_at_instantiation

/-- info: 'SvelteRender.Pkg15Components03.Frag.static_kept' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg15Components03.Frag.static_kept

/-- info: 'SvelteRender.Pkg15Components03.Frag.static_reached' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg15Components03.Frag.static_reached

/-- info: 'SvelteRender.Pkg15Components03.Frag.fragment_dynamic' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg15Components03.Frag.fragment_dynamic

/-- info: 'SvelteRender.Pkg15Components03.Frag.render_completes' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg15Components03.Frag.render_completes

/-- info: 'SvelteRender.Pkg15Components03.toProg_below' does not depend on any axioms -/
#guard_msgs in #print axioms SvelteRender.Pkg15Components03.toProg_below

/-- info: 'SvelteRender.Pkg15Components03.visited_scope' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg15Components03.visited_scope

/-- info: 'SvelteRender.Pkg15Components03.mapM_mem' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg15Components03.mapM_mem

/-- info: 'SvelteRender.Pkg15Components03.build_scope' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg15Components03.build_scope

/-- info: 'SvelteRender.Pkg15Components03.build_ordered' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg15Components03.build_ordered

/-- info: 'SvelteRender.Pkg15Components03.Examples.ordered' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg15Components03.Examples.ordered

/-- info: 'SvelteRender.Pkg15Components03.Examples.no_throw' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg15Components03.Examples.no_throw
