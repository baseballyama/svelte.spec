/-
  Annex D.6 (SvelteRender), package "22-custom-renderers-08": the axioms of the theorems
  (sec-annex-d-lean-checking).
-/
import SvelteRender.Pkg22CustomRenderers08Events
import SvelteRender.Pkg22CustomRenderers08Examples

/-- info: 'SvelteRender.Pkg22CustomRenderers08.flat_els' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg22CustomRenderers08.flat_els

/-- info: 'SvelteRender.Pkg22CustomRenderers08.els_ran' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg22CustomRenderers08.els_ran

/-- info: 'SvelteRender.Pkg22CustomRenderers08.addManaged_size' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg22CustomRenderers08.addManaged_size

/-- info: 'SvelteRender.Pkg22CustomRenderers08.attach_size' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg22CustomRenderers08.attach_size

/-- info: 'SvelteRender.Pkg22CustomRenderers08.bindTypes_size' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg22CustomRenderers08.bindTypes_size

/-- info: 'SvelteRender.Pkg22CustomRenderers08.bindAll_size' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg22CustomRenderers08.bindAll_size

/-- info: 'SvelteRender.Pkg22CustomRenderers08.newEl_size' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg22CustomRenderers08.newEl_size

/-- info: 'SvelteRender.Pkg22CustomRenderers08.build_els' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg22CustomRenderers08.build_els

/-- info: 'SvelteRender.Pkg22CustomRenderers08.destroy_size' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg22CustomRenderers08.destroy_size

/-- info: 'SvelteRender.Pkg22CustomRenderers08.upd_els' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg22CustomRenderers08.upd_els

/-- info: 'SvelteRender.Pkg22CustomRenderers08.updAll_els' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg22CustomRenderers08.updAll_els

/-- info: 'SvelteRender.Pkg22CustomRenderers08.runActs_size' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg22CustomRenderers08.runActs_size

/-- info: 'SvelteRender.Pkg22CustomRenderers08.drain_size' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg22CustomRenderers08.drain_size

/-- info: 'SvelteRender.Pkg22CustomRenderers08.Els.refl' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg22CustomRenderers08.Els.refl

/-- info: 'SvelteRender.Pkg22CustomRenderers08.Els.trans' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg22CustomRenderers08.Els.trans

/-- info: 'SvelteRender.Pkg22CustomRenderers08.round_els' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg22CustomRenderers08.round_els

/-- info: 'SvelteRender.Pkg22CustomRenderers08.flush_els' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg22CustomRenderers08.flush_els

/-- info: 'SvelteRender.Pkg22CustomRenderers08.finish_els' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg22CustomRenderers08.finish_els

/-- info: 'SvelteRender.Pkg22CustomRenderers08.mount_els' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg22CustomRenderers08.mount_els

/-- info: 'SvelteRender.Pkg22CustomRenderers08.stepW_els' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg22CustomRenderers08.stepW_els

/-- info: 'SvelteRender.Pkg22CustomRenderers08.step_els' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg22CustomRenderers08.step_els

/-- info: 'SvelteRender.Pkg22CustomRenderers08.insert_doc' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg22CustomRenderers08.insert_doc

/-- info: 'SvelteRender.Pkg22CustomRenderers08.inv_moved' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg22CustomRenderers08.inv_moved

/-- info: 'SvelteRender.Pkg22CustomRenderers08.box_mem' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg22CustomRenderers08.box_mem

/-- info: 'SvelteRender.Pkg22CustomRenderers08.moved_inv' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg22CustomRenderers08.moved_inv

/-- info: 'SvelteRender.Pkg22CustomRenderers08.cstep_inv' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg22CustomRenderers08.cstep_inv

/-- info: 'SvelteRender.Pkg22CustomRenderers08.csteps_inv' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg22CustomRenderers08.csteps_inv

/-- info: 'SvelteRender.Pkg22CustomRenderers08.CReach.inv' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg22CustomRenderers08.CReach.inv

/-- info: 'SvelteRender.Pkg22CustomRenderers08.container_events' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg22CustomRenderers08.container_events

/-- info: 'SvelteRender.Pkg22CustomRenderers08.container_events_element' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg22CustomRenderers08.container_events_element

/-- info: 'SvelteRender.Pkg22CustomRenderers08.path_inside' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg22CustomRenderers08.path_inside

/-- info: 'SvelteRender.Pkg22CustomRenderers08.container_confined' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg22CustomRenderers08.container_confined

/-- info: 'SvelteRender.Pkg22CustomRenderers08.content_inside' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg22CustomRenderers08.content_inside

/-- info: 'SvelteRender.Pkg22CustomRenderers08.Examples.reach0' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg22CustomRenderers08.Examples.reach0

/-- info: 'SvelteRender.Pkg22CustomRenderers08.Examples.reach1' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg22CustomRenderers08.Examples.reach1

/-- info: 'SvelteRender.Pkg22CustomRenderers08.Examples.video' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteRender.Pkg22CustomRenderers08.Examples.video
