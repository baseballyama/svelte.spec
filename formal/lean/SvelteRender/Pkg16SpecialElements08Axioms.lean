/-
  Annex D.6 (SvelteRender): axiom audit of the package 16-special-elements-08, in the form of
  sec-annex-d-lean-checking. Each `#guard_msgs` fails the build if a theorem depends on anything
  beyond Lean's standard axioms (`propext`, `Classical.choice`, `Quot.sound`). Every theorem of
  `Pkg16SpecialElements08Proofs.lean`, `...Theorems.lean`,
  `...Examples.lean` and `...Source.lean` is listed here.
-/

import SvelteRender.Pkg16SpecialElements08Command
import SvelteRender.Pkg16SpecialElements08Theorems
import SvelteRender.Pkg16SpecialElements08Examples
import SvelteRender.Pkg16SpecialElements08Source

/-- info: 'SvelteRender.Pkg16SpecialElements08.rbind_ok' does not depend on any axioms -/
#guard_msgs in #print axioms SvelteRender.Pkg16SpecialElements08.rbind_ok

/-- info: 'SvelteRender.Pkg16SpecialElements08.bind_ok' does not depend on any axioms -/
#guard_msgs in #print axioms SvelteRender.Pkg16SpecialElements08.bind_ok

/-- info: 'SvelteRender.Pkg16SpecialElements08.pure_ok' does not depend on any axioms -/
#guard_msgs in #print axioms SvelteRender.Pkg16SpecialElements08.pure_ok

/-- info: 'SvelteRender.Pkg16SpecialElements08.rpure_ok' does not depend on any axioms -/
#guard_msgs in #print axioms SvelteRender.Pkg16SpecialElements08.rpure_ok

/-- info: 'SvelteRender.Pkg16SpecialElements08.ev_ok' does not depend on any axioms -/
#guard_msgs in #print axioms SvelteRender.Pkg16SpecialElements08.ev_ok

/-- info: 'SvelteRender.Pkg16SpecialElements08.fresh_ok' does not depend on any axioms -/
#guard_msgs in #print axioms SvelteRender.Pkg16SpecialElements08.fresh_ok

/-- info: 'SvelteRender.Pkg16SpecialElements08.snsOf_eq' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteRender.Pkg16SpecialElements08.snsOf_eq

/-- info: 'SvelteRender.Pkg16SpecialElements08.xvOf_ok' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg16SpecialElements08.xvOf_ok

/-- info: 'SvelteRender.Pkg16SpecialElements08.planDyn_ok' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg16SpecialElements08.planDyn_ok

/-- info: 'SvelteRender.Pkg16SpecialElements08.planComp_ok' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg16SpecialElements08.planComp_ok

/-- info: 'SvelteRender.Pkg16SpecialElements08.planRender_ok' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg16SpecialElements08.planRender_ok

/-- info: 'SvelteRender.Pkg16SpecialElements08.planEach_ok' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteRender.Pkg16SpecialElements08.planEach_ok

/-- info: 'SvelteRender.Pkg16SpecialElements08.planAwait_ok' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteRender.Pkg16SpecialElements08.planAwait_ok

/-- info: 'SvelteRender.Pkg16SpecialElements08.planElement_ok' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg16SpecialElements08.planElement_ok

/-- info: 'SvelteRender.Pkg16SpecialElements08.planOf_ok' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg16SpecialElements08.planOf_ok

/-- info: 'SvelteRender.Pkg16SpecialElements08.Kept.refl' does not depend on any axioms -/
#guard_msgs in #print axioms SvelteRender.Pkg16SpecialElements08.Kept.refl

/-- info: 'SvelteRender.Pkg16SpecialElements08.Kept.trans' does not depend on any axioms -/
#guard_msgs in #print axioms SvelteRender.Pkg16SpecialElements08.Kept.trans

/-- info: 'SvelteRender.Pkg16SpecialElements08.Upd.nil' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg16SpecialElements08.Upd.nil

/-- info: 'SvelteRender.Pkg16SpecialElements08.Upd.weaken' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg16SpecialElements08.Upd.weaken

/-- info: 'SvelteRender.Pkg16SpecialElements08.Upd.append' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg16SpecialElements08.Upd.append

/-- info: 'SvelteRender.Pkg16SpecialElements08.Upd.new' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg16SpecialElements08.Upd.new

/-- info: 'SvelteRender.Pkg16SpecialElements08.Upd.stay' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg16SpecialElements08.Upd.stay

/-- info: 'SvelteRender.Pkg16SpecialElements08.takeKey_ok' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteRender.Pkg16SpecialElements08.takeKey_ok

/-- info: 'SvelteRender.Pkg16SpecialElements08.createNs_ok' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg16SpecialElements08.createNs_ok

/-- info: 'SvelteRender.Pkg16SpecialElements08.mount_ok' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg16SpecialElements08.mount_ok

/-- info: 'SvelteRender.Pkg16SpecialElements08.update_ok' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg16SpecialElements08.update_ok

/-- info: 'SvelteRender.Pkg16SpecialElements08.root_cx' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg16SpecialElements08.root_cx

/-- info: 'SvelteRender.Pkg16SpecialElements08.occ_ids' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteRender.Pkg16SpecialElements08.occ_ids

/-- info: 'SvelteRender.Pkg16SpecialElements08.occL_ids' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteRender.Pkg16SpecialElements08.occL_ids

/-- info: 'SvelteRender.Pkg16SpecialElements08.run_inv' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg16SpecialElements08.run_inv

/-- info: 'SvelteRender.Pkg16SpecialElements08.runFrom_run' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg16SpecialElements08.runFrom_run

/-- info: 'SvelteRender.Pkg16SpecialElements08.runAll_run' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg16SpecialElements08.runAll_run

/-- info: 'SvelteRender.Pkg16SpecialElements08.near_ancNs' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteRender.Pkg16SpecialElements08.near_ancNs

/-- info: 'SvelteRender.Pkg16SpecialElements08.creation_uri' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg16SpecialElements08.creation_uri

/-- info: 'SvelteRender.Pkg16SpecialElements08.static_ns' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg16SpecialElements08.static_ns

/-- info: 'SvelteRender.Pkg16SpecialElements08.svg_parent' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg16SpecialElements08.svg_parent

/-- info: 'SvelteRender.Pkg16SpecialElements08.foreign_object' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg16SpecialElements08.foreign_object

/-- info: 'SvelteRender.Pkg16SpecialElements08.svg_tag' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg16SpecialElements08.svg_tag

/-- info: 'SvelteRender.Pkg16SpecialElements08.xmlns_svg' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg16SpecialElements08.xmlns_svg

/-- info: 'SvelteRender.Pkg16SpecialElements08.xmlns_other' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg16SpecialElements08.xmlns_other

/-- info: 'SvelteRender.Pkg16SpecialElements08.mathml_static' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg16SpecialElements08.mathml_static

/-- info: 'SvelteRender.Pkg16SpecialElements08.mathml_parent' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg16SpecialElements08.mathml_parent

/-- info: 'SvelteRender.Pkg16SpecialElements08.mathml_xmlns' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg16SpecialElements08.mathml_xmlns

/-- info: 'SvelteRender.Pkg16SpecialElements08.dynamic_xmlns' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg16SpecialElements08.dynamic_xmlns

/-- info: 'SvelteRender.Pkg16SpecialElements08.ids_nodup' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg16SpecialElements08.ids_nodup

/-- info: 'SvelteRender.Pkg16SpecialElements08.planOf_dyn' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg16SpecialElements08.planOf_dyn

/-- info: 'SvelteRender.Pkg16SpecialElements08.mP_dyn' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg16SpecialElements08.mP_dyn

/-- info: 'SvelteRender.Pkg16SpecialElements08.create_element' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg16SpecialElements08.create_element

/-- info: 'SvelteRender.Pkg16SpecialElements08.create_falsy' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg16SpecialElements08.create_falsy

/-- info: 'SvelteRender.Pkg16SpecialElements08.update_keep' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg16SpecialElements08.update_keep

/-- info: 'SvelteRender.Pkg16SpecialElements08.update_new' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg16SpecialElements08.update_new

/-- info: 'SvelteRender.Pkg16SpecialElements08.occ_dom' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg16SpecialElements08.occ_dom

/-- info: 'SvelteRender.Pkg16SpecialElements08.occs_dom' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg16SpecialElements08.occs_dom

/-- info: 'SvelteRender.Pkg16SpecialElements08.Ex.states_shown' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg16SpecialElements08.Ex.states_shown

/-- info: 'SvelteRender.Pkg16SpecialElements08.Ex.states_run' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg16SpecialElements08.Ex.states_run

/-- info: 'SvelteRender.Pkg16SpecialElements08.Ex.states_places' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg16SpecialElements08.Ex.states_places

/-- info: 'SvelteRender.Pkg16SpecialElements08.ScOk.vals' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg16SpecialElements08.ScOk.vals

/-- info: 'SvelteRender.Pkg16SpecialElements08.ScOk.append' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg16SpecialElements08.ScOk.append

/-- info: 'SvelteRender.Pkg16SpecialElements08.ScOk.hoist' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg16SpecialElements08.ScOk.hoist

/-- info: 'SvelteRender.Pkg16SpecialElements08.ScOk.lookup' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg16SpecialElements08.ScOk.lookup

/-- info: 'SvelteRender.Pkg16SpecialElements08.snipsOf_at' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg16SpecialElements08.snipsOf_at

/-- info: 'SvelteRender.Pkg16SpecialElements08.constSc_ok' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg16SpecialElements08.constSc_ok

/-- info: 'SvelteRender.Pkg16SpecialElements08.fragSc_ok' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg16SpecialElements08.fragSc_ok

/-- info: 'SvelteRender.Pkg16SpecialElements08.mapR_all' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteRender.Pkg16SpecialElements08.mapR_all

/-- info: 'SvelteRender.Pkg16SpecialElements08.at_inside' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg16SpecialElements08.at_inside

/-- info: 'SvelteRender.Pkg16SpecialElements08.at_nil' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg16SpecialElements08.at_nil

/-- info: 'SvelteRender.Pkg16SpecialElements08.pickBranch_mem' does not depend on any axioms -/
#guard_msgs in #print axioms SvelteRender.Pkg16SpecialElements08.pickBranch_mem

/-- info: 'SvelteRender.Pkg16SpecialElements08.planDyn_at' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg16SpecialElements08.planDyn_at

/-- info: 'SvelteRender.Pkg16SpecialElements08.propSc_ok' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg16SpecialElements08.propSc_ok

/-- info: 'SvelteRender.Pkg16SpecialElements08.planComp_at' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg16SpecialElements08.planComp_at

/-- info: 'SvelteRender.Pkg16SpecialElements08.planRender_at' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg16SpecialElements08.planRender_at

/-- info: 'SvelteRender.Pkg16SpecialElements08.planEach_at' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg16SpecialElements08.planEach_at

/-- info: 'SvelteRender.Pkg16SpecialElements08.planAwait_at' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg16SpecialElements08.planAwait_at

/-- info: 'SvelteRender.Pkg16SpecialElements08.planElement_at' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg16SpecialElements08.planElement_at

/-- info: 'SvelteRender.Pkg16SpecialElements08.planOf_at' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg16SpecialElements08.planOf_at

/-- info: 'SvelteRender.Pkg16SpecialElements08.AllSrc.nil' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg16SpecialElements08.AllSrc.nil

/-- info: 'SvelteRender.Pkg16SpecialElements08.AllSrc.append' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg16SpecialElements08.AllSrc.append

/-- info: 'SvelteRender.Pkg16SpecialElements08.AllSrc.one' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg16SpecialElements08.AllSrc.one

/-- info: 'SvelteRender.Pkg16SpecialElements08.mount_src' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg16SpecialElements08.mount_src

/-- info: 'SvelteRender.Pkg16SpecialElements08.update_src' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg16SpecialElements08.update_src

/-- info: 'SvelteRender.Pkg16SpecialElements08.source_at' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg16SpecialElements08.source_at

/-- info: 'SvelteRender.Pkg16SpecialElements08.near_src' does not depend on any axioms -/
#guard_msgs in #print axioms SvelteRender.Pkg16SpecialElements08.near_src

/-- info: 'SvelteRender.Pkg16SpecialElements08.foreign_object_src' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg16SpecialElements08.foreign_object_src

/-- info: 'SvelteRender.Pkg16SpecialElements08.static_in_dynamic' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteRender.Pkg16SpecialElements08.static_in_dynamic

/-- info: 'SvelteRender.Pkg16SpecialElements08.svg_parent_dynamic' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg16SpecialElements08.svg_parent_dynamic
