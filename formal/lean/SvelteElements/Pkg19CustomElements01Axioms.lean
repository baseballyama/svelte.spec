/-
  Annex D.12 (SvelteElements), package "19-custom-elements-01": axiom audit of the files
  `SvelteElements/Pkg19CustomElements01*.lean`. Each `#guard_msgs` fails the build if a theorem
  depends on anything beyond the standard axioms (`propext`, `Classical.choice`, `Quot.sound`). Every
  theorem of these files is listed here (sec-annex-d-lean-checking).
-/
import SvelteElements.Pkg19CustomElements01ElProofs
import SvelteElements.Pkg19CustomElements01Examples

/-- info: 'SvelteElements.Pkg19CustomElements01.Grow.refl' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteElements.Pkg19CustomElements01.Grow.refl

/-- info: 'SvelteElements.Pkg19CustomElements01.Grow.trans' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteElements.Pkg19CustomElements01.Grow.trans

/-- info: 'SvelteElements.Pkg19CustomElements01.Grow.length' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteElements.Pkg19CustomElements01.Grow.length

/-- info: 'SvelteElements.Pkg19CustomElements01.Good.refl' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteElements.Pkg19CustomElements01.Good.refl

/-- info: 'SvelteElements.Pkg19CustomElements01.Good.trans' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteElements.Pkg19CustomElements01.Good.trans

/-- info: 'SvelteElements.Pkg19CustomElements01.good_same' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteElements.Pkg19CustomElements01.good_same

/-- info: 'SvelteElements.Pkg19CustomElements01.define_ok' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteElements.Pkg19CustomElements01.define_ok

/-- info: 'SvelteElements.Pkg19CustomElements01.define_error' does not depend on any axioms -/
#guard_msgs in #print axioms SvelteElements.Pkg19CustomElements01.define_error

/-- info: 'SvelteElements.Pkg19CustomElements01.classOf_lt' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteElements.Pkg19CustomElements01.classOf_lt

/-- info: 'SvelteElements.Pkg19CustomElements01.define_good' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteElements.Pkg19CustomElements01.define_good

/-- info: 'SvelteElements.Pkg19CustomElements01.absorb_good' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteElements.Pkg19CustomElements01.absorb_good

/-- info: 'SvelteElements.Pkg19CustomElements01.emit_good' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteElements.Pkg19CustomElements01.emit_good

/-- info: 'SvelteElements.Pkg19CustomElements01.evalItem_good' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteElements.Pkg19CustomElements01.evalItem_good

/-- info: 'SvelteElements.Pkg19CustomElements01.evalItems_good' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteElements.Pkg19CustomElements01.evalItems_good

/-- info: 'SvelteElements.Pkg19CustomElements01.evalShadow_good' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteElements.Pkg19CustomElements01.evalShadow_good

/-- info: 'SvelteElements.Pkg19CustomElements01.evalExtend_good' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteElements.Pkg19CustomElements01.evalExtend_good

/-- info: 'SvelteElements.Pkg19CustomElements01.evalShadow_registry' does not depend on any axioms -/
#guard_msgs in #print axioms SvelteElements.Pkg19CustomElements01.evalShadow_registry

/-- info: 'SvelteElements.Pkg19CustomElements01.evalExtend_registry' does not depend on any axioms -/
#guard_msgs in #print axioms SvelteElements.Pkg19CustomElements01.evalExtend_registry

/-- info: 'SvelteElements.Pkg19CustomElements01.withClass_good' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteElements.Pkg19CustomElements01.withClass_good

/-- info: 'SvelteElements.Pkg19CustomElements01.createClass_good' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteElements.Pkg19CustomElements01.createClass_good

/-- info: 'SvelteElements.Pkg19CustomElements01.createClass_registry' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteElements.Pkg19CustomElements01.createClass_registry

/-- info: 'SvelteElements.Pkg19CustomElements01.setElement_good' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteElements.Pkg19CustomElements01.setElement_good

/-- info: 'SvelteElements.Pkg19CustomElements01.defineCE_cases' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteElements.Pkg19CustomElements01.defineCE_cases

/-- info: 'SvelteElements.Pkg19CustomElements01.Course.good' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteElements.Pkg19CustomElements01.Course.good

/-- info: 'SvelteElements.Pkg19CustomElements01.Course.good3' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteElements.Pkg19CustomElements01.Course.good3

/-- info: 'SvelteElements.Pkg19CustomElements01.finish_good' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteElements.Pkg19CustomElements01.finish_good

/-- info: 'SvelteElements.Pkg19CustomElements01.defineCE_good' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteElements.Pkg19CustomElements01.defineCE_good

/-- info: 'SvelteElements.Pkg19CustomElements01.afterScript_good' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteElements.Pkg19CustomElements01.afterScript_good

/-- info: 'SvelteElements.Pkg19CustomElements01.evalMod_script_error' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteElements.Pkg19CustomElements01.evalMod_script_error

/-- info: 'SvelteElements.Pkg19CustomElements01.evalMod_ordinary' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteElements.Pkg19CustomElements01.evalMod_ordinary

/-- info: 'SvelteElements.Pkg19CustomElements01.evalMod_ce' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteElements.Pkg19CustomElements01.evalMod_ce

/-- info: 'SvelteElements.Pkg19CustomElements01.evalMod_good' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteElements.Pkg19CustomElements01.evalMod_good

/-- info: 'SvelteElements.Pkg19CustomElements01.run_good' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteElements.Pkg19CustomElements01.run_good

/-- info: 'SvelteElements.Pkg19CustomElements01.run_append' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteElements.Pkg19CustomElements01.run_append

/-- info: 'SvelteElements.Pkg19CustomElements01.run_length' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteElements.Pkg19CustomElements01.run_length

/-- info: 'SvelteElements.Pkg19CustomElements01.at_of_mem' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteElements.Pkg19CustomElements01.at_of_mem

/-- info: 'SvelteElements.Pkg19CustomElements01.At.good' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteElements.Pkg19CustomElements01.At.good

/-- info: 'SvelteElements.Pkg19CustomElements01.no_element' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteElements.Pkg19CustomElements01.no_element

/-- info: 'SvelteElements.Pkg19CustomElements01.config_isSome' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteElements.Pkg19CustomElements01.config_isSome

/-- info: 'SvelteElements.Pkg19CustomElements01.ce_outcome' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteElements.Pkg19CustomElements01.ce_outcome

/-- info: 'SvelteElements.Pkg19CustomElements01.skips_iff' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteElements.Pkg19CustomElements01.skips_iff

/-- info: 'SvelteElements.Pkg19CustomElements01.define_tag' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteElements.Pkg19CustomElements01.define_tag

/-- info: 'SvelteElements.Pkg19CustomElements01.defined_throws' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteElements.Pkg19CustomElements01.defined_throws

/-- info: 'SvelteElements.Pkg19CustomElements01.define_twice_throws' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteElements.Pkg19CustomElements01.define_twice_throws

/-- info: 'SvelteElements.Pkg19CustomElements01.hmr_defined' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteElements.Pkg19CustomElements01.hmr_defined

/-- info: 'SvelteElements.Pkg19CustomElements01.getElem?_grow' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteElements.Pkg19CustomElements01.getElem?_grow

/-- info: 'SvelteElements.Pkg19CustomElements01.evalShadow_value' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteElements.Pkg19CustomElements01.evalShadow_value

/-- info: 'SvelteElements.Pkg19CustomElements01.evalShadow_trace' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteElements.Pkg19CustomElements01.evalShadow_trace

/-- info: 'SvelteElements.Pkg19CustomElements01.evalExtend_trace' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteElements.Pkg19CustomElements01.evalExtend_trace

/-- info: 'SvelteElements.Pkg19CustomElements01.finish_same' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteElements.Pkg19CustomElements01.finish_same

/-- info: 'SvelteElements.Pkg19CustomElements01.Course.spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteElements.Pkg19CustomElements01.Course.spec

/-- info: 'SvelteElements.Pkg19CustomElements01.evalItems_trace' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteElements.Pkg19CustomElements01.evalItems_trace

/-- info: 'SvelteElements.Pkg19CustomElements01.element_class' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteElements.Pkg19CustomElements01.element_class

/-- info: 'SvelteElements.Pkg19CustomElements01.extend_called_once' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteElements.Pkg19CustomElements01.extend_called_once

/-- info: 'SvelteElements.Pkg19CustomElements01.extend_defined' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteElements.Pkg19CustomElements01.extend_defined

/-- info: 'SvelteElements.Pkg19CustomElements01.getAttr_append' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteElements.Pkg19CustomElements01.getAttr_append

/-- info: 'SvelteElements.Pkg19CustomElements01.allocate_none' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteElements.Pkg19CustomElements01.allocate_none

/-- info: 'SvelteElements.Pkg19CustomElements01.allocate_some' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteElements.Pkg19CustomElements01.allocate_some

/-- info: 'SvelteElements.Pkg19CustomElements01.lookup_allocate' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteElements.Pkg19CustomElements01.lookup_allocate

/-- info: 'SvelteElements.Pkg19CustomElements01.scope_own' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteElements.Pkg19CustomElements01.scope_own

/-- info: 'SvelteElements.Pkg19CustomElements01.getAttr_imports' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteElements.Pkg19CustomElements01.getAttr_imports

/-- info: 'SvelteElements.Pkg19CustomElements01.getAttr_imports_isSome' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteElements.Pkg19CustomElements01.getAttr_imports_isSome

/-- info: 'SvelteElements.Pkg19CustomElements01.scope_import' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteElements.Pkg19CustomElements01.scope_import

/-- info: 'SvelteElements.Pkg19CustomElements01.scope_only' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteElements.Pkg19CustomElements01.scope_only

/-- info: 'SvelteElements.Pkg19CustomElements01.evalMod_inst' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteElements.Pkg19CustomElements01.evalMod_inst

/-- info: 'SvelteElements.Pkg19CustomElements01.instance_irrelevant' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteElements.Pkg19CustomElements01.instance_irrelevant

/-- info: 'SvelteElements.Pkg19CustomElements01.config_after_script' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteElements.Pkg19CustomElements01.config_after_script

/-- info: 'SvelteElements.Pkg19CustomElements01.defineCE_no_tag' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteElements.Pkg19CustomElements01.defineCE_no_tag

/-- info: 'SvelteElements.Pkg19CustomElements01.no_tag_registry' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteElements.Pkg19CustomElements01.no_tag_registry

/-- info: 'SvelteElements.Pkg19CustomElements01.evalItems_registry' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteElements.Pkg19CustomElements01.evalItems_registry

/-- info: 'SvelteElements.Pkg19CustomElements01.afterScript_registry' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteElements.Pkg19CustomElements01.afterScript_registry

/-- info: 'SvelteElements.Pkg19CustomElements01.getAttr_none_or' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteElements.Pkg19CustomElements01.getAttr_none_or

/-- info: 'SvelteElements.Pkg19CustomElements01.no_tag_register' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteElements.Pkg19CustomElements01.no_tag_register

/-- info: 'SvelteElements.Pkg19CustomElements01.evalItems_calm' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteElements.Pkg19CustomElements01.evalItems_calm

/-- info: 'SvelteElements.Pkg19CustomElements01.calm_script' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteElements.Pkg19CustomElements01.calm_script

/-- info: 'SvelteElements.Pkg19CustomElements01.calm_course' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteElements.Pkg19CustomElements01.calm_course

/-- info: 'SvelteElements.Pkg19CustomElements01.calm_step' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteElements.Pkg19CustomElements01.calm_step

/-- info: 'SvelteElements.Pkg19CustomElements01.run_throws_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteElements.Pkg19CustomElements01.run_throws_iff

/-- info: 'SvelteElements.Pkg19CustomElements01.define_full' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteElements.Pkg19CustomElements01.define_full

/-- info: 'SvelteElements.Pkg19CustomElements01.hostChain_grow' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteElements.Pkg19CustomElements01.hostChain_grow

/-- info: 'SvelteElements.Pkg19CustomElements01.host_grow' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteElements.Pkg19CustomElements01.host_grow

/-- info: 'SvelteElements.Pkg19CustomElements01.hostChain_rec' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteElements.Pkg19CustomElements01.hostChain_rec

/-- info: 'SvelteElements.Pkg19CustomElements01.module_element' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteElements.Pkg19CustomElements01.module_element

/-- info: 'SvelteElements.Pkg19CustomElements01.renderNodes_inst' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteElements.Pkg19CustomElements01.renderNodes_inst

/-- info: 'SvelteElements.Pkg19CustomElements01.renderNodes_light' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteElements.Pkg19CustomElements01.renderNodes_light

/-- info: 'SvelteElements.Pkg19CustomElements01.filter_erase_light' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteElements.Pkg19CustomElements01.filter_erase_light

/-- info: 'SvelteElements.Pkg19CustomElements01.eStep_placed' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteElements.Pkg19CustomElements01.eStep_placed

/-- info: 'SvelteElements.Pkg19CustomElements01.eRun_placed' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteElements.Pkg19CustomElements01.eRun_placed

/-- info: 'SvelteElements.Pkg19CustomElements01.construct_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteElements.Pkg19CustomElements01.construct_spec

/-- info: 'SvelteElements.Pkg19CustomElements01.construct_placed' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteElements.Pkg19CustomElements01.construct_placed

/-- info: 'SvelteElements.Pkg19CustomElements01.creation_appends' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteElements.Pkg19CustomElements01.creation_appends

/-- info: 'SvelteElements.Pkg19CustomElements01.shadow_none_run' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteElements.Pkg19CustomElements01.shadow_none_run

/-- info: 'SvelteElements.Pkg19CustomElements01.attachers_head' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteElements.Pkg19CustomElements01.attachers_head

/-- info: 'SvelteElements.Pkg19CustomElements01.callAttach_first' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteElements.Pkg19CustomElements01.callAttach_first

/-- info: 'SvelteElements.Pkg19CustomElements01.shadow_init_run' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteElements.Pkg19CustomElements01.shadow_init_run

/-- info: 'SvelteElements.Pkg19CustomElements01.returned_target' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteElements.Pkg19CustomElements01.returned_target

/-- info: 'SvelteElements.Pkg19CustomElements01.KeepOwn.same' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteElements.Pkg19CustomElements01.KeepOwn.same

/-- info: 'SvelteElements.Pkg19CustomElements01.KeepOwn.trans' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteElements.Pkg19CustomElements01.KeepOwn.trans

/-- info: 'SvelteElements.Pkg19CustomElements01.schedule_same' does not depend on any axioms -/
#guard_msgs in #print axioms SvelteElements.Pkg19CustomElements01.schedule_same

/-- info: 'SvelteElements.Pkg19CustomElements01.writeProp_same' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteElements.Pkg19CustomElements01.writeProp_same

/-- info: 'SvelteElements.Pkg19CustomElements01.reflect_same' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteElements.Pkg19CustomElements01.reflect_same

/-- info: 'SvelteElements.Pkg19CustomElements01.flush_same' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteElements.Pkg19CustomElements01.flush_same

/-- info: 'SvelteElements.Pkg19CustomElements01.flushSync_same' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteElements.Pkg19CustomElements01.flushSync_same

/-- info: 'SvelteElements.Pkg19CustomElements01.attributeChanged_same' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteElements.Pkg19CustomElements01.attributeChanged_same

/-- info: 'SvelteElements.Pkg19CustomElements01.adopt_own' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteElements.Pkg19CustomElements01.adopt_own

/-- info: 'SvelteElements.Pkg19CustomElements01.createU_keep' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteElements.Pkg19CustomElements01.createU_keep

/-- info: 'SvelteElements.Pkg19CustomElements01.hstep_keep' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteElements.Pkg19CustomElements01.hstep_keep

/-- info: 'SvelteElements.Pkg19CustomElements01.eRun_keep' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteElements.Pkg19CustomElements01.eRun_keep

/-- info: 'SvelteElements.Pkg19CustomElements01.getAttr_foldl_set' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteElements.Pkg19CustomElements01.getAttr_foldl_set

/-- info: 'SvelteElements.Pkg19CustomElements01.fieldProps_head' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteElements.Pkg19CustomElements01.fieldProps_head

/-- info: 'SvelteElements.Pkg19CustomElements01.extend_available' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteElements.Pkg19CustomElements01.extend_available

/-- info: 'SvelteElements.Pkg19CustomElements01.Examples.wf_start' does not depend on any axioms -/
#guard_msgs in #print axioms SvelteElements.Pkg19CustomElements01.Examples.wf_start

/-- info: 'SvelteElements.Pkg19CustomElements01.Examples.full_ok' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteElements.Pkg19CustomElements01.Examples.full_ok

/-- info: 'SvelteElements.Pkg19CustomElements01.Examples.full_host' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteElements.Pkg19CustomElements01.Examples.full_host

/-- info: 'SvelteElements.Pkg19CustomElements01.Examples.bare_ok' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteElements.Pkg19CustomElements01.Examples.bare_ok

/-- info: 'SvelteElements.Pkg19CustomElements01.Examples.untagged_ok' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteElements.Pkg19CustomElements01.Examples.untagged_ok

/-- info: 'SvelteElements.Pkg19CustomElements01.Examples.again_ok' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteElements.Pkg19CustomElements01.Examples.again_ok

/-- info: 'SvelteElements.Pkg19CustomElements01.Examples.again_hmr_ok' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteElements.Pkg19CustomElements01.Examples.again_hmr_ok

/-- info: 'SvelteElements.Pkg19CustomElements01.Examples.ordinary_ok' does not depend on any axioms -/
#guard_msgs in #print axioms SvelteElements.Pkg19CustomElements01.Examples.ordinary_ok

/-- info: 'SvelteElements.Pkg19CustomElements01.Examples.full_scope' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteElements.Pkg19CustomElements01.Examples.full_scope

/-- info: 'SvelteElements.Pkg19CustomElements01.Examples.calm_ok' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteElements.Pkg19CustomElements01.Examples.calm_ok

/-- info: 'SvelteElements.Pkg19CustomElements01.defineCE_trace' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteElements.Pkg19CustomElements01.defineCE_trace

/-- info: 'SvelteElements.Pkg19CustomElements01.config_prefix' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteElements.Pkg19CustomElements01.config_prefix

/-- info: 'SvelteElements.Pkg19CustomElements01.extend_calls' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteElements.Pkg19CustomElements01.extend_calls

/-- info: 'SvelteElements.Pkg19CustomElements01.host_direct' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteElements.Pkg19CustomElements01.host_direct

/-- info: 'SvelteElements.Pkg19CustomElements01.hostChain_head' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteElements.Pkg19CustomElements01.hostChain_head

/-- info: 'SvelteElements.Pkg19CustomElements01.extend_members_run' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteElements.Pkg19CustomElements01.extend_members_run

/-- info: 'SvelteElements.Pkg19CustomElements01.Examples.full_user' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteElements.Pkg19CustomElements01.Examples.full_user

/-- info: 'SvelteElements.Pkg19CustomElements01.extend_falsy' does not depend on any axioms -/
#guard_msgs in #print axioms SvelteElements.Pkg19CustomElements01.extend_falsy

/-- info: 'SvelteElements.Pkg19CustomElements01.extend_truthy' does not depend on any axioms -/
#guard_msgs in #print axioms SvelteElements.Pkg19CustomElements01.extend_truthy
