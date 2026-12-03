/-
  Annex D.10 (SvelteStdlib): axiom audit of the files `SvelteStdlib/ELInt*.lean` (area "el-int":
  the constructors and brand checks of `SvelteURL` over a heap of objects, and `readonly` over the
  store machine). Each `#guard_msgs` fails the build if a theorem depends on anything beyond the
  standard axioms (`propext`, `Classical.choice`, `Quot.sound`), for example `sorryAx`. Every
  theorem of these files is listed here (sec-annex-d-lean-checking, sec-annex-d-stdlib-el-int).
-/

import SvelteStdlib.ELIntURL
import SvelteStdlib.ELIntReadonly

/-- info: 'SvelteStdlib.ELIntURL.hinv_empty' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteStdlib.ELIntURL.hinv_empty

/-- info: 'SvelteStdlib.ELIntURL.createParams_sync' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteStdlib.ELIntURL.createParams_sync

/-- info: 'SvelteStdlib.ELIntURL.getElem?_append_last' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteStdlib.ELIntURL.getElem?_append_last

/-- info: 'SvelteStdlib.ELIntURL.getElem?_append_lt' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteStdlib.ELIntURL.getElem?_append_lt

/-- info: 'SvelteStdlib.ELIntURL.getElem?_append_cases' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteStdlib.ELIntURL.getElem?_append_cases

/-- info: 'SvelteStdlib.ELIntURL.modify_last' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteStdlib.ELIntURL.modify_last

/-- info: 'SvelteStdlib.ELIntURL.getElem?_lt' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteStdlib.ELIntURL.getElem?_lt

/-- info: 'SvelteStdlib.ELIntURL.newURL_inv' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteStdlib.ELIntURL.newURL_inv

/-- info: 'SvelteStdlib.ELIntURL.hinv_append' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteStdlib.ELIntURL.hinv_append

/-- info: 'SvelteStdlib.ELIntURL.hstep_inv' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStdlib.ELIntURL.hstep_inv

/-- info: 'SvelteStdlib.ELIntURL.hrun_inv' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStdlib.ELIntURL.hrun_inv

/-- info: 'SvelteStdlib.ELIntURL.heap_inv' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStdlib.ELIntURL.heap_inv

/-- info: 'SvelteStdlib.ELIntURL.brand_get' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStdlib.ELIntURL.brand_get

/-- info: 'SvelteStdlib.ELIntURL.brand_set' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStdlib.ELIntURL.brand_set

/-- info: 'SvelteStdlib.ELIntURL.brand_read' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStdlib.ELIntURL.brand_read

/-- info: 'SvelteStdlib.ELIntURL.brand_write' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStdlib.ELIntURL.brand_write

/-- info: 'SvelteStdlib.ELIntURL.ctor_errors' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStdlib.ELIntURL.ctor_errors

/-- info: 'SvelteStdlib.ELIntURL.ctor_copy' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStdlib.ELIntURL.ctor_copy

/-- info: 'SvelteStdlib.ELIntURL.getElem?_modify_foreign' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStdlib.ELIntURL.getElem?_modify_foreign

/-- info: 'SvelteStdlib.ELIntURL.hstep_foreign' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStdlib.ELIntURL.hstep_foreign

/-- info: 'SvelteStdlib.ELIntURL.hrun_foreign' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStdlib.ELIntURL.hrun_foreign

/-- info: 'SvelteStdlib.ELIntURL.foreign_stable' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStdlib.ELIntURL.foreign_stable

/-- info: 'SvelteStdlib.ELIntURL.hstep_frame' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStdlib.ELIntURL.hstep_frame

/-- info: 'SvelteStdlib.ELIntURL.hrun_frame' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStdlib.ELIntURL.hrun_frame

/-- info: 'SvelteStdlib.ELIntURL.copy_independent' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStdlib.ELIntURL.copy_independent

/-- info: 'SvelteStdlib.ELIntReadonly.reachP_reach' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStdlib.ELIntReadonly.reachP_reach

/-- info: 'SvelteStdlib.ELIntReadonly.startValue_mem' does not depend on any axioms -/
#guard_msgs in #print axioms SvelteStdlib.ELIntReadonly.startValue_mem

/-- info: 'SvelteStdlib.ELIntReadonly.G_congr' does not depend on any axioms -/
#guard_msgs in #print axioms SvelteStdlib.ELIntReadonly.G_congr

/-- info: 'SvelteStdlib.ELIntReadonly.storeSet_G' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStdlib.ELIntReadonly.storeSet_G

/-- info: 'SvelteStdlib.ELIntReadonly.addSub_G' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteStdlib.ELIntReadonly.addSub_G

/-- info: 'SvelteStdlib.ELIntReadonly.startWritable_G' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteStdlib.ELIntReadonly.startWritable_G

/-- info: 'SvelteStdlib.ELIntReadonly.derived_ne' does not depend on any axioms -/
#guard_msgs in #print axioms SvelteStdlib.ELIntReadonly.derived_ne

/-- info: 'SvelteStdlib.ELIntReadonly.sync_G' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStdlib.ELIntReadonly.sync_G

/-- info: 'SvelteStdlib.ELIntReadonly.derivedLoop_G' does not depend on any axioms -/
#guard_msgs in #print axioms SvelteStdlib.ELIntReadonly.derivedLoop_G

/-- info: 'SvelteStdlib.ELIntReadonly.startDerived_G' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStdlib.ELIntReadonly.startDerived_G

/-- info: 'SvelteStdlib.ELIntReadonly.subscribe_G' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStdlib.ELIntReadonly.subscribe_G

/-- info: 'SvelteStdlib.ELIntReadonly.unsubscribe_val' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStdlib.ELIntReadonly.unsubscribe_val

/-- info: 'SvelteStdlib.ELIntReadonly.unsubscribe_G' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStdlib.ELIntReadonly.unsubscribe_G

/-- info: 'SvelteStdlib.ELIntReadonly.callRun_G' does not depend on any axioms -/
#guard_msgs in #print axioms SvelteStdlib.ELIntReadonly.callRun_G

/-- info: 'SvelteStdlib.ELIntReadonly.callRun_noSet' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteStdlib.ELIntReadonly.callRun_noSet

/-- info: 'SvelteStdlib.ELIntReadonly.execAct_G' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStdlib.ELIntReadonly.execAct_G

/-- info: 'SvelteStdlib.ELIntReadonly.execAct_noSet' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStdlib.ELIntReadonly.execAct_noSet

/-- info: 'SvelteStdlib.ELIntReadonly.step_inv' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStdlib.ELIntReadonly.step_inv

/-- info: 'SvelteStdlib.ELIntReadonly.readonly_value_mem' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStdlib.ELIntReadonly.readonly_value_mem

/-- info: 'SvelteStdlib.ELIntReadonly.readonly_value_const' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStdlib.ELIntReadonly.readonly_value_const

/-- info: 'SvelteStdlib.ELIntReadonly.lower_ro' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStdlib.ELIntReadonly.lower_ro

/-- info: 'SvelteStdlib.ELIntReadonly.lowerP_noSet' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStdlib.ELIntReadonly.lowerP_noSet

/-- info: 'SvelteStdlib.ELIntReadonly.readonly_objects' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStdlib.ELIntReadonly.readonly_objects
