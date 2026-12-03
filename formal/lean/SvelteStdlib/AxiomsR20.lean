/-
  Annex D.10 (SvelteStdlib): axiom audit of the files `SvelteStdlib/R20*.lean` (area "r20":
  `SvelteURL` and `SvelteURLSearchParams` over whole programs of the heap model, their reading
  methods and iterators, and `readonly` with a start function that sets values later). Each
  `#guard_msgs` fails the build if a theorem depends on anything beyond the standard axioms
  (`propext`, `Classical.choice`, `Quot.sound`). Every theorem of these files is listed here
  (sec-annex-d-lean-checking, sec-annex-d-stdlib-r20).
-/

import SvelteStdlib.R20URL
import SvelteStdlib.R20Iter
import SvelteStdlib.R20Readonly

/-- info: 'SvelteStdlib.R20URL.Same.refl' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteStdlib.R20URL.Same.refl

/-- info: 'SvelteStdlib.R20URL.Same.trans' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteStdlib.R20URL.Same.trans

/-- info: 'SvelteStdlib.R20URL.Keeps.refl' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteStdlib.R20URL.Keeps.refl

/-- info: 'SvelteStdlib.R20URL.Keeps.trans' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteStdlib.R20URL.Keeps.trans

/-- info: 'SvelteStdlib.R20URL.keeps_append' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteStdlib.R20URL.keeps_append

/-- info: 'SvelteStdlib.R20URL.keeps_set' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteStdlib.R20URL.keeps_set

/-- info: 'SvelteStdlib.R20URL.hstep_keeps' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStdlib.R20URL.hstep_keeps

/-- info: 'SvelteStdlib.R20URL.hrun_keeps' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStdlib.R20URL.hrun_keeps

/-- info: 'SvelteStdlib.R20URL.same_run' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStdlib.R20URL.same_run

/-- info: 'SvelteStdlib.R20URL.hrun_append' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStdlib.R20URL.hrun_append

/-- info: 'SvelteStdlib.R20URL.insert_noop' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStdlib.R20URL.insert_noop

/-- info: 'SvelteStdlib.R20URL.hstep_error' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStdlib.R20URL.hstep_error

/-- info: 'SvelteStdlib.R20URL.hrun_length' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStdlib.R20URL.hrun_length

/-- info: 'SvelteStdlib.R20URL.erase_errors' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStdlib.R20URL.erase_errors

/-- info: 'SvelteStdlib.R20URL.same_notURL' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteStdlib.R20URL.same_notURL

/-- info: 'SvelteStdlib.R20URL.same_noVersion' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteStdlib.R20URL.same_noVersion

/-- info: 'SvelteStdlib.R20URL.insert_set_fail' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStdlib.R20URL.insert_set_fail

/-- info: 'SvelteStdlib.R20URL.insert_write_fail' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStdlib.R20URL.insert_write_fail

/-- info: 'SvelteStdlib.R20URL.insert_call_fail' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStdlib.R20URL.insert_call_fail

/-- info: 'SvelteStdlib.R20URL.insert_bad_url' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStdlib.R20URL.insert_bad_url

/-- info: 'SvelteStdlib.R20URL.countP_set_same' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteStdlib.R20URL.countP_set_same

/-- info: 'SvelteStdlib.R20URL.countP_modify_same' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteStdlib.R20URL.countP_modify_same

/-- info: 'SvelteStdlib.R20URL.hstep_count' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStdlib.R20URL.hstep_count

/-- info: 'SvelteStdlib.R20URL.hrun_count' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStdlib.R20URL.hrun_count

/-- info: 'SvelteStdlib.R20URL.surl_count' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStdlib.R20URL.surl_count

/-- info: 'SvelteStdlib.R20URL.holder_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStdlib.R20URL.holder_le

/-- info: 'SvelteStdlib.R20URL.heap_no_lost_change' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStdlib.R20URL.heap_no_lost_change

/-- info: 'SvelteStdlib.R20Iter.slist_keeps' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteStdlib.R20Iter.slist_keeps

/-- info: 'SvelteStdlib.R20Iter.blist_keeps' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteStdlib.R20Iter.blist_keeps

/-- info: 'SvelteStdlib.R20Iter.slist_blist' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteStdlib.R20Iter.slist_blist

/-- info: 'SvelteStdlib.R20Iter.istep_inv' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStdlib.R20Iter.istep_inv

/-- info: 'SvelteStdlib.R20Iter.irun_inv' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStdlib.R20Iter.irun_inv

/-- info: 'SvelteStdlib.R20Iter.iinv_empty' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteStdlib.R20Iter.iinv_empty

/-- info: 'SvelteStdlib.R20Iter.iheap_inv' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStdlib.R20Iter.iheap_inv

/-- info: 'SvelteStdlib.R20Iter.brand_read_ext' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStdlib.R20Iter.brand_read_ext

/-- info: 'SvelteStdlib.R20Iter.next_follows_url' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStdlib.R20Iter.next_follows_url

/-- info: 'SvelteStdlib.R20Iter.drain_aux' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStdlib.R20Iter.drain_aux

/-- info: 'SvelteStdlib.R20Iter.iter_drain' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStdlib.R20Iter.iter_drain

/-- info: 'SvelteStdlib.R20Iter.slist_append' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStdlib.R20Iter.slist_append

/-- info: 'SvelteStdlib.R20Iter.iter_after_done' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStdlib.R20Iter.iter_after_done

/-- info: 'SvelteStdlib.R20Iter.sym_iter' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStdlib.R20Iter.sym_iter

/-- info: 'SvelteStdlib.R20Readonly.storeSet_self' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStdlib.R20Readonly.storeSet_self

/-- info: 'SvelteStdlib.R20Readonly.execAct_AG' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStdlib.R20Readonly.execAct_AG

/-- info: 'SvelteStdlib.R20Readonly.step_ainv' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStdlib.R20Readonly.step_ainv

/-- info: 'SvelteStdlib.R20Readonly.readonly_async_mem' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStdlib.R20Readonly.readonly_async_mem

/-- info: 'SvelteStdlib.R20Readonly.readonly_async_nil' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStdlib.R20Readonly.readonly_async_nil

/-- info: 'SvelteStdlib.R20Readonly.readonly_objects_async' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStdlib.R20Readonly.readonly_objects_async
