/-
  Annex D (SvelteStdlib): axiom audit. Each `#guard_msgs` fails the build if a theorem of the
  library depends on anything beyond Lean's standard axioms (`propext`, `Classical.choice`,
  `Quot.sound`), for example `sorryAx`. Every theorem of the library is listed here, in the
  order of its source file (sec-annex-d-lean-checking). See spec/93-annex-d-formal/10-stdlib.md.
-/
import SvelteStdlib.Sources
import SvelteStdlib.Assoc
import SvelteStdlib.Map
import SvelteStdlib.MapProofs
import SvelteStdlib.MapTrack
import SvelteStdlib.MapReq
import SvelteStdlib.SetReq
import SvelteStdlib.Date
import SvelteStdlib.Subscriber
import SvelteStdlib.Store
import SvelteStdlib.StoreProofs
import SvelteStdlib.StoreGlitch
import SvelteStdlib.Motion
import SvelteStdlib.SpringConv

/-! ### SvelteStdlib.Sources -/

/-- info: 'SvelteStdlib.Heap.Le.refl' does not depend on any axioms -/
#guard_msgs in #print axioms SvelteStdlib.Heap.Le.refl

/-- info: 'SvelteStdlib.Heap.Le.trans' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteStdlib.Heap.Le.trans

/-- info: 'SvelteStdlib.Heap.alloc_le' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteStdlib.Heap.alloc_le

/-- info: 'SvelteStdlib.Heap.iset_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStdlib.Heap.iset_le

/-- info: 'SvelteStdlib.Heap.alloc_next' does not depend on any axioms -/
#guard_msgs in #print axioms SvelteStdlib.Heap.alloc_next

/-- info: 'SvelteStdlib.Heap.alloc_id' does not depend on any axioms -/
#guard_msgs in #print axioms SvelteStdlib.Heap.alloc_id

/-- info: 'SvelteStdlib.Heap.iset_next' does not depend on any axioms -/
#guard_msgs in #print axioms SvelteStdlib.Heap.iset_next

/-- info: 'SvelteStdlib.Heap.alloc_val_new' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteStdlib.Heap.alloc_val_new

/-- info: 'SvelteStdlib.Heap.alloc_ver_new' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteStdlib.Heap.alloc_ver_new

/-- info: 'SvelteStdlib.Heap.alloc_cell_old' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteStdlib.Heap.alloc_cell_old

/-- info: 'SvelteStdlib.Heap.iset_cell_other' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteStdlib.Heap.iset_cell_other

/-- info: 'SvelteStdlib.Heap.iset_val_self' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteStdlib.Heap.iset_val_self

/-- info: 'SvelteStdlib.Heap.iset_ver_self' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteStdlib.Heap.iset_ver_self

/-- info: 'SvelteStdlib.Heap.val_iset' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteStdlib.Heap.val_iset

/-- info: 'SvelteStdlib.Heap.ver_iset' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteStdlib.Heap.ver_iset

/-- info: 'SvelteStdlib.Heap.val_alloc' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteStdlib.Heap.val_alloc

/-- info: 'SvelteStdlib.Heap.ver_alloc' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteStdlib.Heap.ver_alloc

/-- info: 'SvelteStdlib.Recorded.mono' does not depend on any axioms -/
#guard_msgs in #print axioms SvelteStdlib.Recorded.mono

/-- info: 'SvelteStdlib.Valid.back' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteStdlib.Valid.back

/-- info: 'SvelteStdlib.Valid.val_eq' does not depend on any axioms -/
#guard_msgs in #print axioms SvelteStdlib.Valid.val_eq

/-- info: 'SvelteStdlib.Valid.nil' does not depend on any axioms -/
#guard_msgs in #print axioms SvelteStdlib.Valid.nil

/-- info: 'SvelteStdlib.Valid.cons' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteStdlib.Valid.cons

/-! ### SvelteStdlib.Assoc -/

/-- info: 'SvelteStdlib.alookup_nil' does not depend on any axioms -/
#guard_msgs in #print axioms SvelteStdlib.alookup_nil

/-- info: 'SvelteStdlib.alookup_cons' does not depend on any axioms -/
#guard_msgs in #print axioms SvelteStdlib.alookup_cons

/-- info: 'SvelteStdlib.akeys_nil' does not depend on any axioms -/
#guard_msgs in #print axioms SvelteStdlib.akeys_nil

/-- info: 'SvelteStdlib.akeys_cons' does not depend on any axioms -/
#guard_msgs in #print axioms SvelteStdlib.akeys_cons

/-- info: 'SvelteStdlib.akeys_append' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteStdlib.akeys_append

/-- info: 'SvelteStdlib.alookup_eq_none' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteStdlib.alookup_eq_none

/-- info: 'SvelteStdlib.alookup_isSome' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStdlib.alookup_isSome

/-- info: 'SvelteStdlib.mem_akeys_of_alookup' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStdlib.mem_akeys_of_alookup

/-- info: 'SvelteStdlib.alookup_append' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteStdlib.alookup_append

/-- info: 'SvelteStdlib.alookup_aset_self' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteStdlib.alookup_aset_self

/-- info: 'SvelteStdlib.alookup_aset_other' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteStdlib.alookup_aset_other

/-- info: 'SvelteStdlib.akeys_aset_mem' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteStdlib.akeys_aset_mem

/-- info: 'SvelteStdlib.akeys_aset_not_mem' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteStdlib.akeys_aset_not_mem

/-- info: 'SvelteStdlib.length_aset_mem' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteStdlib.length_aset_mem

/-- info: 'SvelteStdlib.length_aset_not_mem' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteStdlib.length_aset_not_mem

/-- info: 'SvelteStdlib.nodup_aset' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteStdlib.nodup_aset

/-- info: 'SvelteStdlib.aerase_not_mem' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteStdlib.aerase_not_mem

/-- info: 'SvelteStdlib.alookup_aerase_self' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteStdlib.alookup_aerase_self

/-- info: 'SvelteStdlib.alookup_aerase_other' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteStdlib.alookup_aerase_other

/-- info: 'SvelteStdlib.akeys_aerase_sub' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteStdlib.akeys_aerase_sub

/-- info: 'SvelteStdlib.nodup_aerase' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteStdlib.nodup_aerase

/-- info: 'SvelteStdlib.length_aerase_mem' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteStdlib.length_aerase_mem

/-- info: 'SvelteStdlib.mem_akeys_aerase' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStdlib.mem_akeys_aerase

/-! ### SvelteStdlib.Map -/

/-- info: 'SvelteStdlib.incr_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStdlib.incr_le

/-- info: 'SvelteStdlib.incr_next' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteStdlib.incr_next

/-- info: 'SvelteStdlib.incr_ver' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStdlib.incr_ver

/-- info: 'SvelteStdlib.val_incr' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteStdlib.val_incr

/-- info: 'SvelteStdlib.ver_incr' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStdlib.ver_incr

/-- info: 'SvelteStdlib.incr_cell_other' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteStdlib.incr_cell_other

/-- info: 'SvelteStdlib.veq_refl' does not depend on any axioms -/
#guard_msgs in #print axioms SvelteStdlib.veq_refl

/-- info: 'SvelteStdlib.veq_trans' does not depend on any axioms -/
#guard_msgs in #print axioms SvelteStdlib.veq_trans

/-- info: 'SvelteStdlib.isetAll_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStdlib.isetAll_le

/-- info: 'SvelteStdlib.isetAll_next' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteStdlib.isetAll_next

/-- info: 'SvelteStdlib.isetAll_cell_other' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteStdlib.isetAll_cell_other

/-- info: 'SvelteStdlib.isetAll_changes' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStdlib.isetAll_changes

/-! ### SvelteStdlib.MapProofs -/

/-- info: 'SvelteStdlib.alookup_mem' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteStdlib.alookup_mem

/-- info: 'SvelteStdlib.alookup_of_mem' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteStdlib.alookup_of_mem

/-- info: 'SvelteStdlib.SMap.keySource_data' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteStdlib.SMap.keySource_data

/-- info: 'SvelteStdlib.SMap.keySource_le' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteStdlib.SMap.keySource_le

/-- info: 'SvelteStdlib.SMap.keySource_mono' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteStdlib.SMap.keySource_mono

/-- info: 'SvelteStdlib.SMap.keySource_some' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteStdlib.SMap.keySource_some

/-- info: 'SvelteStdlib.SMap.keySource_none' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteStdlib.SMap.keySource_none

/-- info: 'SvelteStdlib.SMap.keySource_inv' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStdlib.SMap.keySource_inv

/-- info: 'SvelteStdlib.SMap.ensureKeys_props' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteStdlib.SMap.ensureKeys_props

/-- info: 'SvelteStdlib.SMap.ensureKeys_inv' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStdlib.SMap.ensureKeys_inv

/-- info: 'SvelteStdlib.SMap.ensureKeys_covers' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStdlib.SMap.ensureKeys_covers

/-- info: 'SvelteStdlib.SMap.read_props' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteStdlib.SMap.read_props

/-- info: 'SvelteStdlib.SMap.read_inv' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStdlib.SMap.read_inv

/-- info: 'SvelteStdlib.SMap.read_builtin' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStdlib.SMap.read_builtin

/-- info: 'SvelteStdlib.SMap.write_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStdlib.SMap.write_le

/-- info: 'SvelteStdlib.SMap.step_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStdlib.SMap.step_le

/-- info: 'SvelteStdlib.SMap.ks_ids_mem' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteStdlib.SMap.ks_ids_mem

/-- info: 'SvelteStdlib.SMap.ks_of_id_mem' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteStdlib.SMap.ks_of_id_mem

/-- info: 'SvelteStdlib.SMap.write_inv' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStdlib.SMap.write_inv

/-- info: 'SvelteStdlib.SMap.step_inv' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStdlib.SMap.step_inv

/-! ### SvelteStdlib.MapTrack -/

/-- info: 'SvelteStdlib.not_valid_of_bumped' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteStdlib.not_valid_of_bumped

/-- info: 'SvelteStdlib.bumped_of_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStdlib.bumped_of_le

/-- info: 'SvelteStdlib.SMap.ERel_refl' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteStdlib.SMap.ERel_refl

/-- info: 'SvelteStdlib.SMap.ORel_refl' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteStdlib.SMap.ORel_refl

/-- info: 'SvelteStdlib.SMap.ResRel_refl' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteStdlib.SMap.ResRel_refl

/-- info: 'SvelteStdlib.SMap.ERel_trans' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteStdlib.SMap.ERel_trans

/-- info: 'SvelteStdlib.SMap.ORel_trans' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteStdlib.SMap.ORel_trans

/-- info: 'SvelteStdlib.SMap.ResRel_trans' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteStdlib.SMap.ResRel_trans

/-- info: 'SvelteStdlib.SMap.ERel_aset' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteStdlib.SMap.ERel_aset

/-- info: 'SvelteStdlib.SMap.set_new_bumps' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStdlib.SMap.set_new_bumps

/-- info: 'SvelteStdlib.SMap.set_src_bumps' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStdlib.SMap.set_src_bumps

/-- info: 'SvelteStdlib.SMap.delete_bumps' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStdlib.SMap.delete_bumps

/-- info: 'SvelteStdlib.SMap.clear_bumps' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStdlib.SMap.clear_bumps

/-- info: 'SvelteStdlib.SMap.facts_read' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStdlib.SMap.facts_read

/-- info: 'SvelteStdlib.SMap.facts_mono' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteStdlib.SMap.facts_mono

/-- info: 'SvelteStdlib.SMap.mem_single' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteStdlib.SMap.mem_single

/-- info: 'SvelteStdlib.SMap.facts_write' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStdlib.SMap.facts_write

/-- info: 'SvelteStdlib.SMap.facts_res' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteStdlib.SMap.facts_res

/-- info: 'SvelteStdlib.SMap.track_read' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStdlib.SMap.track_read

/-- info: 'SvelteStdlib.SMap.track_step' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStdlib.SMap.track_step

/-- info: 'SvelteStdlib.SMap.track_run' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStdlib.SMap.track_run

/-- info: 'SvelteStdlib.SMap.no_lost_change' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStdlib.SMap.no_lost_change

/-! ### SvelteStdlib.MapReq -/

/-- info: 'SvelteStdlib.SMap.keySource_ver' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteStdlib.SMap.keySource_ver

/-- info: 'SvelteStdlib.SMap.ensureKeys_ver' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteStdlib.SMap.ensureKeys_ver

/-- info: 'SvelteStdlib.SMap.read_valid' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteStdlib.SMap.read_valid

/-- info: 'SvelteStdlib.SMap.read_present' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStdlib.SMap.read_present

/-- info: 'SvelteStdlib.SMap.set_frame' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStdlib.SMap.set_frame

/-- info: 'SvelteStdlib.SMap.delete_frame' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStdlib.SMap.delete_frame

/-- info: 'SvelteStdlib.SMap.get_present_isolated' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStdlib.SMap.get_present_isolated

/-- info: 'SvelteStdlib.SMap.size_value_change' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStdlib.SMap.size_value_change

/-- info: 'SvelteStdlib.SMap.set_same' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStdlib.SMap.set_same

/-- info: 'SvelteStdlib.SMap.delete_absent_clear_empty' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteStdlib.SMap.delete_absent_clear_empty

/-- info: 'SvelteStdlib.SMap.get_present_notified' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStdlib.SMap.get_present_notified

/-- info: 'SvelteStdlib.SMap.get_absent_notified' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStdlib.SMap.get_absent_notified

/-- info: 'SvelteStdlib.SMap.whole_notified' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStdlib.SMap.whole_notified

/-! ### SvelteStdlib.SetReq -/

/-- info: 'SvelteStdlib.SSet.has_present' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStdlib.SSet.has_present

/-- info: 'SvelteStdlib.SSet.has_absent' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStdlib.SSet.has_absent

/-- info: 'SvelteStdlib.SSet.whole_notified' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStdlib.SSet.whole_notified

/-- info: 'SvelteStdlib.SSet.add_present_ver' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStdlib.SSet.add_present_ver

/-- info: 'SvelteStdlib.SSet.read_deps_alloc' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStdlib.SSet.read_deps_alloc

/-- info: 'SvelteStdlib.SSet.add_present' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStdlib.SSet.add_present

/-- info: 'SvelteStdlib.SSet.delete_absent_clear_empty' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteStdlib.SSet.delete_absent_clear_empty

/-! ### SvelteStdlib.Date -/

/-- info: 'SvelteStdlib.SDate.notifiedB_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStdlib.SDate.notifiedB_iff

/-- info: 'SvelteStdlib.SDate.write_ders' does not depend on any axioms -/
#guard_msgs in #print axioms SvelteStdlib.SDate.write_ders

/-- info: 'SvelteStdlib.SDate.write_tver' does not depend on any axioms -/
#guard_msgs in #print axioms SvelteStdlib.SDate.write_tver

/-- info: 'SvelteStdlib.SDate.writes_ders' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteStdlib.SDate.writes_ders

/-- info: 'SvelteStdlib.SDate.tver_le_write' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteStdlib.SDate.tver_le_write

/-- info: 'SvelteStdlib.SDate.tver_le_writes' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteStdlib.SDate.tver_le_writes

/-- info: 'SvelteStdlib.SDate.refresh_tver' does not depend on any axioms -/
#guard_msgs in #print axioms SvelteStdlib.SDate.refresh_tver

/-- info: 'SvelteStdlib.SDate.refresh_time' does not depend on any axioms -/
#guard_msgs in #print axioms SvelteStdlib.SDate.refresh_time

/-- info: 'SvelteStdlib.SDate.refresh_src' does not depend on any axioms -/
#guard_msgs in #print axioms SvelteStdlib.SDate.refresh_src

/-- info: 'SvelteStdlib.SDate.refresh_some' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteStdlib.SDate.refresh_some

/-- info: 'SvelteStdlib.SDate.refresh_none' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteStdlib.SDate.refresh_none

/-- info: 'SvelteStdlib.SDate.refresh_cell' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteStdlib.SDate.refresh_cell

/-- info: 'SvelteStdlib.SDate.refresh_other' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteStdlib.SDate.refresh_other

/-- info: 'SvelteStdlib.SDate.refresh_mono' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStdlib.SDate.refresh_mono

/-- info: 'SvelteStdlib.SDate.hist_refresh' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStdlib.SDate.hist_refresh

/-- info: 'SvelteStdlib.SDate.hist_step' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStdlib.SDate.hist_step

/-- info: 'SvelteStdlib.SDate.hist_run' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStdlib.SDate.hist_run

/-- info: 'SvelteStdlib.SDate.hist_readNo' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteStdlib.SDate.hist_readNo

/-- info: 'SvelteStdlib.SDate.getter_exact' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStdlib.SDate.getter_exact

/-- info: 'SvelteStdlib.SDate.getter_args' does not depend on any axioms -/
#guard_msgs in #print axioms SvelteStdlib.SDate.getter_args

/-- info: 'SvelteStdlib.SDate.inv_create' does not depend on any axioms -/
#guard_msgs in #print axioms SvelteStdlib.SDate.inv_create

/-- info: 'SvelteStdlib.SDate.inv_step' does not depend on any axioms -/
#guard_msgs in #print axioms SvelteStdlib.SDate.inv_step

/-- info: 'SvelteStdlib.SDate.setter_same' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteStdlib.SDate.setter_same

/-- info: 'SvelteStdlib.SDate.no_lost_change' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStdlib.SDate.no_lost_change

/-- info: 'SvelteStdlib.SDate.good_create' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteStdlib.SDate.good_create

/-- info: 'SvelteStdlib.SDate.good_write' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStdlib.SDate.good_write

/-- info: 'SvelteStdlib.SDate.good_refresh' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteStdlib.SDate.good_refresh

/-- info: 'SvelteStdlib.SDate.good_step' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStdlib.SDate.good_step

/-- info: 'SvelteStdlib.SDate.good_run' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStdlib.SDate.good_run

/-- info: 'SvelteStdlib.SDate.no_lost_change_host' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStdlib.SDate.no_lost_change_host

/-- info: 'SvelteStdlib.SDate.shared' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStdlib.SDate.shared

/-! ### SvelteStdlib.Subscriber -/

/-- info: 'SvelteStdlib.Subscriber.inv_init' does not depend on any axioms -/
#guard_msgs in #print axioms SvelteStdlib.Subscriber.inv_init

/-- info: 'SvelteStdlib.Subscriber.inv_step' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStdlib.Subscriber.inv_step

/-- info: 'SvelteStdlib.Subscriber.inv_run' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStdlib.Subscriber.inv_run

/-- info: 'SvelteStdlib.Subscriber.start_stop_alternate' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStdlib.Subscriber.start_stop_alternate

/-- info: 'SvelteStdlib.Subscriber.sub_untracked' does not depend on any axioms -/
#guard_msgs in #print axioms SvelteStdlib.Subscriber.sub_untracked

/-- info: 'SvelteStdlib.Subscriber.sub_start' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteStdlib.Subscriber.sub_start

/-- info: 'SvelteStdlib.Subscriber.rerun_keeps' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteStdlib.Subscriber.rerun_keeps

/-- info: 'SvelteStdlib.Subscriber.stop_last' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteStdlib.Subscriber.stop_last

/-- info: 'SvelteStdlib.Subscriber.no_stop_while_alive' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteStdlib.Subscriber.no_stop_while_alive

/-- info: 'SvelteStdlib.Subscriber.update_notifies' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStdlib.Subscriber.update_notifies

/-- info: 'SvelteStdlib.Subscriber.stop_bumps' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteStdlib.Subscriber.stop_bumps

/-- info: 'SvelteStdlib.Subscriber.held_append' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteStdlib.Subscriber.held_append

/-- info: 'SvelteStdlib.Subscriber.held_alt' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteStdlib.Subscriber.held_alt

/-- info: 'SvelteStdlib.Subscriber.held_iff_active' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStdlib.Subscriber.held_iff_active

/-! ### SvelteStdlib.Store -/

/-- info: 'SvelteStdlib.Store.upd_same' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteStdlib.Store.upd_same

/-- info: 'SvelteStdlib.Store.upd_other' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteStdlib.Store.upd_other

/-- info: 'SvelteStdlib.Store.upd_apply' does not depend on any axioms -/
#guard_msgs in #print axioms SvelteStdlib.Store.upd_apply

/-! ### SvelteStdlib.StoreProofs -/

/-- info: 'SvelteStdlib.Store.QSame.refl' does not depend on any axioms -/
#guard_msgs in #print axioms SvelteStdlib.Store.QSame.refl

/-- info: 'SvelteStdlib.Store.QSame.trans' does not depend on any axioms -/
#guard_msgs in #print axioms SvelteStdlib.Store.QSame.trans

/-- info: 'SvelteStdlib.Store.QExt.refl' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteStdlib.Store.QExt.refl

/-- info: 'SvelteStdlib.Store.QExt.trans' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteStdlib.Store.QExt.trans

/-- info: 'SvelteStdlib.Store.QSame.ext' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteStdlib.Store.QSame.ext

/-- info: 'SvelteStdlib.Store.foldl_inv' does not depend on any axioms -/
#guard_msgs in #print axioms SvelteStdlib.Store.foldl_inv

/-- info: 'SvelteStdlib.Store.notify_props' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStdlib.Store.notify_props

/-- info: 'SvelteStdlib.Store.foldl_notify' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStdlib.Store.foldl_notify

/-- info: 'SvelteStdlib.Store.storeSet_props' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStdlib.Store.storeSet_props

/-- info: 'SvelteStdlib.Store.derivedLoop_inv' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteStdlib.Store.derivedLoop_inv

/-- info: 'SvelteStdlib.Store.startDerived_props' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStdlib.Store.startDerived_props

/-- info: 'SvelteStdlib.Store.subscribe_props' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStdlib.Store.subscribe_props

/-- info: 'SvelteStdlib.Store.unsubscribe_props' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStdlib.Store.unsubscribe_props

/-- info: 'SvelteStdlib.Store.Live.liveTo' does not depend on any axioms -/
#guard_msgs in #print axioms SvelteStdlib.Store.Live.liveTo

/-- info: 'SvelteStdlib.Store.Live.of_liveTo' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteStdlib.Store.Live.of_liveTo

/-- info: 'SvelteStdlib.Store.Live.congr' does not depend on any axioms -/
#guard_msgs in #print axioms SvelteStdlib.Store.Live.congr

/-- info: 'SvelteStdlib.Store.callRun_props' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteStdlib.Store.callRun_props

/-- info: 'SvelteStdlib.Store.inv_next' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteStdlib.Store.inv_next

/-- info: 'SvelteStdlib.Store.storeSet_live' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStdlib.Store.storeSet_live

/-- info: 'SvelteStdlib.Store.execAct_props' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStdlib.Store.execAct_props

/-- info: 'SvelteStdlib.Store.sync_props' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStdlib.Store.sync_props

/-- info: 'SvelteStdlib.Store.inv_deliver' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteStdlib.Store.inv_deliver

/-- info: 'SvelteStdlib.Store.step_inv' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStdlib.Store.step_inv

/-- info: 'SvelteStdlib.Store.reach_inv' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStdlib.Store.reach_inv

/-- info: 'SvelteStdlib.Store.reach_started_iff_subscribers' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStdlib.Store.reach_started_iff_subscribers

/-- info: 'SvelteStdlib.Store.reach_queue_fifo' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStdlib.Store.reach_queue_fifo

/-- info: 'SvelteStdlib.Store.reach_quiescent_delivered' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStdlib.Store.reach_quiescent_delivered

/-- info: 'SvelteStdlib.Store.subscribe_writable_start' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStdlib.Store.subscribe_writable_start

/-- info: 'SvelteStdlib.Store.unsubscribe_writable_stop' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStdlib.Store.unsubscribe_writable_stop

/-- info: 'SvelteStdlib.Store.unsubscribe_twice' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStdlib.Store.unsubscribe_twice

/-! ### SvelteStdlib.StoreGlitch -/

/-- info: 'SvelteStdlib.Store.run_reach' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStdlib.Store.run_reach

/-- info: 'SvelteStdlib.Store.notify_log' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStdlib.Store.notify_log

/-- info: 'SvelteStdlib.Store.foldl_notify_log' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStdlib.Store.foldl_notify_log

/-- info: 'SvelteStdlib.Store.storeSet_log' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStdlib.Store.storeSet_log

/-- info: 'SvelteStdlib.Store.sync_calls_fn' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStdlib.Store.sync_calls_fn

/-- info: 'SvelteStdlib.Store.glitch_counterexample' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStdlib.Store.glitch_counterexample

/-- info: 'SvelteStdlib.Store.diamond_example' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStdlib.Store.diamond_example

/-- info: 'SvelteStdlib.Store.unequal_paths_example' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStdlib.Store.unequal_paths_example

/-! ### SvelteStdlib.Motion -/

/-- info: 'SvelteStdlib.Motion.linear_endpoints' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStdlib.Motion.linear_endpoints

/-- info: 'SvelteStdlib.Motion.quad_endpoints' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStdlib.Motion.quad_endpoints

/-- info: 'SvelteStdlib.Motion.cubic_endpoints' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStdlib.Motion.cubic_endpoints

/-- info: 'SvelteStdlib.Motion.quart_endpoints' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStdlib.Motion.quart_endpoints

/-- info: 'SvelteStdlib.Motion.quint_endpoints' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStdlib.Motion.quint_endpoints

/-- info: 'SvelteStdlib.Motion.back_endpoints' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStdlib.Motion.back_endpoints

/-- info: 'SvelteStdlib.Motion.bounceOut_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStdlib.Motion.bounceOut_zero

/-- info: 'SvelteStdlib.Motion.bounceOut_one' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStdlib.Motion.bounceOut_one

/-- info: 'SvelteStdlib.Motion.bounce_endpoints' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStdlib.Motion.bounce_endpoints

/-- info: 'SvelteStdlib.Motion.bounceOut_continuous' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStdlib.Motion.bounceOut_continuous

/-- info: 'SvelteStdlib.Motion.expo_endpoints' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteStdlib.Motion.expo_endpoints

/-- info: 'SvelteStdlib.Motion.sine_endpoints' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStdlib.Motion.sine_endpoints

/-- info: 'SvelteStdlib.Motion.tween_end' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteStdlib.Motion.tween_end

/-- info: 'SvelteStdlib.Motion.tween_start_end' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStdlib.Motion.tween_start_end

/-- info: 'SvelteStdlib.Motion.tween_between' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStdlib.Motion.tween_between

/-- info: 'SvelteStdlib.Motion.lerp_same' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStdlib.Motion.lerp_same

/-- info: 'SvelteStdlib.Motion.spring_settle' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteStdlib.Motion.spring_settle

/-- info: 'SvelteStdlib.Motion.spring_dt_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStdlib.Motion.spring_dt_zero

/-- info: 'SvelteStdlib.Motion.spring_dflt_step' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStdlib.Motion.spring_dflt_step

/-! ### SvelteStdlib.SpringConv -/

/-- info: 'SvelteStdlib.Motion.ncast_nonneg' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStdlib.Motion.ncast_nonneg

/-- info: 'SvelteStdlib.Motion.qp_succ' does not depend on any axioms -/
#guard_msgs in #print axioms SvelteStdlib.Motion.qp_succ

/-- info: 'SvelteStdlib.Motion.qp_nonneg' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStdlib.Motion.qp_nonneg

/-- info: 'SvelteStdlib.Motion.qp_le_one' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStdlib.Motion.qp_le_one

/-- info: 'SvelteStdlib.Motion.qp_anti' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStdlib.Motion.qp_anti

/-- info: 'SvelteStdlib.Motion.qp_bernoulli' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStdlib.Motion.qp_bernoulli

/-- info: 'SvelteStdlib.Motion.sErr_factor' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStdlib.Motion.sErr_factor

/-- info: 'SvelteStdlib.Motion.sErr_bound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStdlib.Motion.sErr_bound

/-- info: 'SvelteStdlib.Motion.abs_bounds' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStdlib.Motion.abs_bounds

/-- info: 'SvelteStdlib.Motion.fabs_lt' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStdlib.Motion.fabs_lt

/-- info: 'SvelteStdlib.Motion.sErr_small' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStdlib.Motion.sErr_small

/-- info: 'SvelteStdlib.Motion.frames_follow' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStdlib.Motion.frames_follow

/-- info: 'SvelteStdlib.Motion.spring_converges' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStdlib.Motion.spring_converges
