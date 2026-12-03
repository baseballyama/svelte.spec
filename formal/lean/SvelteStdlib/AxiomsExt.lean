/-
  Annex D (SvelteStdlib, area "ext"): the axiom audit of the theorems of SvelteStdlib/Ext*.lean
  (sec-annex-d-stdlib-ext). Each theorem depends only on the standard axioms (propext,
  Classical.choice, Quot.sound) or on none, and on no axiom of the project.
-/

import SvelteStdlib.ExtURL
import SvelteStdlib.ExtServer
import SvelteStdlib.ExtToStore

/-- info: 'SvelteStdlib.FullURL.Ext.xrun_base' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStdlib.FullURL.Ext.xrun_base

/-- info: 'SvelteStdlib.FullURL.Ext.xsync_create' does not depend on any axioms -/
#guard_msgs in #print axioms SvelteStdlib.FullURL.Ext.xsync_create

/-- info: 'SvelteStdlib.FullURL.Ext.xsync_step' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStdlib.FullURL.Ext.xsync_step

/-- info: 'SvelteStdlib.FullURL.Ext.xsync_run' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStdlib.FullURL.Ext.xsync_run

/-- info: 'SvelteStdlib.FullURL.Ext.CLe.refl' does not depend on any axioms -/
#guard_msgs in #print axioms SvelteStdlib.FullURL.Ext.CLe.refl

/-- info: 'SvelteStdlib.FullURL.Ext.CLe.trans' does not depend on any axioms -/
#guard_msgs in #print axioms SvelteStdlib.FullURL.Ext.CLe.trans

/-- info: 'SvelteStdlib.FullURL.Ext.cset_cle' does not depend on any axioms -/
#guard_msgs in #print axioms SvelteStdlib.FullURL.Ext.cset_cle

/-- info: 'SvelteStdlib.FullURL.Ext.xrun_cle' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStdlib.FullURL.Ext.xrun_cle

/-- info: 'SvelteStdlib.FullURL.Ext.not_xnotified_ver' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStdlib.FullURL.Ext.not_xnotified_ver

/-- info: 'SvelteStdlib.FullURL.Ext.xnotified_base' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteStdlib.FullURL.Ext.xnotified_base

/-- info: 'SvelteStdlib.FullURL.Ext.composite_no_lost_change_x' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStdlib.FullURL.Ext.composite_no_lost_change_x

/-- info: 'SvelteStdlib.FullURL.Ext.composite_rerun' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStdlib.FullURL.Ext.composite_rerun

/-- info: 'SvelteStdlib.FullURL.Ext.composite_first_kept' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteStdlib.FullURL.Ext.composite_first_kept

/-- info: 'SvelteStdlib.FullURL.Ext.href_stale_fixed' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStdlib.FullURL.Ext.href_stale_fixed

/-- info: 'SvelteStdlib.FullURL.Ext.href_stale_sort_fixed' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStdlib.FullURL.Ext.href_stale_sort_fixed

/-- info: 'SvelteStdlib.FullURL.Ext.origin_stale_fixed' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStdlib.FullURL.Ext.origin_stale_fixed

/-- info: 'SvelteStdlib.FullURL.Ext.xstep_same_url' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStdlib.FullURL.Ext.xstep_same_url

/-- info: 'SvelteStdlib.FullURL.Ext.urlSet_url' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteStdlib.FullURL.Ext.urlSet_url

/-- info: 'SvelteStdlib.FullURL.Ext.xstep_url' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStdlib.FullURL.Ext.xstep_url

/-- info: 'SvelteStdlib.FullURL.Ext.construct_spec' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteStdlib.FullURL.Ext.construct_spec

/-- info: 'SvelteStdlib.FullURL.Ext.construct_svelte' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteStdlib.FullURL.Ext.construct_svelte

/-- info: 'SvelteStdlib.FullURL.Ext.brand_checks' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteStdlib.FullURL.Ext.brand_checks

/-- info: 'SvelteStdlib.SSet.Ext.akeys_aerase' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteStdlib.SSet.Ext.akeys_aerase

/-- info: 'SvelteStdlib.SSet.Ext.builtin_toMap' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteStdlib.SSet.Ext.builtin_toMap

/-- info: 'SvelteStdlib.SSet.Ext.builtinWrite_toMap' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteStdlib.SSet.Ext.builtinWrite_toMap

/-- info: 'SvelteStdlib.SSet.Ext.serverRun_toMap' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteStdlib.SSet.Ext.serverRun_toMap

/-- info: 'SvelteStdlib.SSet.Ext.set_client_server_agree' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStdlib.SSet.Ext.set_client_server_agree

/-- info: 'SvelteStdlib.SSet.Ext.nextAux_spec' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteStdlib.SSet.Ext.nextAux_spec

/-- info: 'SvelteStdlib.SSet.Ext.next_remaining' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteStdlib.SSet.Ext.next_remaining

/-- info: 'SvelteStdlib.SSet.Ext.drain_all' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteStdlib.SSet.Ext.drain_all

/-- info: 'SvelteStdlib.SSet.Ext.compact_drop_append' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteStdlib.SSet.Ext.compact_drop_append

/-- info: 'SvelteStdlib.SSet.Ext.compact_map_del' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteStdlib.SSet.Ext.compact_map_del

/-- info: 'SvelteStdlib.SSet.Ext.drop_map' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteStdlib.SSet.Ext.drop_map

/-- info: 'SvelteStdlib.SSet.Ext.remaining_write' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteStdlib.SSet.Ext.remaining_write

/-- info: 'SvelteStdlib.SSet.Ext.next_ok' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteStdlib.SSet.Ext.next_ok

/-- info: 'SvelteStdlib.SSet.Ext.write_ok' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteStdlib.SSet.Ext.write_ok

/-- info: 'SvelteStdlib.SSet.Ext.compact_write' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteStdlib.SSet.Ext.compact_write

/-- info: 'SvelteStdlib.SSet.Ext.client_setdata' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteStdlib.SSet.Ext.client_setdata

/-- info: 'SvelteStdlib.SSet.Ext.values_iterator' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStdlib.SSet.Ext.values_iterator

/-- info: 'SvelteStdlib.SDate.Ext.date_client_server_agree' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStdlib.SDate.Ext.date_client_server_agree

/-- info: 'SvelteStdlib.FullStore.Ext.reach_step' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteStdlib.FullStore.Ext.reach_step

/-- info: 'SvelteStdlib.FullStore.Ext.tostore_outlives_parent' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteStdlib.FullStore.Ext.tostore_outlives_parent

/-- info: 'SvelteStdlib.FullStore.Ext.tostore_late_start' does not depend on any axioms -/
#guard_msgs in #print axioms SvelteStdlib.FullStore.Ext.tostore_late_start
