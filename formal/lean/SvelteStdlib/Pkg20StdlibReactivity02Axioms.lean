/-
  Annex D.10 (SvelteStdlib), work package 20-stdlib-reactivity-02: the axioms of every theorem of
  Pkg20StdlibReactivity02*.lean (sec-annex-d-core-axioms). Only the standard axioms propext,
  Classical.choice and Quot.sound may appear.
-/

import SvelteStdlib.Pkg20StdlibReactivity02Examples

/-- info: 'SvelteStdlib.Pkg20StdlibReactivity02.mem_firstOcc' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteStdlib.Pkg20StdlibReactivity02.mem_firstOcc

/-- info: 'SvelteStdlib.Pkg20StdlibReactivity02.firstOcc_nodup' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteStdlib.Pkg20StdlibReactivity02.firstOcc_nodup

/-- info: 'SvelteStdlib.Pkg20StdlibReactivity02.firstOcc_order' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteStdlib.Pkg20StdlibReactivity02.firstOcc_order

/-- info: 'SvelteStdlib.Pkg20StdlibReactivity02.aset_append' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteStdlib.Pkg20StdlibReactivity02.aset_append

/-- info: 'SvelteStdlib.Pkg20StdlibReactivity02.foldl_aset_nodup' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteStdlib.Pkg20StdlibReactivity02.foldl_aset_nodup

/-- info: 'SvelteStdlib.Pkg20StdlibReactivity02.alookup_fold' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteStdlib.Pkg20StdlibReactivity02.alookup_fold

/-- info: 'SvelteStdlib.Pkg20StdlibReactivity02.akeys_fold' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteStdlib.Pkg20StdlibReactivity02.akeys_fold

/-- info: 'SvelteStdlib.Pkg20StdlibReactivity02.assoc_ext' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteStdlib.Pkg20StdlibReactivity02.assoc_ext

/-- info: 'SvelteStdlib.Pkg20StdlibReactivity02.lastVal_isSome' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteStdlib.Pkg20StdlibReactivity02.lastVal_isSome

/-- info: 'SvelteStdlib.Pkg20StdlibReactivity02.filterMap_keys' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteStdlib.Pkg20StdlibReactivity02.filterMap_keys

/-- info: 'SvelteStdlib.Pkg20StdlibReactivity02.contents_keys' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteStdlib.Pkg20StdlibReactivity02.contents_keys

/-- info: 'SvelteStdlib.Pkg20StdlibReactivity02.alookup_filterMap' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteStdlib.Pkg20StdlibReactivity02.alookup_filterMap

/-- info: 'SvelteStdlib.Pkg20StdlibReactivity02.contents_lookup' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteStdlib.Pkg20StdlibReactivity02.contents_lookup

/-- info: 'SvelteStdlib.Pkg20StdlibReactivity02.contents_nodup' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteStdlib.Pkg20StdlibReactivity02.contents_nodup

/-- info: 'SvelteStdlib.Pkg20StdlibReactivity02.fold_contents' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteStdlib.Pkg20StdlibReactivity02.fold_contents

/-- info: 'SvelteStdlib.Pkg20StdlibReactivity02.create_contents' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteStdlib.Pkg20StdlibReactivity02.create_contents

/-- info: 'SvelteStdlib.Pkg20StdlibReactivity02.ofData_inv' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteStdlib.Pkg20StdlibReactivity02.ofData_inv

/-- info: 'SvelteStdlib.Pkg20StdlibReactivity02.loop_items' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteStdlib.Pkg20StdlibReactivity02.loop_items

/-- info: 'SvelteStdlib.Pkg20StdlibReactivity02.loop_result' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteStdlib.Pkg20StdlibReactivity02.loop_result

/-- info: 'SvelteStdlib.Pkg20StdlibReactivity02.loop_done' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteStdlib.Pkg20StdlibReactivity02.loop_done

/-- info: 'SvelteStdlib.Pkg20StdlibReactivity02.loop_throw' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteStdlib.Pkg20StdlibReactivity02.loop_throw

/-- info: 'SvelteStdlib.Pkg20StdlibReactivity02.loop_bad' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteStdlib.Pkg20StdlibReactivity02.loop_bad

/-- info: 'SvelteStdlib.Pkg20StdlibReactivity02.getIterator_iter' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteStdlib.Pkg20StdlibReactivity02.getIterator_iter

/-- info: 'SvelteStdlib.Pkg20StdlibReactivity02.collect_ok' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteStdlib.Pkg20StdlibReactivity02.collect_ok

/-- info: 'SvelteStdlib.Pkg20StdlibReactivity02.collect_result' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteStdlib.Pkg20StdlibReactivity02.collect_result

/-- info: 'SvelteStdlib.Pkg20StdlibReactivity02.collect_fails' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteStdlib.Pkg20StdlibReactivity02.collect_fails

/-- info: 'SvelteStdlib.Pkg20StdlibReactivity02.native_skipped' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStdlib.Pkg20StdlibReactivity02.native_skipped

/-- info: 'SvelteStdlib.Pkg20StdlibReactivity02.native_collect' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStdlib.Pkg20StdlibReactivity02.native_collect

/-- info: 'SvelteStdlib.Pkg20StdlibReactivity02.construct_gives' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStdlib.Pkg20StdlibReactivity02.construct_gives

/-- info: 'SvelteStdlib.Pkg20StdlibReactivity02.construct_fails' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStdlib.Pkg20StdlibReactivity02.construct_fails

/-- info: 'SvelteStdlib.Pkg20StdlibReactivity02.construct_result' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStdlib.Pkg20StdlibReactivity02.construct_result

/-- info: 'SvelteStdlib.Pkg20StdlibReactivity02.build_reads' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStdlib.Pkg20StdlibReactivity02.build_reads

/-- info: 'SvelteStdlib.Pkg20StdlibReactivity02.created' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStdlib.Pkg20StdlibReactivity02.created

/-- info: 'SvelteStdlib.Pkg20StdlibReactivity02.map_constructor' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStdlib.Pkg20StdlibReactivity02.map_constructor

/-- info: 'SvelteStdlib.Pkg20StdlibReactivity02.construct_empty' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStdlib.Pkg20StdlibReactivity02.construct_empty

/-- info: 'SvelteStdlib.Pkg20StdlibReactivity02.map_constructor_empty' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStdlib.Pkg20StdlibReactivity02.map_constructor_empty

/-- info: 'SvelteStdlib.Pkg20StdlibReactivity02.construct_not_iterable' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStdlib.Pkg20StdlibReactivity02.construct_not_iterable

/-- info: 'SvelteStdlib.Pkg20StdlibReactivity02.map_not_iterable' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStdlib.Pkg20StdlibReactivity02.map_not_iterable

/-- info: 'SvelteStdlib.Pkg20StdlibReactivity02.map_bad_element' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStdlib.Pkg20StdlibReactivity02.map_bad_element

/-- info: 'SvelteStdlib.Pkg20StdlibReactivity02.construct_dev_throws' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStdlib.Pkg20StdlibReactivity02.construct_dev_throws

/-- info: 'SvelteStdlib.Pkg20StdlibReactivity02.map_dev_throws' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStdlib.Pkg20StdlibReactivity02.map_dev_throws

/-- info: 'SvelteStdlib.Pkg20StdlibReactivity02.nativeMap_throws' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStdlib.Pkg20StdlibReactivity02.nativeMap_throws

/-- info: 'SvelteStdlib.Pkg20StdlibReactivity02.construct_falsy' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStdlib.Pkg20StdlibReactivity02.construct_falsy

/-- info: 'SvelteStdlib.Pkg20StdlibReactivity02.map_prod_falsy' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStdlib.Pkg20StdlibReactivity02.map_prod_falsy

/-- info: 'SvelteStdlib.Pkg20StdlibReactivity02.falsy_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStdlib.Pkg20StdlibReactivity02.falsy_iff

/-- info: 'SvelteStdlib.Pkg20StdlibReactivity02.element_first_two' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteStdlib.Pkg20StdlibReactivity02.element_first_two

/-- info: 'SvelteStdlib.Pkg20StdlibReactivity02.map_prod_gives' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStdlib.Pkg20StdlibReactivity02.map_prod_gives

/-- info: 'SvelteStdlib.Pkg20StdlibReactivity02.map_prod_bad_element' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStdlib.Pkg20StdlibReactivity02.map_prod_bad_element

/-- info: 'SvelteStdlib.Pkg20StdlibReactivity02.set_values' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteStdlib.Pkg20StdlibReactivity02.set_values

/-- info: 'SvelteStdlib.Pkg20StdlibReactivity02.set_constructor' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStdlib.Pkg20StdlibReactivity02.set_constructor

/-- info: 'SvelteStdlib.Pkg20StdlibReactivity02.set_constructor_empty' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStdlib.Pkg20StdlibReactivity02.set_constructor_empty

/-- info: 'SvelteStdlib.Pkg20StdlibReactivity02.set_not_iterable' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStdlib.Pkg20StdlibReactivity02.set_not_iterable

/-- info: 'SvelteStdlib.Pkg20StdlibReactivity02.set_dev_throws' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStdlib.Pkg20StdlibReactivity02.set_dev_throws

/-- info: 'SvelteStdlib.Pkg20StdlibReactivity02.set_prod_falsy' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStdlib.Pkg20StdlibReactivity02.set_prod_falsy

/-- info: 'SvelteStdlib.Pkg20StdlibReactivity02.get_last' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteStdlib.Pkg20StdlibReactivity02.get_last

/-- info: 'SvelteStdlib.Pkg20StdlibReactivity02.string_element' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStdlib.Pkg20StdlibReactivity02.string_element

/-- info: 'SvelteStdlib.Pkg20StdlibReactivity02.string_element_native' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteStdlib.Pkg20StdlibReactivity02.string_element_native

/-- info: 'SvelteStdlib.Pkg20StdlibReactivity02.pair_read' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStdlib.Pkg20StdlibReactivity02.pair_read

/-- info: 'SvelteStdlib.Pkg20StdlibReactivity02.pairs_items' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStdlib.Pkg20StdlibReactivity02.pairs_items

/-- info: 'SvelteStdlib.Pkg20StdlibReactivity02.map_of_arrays' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStdlib.Pkg20StdlibReactivity02.map_of_arrays

/-- info: 'SvelteStdlib.Pkg20StdlibReactivity02.newParamsCore_cons' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteStdlib.Pkg20StdlibReactivity02.newParamsCore_cons

/-- info: 'SvelteStdlib.Pkg20StdlibReactivity02.hstep_cons' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStdlib.Pkg20StdlibReactivity02.hstep_cons

/-- info: 'SvelteStdlib.Pkg20StdlibReactivity02.urun_cons' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStdlib.Pkg20StdlibReactivity02.urun_cons

/-- info: 'SvelteStdlib.Pkg20StdlibReactivity02.params_constructor' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStdlib.Pkg20StdlibReactivity02.params_constructor

/-- info: 'SvelteStdlib.Pkg20StdlibReactivity02.init_string' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStdlib.Pkg20StdlibReactivity02.init_string

/-- info: 'SvelteStdlib.Pkg20StdlibReactivity02.init_nothing' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStdlib.Pkg20StdlibReactivity02.init_nothing

/-- info: 'SvelteStdlib.Pkg20StdlibReactivity02.foldl_snoc' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteStdlib.Pkg20StdlibReactivity02.foldl_snoc

/-- info: 'SvelteStdlib.Pkg20StdlibReactivity02.strSeq_iterates' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteStdlib.Pkg20StdlibReactivity02.strSeq_iterates

/-- info: 'SvelteStdlib.Pkg20StdlibReactivity02.toPairs_map' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteStdlib.Pkg20StdlibReactivity02.toPairs_map

/-- info: 'SvelteStdlib.Pkg20StdlibReactivity02.toPairs_none' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteStdlib.Pkg20StdlibReactivity02.toPairs_none

/-- info: 'SvelteStdlib.Pkg20StdlibReactivity02.init_sequence' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStdlib.Pkg20StdlibReactivity02.init_sequence

/-- info: 'SvelteStdlib.Pkg20StdlibReactivity02.recordOf_props' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteStdlib.Pkg20StdlibReactivity02.recordOf_props

/-- info: 'SvelteStdlib.Pkg20StdlibReactivity02.props_keys' does not depend on any axioms -/
#guard_msgs in #print axioms SvelteStdlib.Pkg20StdlibReactivity02.props_keys

/-- info: 'SvelteStdlib.Pkg20StdlibReactivity02.init_record' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStdlib.Pkg20StdlibReactivity02.init_record

/-- info: 'SvelteStdlib.Pkg20StdlibReactivity02.url_constructor' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStdlib.Pkg20StdlibReactivity02.url_constructor

/-- info: 'SvelteStdlib.Pkg20StdlibReactivity02.url_object_arg' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteStdlib.Pkg20StdlibReactivity02.url_object_arg

/-- info: 'SvelteStdlib.Pkg20StdlibReactivity02.url_copy' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStdlib.Pkg20StdlibReactivity02.url_copy

/-- info: 'SvelteStdlib.Pkg20StdlibReactivity02.Cmd.roundB_sound' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteStdlib.Pkg20StdlibReactivity02.Cmd.roundB_sound

/-- info: 'SvelteStdlib.Pkg20StdlibReactivity02.nativeSet_throws' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStdlib.Pkg20StdlibReactivity02.nativeSet_throws

/-- info: 'SvelteStdlib.Pkg20StdlibReactivity02.array_items' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStdlib.Pkg20StdlibReactivity02.array_items

/-- info: 'SvelteStdlib.Pkg20StdlibReactivity02.array_iterates' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStdlib.Pkg20StdlibReactivity02.array_iterates

/-- info: 'SvelteStdlib.Pkg20StdlibReactivity02.set_of_array' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStdlib.Pkg20StdlibReactivity02.set_of_array

/-- info: 'SvelteStdlib.Pkg20StdlibReactivity02.map_prod_of_strings' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStdlib.Pkg20StdlibReactivity02.map_prod_of_strings

/-- info: 'SvelteStdlib.Pkg20StdlibReactivity02.params_creates' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStdlib.Pkg20StdlibReactivity02.params_creates

/-- info: 'SvelteStdlib.Pkg20StdlibReactivity02.params_forms' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteStdlib.Pkg20StdlibReactivity02.params_forms
