/-
  Annex D.6 (SvelteRender): axiom audit of the modules `Pkg09ControlFlow05*.lean`, in the form of
  sec-annex-d-lean-checking. Each `#guard_msgs` fails the build if a theorem depends on anything
  beyond Lean's standard axioms (`propext`, `Classical.choice`, `Quot.sound`). Every theorem of
  the modules is listed here, in file order.
-/

import SvelteRender.Pkg09ControlFlow05Examples

/-- info: 'SvelteRender.Pkg09ControlFlow05.JIter.Ends.succ' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteRender.Pkg09ControlFlow05.JIter.Ends.succ

/-- info: 'SvelteRender.Pkg09ControlFlow05.mapM_ok' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg09ControlFlow05.mapM_ok

/-- info: 'SvelteRender.Pkg09ControlFlow05.toLength_nat' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg09ControlFlow05.toLength_nat

/-- info: 'SvelteRender.Pkg09ControlFlow05.getV_ok' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg09ControlFlow05.getV_ok

/-- info: 'SvelteRender.Pkg09ControlFlow05.readArrayLike_ok' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg09ControlFlow05.readArrayLike_ok

/-- info: 'SvelteRender.Pkg09ControlFlow05.range_map_get' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg09ControlFlow05.range_map_get

/-- info: 'SvelteRender.Pkg09ControlFlow05.readArrayLike_arr' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg09ControlFlow05.readArrayLike_arr

/-- info: 'SvelteRender.Pkg09ControlFlow05.arrayFrom_length' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg09ControlFlow05.arrayFrom_length

/-- info: 'SvelteRender.Pkg09ControlFlow05.list_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg09ControlFlow05.list_eq

/-- info: 'SvelteRender.Pkg09ControlFlow05.list_mode' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg09ControlFlow05.list_mode

/-- info: 'SvelteRender.Pkg09ControlFlow05.list_array' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg09ControlFlow05.list_array

/-- info: 'SvelteRender.Pkg09ControlFlow05.readArrayLike_proxy' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg09ControlFlow05.readArrayLike_proxy

/-- info: 'SvelteRender.Pkg09ControlFlow05.list_proxy_array' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg09ControlFlow05.list_proxy_array

/-- info: 'SvelteRender.Pkg09ControlFlow05.list_isArray' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg09ControlFlow05.list_isArray

/-- info: 'SvelteRender.Pkg09ControlFlow05.list_nullish' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg09ControlFlow05.list_nullish

/-- info: 'SvelteRender.Pkg09ControlFlow05.collect_ok' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg09ControlFlow05.collect_ok

/-- info: 'SvelteRender.Pkg09ControlFlow05.run_ok' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg09ControlFlow05.run_ok

/-- info: 'SvelteRender.Pkg09ControlFlow05.collect_error' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg09ControlFlow05.collect_error

/-- info: 'SvelteRender.Pkg09ControlFlow05.ofList_run' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg09ControlFlow05.ofList_run

/-- info: 'SvelteRender.Pkg09ControlFlow05.list_iter' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg09ControlFlow05.list_iter

/-- info: 'SvelteRender.Pkg09ControlFlow05.list_iterable' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg09ControlFlow05.list_iterable

/-- info: 'SvelteRender.Pkg09ControlFlow05.list_iterable_throw' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg09ControlFlow05.list_iterable_throw

/-- info: 'SvelteRender.Pkg09ControlFlow05.list_set' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg09ControlFlow05.list_set

/-- info: 'SvelteRender.Pkg09ControlFlow05.list_map' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg09ControlFlow05.list_map

/-- info: 'SvelteRender.Pkg09ControlFlow05.codePoints_encode' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg09ControlFlow05.codePoints_encode

/-- info: 'SvelteRender.Pkg09ControlFlow05.codePoints_units' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg09ControlFlow05.codePoints_units

/-- info: 'SvelteRender.Pkg09ControlFlow05.codePoints_spec' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg09ControlFlow05.codePoints_spec

/-- info: 'SvelteRender.Pkg09ControlFlow05.list_string' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg09ControlFlow05.list_string

/-- info: 'SvelteRender.Pkg09ControlFlow05.list_string_chars' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg09ControlFlow05.list_string_chars

/-- info: 'SvelteRender.Pkg09ControlFlow05.list_noIter' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg09ControlFlow05.list_noIter

/-- info: 'SvelteRender.Pkg09ControlFlow05.list_arrayLike' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg09ControlFlow05.list_arrayLike

/-- info: 'SvelteRender.Pkg09ControlFlow05.list_arrayLike_any' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg09ControlFlow05.list_arrayLike_any

/-- info: 'SvelteRender.Pkg09ControlFlow05.list_other' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg09ControlFlow05.list_other

/-- info: 'SvelteRender.Pkg09ControlFlow05.collection_cases' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteRender.Pkg09ControlFlow05.collection_cases

/-- info: 'SvelteRender.Pkg09ControlFlow05.toBool_false_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg09ControlFlow05.toBool_false_iff

/-- info: 'SvelteRender.Pkg09ControlFlow05.toBool_object' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg09ControlFlow05.toBool_object

/-- info: 'SvelteRender.Pkg09ControlFlow05.truthy_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg09ControlFlow05.truthy_eq

/-- info: 'SvelteRender.Pkg09ControlFlow05.if_truthiness_render' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg09ControlFlow05.if_truthiness_render

/-- info: 'SvelteRender.Pkg09ControlFlow05.if_truthiness_mount' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg09ControlFlow05.if_truthiness_mount

/-- info: 'SvelteRender.Pkg09ControlFlow05.if_truthiness_update' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg09ControlFlow05.if_truthiness_update

/-- info: 'SvelteRender.Pkg09ControlFlow05.sameValueZero_num' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg09ControlFlow05.sameValueZero_num

/-- info: 'SvelteRender.Pkg09ControlFlow05.strictEq_num' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg09ControlFlow05.strictEq_num

/-- info: 'SvelteRender.Pkg09ControlFlow05.strictEq_nonNum' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg09ControlFlow05.strictEq_nonNum

/-- info: 'SvelteRender.Pkg09ControlFlow05.sameValueZero_object' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg09ControlFlow05.sameValueZero_object

/-- info: 'SvelteRender.Pkg09ControlFlow05.hasDup_iff' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg09ControlFlow05.hasDup_iff

/-- info: 'SvelteRender.Pkg09ControlFlow05.mNode_each' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg09ControlFlow05.mNode_each

/-- info: 'SvelteRender.Pkg09ControlFlow05.uNode_each' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg09ControlFlow05.uNode_each

/-- info: 'SvelteRender.Pkg09ControlFlow05.mapM_indexed' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg09ControlFlow05.mapM_indexed

/-- info: 'SvelteRender.Pkg09ControlFlow05.Elements.head' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg09ControlFlow05.Elements.head

/-- info: 'SvelteRender.Pkg09ControlFlow05.mapR_map' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg09ControlFlow05.mapR_map

/-- info: 'SvelteRender.Pkg09ControlFlow05.dup_range' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg09ControlFlow05.dup_range

/-- info: 'SvelteRender.Pkg09ControlFlow05.each_key_duplicate' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg09ControlFlow05.each_key_duplicate

/-- info: 'SvelteRender.Pkg09ControlFlow05.each_unkeyed_no_duplicate' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg09ControlFlow05.each_unkeyed_no_duplicate

/-- info: 'SvelteRender.Pkg09ControlFlow05.unmark_mark' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg09ControlFlow05.unmark_mark

/-- info: 'SvelteRender.Pkg09ControlFlow05.devCtx_key' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg09ControlFlow05.devCtx_key

/-- info: 'SvelteRender.Pkg09ControlFlow05.devCtx_other' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg09ControlFlow05.devCtx_other

/-- info: 'SvelteRender.Pkg09ControlFlow05.each_key_volatile' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg09ControlFlow05.each_key_volatile

/-- info: 'SvelteRender.Pkg09ControlFlow05.each_key_dev' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg09ControlFlow05.each_key_dev

/-- info: 'SvelteRender.Pkg09ControlFlow05.shapeName_iff' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteRender.Pkg09ControlFlow05.shapeName_iff

/-- info: 'SvelteRender.Pkg09ControlFlow05.isKeyed_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg09ControlFlow05.isKeyed_iff

/-- info: 'SvelteRender.Pkg09ControlFlow05.prepKey_isSome' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg09ControlFlow05.prepKey_isSome

/-- info: 'SvelteRender.Pkg09ControlFlow05.stBind' does not depend on any axioms -/
#guard_msgs in #print axioms SvelteRender.Pkg09ControlFlow05.stBind

/-- info: 'SvelteRender.Pkg09ControlFlow05.lower_each' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg09ControlFlow05.lower_each

/-- info: 'SvelteRender.Pkg09ControlFlow05.unkeyed_lower' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg09ControlFlow05.unkeyed_lower

/-- info: 'SvelteRender.Pkg09ControlFlow05.lookupKey_numbered' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg09ControlFlow05.lookupKey_numbered

/-- info: 'SvelteRender.Pkg09ControlFlow05.mapR_congr' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg09ControlFlow05.mapR_congr

/-- info: 'SvelteRender.Pkg09ControlFlow05.indexed_mem' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg09ControlFlow05.indexed_mem

/-- info: 'SvelteRender.Pkg09ControlFlow05.index_key_unkeyed' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg09ControlFlow05.index_key_unkeyed

/-- info: 'SvelteRender.Pkg09ControlFlow05.index_sameValueZero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg09ControlFlow05.index_sameValueZero

/-- info: 'SvelteRender.Pkg09ControlFlow05.Examples.eval_xs' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg09ControlFlow05.Examples.eval_xs

/-- info: 'SvelteRender.Pkg09ControlFlow05.Examples.elements_ok' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg09ControlFlow05.Examples.elements_ok

/-- info: 'SvelteRender.Pkg09ControlFlow05.Examples.key_x' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg09ControlFlow05.Examples.key_x

/-- info: 'SvelteRender.Pkg09ControlFlow05.Examples.key_x_twice' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg09ControlFlow05.Examples.key_x_twice

/-- info: 'SvelteRender.Pkg09ControlFlow05.Examples.nan_nan_duplicate' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg09ControlFlow05.Examples.nan_nan_duplicate

/-- info: 'SvelteRender.Pkg09ControlFlow05.Examples.nan_volatile' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg09ControlFlow05.Examples.nan_volatile

/-- info: 'SvelteRender.Pkg09ControlFlow05.Examples.object_volatile' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg09ControlFlow05.Examples.object_volatile

/-- info: 'SvelteRender.Pkg09ControlFlow05.Examples.tick_volatile' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg09ControlFlow05.Examples.tick_volatile

/-- info: 'SvelteRender.Pkg09ControlFlow05.Examples.key_index' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg09ControlFlow05.Examples.key_index

/-- info: 'SvelteRender.Pkg09ControlFlow05.readArrayLike_arrOwn' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg09ControlFlow05.readArrayLike_arrOwn

/-- info: 'SvelteRender.Pkg09ControlFlow05.list_array_own' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg09ControlFlow05.list_array_own

/-- info: 'SvelteRender.Pkg09ControlFlow05.list_arrayLike_throw' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg09ControlFlow05.list_arrayLike_throw

/-- info: 'SvelteRender.Pkg09ControlFlow05.shapeName_mono' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg09ControlFlow05.shapeName_mono

/-- info: 'SvelteRender.Pkg09ControlFlow05.IsRef.unique' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteRender.Pkg09ControlFlow05.IsRef.unique

/-- info: 'SvelteRender.Pkg09ControlFlow05.isKeyed_ref' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteRender.Pkg09ControlFlow05.isKeyed_ref
