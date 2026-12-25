/-
  Annex D.1, package 15-components-04 (sec-annex-d-lean-pkg-15-components-04): axiom audit of the theorems of
  `Pkg15Components04*.lean`. Each `#guard_msgs` fails the build if a theorem depends on anything beyond
  Lean's standard axioms (`propext`, `Classical.choice`, `Quot.sound`), for example `sorryAx`. The checks
  of `Pkg15Components04Examples.lean` are imported so that they are built.
-/
import SvelteReactivity.Pkg15Components04Examples

/-- info: 'SvelteReactivity.Pkg15Components04.Prg.bind_ret_right' depends on axioms: [Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg15Components04.Prg.bind_ret_right

/-- info: 'SvelteReactivity.Pkg15Components04.Prg.bind_assoc' depends on axioms: [Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg15Components04.Prg.bind_assoc

/-- info: 'SvelteReactivity.Pkg15Components04.M_pure_bind' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg15Components04.M_pure_bind

/-- info: 'SvelteReactivity.Pkg15Components04.M_bind_pure' depends on axioms: [Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg15Components04.M_bind_pure

/-- info: 'SvelteReactivity.Pkg15Components04.M_bind_assoc' depends on axioms: [Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg15Components04.M_bind_assoc

/-- info: 'SvelteReactivity.Pkg15Components04.To.pure_iff' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg15Components04.To.pure_iff

/-- info: 'SvelteReactivity.Pkg15Components04.To.bind_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg15Components04.To.bind_iff

/-- info: 'SvelteReactivity.Pkg15Components04.To.unique' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg15Components04.To.unique

/-- info: 'SvelteReactivity.Pkg15Components04.Lacks.append' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg15Components04.Lacks.append

/-- info: 'SvelteReactivity.Pkg15Components04.getR_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg15Components04.getR_iff

/-- info: 'SvelteReactivity.Pkg15Components04.get_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg15Components04.get_iff

/-- info: 'SvelteReactivity.Pkg15Components04.prop_some' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg15Components04.prop_some

/-- info: 'SvelteReactivity.Pkg15Components04.prop_none' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg15Components04.prop_none

/-- info: 'SvelteReactivity.Pkg15Components04.spread_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg15Components04.spread_iff

/-- info: 'SvelteReactivity.Pkg15Components04.nullish_notObject' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg15Components04.nullish_notObject

/-- info: 'SvelteReactivity.Pkg15Components04.spread_nullish' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg15Components04.spread_nullish

/-- info: 'SvelteReactivity.Pkg15Components04.own_property' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg15Components04.own_property

/-- info: 'SvelteReactivity.Pkg15Components04.absent_property' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg15Components04.absent_property

/-- info: 'SvelteReactivity.Pkg15Components04.proxifyO_ret' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg15Components04.proxifyO_ret

/-- info: 'SvelteReactivity.Pkg15Components04.initial_ret' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg15Components04.initial_ret

/-- info: 'SvelteReactivity.Pkg15Components04.phas_value' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg15Components04.phas_value

/-- info: 'SvelteReactivity.Pkg15Components04.addNew_append' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg15Components04.addNew_append

/-- info: 'SvelteReactivity.Pkg15Components04.addNew_prefix' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg15Components04.addNew_prefix

/-- info: 'SvelteReactivity.Pkg15Components04.addNew_mem' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg15Components04.addNew_mem

/-- info: 'SvelteReactivity.Pkg15Components04.addNew_nodup' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg15Components04.addNew_nodup

/-- info: 'SvelteReactivity.Pkg15Components04.addNew_firstOcc' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg15Components04.addNew_firstOcc

/-- info: 'SvelteReactivity.Pkg15Components04.FirstOcc.unique' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg15Components04.FirstOcc.unique

/-- info: 'SvelteReactivity.Pkg15Components04.keysAll_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg15Components04.keysAll_iff

/-- info: 'SvelteReactivity.Pkg15Components04.keys_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg15Components04.keys_iff

/-- info: 'SvelteReactivity.Pkg15Components04.nameOf_keyOf' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg15Components04.nameOf_keyOf

/-- info: 'SvelteReactivity.Pkg15Components04.keyOf_injective' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg15Components04.keyOf_injective

/-- info: 'SvelteReactivity.Pkg15Components04.keyOf_isStr' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg15Components04.keyOf_isStr

/-- info: 'SvelteReactivity.Pkg15Components04.keyOf_ne_sym' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg15Components04.keyOf_ne_sym

/-- info: 'SvelteReactivity.Pkg15Components04.itemEntries_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg15Components04.itemEntries_eq

/-- info: 'SvelteReactivity.Pkg15Components04.create_evaluates_only' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg15Components04.create_evaluates_only

/-- info: 'SvelteReactivity.Pkg15Components04.create_nothing' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg15Components04.create_nothing

/-- info: 'SvelteReactivity.Pkg15Components04.assemble_append' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg15Components04.assemble_append

/-- info: 'SvelteReactivity.Pkg15Components04.assemble_other' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg15Components04.assemble_other

/-- info: 'SvelteReactivity.Pkg15Components04.binds_other' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg15Components04.binds_other

/-- info: 'SvelteReactivity.Pkg15Components04.getR_skip' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg15Components04.getR_skip

/-- info: 'SvelteReactivity.Pkg15Components04.propsGet_last' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg15Components04.propsGet_last

/-- info: 'SvelteReactivity.Pkg15Components04.attribute_prop' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg15Components04.attribute_prop

/-- info: 'SvelteReactivity.Pkg15Components04.runAll_mem' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg15Components04.runAll_mem

/-- info: 'SvelteReactivity.Pkg15Components04.onceOps_append' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg15Components04.onceOps_append

/-- info: 'SvelteReactivity.Pkg15Components04.attribute_prop_once' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg15Components04.attribute_prop_once

/-- info: 'SvelteReactivity.Pkg15Components04.attribute_key' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg15Components04.attribute_key

/-- info: 'SvelteReactivity.Pkg15Components04.attr_boolean' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg15Components04.attr_boolean

/-- info: 'SvelteReactivity.Pkg15Components04.attr_expression' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg15Components04.attr_expression

/-- info: 'SvelteReactivity.Pkg15Components04.concat_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg15Components04.concat_iff

/-- info: 'SvelteReactivity.Pkg15Components04.attr_concat' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg15Components04.attr_concat

/-- info: 'SvelteReactivity.Pkg15Components04.attr_text' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg15Components04.attr_text

/-- info: 'SvelteReactivity.Pkg15Components04.unquote_create' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg15Components04.unquote_create

/-- info: 'SvelteReactivity.Pkg15Components04.unquote_instance' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg15Components04.unquote_instance

/-- info: 'SvelteReactivity.Pkg15Components04.custom_not_passed' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg15Components04.custom_not_passed

/-- info: 'SvelteReactivity.Pkg15Components04.assemble_custom' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg15Components04.assemble_custom

/-- info: 'SvelteReactivity.Pkg15Components04.propsHas_other' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg15Components04.propsHas_other

/-- info: 'SvelteReactivity.Pkg15Components04.custom_key' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg15Components04.custom_key

/-- info: 'SvelteReactivity.Pkg15Components04.custom_declared' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg15Components04.custom_declared

/-- info: 'SvelteReactivity.Pkg15Components04.customAttrs_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg15Components04.customAttrs_eq

/-- info: 'SvelteReactivity.Pkg15Components04.isCustom_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg15Components04.isCustom_iff

/-- info: 'SvelteReactivity.Pkg15Components04.getR_drop' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg15Components04.getR_drop

/-- info: 'SvelteReactivity.Pkg15Components04.setR_drop' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg15Components04.setR_drop

/-- info: 'SvelteReactivity.Pkg15Components04.bind_export' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg15Components04.bind_export

/-- info: 'SvelteReactivity.Pkg15Components04.bind_export_passed' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg15Components04.bind_export_passed

/-- info: 'SvelteReactivity.Pkg15Components04.Away.nil' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg15Components04.Away.nil

/-- info: 'SvelteReactivity.Pkg15Components04.Away.append' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg15Components04.Away.append

/-- info: 'SvelteReactivity.Pkg15Components04.Ext.refl' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg15Components04.Ext.refl

/-- info: 'SvelteReactivity.Pkg15Components04.Ext.same' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg15Components04.Ext.same

/-- info: 'SvelteReactivity.Pkg15Components04.Ext.trans' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg15Components04.Ext.trans

/-- info: 'SvelteReactivity.Pkg15Components04.Ext.foldl' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg15Components04.Ext.foldl

/-- info: 'SvelteReactivity.Pkg15Components04.Up.child' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg15Components04.Up.child

/-- info: 'SvelteReactivity.Pkg15Components04.runTeardown_ext' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg15Components04.runTeardown_ext

/-- info: 'SvelteReactivity.Pkg15Components04.destroyTail_ext' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg15Components04.destroyTail_ext

/-- info: 'SvelteReactivity.Pkg15Components04.destroy_ext' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg15Components04.destroy_ext

/-- info: 'SvelteReactivity.Pkg15Components04.destroyKids_ext' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg15Components04.destroyKids_ext

/-- info: 'SvelteReactivity.Pkg15Components04.boundaryUp_ext' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg15Components04.boundaryUp_ext

/-- info: 'SvelteReactivity.Pkg15Components04.invokeBoundary_ext' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg15Components04.invokeBoundary_ext

/-- info: 'SvelteReactivity.Pkg15Components04.handleError_ext' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg15Components04.handleError_ext

/-- info: 'SvelteReactivity.Pkg15Components04.runBody_ext' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg15Components04.runBody_ext

/-- info: 'SvelteReactivity.Pkg15Components04.runEffect_ext' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg15Components04.runEffect_ext

/-- info: 'SvelteReactivity.Pkg15Components04.Kept.of_fr' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg15Components04.Kept.of_fr

/-- info: 'SvelteReactivity.Pkg15Components04.Kept.congr' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg15Components04.Kept.congr

/-- info: 'SvelteReactivity.Pkg15Components04.Kept.not_dirty' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg15Components04.Kept.not_dirty

/-- info: 'SvelteReactivity.Pkg15Components04.visit_stays' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg15Components04.visit_stays

/-- info: 'SvelteReactivity.Pkg15Components04.visits_stay' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg15Components04.visits_stay

/-- info: 'SvelteReactivity.Pkg15Components04.step_stays' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg15Components04.step_stays

/-- info: 'SvelteReactivity.Pkg15Components04.flushLoop_stays' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg15Components04.flushLoop_stays

/-- info: 'SvelteReactivity.Pkg15Components04.flush_kept' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg15Components04.flush_kept

/-- info: 'SvelteReactivity.Pkg15Components04.topRun_stays' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg15Components04.topRun_stays

/-- info: 'SvelteReactivity.Pkg15Components04.topRun_kept' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg15Components04.topRun_kept

/-- info: 'SvelteReactivity.Pkg15Components04.untracked_no_deps' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg15Components04.untracked_no_deps

/-- info: 'SvelteReactivity.Pkg15Components04.kept_reachable' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg15Components04.kept_reachable

/-- info: 'SvelteReactivity.Pkg15Components04.reads_bind' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg15Components04.reads_bind

/-- info: 'SvelteReactivity.Pkg15Components04.reads_bind_left' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg15Components04.reads_bind_left

/-- info: 'SvelteReactivity.Pkg15Components04.reads_are_deps' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg15Components04.reads_are_deps

/-- info: 'SvelteReactivity.Pkg15Components04.getR_reads' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg15Components04.getR_reads

/-- info: 'SvelteReactivity.Pkg15Components04.get_tracks' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg15Components04.get_tracks

/-- info: 'SvelteReactivity.Pkg15Components04.spread_tracks' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg15Components04.spread_tracks

/-- info: 'SvelteReactivity.Pkg15Components04.srcOf_append_new' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg15Components04.srcOf_append_new

/-- info: 'SvelteReactivity.Pkg15Components04.proxifyO_prx' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg15Components04.proxifyO_prx

/-- info: 'SvelteReactivity.Pkg15Components04.newKey_tracks' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg15Components04.newKey_tracks

/-- info: 'SvelteReactivity.Pkg15Components04.phas_tracks' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg15Components04.phas_tracks

/-- info: 'SvelteReactivity.Pkg15Components04.pget_tracks' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg15Components04.pget_tracks

/-- info: 'SvelteReactivity.Pkg15Components04.keys_tracks' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg15Components04.keys_tracks

/-- info: 'SvelteReactivity.Pkg15Components04.keysAll_tracks' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg15Components04.keysAll_tracks

/-- info: 'SvelteReactivity.Pkg15Components04.untracked_property' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg15Components04.untracked_property

/-- info: 'SvelteReactivity.Pkg15Components04.bind_changes' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg15Components04.bind_changes

/-- info: 'SvelteReactivity.Pkg15Components04.bind_ok' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg15Components04.bind_ok

/-- info: 'SvelteReactivity.Pkg15Components04.setS_changes' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg15Components04.setS_changes

/-- info: 'SvelteReactivity.Pkg15Components04.proxify_then' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg15Components04.proxify_then

/-- info: 'SvelteReactivity.Pkg15Components04.pset_reads' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg15Components04.pset_reads

/-- info: 'SvelteReactivity.Pkg15Components04.pdelete_reads' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg15Components04.pdelete_reads

/-- info: 'SvelteReactivity.Pkg15Components04.peek_changes' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg15Components04.peek_changes

/-- info: 'SvelteReactivity.Pkg15Components04.set_then' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg15Components04.set_then

/-- info: 'SvelteReactivity.Pkg15Components04.padd_version' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg15Components04.padd_version

/-- info: 'SvelteReactivity.Pkg15Components04.setVar_reads' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg15Components04.setVar_reads

/-- info: 'SvelteReactivity.Pkg15Components04.setVar_tracks' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg15Components04.setVar_tracks

/-- info: 'SvelteReactivity.Pkg15Components04.update_reaches' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg15Components04.update_reaches

/-- info: 'SvelteReactivity.Pkg15Components04.attribute_live' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg15Components04.attribute_live

/-- info: 'SvelteReactivity.Pkg15Components04.spread_live' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg15Components04.spread_live

/-- info: 'SvelteReactivity.Pkg15Components04.keys_live' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg15Components04.keys_live

/-- info: 'SvelteReactivity.Pkg15Components04.mount_given' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg15Components04.mount_given

/-- info: 'SvelteReactivity.Pkg15Components04.mount_empty' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg15Components04.mount_empty

/-- info: 'SvelteReactivity.Pkg15Components04.mount_live' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg15Components04.mount_live

/-- info: 'SvelteReactivity.Pkg15Components04.quiet_phas' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg15Components04.quiet_phas

/-- info: 'SvelteReactivity.Pkg15Components04.quiet_vHas' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg15Components04.quiet_vHas

/-- info: 'SvelteReactivity.Pkg15Components04.quiet_pgop' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg15Components04.quiet_pgop

/-- info: 'SvelteReactivity.Pkg15Components04.quiet_vGop' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg15Components04.quiet_vGop

/-- info: 'SvelteReactivity.Pkg15Components04.quiet_lookup' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg15Components04.quiet_lookup

/-- info: 'SvelteReactivity.Pkg15Components04.quiet_getR' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg15Components04.quiet_getR

/-- info: 'SvelteReactivity.Pkg15Components04.quiet_setR' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg15Components04.quiet_setR

/-- info: 'SvelteReactivity.Pkg15Components04.quiet_concat' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg15Components04.quiet_concat

/-- info: 'SvelteReactivity.Pkg15Components04.quiet_attrVal' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg15Components04.quiet_attrVal

/-- info: 'SvelteReactivity.Pkg15Components04.quiet_runAll' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg15Components04.quiet_runAll

/-- info: 'SvelteReactivity.Pkg15Components04.quiet_onceOps' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg15Components04.quiet_onceOps

/-- info: 'SvelteReactivity.Pkg15Components04.quiets_assemble' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg15Components04.quiets_assemble

/-- info: 'SvelteReactivity.Pkg15Components04.quiet_instantiate' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg15Components04.quiet_instantiate

/-- info: 'SvelteReactivity.Pkg15Components04.instance_no_deps' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg15Components04.instance_no_deps

/-- info: 'SvelteReactivity.Pkg15Components04.Examples.gives' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg15Components04.Examples.gives

/-- info: 'SvelteReactivity.Pkg15Components04.Examples.not_once' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg15Components04.Examples.not_once

/-- info: 'SvelteReactivity.Pkg15Components04.Examples.once' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg15Components04.Examples.once

/-- info: 'SvelteReactivity.Pkg15Components04.Examples.gives_needs_last' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg15Components04.Examples.gives_needs_last

/-- info: 'SvelteReactivity.Pkg15Components04.Examples.concat_form' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg15Components04.Examples.concat_form

/-- info: 'SvelteReactivity.Pkg15Components04.Examples.unquoted' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg15Components04.Examples.unquoted

/-- info: 'SvelteReactivity.Pkg15Components04.Examples.custom_names' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg15Components04.Examples.custom_names

/-- info: 'SvelteReactivity.Pkg15Components04.Examples.keys_differ' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg15Components04.Examples.keys_differ

/-- info: 'SvelteReactivity.Pkg15Components04.Examples.not_declared' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg15Components04.Examples.not_declared

/-- info: 'SvelteReactivity.Pkg15Components04.Examples.created' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg15Components04.Examples.created

/-- info: 'SvelteReactivity.Pkg15Components04.Examples.acyclic' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg15Components04.Examples.acyclic

/-- info: 'SvelteReactivity.Pkg15Components04.Examples.up' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg15Components04.Examples.up

/-- info: 'SvelteReactivity.Pkg15Components04.Examples.start_reachable' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg15Components04.Examples.start_reachable

/-- info: 'SvelteReactivity.Pkg15Components04.Examples.new_value' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg15Components04.Examples.new_value

/-- info: 'SvelteReactivity.Pkg15Components04.Examples.trackable' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg15Components04.Examples.trackable

/-- info: 'SvelteReactivity.Pkg15Components04.Examples.laws' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg15Components04.Examples.laws

/-- info: 'SvelteReactivity.Pkg15Components04.Examples.env_quiet' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg15Components04.Examples.env_quiet

/-- info: 'SvelteReactivity.Pkg15Components04.Examples.host_quiet' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg15Components04.Examples.host_quiet

/-- info: 'SvelteReactivity.Pkg15Components04.Examples.child_quiet' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg15Components04.Examples.child_quiet

/-- info: 'SvelteReactivity.Pkg15Components04.defer_made' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg15Components04.defer_made

/-- info: 'SvelteReactivity.Pkg15Components04.itemEntry_made' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg15Components04.itemEntry_made

/-- info: 'SvelteReactivity.Pkg15Components04.itemEntries_made' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg15Components04.itemEntries_made

/-- info: 'SvelteReactivity.Pkg15Components04.created_layers' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg15Components04.created_layers

/-- info: 'SvelteReactivity.Pkg15Components04.MadeAll.split' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg15Components04.MadeAll.split

/-- info: 'SvelteReactivity.Pkg15Components04.element_split' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg15Components04.element_split

/-- info: 'SvelteReactivity.Pkg15Components04.spread_layer' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg15Components04.spread_layer

/-- info: 'SvelteReactivity.Pkg15Components04.prop_key' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg15Components04.prop_key

/-- info: 'SvelteReactivity.Pkg15Components04.bind_export_key' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg15Components04.bind_export_key

/-- info: 'SvelteReactivity.Pkg15Components04.own_keys' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg15Components04.own_keys

/-- info: 'SvelteReactivity.Pkg15Components04.spread_own_keys' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg15Components04.spread_own_keys

/-- info: 'SvelteReactivity.Pkg15Components04.ext_keys' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg15Components04.ext_keys

/-- info: 'SvelteReactivity.Pkg15Components04.propOf_isSome' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg15Components04.propOf_isSome

/-- info: 'SvelteReactivity.Pkg15Components04.ord_keys' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg15Components04.ord_keys

/-- info: 'SvelteReactivity.Pkg15Components04.attribute_state_live' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg15Components04.attribute_state_live

/-- info: 'SvelteReactivity.Pkg15Components04.spread_state_layer' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg15Components04.spread_state_layer

/-- info: 'SvelteReactivity.Pkg15Components04.bump_changes' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg15Components04.bump_changes

/-- info: 'SvelteReactivity.Pkg15Components04.proxify_objs' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg15Components04.proxify_objs

/-- info: 'SvelteReactivity.Pkg15Components04.createProp_to' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg15Components04.createProp_to

/-- info: 'SvelteReactivity.Pkg15Components04.padd_key_version' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg15Components04.padd_key_version

/-- info: 'SvelteReactivity.Pkg15Components04.pdelete_version' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg15Components04.pdelete_version

/-- info: 'SvelteReactivity.Pkg15Components04.mount_keys_live' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg15Components04.mount_keys_live

/-- info: 'SvelteReactivity.Pkg15Components04.Examples.once_ev' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg15Components04.Examples.once_ev

/-- info: 'SvelteReactivity.Pkg15Components04.Examples.once_concat' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg15Components04.Examples.once_concat

/-- info: 'SvelteReactivity.Pkg15Components04.Examples.once_sound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg15Components04.Examples.once_sound

/-- info: 'SvelteReactivity.Pkg15Components04.Examples.once_unsound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg15Components04.Examples.once_unsound

/-- info: 'SvelteReactivity.Pkg15Components04.Examples.reads_state' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg15Components04.Examples.reads_state

/-- info: 'SvelteReactivity.Pkg15Components04.Examples.version_equals' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg15Components04.Examples.version_equals

/-- info: 'SvelteReactivity.Pkg15Components04.Examples.add_unread' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg15Components04.Examples.add_unread

/-- info: 'SvelteReactivity.Pkg15Components04.Examples.literal' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteReactivity.Pkg15Components04.Examples.literal
