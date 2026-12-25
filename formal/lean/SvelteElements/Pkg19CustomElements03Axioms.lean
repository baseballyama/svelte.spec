/-
  Annex D.12 (SvelteElements), package "19-custom-elements-03": axiom audit of the files
  `SvelteElements/Pkg19CustomElements03*.lean`. Each `#guard_msgs` fails the build if a theorem
  depends on anything beyond the standard axioms (`propext`, `Classical.choice`, `Quot.sound`). Every
  theorem of these files is listed here (sec-annex-d-lean-checking).
-/
import SvelteElements.Pkg19CustomElements03Sync
import SvelteElements.Pkg19CustomElements03Conserv
import SvelteElements.Pkg19CustomElements03Examples

/-- info: 'SvelteElements.Pkg19CustomElements03.toLower_toLower' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteElements.Pkg19CustomElements03.toLower_toLower

/-- info: 'SvelteElements.Pkg19CustomElements03.lower_lower' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteElements.Pkg19CustomElements03.lower_lower

/-- info: 'SvelteElements.Pkg19CustomElements03.lowerLaws_lower' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteElements.Pkg19CustomElements03.lowerLaws_lower

/-- info: 'SvelteElements.Pkg19CustomElements03.propsDefinition_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteElements.Pkg19CustomElements03.propsDefinition_eq

/-- info: 'SvelteElements.Pkg19CustomElements03.unlisted_no_type' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteElements.Pkg19CustomElements03.unlisted_no_type

/-- info: 'SvelteElements.Pkg19CustomElements03.listed_inferred' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteElements.Pkg19CustomElements03.listed_inferred

/-- info: 'SvelteElements.Pkg19CustomElements03.observed_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteElements.Pkg19CustomElements03.observed_eq

/-- info: 'SvelteElements.Pkg19CustomElements03.matchesL_iff' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteElements.Pkg19CustomElements03.matchesL_iff

/-- info: 'SvelteElements.Pkg19CustomElements03.propNameL_at' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteElements.Pkg19CustomElements03.propNameL_at

/-- info: 'SvelteElements.Pkg19CustomElements03.propNameL_none' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteElements.Pkg19CustomElements03.propNameL_none

/-- info: 'SvelteElements.Pkg19CustomElements03.propNameL_cases' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteElements.Pkg19CustomElements03.propNameL_cases

/-- info: 'SvelteElements.Pkg19CustomElements03.attrOf_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteElements.Pkg19CustomElements03.attrOf_spec

/-- info: 'SvelteElements.Pkg19CustomElements03.attrOf_of_nodup' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteElements.Pkg19CustomElements03.attrOf_of_nodup

/-- info: 'SvelteElements.Pkg19CustomElements03.written_name' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteElements.Pkg19CustomElements03.written_name

/-- info: 'SvelteElements.Pkg19CustomElements03.own_name_not_observed' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteElements.Pkg19CustomElements03.own_name_not_observed

/-- info: 'SvelteElements.Pkg19CustomElements03.toProp_string' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteElements.Pkg19CustomElements03.toProp_string

/-- info: 'SvelteElements.Pkg19CustomElements03.toProp_number' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteElements.Pkg19CustomElements03.toProp_number

/-- info: 'SvelteElements.Pkg19CustomElements03.toProp_boolean' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteElements.Pkg19CustomElements03.toProp_boolean

/-- info: 'SvelteElements.Pkg19CustomElements03.toProp_json' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteElements.Pkg19CustomElements03.toProp_json

/-- info: 'SvelteElements.Pkg19CustomElements03.coerce_boolean' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteElements.Pkg19CustomElements03.coerce_boolean

/-- info: 'SvelteElements.Pkg19CustomElements03.coerce_other' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteElements.Pkg19CustomElements03.coerce_other

/-- info: 'SvelteElements.Pkg19CustomElements03.getAttr_foldr_frame' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteElements.Pkg19CustomElements03.getAttr_foldr_frame

/-- info: 'SvelteElements.Pkg19CustomElements03.snapshot_undeclared' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteElements.Pkg19CustomElements03.snapshot_undeclared

/-- info: 'SvelteElements.Pkg19CustomElements03.isDeclared_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteElements.Pkg19CustomElements03.isDeclared_iff

/-- info: 'SvelteElements.Pkg19CustomElements03.snapD' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteElements.Pkg19CustomElements03.snapD

/-- info: 'SvelteElements.Pkg19CustomElements03.snapU' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteElements.Pkg19CustomElements03.snapU

/-- info: 'SvelteElements.Pkg19CustomElements03.schedule_frame' does not depend on any axioms -/
#guard_msgs in #print axioms SvelteElements.Pkg19CustomElements03.schedule_frame

/-- info: 'SvelteElements.Pkg19CustomElements03.instGet_some' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteElements.Pkg19CustomElements03.instGet_some

/-- info: 'SvelteElements.Pkg19CustomElements03.writeB_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteElements.Pkg19CustomElements03.writeB_spec

/-- info: 'SvelteElements.Pkg19CustomElements03.attrChanged_ok' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteElements.Pkg19CustomElements03.attrChanged_ok

/-- info: 'SvelteElements.Pkg19CustomElements03.attrChanged_error' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteElements.Pkg19CustomElements03.attrChanged_error

/-- info: 'SvelteElements.Pkg19CustomElements03.attr_unobserved_change' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteElements.Pkg19CustomElements03.attr_unobserved_change

/-- info: 'SvelteElements.Pkg19CustomElements03.attr_sets_prop' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteElements.Pkg19CustomElements03.attr_sets_prop

/-- info: 'SvelteElements.Pkg19CustomElements03.attr_updates' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteElements.Pkg19CustomElements03.attr_updates

/-- info: 'SvelteElements.Pkg19CustomElements03.attr_type_string' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteElements.Pkg19CustomElements03.attr_type_string

/-- info: 'SvelteElements.Pkg19CustomElements03.attr_type_number' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteElements.Pkg19CustomElements03.attr_type_number

/-- info: 'SvelteElements.Pkg19CustomElements03.attr_type_boolean' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteElements.Pkg19CustomElements03.attr_type_boolean

/-- info: 'SvelteElements.Pkg19CustomElements03.attr_type_json' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteElements.Pkg19CustomElements03.attr_type_json

/-- info: 'SvelteElements.Pkg19CustomElements03.own_name_ignored' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteElements.Pkg19CustomElements03.own_name_ignored

/-- info: 'SvelteElements.Pkg19CustomElements03.initialDataL_keeps' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteElements.Pkg19CustomElements03.initialDataL_keeps

/-- info: 'SvelteElements.Pkg19CustomElements03.initialDataL_first' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteElements.Pkg19CustomElements03.initialDataL_first

/-- info: 'SvelteElements.Pkg19CustomElements03.initRecord_spec' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteElements.Pkg19CustomElements03.initRecord_spec

/-- info: 'SvelteElements.Pkg19CustomElements03.getAttr_map_pair' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteElements.Pkg19CustomElements03.getAttr_map_pair

/-- info: 'SvelteElements.Pkg19CustomElements03.cur_mk'' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteElements.Pkg19CustomElements03.cur_mk'

/-- info: 'SvelteElements.Pkg19CustomElements03.shown_mk'' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteElements.Pkg19CustomElements03.shown_mk'

/-- info: 'SvelteElements.Pkg19CustomElements03.createP_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteElements.Pkg19CustomElements03.createP_spec

/-- info: 'SvelteElements.Pkg19CustomElements03.hasProp_read' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteElements.Pkg19CustomElements03.hasProp_read

/-- info: 'SvelteElements.Pkg19CustomElements03.create_has' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteElements.Pkg19CustomElements03.create_has

/-- info: 'SvelteElements.Pkg19CustomElements03.create_stored' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteElements.Pkg19CustomElements03.create_stored

/-- info: 'SvelteElements.Pkg19CustomElements03.create_attribute' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteElements.Pkg19CustomElements03.create_attribute

/-- info: 'SvelteElements.Pkg19CustomElements03.find_of_getAttr' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteElements.Pkg19CustomElements03.find_of_getAttr

/-- info: 'SvelteElements.Pkg19CustomElements03.create_unknown' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteElements.Pkg19CustomElements03.create_unknown

/-- info: 'SvelteElements.Pkg19CustomElements03.create_absent' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteElements.Pkg19CustomElements03.create_absent

/-- info: 'SvelteElements.Pkg19CustomElements03.flush_has' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteElements.Pkg19CustomElements03.flush_has

/-- info: 'SvelteElements.Pkg19CustomElements03.reflectL_data_or' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteElements.Pkg19CustomElements03.reflectL_data_or

/-- info: 'SvelteElements.Pkg19CustomElements03.flush_data' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteElements.Pkg19CustomElements03.flush_data

/-- info: 'SvelteElements.Pkg19CustomElements03.instGet_accV' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteElements.Pkg19CustomElements03.instGet_accV

/-- info: 'SvelteElements.Pkg19CustomElements03.assignProp_props' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteElements.Pkg19CustomElements03.assignProp_props

/-- info: 'SvelteElements.Pkg19CustomElements03.setProp_passes' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteElements.Pkg19CustomElements03.setProp_passes

/-- info: 'SvelteElements.Pkg19CustomElements03.assignP_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteElements.Pkg19CustomElements03.assignP_spec

/-- info: 'SvelteElements.Pkg19CustomElements03.create_bound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteElements.Pkg19CustomElements03.create_bound

/-- info: 'SvelteElements.Pkg19CustomElements03.Life.refl' does not depend on any axioms -/
#guard_msgs in #print axioms SvelteElements.Pkg19CustomElements03.Life.refl

/-- info: 'SvelteElements.Pkg19CustomElements03.Life.trans' does not depend on any axioms -/
#guard_msgs in #print axioms SvelteElements.Pkg19CustomElements03.Life.trans

/-- info: 'SvelteElements.Pkg19CustomElements03.Life.keep' does not depend on any axioms -/
#guard_msgs in #print axioms SvelteElements.Pkg19CustomElements03.Life.keep

/-- info: 'SvelteElements.Pkg19CustomElements03.isSome_setAttr' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteElements.Pkg19CustomElements03.isSome_setAttr

/-- info: 'SvelteElements.Pkg19CustomElements03.life_writeB' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteElements.Pkg19CustomElements03.life_writeB

/-- info: 'SvelteElements.Pkg19CustomElements03.life_flush' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteElements.Pkg19CustomElements03.life_flush

/-- info: 'SvelteElements.Pkg19CustomElements03.life_create' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteElements.Pkg19CustomElements03.life_create

/-- info: 'SvelteElements.Pkg19CustomElements03.life_queue' does not depend on any axioms -/
#guard_msgs in #print axioms SvelteElements.Pkg19CustomElements03.life_queue

/-- info: 'SvelteElements.Pkg19CustomElements03.life_task' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteElements.Pkg19CustomElements03.life_task

/-- info: 'SvelteElements.Pkg19CustomElements03.life_drain' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteElements.Pkg19CustomElements03.life_drain

/-- info: 'SvelteElements.Pkg19CustomElements03.life_attr' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteElements.Pkg19CustomElements03.life_attr

/-- info: 'SvelteElements.Pkg19CustomElements03.life_setProp' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteElements.Pkg19CustomElements03.life_setProp

/-- info: 'SvelteElements.Pkg19CustomElements03.life_step' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteElements.Pkg19CustomElements03.life_step

/-- info: 'SvelteElements.Pkg19CustomElements03.life_run' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteElements.Pkg19CustomElements03.life_run

/-- info: 'SvelteElements.Pkg19CustomElements03.prop_record' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteElements.Pkg19CustomElements03.prop_record

/-- info: 'SvelteElements.Pkg19CustomElements03.boolean_prop_set' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteElements.Pkg19CustomElements03.boolean_prop_set

/-- info: 'SvelteElements.Pkg19CustomElements03.create_rest' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteElements.Pkg19CustomElements03.create_rest

/-- info: 'SvelteElements.Pkg19CustomElements03.settle_create' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteElements.Pkg19CustomElements03.settle_create

/-- info: 'SvelteElements.Pkg19CustomElements03.settle_has' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteElements.Pkg19CustomElements03.settle_has

/-- info: 'SvelteElements.Pkg19CustomElements03.attr_before_connect' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteElements.Pkg19CustomElements03.attr_before_connect

/-- info: 'SvelteElements.Pkg19CustomElements03.connect_attribute' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteElements.Pkg19CustomElements03.connect_attribute

/-- info: 'SvelteElements.Pkg19CustomElements03.prop_before_connect' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteElements.Pkg19CustomElements03.prop_before_connect

/-- info: 'SvelteElements.Pkg19CustomElements03.other_prop_set' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteElements.Pkg19CustomElements03.other_prop_set

/-- info: 'SvelteElements.Pkg19CustomElements03.unlisted_attr' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteElements.Pkg19CustomElements03.unlisted_attr

/-- info: 'SvelteElements.Pkg19CustomElements03.Agree.trans' does not depend on any axioms -/
#guard_msgs in #print axioms SvelteElements.Pkg19CustomElements03.Agree.trans

/-- info: 'SvelteElements.Pkg19CustomElements03.instGet_write' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteElements.Pkg19CustomElements03.instGet_write

/-- info: 'SvelteElements.Pkg19CustomElements03.InSync.congr' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteElements.Pkg19CustomElements03.InSync.congr

/-- info: 'SvelteElements.Pkg19CustomElements03.instGet_ne' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteElements.Pkg19CustomElements03.instGet_ne

/-- info: 'SvelteElements.Pkg19CustomElements03.sync_writeB' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteElements.Pkg19CustomElements03.sync_writeB

/-- info: 'SvelteElements.Pkg19CustomElements03.cur_assignProp_ne' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteElements.Pkg19CustomElements03.cur_assignProp_ne

/-- info: 'SvelteElements.Pkg19CustomElements03.sync_local' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteElements.Pkg19CustomElements03.sync_local

/-- info: 'SvelteElements.Pkg19CustomElements03.sync_flush' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteElements.Pkg19CustomElements03.sync_flush

/-- info: 'SvelteElements.Pkg19CustomElements03.sync_create' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteElements.Pkg19CustomElements03.sync_create

/-- info: 'SvelteElements.Pkg19CustomElements03.sync_task' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteElements.Pkg19CustomElements03.sync_task

/-- info: 'SvelteElements.Pkg19CustomElements03.sync_drain' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteElements.Pkg19CustomElements03.sync_drain

/-- info: 'SvelteElements.Pkg19CustomElements03.sync_flushSync' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteElements.Pkg19CustomElements03.sync_flushSync

/-- info: 'SvelteElements.Pkg19CustomElements03.sync_attr' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteElements.Pkg19CustomElements03.sync_attr

/-- info: 'SvelteElements.Pkg19CustomElements03.sync_setProp' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteElements.Pkg19CustomElements03.sync_setProp

/-- info: 'SvelteElements.Pkg19CustomElements03.sync_assign' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteElements.Pkg19CustomElements03.sync_assign

/-- info: 'SvelteElements.Pkg19CustomElements03.sync_step' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteElements.Pkg19CustomElements03.sync_step

/-- info: 'SvelteElements.Pkg19CustomElements03.sync_run' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteElements.Pkg19CustomElements03.sync_run

/-- info: 'SvelteElements.Pkg19CustomElements03.bound_reads_record' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteElements.Pkg19CustomElements03.bound_reads_record

/-- info: 'SvelteElements.Pkg19CustomElements03.assign_bound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteElements.Pkg19CustomElements03.assign_bound

/-- info: 'SvelteElements.Pkg19CustomElements03.setProp_bound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteElements.Pkg19CustomElements03.setProp_bound

/-- info: 'SvelteElements.Pkg19CustomElements03.boolean_prop_passes' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteElements.Pkg19CustomElements03.boolean_prop_passes

/-- info: 'SvelteElements.Pkg19CustomElements03.other_prop_passes' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteElements.Pkg19CustomElements03.other_prop_passes

/-- info: 'SvelteElements.Pkg19CustomElements03.base_localV' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteElements.Pkg19CustomElements03.base_localV

/-- info: 'SvelteElements.Pkg19CustomElements03.base_inst' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteElements.Pkg19CustomElements03.base_inst

/-- info: 'SvelteElements.Pkg19CustomElements03.base_propName' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteElements.Pkg19CustomElements03.base_propName

/-- info: 'SvelteElements.Pkg19CustomElements03.base_bound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteElements.Pkg19CustomElements03.base_bound

/-- info: 'SvelteElements.Pkg19CustomElements03.base_write' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteElements.Pkg19CustomElements03.base_write

/-- info: 'SvelteElements.Pkg19CustomElements03.base_attrChanged' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteElements.Pkg19CustomElements03.base_attrChanged

/-- info: 'SvelteElements.Pkg19CustomElements03.base_changeAttr' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteElements.Pkg19CustomElements03.base_changeAttr

/-- info: 'SvelteElements.Pkg19CustomElements03.base_flush' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteElements.Pkg19CustomElements03.base_flush

/-- info: 'SvelteElements.Pkg19CustomElements03.base_setProp' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteElements.Pkg19CustomElements03.base_setProp

/-- info: 'SvelteElements.Pkg19CustomElements03.base_assign' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteElements.Pkg19CustomElements03.base_assign

/-- info: 'SvelteElements.Pkg19CustomElements03.base_initialData' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteElements.Pkg19CustomElements03.base_initialData

/-- info: 'SvelteElements.Pkg19CustomElements03.base_create' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteElements.Pkg19CustomElements03.base_create

/-- info: 'SvelteElements.Pkg19CustomElements03.base_drain' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteElements.Pkg19CustomElements03.base_drain

/-- info: 'SvelteElements.Pkg19CustomElements03.base_settle' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteElements.Pkg19CustomElements03.base_settle

/-- info: 'SvelteElements.Pkg19CustomElements03.Examples.boolLaws_toy' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteElements.Pkg19CustomElements03.Examples.boolLaws_toy

/-- info: 'SvelteElements.Pkg19CustomElements03.Examples.definedLaws_toy' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteElements.Pkg19CustomElements03.Examples.definedLaws_toy

/-- info: 'SvelteElements.Pkg19CustomElements03.Examples.safeLaws_toy' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteElements.Pkg19CustomElements03.Examples.safeLaws_toy
