/-
  Annex D.7 (SvelteSSR), work package 12-events-07: the axioms that each theorem of the package depends on.
  The build fails when one depends on another axiom.
-/
import SvelteSSR.Pkg12Events07Examples

namespace SvelteSSR.Pkg12Events07

/-- info: 'SvelteSSR.Pkg12Events07.lowerL_isEmpty' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in #print axioms lowerL_isEmpty

/-- info: 'SvelteSSR.Pkg12Events07.lowerL_decl' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms lowerL_decl

/-- info: 'SvelteSSR.Pkg12Events07.scope_low' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms scope_low

/-- info: 'SvelteSSR.Pkg12Events07.optionVal_low' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms optionVal_low

/-- info: 'SvelteSSR.Pkg12Events07.optionOn_low' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms optionOn_low

/-- info: 'SvelteSSR.Pkg12Events07.snips_low' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in #print axioms snips_low

/-- info: 'SvelteSSR.Pkg12Events07.comps_low' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms comps_low

/-- info: 'SvelteSSR.Pkg12Events07.srv_props' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in #print axioms srv_props

/-- info: 'SvelteSSR.Pkg12Events07.childSel_props' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms childSel_props

/-- info: 'SvelteSSR.Pkg12Events07.thenable_props' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in #print axioms thenable_props

/-- info: 'SvelteSSR.Pkg12Events07.transform_props' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in #print axioms transform_props

/-- info: 'SvelteSSR.Pkg12Events07.noop_props' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in #print axioms noop_props

/-- info: 'SvelteSSR.Pkg12Events07.bNode_low' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms bNode_low

/-- info: 'SvelteSSR.Pkg12Events07.bList_low' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms bList_low

/-- info: 'SvelteSSR.Pkg12Events07.bRender_low' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms bRender_low

/-- info: 'SvelteSSR.Pkg12Events07.bssr_low' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms bssr_low

/-- info: 'SvelteSSR.Pkg12Events07.lowerN_map' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms lowerN_map

/-- info: 'SvelteSSR.Pkg12Events07.lowerL_map' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms lowerL_map

/-- info: 'SvelteSSR.Pkg12Events07.lowerP_map' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms lowerP_map

/-- info: 'SvelteSSR.Pkg12Events07.esrv_map' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms esrv_map

/-- info: 'SvelteSSR.Pkg12Events07.rest_keep' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms rest_keep

/-- info: 'SvelteSSR.Pkg12Events07.rest_event' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms rest_event

/-- info: 'SvelteSSR.Pkg12Events07.rest_append' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms rest_append

/-- info: 'SvelteSSR.Pkg12Events07.staticText_ev' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms staticText_ev

/-- info: 'SvelteSSR.Pkg12Events07.valueAttr_ev' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms valueAttr_ev

/-- info: 'SvelteSSR.Pkg12Events07.isSpread_ev' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms isSpread_ev

/-- info: 'SvelteSSR.Pkg12Events07.steps_ev' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms steps_ev

/-- info: 'SvelteSSR.Pkg12Events07.startTag_ev' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms startTag_ev

/-- info: 'SvelteSSR.Pkg12Events07.startTag_congr' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms startTag_congr

/-- info: 'SvelteSSR.Pkg12Events07.handlerItem_same' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms handlerItem_same

/-- info: 'SvelteSSR.Pkg12Events07.handlers_marks' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms handlers_marks

/-- info: 'SvelteSSR.Pkg12Events07.handlers_items' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms handlers_items

/-- info: 'SvelteSSR.Pkg12Events07.evItem_rest' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms evItem_rest

/-- info: 'SvelteSSR.Pkg12Events07.without_items' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms without_items

/-- info: 'SvelteSSR.Pkg12Events07.server_omitted' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms server_omitted

/-- info: 'SvelteSSR.Pkg12Events07.server_removed' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms server_removed

/-- info: 'SvelteSSR.Pkg12Events07.spreadStep_handler' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms spreadStep_handler

/-- info: 'SvelteSSR.Pkg12Events07.spreadFold_handlers' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms spreadFold_handlers

/-- info: 'SvelteSSR.Pkg12Events07.itemStep_props' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms itemStep_props

/-- info: 'SvelteSSR.Pkg12Events07.steps_props' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms steps_props

/-- info: 'SvelteSSR.Pkg12Events07.spread_server' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms spread_server

/-- info: 'SvelteSSR.Pkg12Events07.spread_server_removed' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms spread_server_removed

/-- info: 'SvelteSSR.Pkg12Events07.replayed_nil' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms replayed_nil

/-- info: 'SvelteSSR.Pkg12Events07.mem_replayed' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms mem_replayed

/-- info: 'SvelteSSR.Pkg12Events07.recs_nil' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms recs_nil

/-- info: 'SvelteSSR.Pkg12Events07.others_tag' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in #print axioms others_tag

/-- info: 'SvelteSSR.Pkg12Events07.others_items' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms others_items

/-- info: 'SvelteSSR.Pkg12Events07.replay_server_others' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms replay_server_others

/-- info: 'SvelteSSR.Pkg12Events07.lower_twice' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms lower_twice

/-- info: 'SvelteSSR.Pkg12Events07.lower_length' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms lower_length

/-- info: 'SvelteSSR.Pkg12Events07.handlerName_lower' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms handlerName_lower

/-- info: 'SvelteSSR.Pkg12Events07.handlerName_key' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms handlerName_key

/-- info: 'SvelteSSR.Pkg12Events07.mem_setEntry' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms mem_setEntry

/-- info: 'SvelteSSR.Pkg12Events07.Added.mem' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Added.mem

/-- info: 'SvelteSSR.Pkg12Events07.spread_names' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms spread_names

/-- info: 'SvelteSSR.Pkg12Events07.item_names' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms item_names

/-- info: 'SvelteSSR.Pkg12Events07.steps_names' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms steps_names

/-- info: 'SvelteSSR.Pkg12Events07.binding_names' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms binding_names

/-- info: 'SvelteSSR.Pkg12Events07.entry_handler' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms entry_handler

/-- info: 'SvelteSSR.Pkg12Events07.handler_onload' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms handler_onload

/-- info: 'SvelteSSR.Pkg12Events07.no_record_entry' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms no_record_entry

/-- info: 'SvelteSSR.Pkg12Events07.recs_names' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms recs_names

/-- info: 'SvelteSSR.Pkg12Events07.steps_recs' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms steps_recs

/-- info: 'SvelteSSR.Pkg12Events07.dataOf_recs' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms dataOf_recs

/-- info: 'SvelteSSR.Pkg12Events07.static_recs' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms static_recs

/-- info: 'SvelteSSR.Pkg12Events07.steps_append_ok' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms steps_append_ok

/-- info: 'SvelteSSR.Pkg12Events07.startTag_recs' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms startTag_recs

/-- info: 'SvelteSSR.Pkg12Events07.mem_lowerL' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms mem_lowerL

/-- info: 'SvelteSSR.Pkg12Events07.image_renders' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms image_renders

/-- info: 'SvelteSSR.Pkg12Events07.element_attrs' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms element_attrs

/-- info: 'SvelteSSR.Pkg12Events07.dynamic_attrs' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms dynamic_attrs

/-- info: 'SvelteSSR.Pkg12Events07.elsL_mono' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms elsL_mono

/-- info: 'SvelteSSR.Pkg12Events07.esrv_origin' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms esrv_origin

/-- info: 'SvelteSSR.Pkg12Events07.not_option' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms not_option

/-- info: 'SvelteSSR.Pkg12Events07.server_element' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms server_element

/-- info: 'SvelteSSR.Pkg12Events07.tagData_names' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms tagData_names

/-- info: 'SvelteSSR.Pkg12Events07.mem_dAttrs' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms mem_dAttrs

/-- info: 'SvelteSSR.Pkg12Events07.server_names' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms server_names

/-- info: 'SvelteSSR.Pkg12Events07.elsL_mono.elsL_mono'' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms elsL_mono.elsL_mono'

/-- info: 'SvelteSSR.Pkg12Events07.mem_upsert_or' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms mem_upsert_or

/-- info: 'SvelteSSR.Pkg12Events07.mem_foldl_upsert' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms mem_foldl_upsert

/-- info: 'SvelteSSR.Pkg12Events07.mem_entries' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms mem_entries

/-- info: 'SvelteSSR.Pkg12Events07.mem_upsert_cases' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms mem_upsert_cases

/-- info: 'SvelteSSR.Pkg12Events07.foldl_upsert_sub' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms foldl_upsert_sub

/-- info: 'SvelteSSR.Pkg12Events07.stat_split' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms stat_split

/-- info: 'SvelteSSR.Pkg12Events07.attributes_differ' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms attributes_differ

/-- info: 'SvelteSSR.Pkg12Events07.Ex.witness_case' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Ex.witness_case

/-- info: 'SvelteSSR.Pkg12Events07.Ex.witness_differ' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Ex.witness_differ

/-- info: 'SvelteSSR.Pkg12Events07.entries_sub' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms entries_sub

/-- info: 'SvelteSSR.Pkg12Events07.lookup_absent' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms lookup_absent

/-- info: 'SvelteSSR.Pkg12Events07.lookup_out' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms lookup_out

/-- info: 'SvelteSSR.Pkg12Events07.shown_plain' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms shown_plain

/-- info: 'SvelteSSR.Pkg12Events07.wants_plain' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms wants_plain

/-- info: 'SvelteSSR.Pkg12Events07.hydrate_client' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms hydrate_client

/-- info: 'SvelteSSR.Pkg12Events07.lowKey_name' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms lowKey_name

/-- info: 'SvelteSSR.Pkg12Events07.no_rec_entry' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms no_rec_entry

/-- info: 'SvelteSSR.Pkg12Events07.removeAttr_absent' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms removeAttr_absent

/-- info: 'SvelteSSR.Pkg12Events07.srvEl_names' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms srvEl_names

/-- info: 'SvelteSSR.Pkg12Events07.recAttrs_removed' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms recAttrs_removed

/-- info: 'SvelteSSR.Pkg12Events07.unrecord_server' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms unrecord_server

/-- info: 'SvelteSSR.Pkg12Events07.hydrated_as_unrecorded' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms hydrated_as_unrecorded

/-- info: 'SvelteSSR.Pkg12Events07.load_plain' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms load_plain

/-- info: 'SvelteSSR.Pkg12Events07.no_recording_attribute' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms no_recording_attribute

/-- info: 'SvelteSSR.Pkg12Events07.attributes_removed' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms attributes_removed

/-- info: 'SvelteSSR.Pkg12Events07.conn_run' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms conn_run

/-- info: 'SvelteSSR.Pkg12Events07.disconnected_from' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms disconnected_from

/-- info: 'SvelteSSR.Pkg12Events07.disconnected_run' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms disconnected_run

/-- info: 'SvelteSSR.Pkg12Events07.before_micro' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms before_micro

/-- info: 'SvelteSSR.Pkg12Events07.replay_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms replay_iff

/-- info: 'SvelteSSR.Pkg12Events07.Ex.host_lawful'' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Ex.host_lawful'

/-- info: 'SvelteSSR.Pkg12Events07.Ex.witness_element' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Ex.witness_element

/-- info: 'SvelteSSR.Pkg12Events07.Ex.witness_hydrate' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Ex.witness_hydrate

end SvelteSSR.Pkg12Events07
