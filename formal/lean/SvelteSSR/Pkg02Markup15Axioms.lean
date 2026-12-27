/-
  Annex D.7 (SvelteSSR), work package 02-markup-15: the axioms that each theorem of the package depends on. The build
  fails when one depends on another axiom.
-/
import SvelteSSR.Pkg02Markup15Examples

namespace SvelteSSR.Pkg02Markup15

/-- info: 'SvelteSSR.Pkg02Markup15.txt_append' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms txt_append

/-- info: 'SvelteSSR.Pkg02Markup15.nodeAttrs_ok' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms nodeAttrs_ok

/-- info: 'SvelteSSR.Pkg02Markup15.txt_one' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms txt_one

/-- info: 'SvelteSSR.Pkg02Markup15.ser_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms ser_spec

/-- info: 'SvelteSSR.Pkg02Markup15.put_ok' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms put_ok

/-- info: 'SvelteSSR.Pkg02Markup15.given_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms given_iff

/-- info: 'SvelteSSR.Pkg02Markup15.Pairs.split' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in #print axioms Pairs.split

/-- info: 'SvelteSSR.Pkg02Markup15.emitP_pieces' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms emitP_pieces

/-- info: 'SvelteSSR.Pkg02Markup15.tagAttrs_plain' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms tagAttrs_plain

/-- info: 'SvelteSSR.Pkg02Markup15.piece' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms piece

/-- info: 'SvelteSSR.Pkg02Markup15.serialize' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms serialize

/-- info: 'SvelteSSR.Pkg02Markup15.ser_boolean' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms ser_boolean

/-- info: 'SvelteSSR.Pkg02Markup15.boolName_facts' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in #print axioms boolName_facts

/-- info: 'SvelteSSR.Pkg02Markup15.lower_defaultValue' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms lower_defaultValue

/-- info: 'SvelteSSR.Pkg02Markup15.lower_defaultChecked' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms lower_defaultChecked

/-- info: 'SvelteSSR.Pkg02Markup15.dflt_none_of_boolean' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms dflt_none_of_boolean

/-- info: 'SvelteSSR.Pkg02Markup15.boolean_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms boolean_iff

/-- info: 'SvelteSSR.Pkg02Markup15.boolean_static' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms boolean_static

/-- info: 'SvelteSSR.Pkg02Markup15.boolean_custom' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms boolean_custom

/-- info: 'SvelteSSR.Pkg02Markup15.boolean_client' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms boolean_client

/-- info: 'SvelteSSR.Pkg02Markup15.badChar_iff' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms badChar_iff

/-- info: 'SvelteSSR.Pkg02Markup15.badKey_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms badKey_iff

/-- info: 'SvelteSSR.Pkg02Markup15.givenM_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms givenM_iff

/-- info: 'SvelteSSR.Pkg02Markup15.emitM_pieces' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms emitM_pieces

/-- info: 'SvelteSSR.Pkg02Markup15.merged_append' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms merged_append

/-- info: 'SvelteSSR.Pkg02Markup15.merged_keys' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms merged_keys

/-- info: 'SvelteSSR.Pkg02Markup15.merged_nodup' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms merged_nodup

/-- info: 'SvelteSSR.Pkg02Markup15.mem_merged' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms mem_merged

/-- info: 'SvelteSSR.Pkg02Markup15.tagAttrs_spread' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms tagAttrs_spread

/-- info: 'SvelteSSR.Pkg02Markup15.spread_text' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms spread_text

/-- info: 'SvelteSSR.Pkg02Markup15.put_mem' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms put_mem

/-- info: 'SvelteSSR.Pkg02Markup15.emitM_names' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms emitM_names

/-- info: 'SvelteSSR.Pkg02Markup15.spread_keys' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms spread_keys

/-- info: 'SvelteSSR.Pkg02Markup15.spread_piece' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms spread_piece

/-- info: 'SvelteSSR.Pkg02Markup15.boolean_spread' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms boolean_spread

/-- info: 'SvelteSSR.Pkg02Markup15.event_not' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms event_not

/-- info: 'SvelteSSR.Pkg02Markup15.default_value' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms default_value

/-- info: 'SvelteSSR.Pkg02Markup15.default_other' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms default_other

/-- info: 'SvelteSSR.Pkg02Markup15.default_value_spread' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms default_value_spread

/-- info: 'SvelteSSR.Pkg02Markup15.out_append' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms out_append

/-- info: 'SvelteSSR.Pkg02Markup15.output_split' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms output_split

/-- info: 'SvelteSSR.Pkg02Markup15.text_server' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms text_server

/-- info: 'SvelteSSR.Pkg02Markup15.element_server' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms element_server

/-- info: 'SvelteSSR.Pkg02Markup15.isTag_name' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms isTag_name

/-- info: 'SvelteSSR.Pkg02Markup15.isTag_ne' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms isTag_ne

/-- info: 'SvelteSSR.Pkg02Markup15.noscript_server' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms noscript_server

/-- info: 'SvelteSSR.Pkg02Markup15.raw_server' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms raw_server

/-- info: 'SvelteSSR.Pkg02Markup15.low_eq' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms low_eq

/-- info: 'SvelteSSR.Pkg02Markup15.lower_low' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms lower_low

/-- info: 'SvelteSSR.Pkg02Markup15.tagName_cased' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms tagName_cased

/-- info: 'SvelteSSR.Pkg02Markup15.srvName_cased' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms srvName_cased

/-- info: 'SvelteSSR.Pkg02Markup15.ser_name' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms ser_name

/-- info: 'SvelteSSR.Pkg02Markup15.ns_case' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms ns_case

/-- info: 'SvelteSSR.Pkg02Markup15.ns_case_spread' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms ns_case_spread

/-- info: 'SvelteSSR.Pkg02Markup15.hydL_cons' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms hydL_cons

/-- info: 'SvelteSSR.Pkg02Markup15.hydL_text' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms hydL_text

/-- info: 'SvelteSSR.Pkg02Markup15.fine_up' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in #print axioms fine_up

/-- info: 'SvelteSSR.Pkg02Markup15.fine_bind' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in #print axioms fine_bind

/-- info: 'SvelteSSR.Pkg02Markup15.loadL_append' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms loadL_append

/-- info: 'SvelteSSR.Pkg02Markup15.load_blk' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms load_blk

/-- info: 'SvelteSSR.Pkg02Markup15.noText_after' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms noText_after

/-- info: 'SvelteSSR.Pkg02Markup15.closeB_ok' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms closeB_ok

/-- info: 'SvelteSSR.Pkg02Markup15.rawOf_load' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms rawOf_load

/-- info: 'SvelteSSR.Pkg02Markup15.hyd_fine' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms hyd_fine

/-- info: 'SvelteSSR.Pkg02Markup15.hydN_fine' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms hydN_fine

/-- info: 'SvelteSSR.Pkg02Markup15.noscript_step' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms noscript_step

/-- info: 'SvelteSSR.Pkg02Markup15.hydL_append' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms hydL_append

/-- info: 'SvelteSSR.Pkg02Markup15.noscript_hydrate' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms noscript_hydrate

/-- info: 'SvelteSSR.Pkg02Markup15.hostLaws' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in #print axioms hostLaws

/-- info: 'SvelteSSR.Pkg02Markup15.born_sane' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms born_sane

/-- info: 'SvelteSSR.Pkg02Markup15.applyV_sane' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms applyV_sane

/-- info: 'SvelteSSR.Pkg02Markup15.applyL_sane' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms applyL_sane

/-- info: 'SvelteSSR.Pkg02Markup15.hydN_el' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms hydN_el

/-- info: 'SvelteSSR.Pkg02Markup15.controls_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms controls_iff

/-- info: 'SvelteSSR.Pkg02Markup15.hasDefault_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms hasDefault_iff

/-- info: 'SvelteSSR.Pkg02Markup15.input_defaults' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms input_defaults

/-- info: 'SvelteSSR.Pkg02Markup15.input_keeps' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms input_keeps

/-- info: 'SvelteSSR.Pkg02Markup15.textarea_text' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms textarea_text

/-- info: 'SvelteSSR.Pkg02Markup15.codesL_append' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms codesL_append

/-- info: 'SvelteSSR.Pkg02Markup15.codesL_past' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms codesL_past

/-- info: 'SvelteSSR.Pkg02Markup15.Sub.lt' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Sub.lt

/-- info: 'SvelteSSR.Pkg02Markup15.up_ok' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in #print axioms up_ok

/-- info: 'SvelteSSR.Pkg02Markup15.closeB_nomis' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms closeB_nomis

/-- info: 'SvelteSSR.Pkg02Markup15.node_records' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms node_records

/-- info: 'SvelteSSR.Pkg02Markup15.adopted_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms adopted_iff

/-- info: 'SvelteSSR.Pkg02Markup15.sameUrl_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms sameUrl_iff

/-- info: 'SvelteSSR.Pkg02Markup15.sameCands_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms sameCands_iff

/-- info: 'SvelteSSR.Pkg02Markup15.changed_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms changed_iff

/-- info: 'SvelteSSR.Pkg02Markup15.codesOf_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms codesOf_iff

/-- info: 'SvelteSSR.Pkg02Markup15.codesL_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms codesL_iff

/-- info: 'SvelteSSR.Pkg02Markup15.attribute_code' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in #print axioms attribute_code

/-- info: 'SvelteSSR.Pkg02Markup15.codes_ne' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in #print axioms codes_ne

/-- info: 'SvelteSSR.Pkg02Markup15.html_code' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in #print axioms html_code

/-- info: 'SvelteSSR.Pkg02Markup15.hydrate_ok' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms hydrate_ok

/-- info: 'SvelteSSR.Pkg02Markup15.mem_warnings' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms mem_warnings

/-- info: 'SvelteSSR.Pkg02Markup15.srcs_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms srcs_iff

/-- info: 'SvelteSSR.Pkg02Markup15.src_warning' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms src_warning

/-- info: 'SvelteSSR.Pkg02Markup15.src_warning_each' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms src_warning_each

/-- info: 'SvelteSSR.Pkg02Markup15.html_warning' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms html_warning

/-- info: 'SvelteSSR.Pkg02Markup15.flag_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms flag_iff

/-- info: 'SvelteSSR.Pkg02Markup15.runtime_known' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in #print axioms runtime_known

/-- info: 'SvelteSSR.Pkg02Markup15.flag_true' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms flag_true

/-- info: 'SvelteSSR.Pkg02Markup15.hydration_ignored' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms hydration_ignored

/-- info: 'SvelteSSR.Pkg02Markup15.snapshot_ignored' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms snapshot_ignored

/-- info: 'SvelteSSR.Pkg02Markup15.mutation_ignored' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms mutation_ignored

/-- info: 'SvelteSSR.Pkg02Markup15.binding_ignored' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms binding_ignored

/-- info: 'SvelteSSR.Pkg02Markup15.non_reactive_ignored' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms non_reactive_ignored

/-- info: 'SvelteSSR.Pkg02Markup15.loss_ignored' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms loss_ignored

/-- info: 'SvelteSSR.Pkg02Markup15.for_loss_ignored' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms for_loss_ignored

/-- info: 'SvelteSSR.Pkg02Markup15.warned_der' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms warned_der

/-- info: 'SvelteSSR.Pkg02Markup15.waterfall_ignored' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms waterfall_ignored

/-- info: 'SvelteSSR.Pkg02Markup15.Dev.value_quote' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Dev.value_quote

/-- info: 'SvelteSSR.Pkg02Markup15.Dev.value_literal' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Dev.value_literal

/-- info: 'SvelteSSR.Pkg02Markup15.Dev.quote_no_lt' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms Dev.quote_no_lt

/-- info: 'SvelteSSR.Pkg02Markup15.Dev.script_reports' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Dev.script_reports

/-- info: 'SvelteSSR.Pkg02Markup15.Dev.message_code' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Dev.message_code

/-- info: 'SvelteSSR.Pkg02Markup15.Dev.mem_once' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Dev.mem_once

/-- info: 'SvelteSSR.Pkg02Markup15.Dev.placement_dev' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Dev.placement_dev

/-- info: 'SvelteSSR.Pkg02Markup15.Dev.placement_prod' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Dev.placement_prod

/-- info: 'SvelteSSR.Pkg02Markup15.Ex.string_cases' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Ex.string_cases

/-- info: 'SvelteSSR.Pkg02Markup15.Ex.laws' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Ex.laws

/-- info: 'SvelteSSR.Pkg02Markup15.Ex.client_laws' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Ex.client_laws

/-- info: 'SvelteSSR.Pkg02Markup15.static_not_dyn' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms static_not_dyn

/-- info: 'SvelteSSR.Pkg02Markup15.dyn_of_none' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms dyn_of_none

/-- info: 'SvelteSSR.Pkg02Markup15.serialize_static' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms serialize_static

/-- info: 'SvelteSSR.Pkg02Markup15.raw_element' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms raw_element

/-- info: 'SvelteSSR.Pkg02Markup15.raw_server_foreign' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms raw_server_foreign

end SvelteSSR.Pkg02Markup15
