/-
  Annex D.7 (SvelteSSR), package "19-custom-elements-08": the axioms that each theorem of the package depends
  on. The build fails when one depends on another axiom.
-/
import SvelteSSR.Pkg19CustomElements08Examples

namespace SvelteSSR.Pkg19CustomElements08

/-- info: 'SvelteSSR.Pkg19CustomElements08.filterMap_eq' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in #print axioms filterMap_eq

/-- info: 'SvelteSSR.Pkg19CustomElements08.restObj_ordinary' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms restObj_ordinary

/-- info: 'SvelteSSR.Pkg19CustomElements08.instEnv_ordinary' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms instEnv_ordinary

/-- info: 'SvelteSSR.Pkg19CustomElements08.nodeL_modules' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms nodeL_modules

/-- info: 'SvelteSSR.Pkg19CustomElements08.node_modules' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms node_modules

/-- info: 'SvelteSSR.Pkg19CustomElements08.run_modules' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms run_modules

/-- info: 'SvelteSSR.Pkg19CustomElements08.start_ordinary' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms start_ordinary

/-- info: 'SvelteSSR.Pkg19CustomElements08.mount_ordinary' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms mount_ordinary

/-- info: 'SvelteSSR.Pkg19CustomElements08.hydrate_ordinary' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms hydrate_ordinary

/-- info: 'SvelteSSR.Pkg19CustomElements08.filterMap_filter_none' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms filterMap_filter_none

/-- info: 'SvelteSSR.Pkg19CustomElements08.serverStyle_mod' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms serverStyle_mod

/-- info: 'SvelteSSR.Pkg19CustomElements08.render_ordinary' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms render_ordinary

/-- info: 'SvelteSSR.Pkg19CustomElements08.render_same' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms render_same

/-- info: 'SvelteSSR.Pkg19CustomElements08.Env.Ordinary.push' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in #print axioms Env.Ordinary.push

/-- info: 'SvelteSSR.Pkg19CustomElements08.Env.Ordinary.not_native' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in #print axioms Env.Ordinary.not_native

/-- info: 'SvelteSSR.Pkg19CustomElements08.Env.Ordinary.fill' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Env.Ordinary.fill

/-- info: 'SvelteSSR.Pkg19CustomElements08.slotMap_ordinary' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms slotMap_ordinary

/-- info: 'SvelteSSR.Pkg19CustomElements08.instEnv_plain' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms instEnv_plain

/-- info: 'SvelteSSR.Pkg19CustomElements08.mapR_mem' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms mapR_mem

/-- info: 'SvelteSSR.Pkg19CustomElements08.hasNativeL_of' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in #print axioms hasNativeL_of

/-- info: 'SvelteSSR.Pkg19CustomElements08.nodeL_native' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms nodeL_native

/-- info: 'SvelteSSR.Pkg19CustomElements08.node_native' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms node_native

/-- info: 'SvelteSSR.Pkg19CustomElements08.run_native' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms run_native

/-- info: 'SvelteSSR.Pkg19CustomElements08.no_native_slot' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms no_native_slot

/-- info: 'SvelteSSR.Pkg19CustomElements08.hosted_slot' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms hosted_slot

/-- info: 'SvelteSSR.Pkg19CustomElements08.lookup_append' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms lookup_append

/-- info: 'SvelteSSR.Pkg19CustomElements08.lookup_map_find' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms lookup_map_find

/-- info: 'SvelteSSR.Pkg19CustomElements08.snip_slotName' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms snip_slotName

/-- info: 'SvelteSSR.Pkg19CustomElements08.slotMap_lookup' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms slotMap_lookup

/-- info: 'SvelteSSR.Pkg19CustomElements08.fillOf_kids' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms fillOf_kids

/-- info: 'SvelteSSR.Pkg19CustomElements08.slot_fallback' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms slot_fallback

/-- info: 'SvelteSSR.Pkg19CustomElements08.slot_content' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms slot_content

/-- info: 'SvelteSSR.Pkg19CustomElements08.slot_snippet' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms slot_snippet

/-- info: 'SvelteSSR.Pkg19CustomElements08.dollar_slot' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms dollar_slot

/-- info: 'SvelteSSR.Pkg19CustomElements08.comp_instance' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms comp_instance

/-- info: 'SvelteSSR.Pkg19CustomElements08.mergeAll_append' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms mergeAll_append

/-- info: 'SvelteSSR.Pkg19CustomElements08.mem_merge_reverse' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms mem_merge_reverse

/-- info: 'SvelteSSR.Pkg19CustomElements08.mem_merge' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms mem_merge

/-- info: 'SvelteSSR.Pkg19CustomElements08.lastValue_mid' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms lastValue_mid

/-- info: 'SvelteSSR.Pkg19CustomElements08.lastValue_mem' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms lastValue_mem

/-- info: 'SvelteSSR.Pkg19CustomElements08.mapR_cons' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in #print axioms mapR_cons

/-- info: 'SvelteSSR.Pkg19CustomElements08.mapR_from' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms mapR_from

/-- info: 'SvelteSSR.Pkg19CustomElements08.mapR_to' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms mapR_to

/-- info: 'SvelteSSR.Pkg19CustomElements08.mapR_append' depends on axioms: [Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms mapR_append

/-- info: 'SvelteSSR.Pkg19CustomElements08.spread_attrs' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms spread_attrs

/-- info: 'SvelteSSR.Pkg19CustomElements08.srvEntries_gives' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms srvEntries_gives

/-- info: 'SvelteSSR.Pkg19CustomElements08.server_spread' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms server_spread

/-- info: 'SvelteSSR.Pkg19CustomElements08.spread_custom_element' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms spread_custom_element

/-- info: 'SvelteSSR.Pkg19CustomElements08.spread_html' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms spread_html

/-- info: 'SvelteSSR.Pkg19CustomElements08.spread_foreign' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms spread_foreign

/-- info: 'SvelteSSR.Pkg19CustomElements08.custom_element_names' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms custom_element_names

/-- info: 'SvelteSSR.Pkg19CustomElements08.html_names' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms html_names

/-- info: 'SvelteSSR.Pkg19CustomElements08.dnode_attr' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms dnode_attr

/-- info: 'SvelteSSR.Pkg19CustomElements08.performAll_append' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms performAll_append

/-- info: 'SvelteSSR.Pkg19CustomElements08.fresh_trace' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms fresh_trace

/-- info: 'SvelteSSR.Pkg19CustomElements08.freshL_trace' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms freshL_trace

/-- info: 'SvelteSSR.Pkg19CustomElements08.claimBlock_trace' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms claimBlock_trace

/-- info: 'SvelteSSR.Pkg19CustomElements08.claim_trace' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms claim_trace

/-- info: 'SvelteSSR.Pkg19CustomElements08.claimL_trace' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms claimL_trace

/-- info: 'SvelteSSR.Pkg19CustomElements08.ceRun_at' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms ceRun_at

/-- info: 'SvelteSSR.Pkg19CustomElements08.perform_calls' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms perform_calls

/-- info: 'SvelteSSR.Pkg19CustomElements08.perform_seen' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms perform_seen

/-- info: 'SvelteSSR.Pkg19CustomElements08.performAll_at' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms performAll_at

/-- info: 'SvelteSSR.Pkg19CustomElements08.hydrate_data' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms hydrate_data

/-- info: 'SvelteSSR.Pkg19CustomElements08.ceCalls_flatten' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms ceCalls_flatten

/-- info: 'SvelteSSR.Pkg19CustomElements08.ce_calls' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms ce_calls

/-- info: 'SvelteSSR.Pkg19CustomElements08.strAttrs_apply' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms strAttrs_apply

/-- info: 'SvelteSSR.Pkg19CustomElements08.hydrated_attrs' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms hydrated_attrs

/-- info: 'SvelteSSR.Pkg19CustomElements08.Ex.hyps' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Ex.hyps

/-- info: 'SvelteSSR.Pkg19CustomElements08.html_attr' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms html_attr

/-- info: 'SvelteSSR.Pkg19CustomElements08.ceRun_first' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms ceRun_first

/-- info: 'SvelteSSR.Pkg19CustomElements08.el_data' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms el_data

/-- info: 'SvelteSSR.Pkg19CustomElements08.lastAttrAct_only' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms lastAttrAct_only

/-- info: 'SvelteSSR.Pkg19CustomElements08.hydrated_attr_value' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms hydrated_attr_value

end SvelteSSR.Pkg19CustomElements08
