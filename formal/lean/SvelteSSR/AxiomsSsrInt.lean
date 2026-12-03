/-
  Annex D.7 (SvelteSSR): axiom audit of the integration files `SvelteSSR/SsrInt*.lean`
  (sec-annex-d-ssr-int): attribute values of the parsed server output, the head with hoisting,
  failed boundaries with the transmitted value, the client's async work, `render` of the root
  instance and custom element data during hydration. Each `#guard_msgs` fails the build if a
  theorem depends on anything beyond Lean's standard axioms (`propext`, `Classical.choice`,
  `Quot.sound`), for example `sorryAx`. Every theorem of these files is listed here
  (sec-annex-d-lean-checking).
-/
import SvelteSSR.SsrIntAttrs
import SvelteSSR.SsrIntHead
import SvelteSSR.SsrIntFailed
import SvelteSSR.SsrIntRoot

/-- info: 'SvelteSSR.ARel.refl_ne' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteSSR.ARel.refl_ne

/-- info: 'SvelteSSR.itemsOut_vals' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteSSR.itemsOut_vals

/-- info: 'SvelteSSR.mapR_vals' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteSSR.mapR_vals

/-- info: 'SvelteSSR.sList_vals' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteSSR.sList_vals

/-- info: 'SvelteSSR.sNode_vals' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteSSR.sNode_vals

/-- info: 'SvelteSSR.sRender_vals' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteSSR.sRender_vals

/-- info: 'SvelteSSR.ssr_parse_values' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteSSR.ssr_parse_values

/-- info: 'SvelteSSR.lookup_filter_ne' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteSSR.lookup_filter_ne

/-- info: 'SvelteSSR.lookup_filter_self' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteSSR.lookup_filter_self

/-- info: 'SvelteSSR.lookup_append_none' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteSSR.lookup_append_none

/-- info: 'SvelteSSR.lookup_append_some' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteSSR.lookup_append_some

/-- info: 'SvelteSSR.updAttr_self' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteSSR.updAttr_self

/-- info: 'SvelteSSR.updAttr_other' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteSSR.updAttr_other

/-- info: 'SvelteSSR.attrStep_keeps' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteSSR.attrStep_keeps

/-- info: 'SvelteSSR.srvStep_attrs' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteSSR.srvStep_attrs

/-- info: 'SvelteSSR.cliStep_attrs' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteSSR.cliStep_attrs

/-- info: 'SvelteSSR.srvFold_other' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteSSR.srvFold_other

/-- info: 'SvelteSSR.cliFold_other' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteSSR.cliFold_other

/-- info: 'SvelteSSR.foldlM_append_ok' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteSSR.foldlM_append_ok

/-- info: 'SvelteSSR.srvFold_at' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteSSR.srvFold_at

/-- info: 'SvelteSSR.cliFold_at' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteSSR.cliFold_at

/-- info: 'SvelteSSR.attrLookup_append_none' does not depend on any axioms -/
#guard_msgs in #print axioms SvelteSSR.attrLookup_append_none

/-- info: 'SvelteSSR.attrLookup_single_ne' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteSSR.attrLookup_single_ne

/-- info: 'SvelteSSR.attrLookup_map' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteSSR.attrLookup_map

/-- info: 'SvelteSSR.dAttrs_lookup' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteSSR.dAttrs_lookup

/-- info: 'SvelteSSR.attrsBy_value' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteSSR.attrsBy_value

/-- info: 'SvelteSSR.attrsBy_string' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteSSR.attrsBy_string

/-- info: 'SvelteSSR.attrsBy_nullish' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteSSR.attrsBy_nullish

/-- info: 'SvelteSSR.attrsBy_boolean_truthy' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteSSR.attrsBy_boolean_truthy

/-- info: 'SvelteSSR.hoistP_snip' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteSSR.hoistP_snip

/-- info: 'SvelteSSR.lookup_map_snd' does not depend on any axioms -/
#guard_msgs in #print axioms SvelteSSR.lookup_map_snd

/-- info: 'SvelteSSR.hoistP_comp' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteSSR.hoistP_comp

/-- info: 'SvelteSSR.constBinds_heads' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteSSR.constBinds_heads

/-- info: 'SvelteSSR.constBinds_others' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteSSR.constBinds_others

/-- info: 'SvelteSSR.constBinds_append_pure' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteSSR.constBinds_append_pure

/-- info: 'SvelteSSR.snippetBinds_heads' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteSSR.snippetBinds_heads

/-- info: 'SvelteSSR.snippetBinds_others' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteSSR.snippetBinds_others

/-- info: 'SvelteSSR.snippetBinds_append' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteSSR.snippetBinds_append

/-- info: 'SvelteSSR.fragScope_hoist' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteSSR.fragScope_hoist

/-- info: 'SvelteSSR.sList_append' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteSSR.sList_append

/-- info: 'SvelteSSR.sNode_head' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteSSR.sNode_head

/-- info: 'SvelteSSR.sList_heads' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteSSR.sList_heads

/-- info: 'SvelteSSR.sList_others' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteSSR.sList_others

/-- info: 'SvelteSSR.sList_hoist' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteSSR.sList_hoist

/-- info: 'SvelteSSR.head_before_components' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteSSR.head_before_components

/-- info: 'SvelteSSR.comp_hoisted' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteSSR.comp_hoisted

/-- info: 'SvelteSSR.ssr_hydrate_hoisted' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteSSR.ssr_hydrate_hoisted

/-- info: 'SvelteSSR.escJ_mem' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteSSR.escJ_mem

/-- info: 'SvelteSSR.escJ_no_lt_aux' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteSSR.escJ_no_lt_aux

/-- info: 'SvelteSSR.escJ_no_lt' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteSSR.escJ_no_lt

/-- info: 'SvelteSSR.escJ_no_gt' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteSSR.escJ_no_gt

/-- info: 'SvelteSSR.isPrefixOf_self_append' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteSSR.isPrefixOf_self_append

/-- info: 'SvelteSSR.srvBoundaryTx_erase' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteSSR.srvBoundaryTx_erase

/-- info: 'SvelteSSR.srvBoundaryTx_failed' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteSSR.srvBoundaryTx_failed

/-- info: 'SvelteSSR.dropPrefix_append' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteSSR.dropPrefix_append

/-- info: 'SvelteSSR.hydrateBoundary_ignores_content' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteSSR.hydrateBoundary_ignores_content

/-- info: 'SvelteSSR.hydrateBoundary_value' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteSSR.hydrateBoundary_value

/-- info: 'SvelteSSR.arel_trans_any' does not depend on any axioms -/
#guard_msgs in #print axioms SvelteSSR.arel_trans_any

/-- info: 'SvelteSSR.ssr_hydrate_failed' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteSSR.ssr_hydrate_failed

/-- info: 'SvelteSSR.find_perm' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteSSR.find_perm

/-- info: 'SvelteSSR.hydrateAsync_perm' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteSSR.hydrateAsync_perm

/-- info: 'SvelteSSR.hydrateAsync_resolved' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteSSR.hydrateAsync_resolved

/-- info: 'SvelteSSR.core_render_sync' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteSSR.core_render_sync

/-- info: 'SvelteSSR.core_render_hydrate' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteSSR.core_render_hydrate

/-- info: 'SvelteSSR.core_render_hydratables' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteSSR.core_render_hydratables

/-- info: 'SvelteSSR.ceHydrate_as_client' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteSSR.ceHydrate_as_client

/-- info: 'SvelteSSR.getAttr_setAttr_self' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteSSR.getAttr_setAttr_self

/-- info: 'SvelteSSR.getAttr_setAttr_other' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteSSR.getAttr_setAttr_other

/-- info: 'SvelteSSR.getAttr_remAttr_self' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteSSR.getAttr_remAttr_self

/-- info: 'SvelteSSR.getAttr_remAttr_other' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteSSR.getAttr_remAttr_other

/-- info: 'SvelteSSR.foldl_ceApply' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteSSR.foldl_ceApply

/-- info: 'SvelteSSR.ceHydrate_attr' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteSSR.ceHydrate_attr

/-- info: 'SvelteSSR.ceHydrate_server_attr' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteSSR.ceHydrate_server_attr

/-- info: 'SvelteSSR.ceHydrate_prop' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteSSR.ceHydrate_prop

/-- info: 'SvelteSSR.dropPrefix_some' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteSSR.dropPrefix_some

/-- info: 'SvelteSSR.claimBlockAs_ok' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteSSR.claimBlockAs_ok

/-- info: 'SvelteSSR.claimNode_boundary' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteSSR.claimNode_boundary

/-- info: 'SvelteSSR.blockWith_own' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteSSR.blockWith_own

/-- info: 'SvelteSSR.hydrateBoundary_failed_as_client' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteSSR.hydrateBoundary_failed_as_client

/-- info: 'SvelteSSR.hydrateBoundary_content_as_client' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteSSR.hydrateBoundary_content_as_client

/-- info: 'SvelteSSR.hydrateBoundary_of_client' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteSSR.hydrateBoundary_of_client

/-- info: 'SvelteSSR.steps_cSt' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteSSR.steps_cSt

/-- info: 'SvelteSSR.steps_comment_any' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteSSR.steps_comment_any

/-- info: 'SvelteSSR.parse_comment_cons' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteSSR.parse_comment_cons

/-- info: 'SvelteSSR.failedMarker_clean' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteSSR.failedMarker_clean

/-- info: 'SvelteSSR.ssr_parse_hydrate_failed' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteSSR.ssr_parse_hydrate_failed
