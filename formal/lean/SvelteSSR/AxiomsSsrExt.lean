/-
  Annex D.7 (SvelteSSR): axiom audit of the extension of the SSR model
  (`SvelteSSR/SsrExt*.lean`: specification markers, parsing without admissibility, updates of
  hydrated content; sec-annex-d-ssr-ext). Each `#guard_msgs` fails the build if a theorem depends
  on anything beyond Lean's standard axioms (`propext`, `Classical.choice`, `Quot.sound`), for
  example `sorryAx`. Every theorem of these files is listed here (sec-annex-d-lean-checking).
-/
import SvelteSSR.SsrExtMarkers
import SvelteSSR.SsrExtParse
import SvelteSSR.SsrExtUpdate
import SvelteSSR.SsrExtMarkersAll
import SvelteSSR.SsrExtUpdateRun

/-- info: 'SvelteSSR.Markers.OK.spec' does not depend on any axioms -/
#guard_msgs in #print axioms SvelteSSR.Markers.OK.spec

/-- info: 'SvelteSSR.Markers.Spec.await_ne' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteSSR.Markers.Spec.await_ne

/-- info: 'SvelteSSR.refMarkers_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteSSR.refMarkers_spec

/-- info: 'SvelteSSR.refMarkers_not_ok' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteSSR.refMarkers_not_ok

/-- info: 'SvelteSSR.SpecM.opening_ne_close' does not depend on any axioms -/
#guard_msgs in #print axioms SvelteSSR.SpecM.opening_ne_close

/-- info: 'SvelteSSR.SpecM.startsClose_blk1' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteSSR.SpecM.startsClose_blk1

/-- info: 'SvelteSSR.SpecM.startsClose_rootOut' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteSSR.SpecM.startsClose_rootOut

/-- info: 'SvelteSSR.SpecM.startsClose_srv' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteSSR.SpecM.startsClose_srv

/-- info: 'SvelteSSR.SpecM.startsCloseL_srv' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteSSR.SpecM.startsCloseL_srv

/-- info: 'SvelteSSR.SpecM.block_srv' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteSSR.SpecM.block_srv

/-- info: 'SvelteSSR.SpecM.skip_raw' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteSSR.SpecM.skip_raw

/-- info: 'SvelteSSR.SpecM.claimNode_srv' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteSSR.SpecM.claimNode_srv

/-- info: 'SvelteSSR.SpecM.claimItems_srv' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteSSR.SpecM.claimItems_srv

/-- info: 'SvelteSSR.SpecM.claimList_srv' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteSSR.SpecM.claimList_srv

/-- info: 'SvelteSSR.SpecM.claimHeads_srv' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteSSR.SpecM.claimHeads_srv

/-- info: 'SvelteSSR.SpecM.hydrate_ssr' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteSSR.SpecM.hydrate_ssr

/-- info: 'SvelteSSR.SpecM.ssr_hydrate' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteSSR.SpecM.ssr_hydrate

/-- info: 'SvelteSSR.SpecM.hydrate_ssr_update' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteSSR.SpecM.hydrate_ssr_update

/-- info: 'SvelteSSR.SpecM.bal_nil' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteSSR.SpecM.bal_nil

/-- info: 'SvelteSSR.SpecM.bal_append' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteSSR.SpecM.bal_append

/-- info: 'SvelteSSR.SpecM.bal_plain' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteSSR.SpecM.bal_plain

/-- info: 'SvelteSSR.SpecM.bal_blk1' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteSSR.SpecM.bal_blk1

/-- info: 'SvelteSSR.SpecM.bal_rootOut' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteSSR.SpecM.bal_rootOut

/-- info: 'SvelteSSR.SpecM.bal_srv' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteSSR.SpecM.bal_srv

/-- info: 'SvelteSSR.SpecM.balL_srv' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteSSR.SpecM.balL_srv

/-- info: 'SvelteSSR.SpecM.balI_srv' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteSSR.SpecM.balI_srv

/-- info: 'SvelteSSR.SpecM.blockWith_mismatch' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteSSR.SpecM.blockWith_mismatch

/-- info: 'SvelteSSR.SpecM.skip_srv_block' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteSSR.SpecM.skip_srv_block

/-- info: 'SvelteSSR.SpecM.hydrate_if_mismatch' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteSSR.SpecM.hydrate_if_mismatch

/-- info: 'SvelteSSR.SpecM.block_mismatch_srv' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteSSR.SpecM.block_mismatch_srv

/-- info: 'SvelteSSR.SpecM.hydrate_await_mismatch' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteSSR.SpecM.hydrate_await_mismatch

/-- info: 'SvelteSSR.SpecM.hydrate_each_mismatch_items' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteSSR.SpecM.hydrate_each_mismatch_items

/-- info: 'SvelteSSR.SpecM.hydrate_each_mismatch_else' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteSSR.SpecM.hydrate_each_mismatch_else

/-- info: 'SvelteSSR.SpecM.srvItems_append' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteSSR.SpecM.srvItems_append

/-- info: 'SvelteSSR.SpecM.claimItems_prefix' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteSSR.SpecM.claimItems_prefix

/-- info: 'SvelteSSR.SpecM.hydrate_each_fewer' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteSSR.SpecM.hydrate_each_fewer

/-- info: 'SvelteSSR.SpecM.hydrate_each_more' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteSSR.SpecM.hydrate_each_more

/-- info: 'SvelteSSR.SpecM.hydrate_html_kept' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteSSR.SpecM.hydrate_html_kept

/-- info: 'SvelteSSR.ARel.norm' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteSSR.ARel.norm

/-- info: 'SvelteSSR.ARel.rootOut' does not depend on any axioms -/
#guard_msgs in #print axioms SvelteSSR.ARel.rootOut

/-- info: 'SvelteSSR.ssr_parse_all' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteSSR.ssr_parse_all

/-- info: 'SvelteSSR.patchSeq_snoc' does not depend on any axioms -/
#guard_msgs in #print axioms SvelteSSR.patchSeq_snoc

/-- info: 'SvelteSSR.patchSeq_lookup' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteSSR.patchSeq_lookup

/-- info: 'SvelteSSR.hydrated_attr_value_seq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteSSR.hydrated_attr_value_seq

/-- info: 'SvelteSSR.idLookup_advance' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteSSR.idLookup_advance

/-- info: 'SvelteSSR.idLookup_advanceSeq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteSSR.idLookup_advanceSeq

/-- info: 'SvelteSSR.realize_advanceSeq_elem' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteSSR.realize_advanceSeq_elem

/-- info: 'SvelteSSR.advance_raws' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteSSR.advance_raws

/-- info: 'SvelteSSR.advanceSeq_raws' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteSSR.advanceSeq_raws

/-- info: 'SvelteSSR.htmlRun_id' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteSSR.htmlRun_id

/-- info: 'SvelteSSR.html_updates_keep' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteSSR.html_updates_keep

/-- info: 'SvelteSSR.SpecM.adoptsA_of_adopts' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteSSR.SpecM.adoptsA_of_adopts

/-- info: 'SvelteSSR.SpecM.block_all' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteSSR.SpecM.block_all

/-- info: 'SvelteSSR.SpecM.arel_blk1' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteSSR.SpecM.arel_blk1

/-- info: 'SvelteSSR.SpecM.claimNode_all' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteSSR.SpecM.claimNode_all

/-- info: 'SvelteSSR.SpecM.claimItems_all' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteSSR.SpecM.claimItems_all

/-- info: 'SvelteSSR.SpecM.claimList_all' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteSSR.SpecM.claimList_all

/-- info: 'SvelteSSR.SpecM.claimHeads_all' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteSSR.SpecM.claimHeads_all

/-- info: 'SvelteSSR.SpecM.hydrate_ssr_all' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteSSR.SpecM.hydrate_ssr_all

/-- info: 'SvelteSSR.SpecM.hydrate_ssr_kids' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteSSR.SpecM.hydrate_ssr_kids

/-- info: 'SvelteSSR.SpecM.ssr_hydrate_all' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteSSR.SpecM.ssr_hydrate_all

/-- info: 'SvelteSSR.SpecM.hydrate_state' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteSSR.SpecM.hydrate_state

/-- info: 'SvelteSSR.SpecM.ssr_hydrate_state' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteSSR.SpecM.ssr_hydrate_state

/-- info: 'SvelteSSR.SpecM.async_ssr_hydrate' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteSSR.SpecM.async_ssr_hydrate

/-- info: 'SvelteSSR.idLookup_advance_gen' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteSSR.idLookup_advance_gen

/-- info: 'SvelteSSR.realize_advance_self' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteSSR.realize_advance_self

/-- info: 'SvelteSSR.realizeL_advance_self' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteSSR.realizeL_advance_self

/-- info: 'SvelteSSR.elemAttrs_ids_sub' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteSSR.elemAttrs_ids_sub

/-- info: 'SvelteSSR.elemAttrsL_ids_sub' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteSSR.elemAttrsL_ids_sub

/-- info: 'SvelteSSR.idLookup_of_nodup' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteSSR.idLookup_of_nodup

/-- info: 'SvelteSSR.lookupOK_of_nodup' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteSSR.lookupOK_of_nodup

/-- info: 'SvelteSSR.realizeL_advance_fixed' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteSSR.realizeL_advance_fixed

/-- info: 'SvelteSSR.domSeq_length' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteSSR.domSeq_length

/-- info: 'SvelteSSR.domSeq_snoc' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteSSR.domSeq_snoc

/-- info: 'SvelteSSR.updRun_views' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteSSR.updRun_views

/-- info: 'SvelteSSR.hydrated_updates_attr' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteSSR.hydrated_updates_attr

/-- info: 'SvelteSSR.hydrate_then_updates' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteSSR.hydrate_then_updates
