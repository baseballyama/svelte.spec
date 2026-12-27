/-
  Annex D.7 (SvelteSSR): axiom audit of the modules `Pkg16SpecialElements14*.lean`, in the form of
  sec-annex-d-lean-checking. Each `#guard_msgs` fails the build if a theorem depends on anything
  beyond Lean's standard axioms (`propext`, `Classical.choice`, `Quot.sound`). Every theorem of
  the modules is listed here, in file order.
-/
import SvelteSSR.Pkg16SpecialElements14Examples

/-- info: 'SvelteSSR.Pkg16SpecialElements14.res_after' depends on axioms: [propext] -/
#guard_msgs(whitespace := lax) in #print axioms SvelteSSR.Pkg16SpecialElements14.res_after

/-- info: 'SvelteSSR.Pkg16SpecialElements14.andThen_snd' does not depend on any axioms -/
#guard_msgs(whitespace := lax) in #print axioms SvelteSSR.Pkg16SpecialElements14.andThen_snd

/-- info: 'SvelteSSR.Pkg16SpecialElements14.collect_late' depends on axioms: [propext] -/
#guard_msgs(whitespace := lax) in #print axioms SvelteSSR.Pkg16SpecialElements14.collect_late

/-- info: 'SvelteSSR.Pkg16SpecialElements14.collect_wait' depends on axioms: [propext] -/
#guard_msgs(whitespace := lax) in #print axioms SvelteSSR.Pkg16SpecialElements14.collect_wait

/-- info: 'SvelteSSR.Pkg16SpecialElements14.collect_await' depends on axioms: [propext] -/
#guard_msgs(whitespace := lax) in #print axioms SvelteSSR.Pkg16SpecialElements14.collect_await

/-- info: 'SvelteSSR.Pkg16SpecialElements14.res_map_box' depends on axioms: [propext] -/
#guard_msgs(whitespace := lax) in #print axioms SvelteSSR.Pkg16SpecialElements14.res_map_box

/-- info: 'SvelteSSR.Pkg16SpecialElements14.res_map_mark' depends on axioms: [propext] -/
#guard_msgs(whitespace := lax) in #print axioms SvelteSSR.Pkg16SpecialElements14.res_map_mark

/-- info: 'SvelteSSR.Pkg16SpecialElements14.res_node' depends on axioms: [propext, Quot.sound] -/
#guard_msgs(whitespace := lax) in #print axioms SvelteSSR.Pkg16SpecialElements14.res_node

/-- info: 'SvelteSSR.Pkg16SpecialElements14.sem_seq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs(whitespace := lax) in #print axioms SvelteSSR.Pkg16SpecialElements14.sem_seq

/-- info: 'SvelteSSR.Pkg16SpecialElements14.sem_expr' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs(whitespace := lax) in #print axioms SvelteSSR.Pkg16SpecialElements14.sem_expr

/-- info: 'SvelteSSR.Pkg16SpecialElements14.sem_ifb' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs(whitespace := lax) in #print axioms SvelteSSR.Pkg16SpecialElements14.sem_ifb

/-- info: 'SvelteSSR.Pkg16SpecialElements14.sem_box' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs(whitespace := lax) in #print axioms SvelteSSR.Pkg16SpecialElements14.sem_box

/-- info: 'SvelteSSR.Pkg16SpecialElements14.sem_comp' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs(whitespace := lax) in #print axioms SvelteSSR.Pkg16SpecialElements14.sem_comp

/-- info: 'SvelteSSR.Pkg16SpecialElements14.res_show' depends on axioms: [propext] -/
#guard_msgs(whitespace := lax) in #print axioms SvelteSSR.Pkg16SpecialElements14.res_show

/-- info: 'SvelteSSR.Pkg16SpecialElements14.res_now' depends on axioms: [propext, Quot.sound] -/
#guard_msgs(whitespace := lax) in #print axioms SvelteSSR.Pkg16SpecialElements14.res_now

/-- info: 'SvelteSSR.Pkg16SpecialElements14.collect_later' depends on axioms: [propext, Quot.sound] -/
#guard_msgs(whitespace := lax) in #print axioms SvelteSSR.Pkg16SpecialElements14.collect_later

/-- info: 'SvelteSSR.Pkg16SpecialElements14.res_handled' depends on axioms: [propext, Quot.sound] -/
#guard_msgs(whitespace := lax) in #print axioms SvelteSSR.Pkg16SpecialElements14.res_handled

/-- info: 'SvelteSSR.Pkg16SpecialElements14.sem_bnd' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs(whitespace := lax) in #print axioms SvelteSSR.Pkg16SpecialElements14.sem_bnd

/-- info: 'SvelteSSR.Pkg16SpecialElements14.render_sem' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs(whitespace := lax) in #print axioms SvelteSSR.Pkg16SpecialElements14.render_sem

/-- info: 'SvelteSSR.Pkg16SpecialElements14.raise_map' does not depend on any axioms -/
#guard_msgs(whitespace := lax) in #print axioms SvelteSSR.Pkg16SpecialElements14.raise_map

/-- info: 'SvelteSSR.Pkg16SpecialElements14.raise_flat' does not depend on any axioms -/
#guard_msgs(whitespace := lax) in #print axioms SvelteSSR.Pkg16SpecialElements14.raise_flat

/-- info: 'SvelteSSR.Pkg16SpecialElements14.bodyR_content' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs(whitespace := lax) in #print axioms SvelteSSR.Pkg16SpecialElements14.bodyR_content

/-- info: 'SvelteSSR.Pkg16SpecialElements14.bodyR_pending' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs(whitespace := lax) in #print axioms SvelteSSR.Pkg16SpecialElements14.bodyR_pending

/-- info: 'SvelteSSR.Pkg16SpecialElements14.sem_passes' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs(whitespace := lax) in #print axioms SvelteSSR.Pkg16SpecialElements14.sem_passes

/-- info: 'SvelteSSR.Pkg16SpecialElements14.handled_raise' depends on axioms: [propext] -/
#guard_msgs(whitespace := lax) in #print axioms SvelteSSR.Pkg16SpecialElements14.handled_raise

/-- info: 'SvelteSSR.Pkg16SpecialElements14.handled_gives' depends on axioms: [propext] -/
#guard_msgs(whitespace := lax) in #print axioms SvelteSSR.Pkg16SpecialElements14.handled_gives

/-- info: 'SvelteSSR.Pkg16SpecialElements14.showR_snip' depends on axioms: [propext] -/
#guard_msgs(whitespace := lax) in #print axioms SvelteSSR.Pkg16SpecialElements14.showR_snip

/-- info: 'SvelteSSR.Pkg16SpecialElements14.boundary_caught' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs(whitespace := lax) in #print axioms SvelteSSR.Pkg16SpecialElements14.boundary_caught

/-- info: 'SvelteSSR.Pkg16SpecialElements14.aft_raise' does not depend on any axioms -/
#guard_msgs(whitespace := lax) in #print axioms SvelteSSR.Pkg16SpecialElements14.aft_raise

/-- info: 'SvelteSSR.Pkg16SpecialElements14.nodeR_now' depends on axioms: [propext] -/
#guard_msgs(whitespace := lax) in #print axioms SvelteSSR.Pkg16SpecialElements14.nodeR_now

/-- info: 'SvelteSSR.Pkg16SpecialElements14.branchR_raise' does not depend on any axioms -/
#guard_msgs(whitespace := lax) in #print axioms SvelteSSR.Pkg16SpecialElements14.branchR_raise

/-- info: 'SvelteSSR.Pkg16SpecialElements14.In.throws' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs(whitespace := lax) in #print axioms SvelteSSR.Pkg16SpecialElements14.In.throws

/-- info: 'SvelteSSR.Pkg16SpecialElements14.In.render' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs(whitespace := lax) in #print axioms SvelteSSR.Pkg16SpecialElements14.In.render

/-- info: 'SvelteSSR.Pkg16SpecialElements14.In.body' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs(whitespace := lax) in #print axioms SvelteSSR.Pkg16SpecialElements14.In.body

/-- info: 'SvelteSSR.Pkg16SpecialElements14.no_failed' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs(whitespace := lax) in #print axioms SvelteSSR.Pkg16SpecialElements14.no_failed

/-- info: 'SvelteSSR.Pkg16SpecialElements14.nested' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs(whitespace := lax) in #print axioms SvelteSSR.Pkg16SpecialElements14.nested

/-- info: 'SvelteSSR.Pkg16SpecialElements14.no_failed_render' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs(whitespace := lax) in #print axioms SvelteSSR.Pkg16SpecialElements14.no_failed_render

/-- info: 'SvelteSSR.Pkg16SpecialElements14.passes_default' does not depend on any axioms -/
#guard_msgs(whitespace := lax) in #print axioms SvelteSSR.Pkg16SpecialElements14.passes_default

/-- info: 'SvelteSSR.Pkg16SpecialElements14.default_rethrow' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs(whitespace := lax) in #print axioms SvelteSSR.Pkg16SpecialElements14.default_rethrow

/-- info: 'SvelteSSR.Pkg16SpecialElements14.failed_shown' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs(whitespace := lax) in #print axioms SvelteSSR.Pkg16SpecialElements14.failed_shown

/-- info: 'SvelteSSR.Pkg16SpecialElements14.source_attr' does not depend on any axioms -/
#guard_msgs(whitespace := lax) in #print axioms SvelteSSR.Pkg16SpecialElements14.source_attr

/-- info: 'SvelteSSR.Pkg16SpecialElements14.aft_ok' depends on axioms: [propext] -/
#guard_msgs(whitespace := lax) in #print axioms SvelteSSR.Pkg16SpecialElements14.aft_ok

/-- info: 'SvelteSSR.Pkg16SpecialElements14.map_ok' does not depend on any axioms -/
#guard_msgs(whitespace := lax) in #print axioms SvelteSSR.Pkg16SpecialElements14.map_ok

/-- info: 'SvelteSSR.Pkg16SpecialElements14.failed_head' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs(whitespace := lax) in #print axioms SvelteSSR.Pkg16SpecialElements14.failed_head

/-- info: 'SvelteSSR.Pkg16SpecialElements14.failed_throws' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs(whitespace := lax) in #print axioms SvelteSSR.Pkg16SpecialElements14.failed_throws

/-- info: 'SvelteSSR.Pkg16SpecialElements14.failed_throws_outer' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs(whitespace := lax) in #print axioms SvelteSSR.Pkg16SpecialElements14.failed_throws_outer

/-- info: 'SvelteSSR.Pkg16SpecialElements14.failed_throws_render' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs(whitespace := lax) in #print axioms SvelteSSR.Pkg16SpecialElements14.failed_throws_render

/-- info: 'SvelteSSR.Pkg16SpecialElements14.transform_throws' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs(whitespace := lax) in #print axioms SvelteSSR.Pkg16SpecialElements14.transform_throws

/-- info: 'SvelteSSR.Pkg16SpecialElements14.transform_throws_outer' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs(whitespace := lax) in #print axioms SvelteSSR.Pkg16SpecialElements14.transform_throws_outer

/-- info: 'SvelteSSR.Pkg16SpecialElements14.transform_throws_render' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs(whitespace := lax) in #print axioms SvelteSSR.Pkg16SpecialElements14.transform_throws_render

/-- info: 'SvelteSSR.Pkg16SpecialElements14.all_after' depends on axioms: [propext] -/
#guard_msgs(whitespace := lax) in #print axioms SvelteSSR.Pkg16SpecialElements14.all_after

/-- info: 'SvelteSSR.Pkg16SpecialElements14.handled_silent' depends on axioms: [propext] -/
#guard_msgs(whitespace := lax) in #print axioms SvelteSSR.Pkg16SpecialElements14.handled_silent

/-- info: 'SvelteSSR.Pkg16SpecialElements14.transform_throws_silent' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs(whitespace := lax) in #print axioms SvelteSSR.Pkg16SpecialElements14.transform_throws_silent

/-- info: 'SvelteSSR.Pkg16SpecialElements14.transform_promise' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs(whitespace := lax) in #print axioms SvelteSSR.Pkg16SpecialElements14.transform_promise

/-- info: 'SvelteSSR.Pkg16SpecialElements14.pending_output' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs(whitespace := lax) in #print axioms SvelteSSR.Pkg16SpecialElements14.pending_output

/-- info: 'SvelteSSR.Pkg16SpecialElements14.pending_content' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs(whitespace := lax) in #print axioms SvelteSSR.Pkg16SpecialElements14.pending_content

/-- info: 'SvelteSSR.Pkg16SpecialElements14.pending_nullish' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs(whitespace := lax) in #print axioms SvelteSSR.Pkg16SpecialElements14.pending_nullish

/-- info: 'SvelteSSR.Pkg16SpecialElements14.content_output' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs(whitespace := lax) in #print axioms SvelteSSR.Pkg16SpecialElements14.content_output

/-- info: 'SvelteSSR.Pkg16SpecialElements14.create_onerror' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs(whitespace := lax) in #print axioms SvelteSSR.Pkg16SpecialElements14.create_onerror

/-- info: 'SvelteSSR.Pkg16SpecialElements14.onerror_unused' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs(whitespace := lax) in #print axioms SvelteSSR.Pkg16SpecialElements14.onerror_unused

/-- info: 'SvelteSSR.Pkg16SpecialElements14.hom_id' does not depend on any axioms -/
#guard_msgs(whitespace := lax) in #print axioms SvelteSSR.Pkg16SpecialElements14.hom_id

/-- info: 'SvelteSSR.Pkg16SpecialElements14.strip_append' depends on axioms: [propext] -/
#guard_msgs(whitespace := lax) in #print axioms SvelteSSR.Pkg16SpecialElements14.strip_append

/-- info: 'SvelteSSR.Pkg16SpecialElements14.strip_mark' depends on axioms: [propext] -/
#guard_msgs(whitespace := lax) in #print axioms SvelteSSR.Pkg16SpecialElements14.strip_mark

/-- info: 'SvelteSSR.Pkg16SpecialElements14.hom_strip' depends on axioms: [propext] -/
#guard_msgs(whitespace := lax) in #print axioms SvelteSSR.Pkg16SpecialElements14.hom_strip

/-- info: 'SvelteSSR.Pkg16SpecialElements14.now_map' does not depend on any axioms -/
#guard_msgs(whitespace := lax) in #print axioms SvelteSSR.Pkg16SpecialElements14.now_map

/-- info: 'SvelteSSR.Pkg16SpecialElements14.later_map' does not depend on any axioms -/
#guard_msgs(whitespace := lax) in #print axioms SvelteSSR.Pkg16SpecialElements14.later_map

/-- info: 'SvelteSSR.Pkg16SpecialElements14.flat_map' does not depend on any axioms -/
#guard_msgs(whitespace := lax) in #print axioms SvelteSSR.Pkg16SpecialElements14.flat_map

/-- info: 'SvelteSSR.Pkg16SpecialElements14.out_map_comp' depends on axioms: [propext] -/
#guard_msgs(whitespace := lax) in #print axioms SvelteSSR.Pkg16SpecialElements14.out_map_comp

/-- info: 'SvelteSSR.Pkg16SpecialElements14.res_map_comp' depends on axioms: [propext] -/
#guard_msgs(whitespace := lax) in #print axioms SvelteSSR.Pkg16SpecialElements14.res_map_comp

/-- info: 'SvelteSSR.Pkg16SpecialElements14.join_map' depends on axioms: [propext] -/
#guard_msgs(whitespace := lax) in #print axioms SvelteSSR.Pkg16SpecialElements14.join_map

/-- info: 'SvelteSSR.Pkg16SpecialElements14.settle_map' does not depend on any axioms -/
#guard_msgs(whitespace := lax) in #print axioms SvelteSSR.Pkg16SpecialElements14.settle_map

/-- info: 'SvelteSSR.Pkg16SpecialElements14.awaitR_map' depends on axioms: [propext] -/
#guard_msgs(whitespace := lax) in #print axioms SvelteSSR.Pkg16SpecialElements14.awaitR_map

/-- info: 'SvelteSSR.Pkg16SpecialElements14.nodeR_map' depends on axioms: [propext, Quot.sound] -/
#guard_msgs(whitespace := lax) in #print axioms SvelteSSR.Pkg16SpecialElements14.nodeR_map

/-- info: 'SvelteSSR.Pkg16SpecialElements14.handledR_map' depends on axioms: [propext, Quot.sound] -/
#guard_msgs(whitespace := lax) in #print axioms SvelteSSR.Pkg16SpecialElements14.handledR_map

/-- info: 'SvelteSSR.Pkg16SpecialElements14.showR_map' depends on axioms: [propext] -/
#guard_msgs(whitespace := lax) in #print axioms SvelteSSR.Pkg16SpecialElements14.showR_map

/-- info: 'SvelteSSR.Pkg16SpecialElements14.insideR_map' depends on axioms: [propext] -/
#guard_msgs(whitespace := lax) in #print axioms SvelteSSR.Pkg16SpecialElements14.insideR_map

/-- info: 'SvelteSSR.Pkg16SpecialElements14.ctx_same' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs(whitespace := lax) in #print axioms SvelteSSR.Pkg16SpecialElements14.ctx_same

/-- info: 'SvelteSSR.Pkg16SpecialElements14.result_strip' depends on axioms: [propext] -/
#guard_msgs(whitespace := lax) in #print axioms SvelteSSR.Pkg16SpecialElements14.result_strip

/-- info: 'SvelteSSR.Pkg16SpecialElements14.content_discarded' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs(whitespace := lax) in #print axioms SvelteSSR.Pkg16SpecialElements14.content_discarded

/-- info: 'SvelteSSR.Pkg16SpecialElements14.content_in_place' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs(whitespace := lax) in #print axioms SvelteSSR.Pkg16SpecialElements14.content_in_place

/-- info: 'SvelteSSR.Pkg16SpecialElements14.calls_append' depends on axioms: [propext] -/
#guard_msgs(whitespace := lax) in #print axioms SvelteSSR.Pkg16SpecialElements14.calls_append

/-- info: 'SvelteSSR.Pkg16SpecialElements14.calls_says' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs(whitespace := lax) in #print axioms SvelteSSR.Pkg16SpecialElements14.calls_says

/-- info: 'SvelteSSR.Pkg16SpecialElements14.calls_nil' depends on axioms: [propext] -/
#guard_msgs(whitespace := lax) in #print axioms SvelteSSR.Pkg16SpecialElements14.calls_nil

/-- info: 'SvelteSSR.Pkg16SpecialElements14.calls_transform' depends on axioms: [propext] -/
#guard_msgs(whitespace := lax) in #print axioms SvelteSSR.Pkg16SpecialElements14.calls_transform

/-- info: 'SvelteSSR.Pkg16SpecialElements14.asks_rs' depends on axioms: [propext] -/
#guard_msgs(whitespace := lax) in #print axioms SvelteSSR.Pkg16SpecialElements14.asks_rs

/-- info: 'SvelteSSR.Pkg16SpecialElements14.Fresh.nil' does not depend on any axioms -/
#guard_msgs(whitespace := lax) in #print axioms SvelteSSR.Pkg16SpecialElements14.Fresh.nil

/-- info: 'SvelteSSR.Pkg16SpecialElements14.Fresh.app' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs(whitespace := lax) in #print axioms SvelteSSR.Pkg16SpecialElements14.Fresh.app

/-- info: 'SvelteSSR.Pkg16SpecialElements14.takes_ok' depends on axioms: [propext] -/
#guard_msgs(whitespace := lax) in #print axioms SvelteSSR.Pkg16SpecialElements14.takes_ok

/-- info: 'SvelteSSR.Pkg16SpecialElements14.takes_error' depends on axioms: [propext] -/
#guard_msgs(whitespace := lax) in #print axioms SvelteSSR.Pkg16SpecialElements14.takes_error

/-- info: 'SvelteSSR.Pkg16SpecialElements14.callP_quiet' depends on axioms: [propext] -/
#guard_msgs(whitespace := lax) in #print axioms SvelteSSR.Pkg16SpecialElements14.callP_quiet

/-- info: 'SvelteSSR.Pkg16SpecialElements14.mk_quiet' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs(whitespace := lax) in #print axioms SvelteSSR.Pkg16SpecialElements14.mk_quiet

/-- info: 'SvelteSSR.Pkg16SpecialElements14.close_ok' depends on axioms: [propext] -/
#guard_msgs(whitespace := lax) in #print axioms SvelteSSR.Pkg16SpecialElements14.close_ok

/-- info: 'SvelteSSR.Pkg16SpecialElements14.claimText_ok' depends on axioms: [propext] -/
#guard_msgs(whitespace := lax) in #print axioms SvelteSSR.Pkg16SpecialElements14.claimText_ok

/-- info: 'SvelteSSR.Pkg16SpecialElements14.claimTakes_ok' depends on axioms: [propext] -/
#guard_msgs(whitespace := lax) in #print axioms SvelteSSR.Pkg16SpecialElements14.claimTakes_ok

/-- info: 'SvelteSSR.Pkg16SpecialElements14.claim_el_cases' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs(whitespace := lax) in #print axioms SvelteSSR.Pkg16SpecialElements14.claim_el_cases

/-- info: 'SvelteSSR.Pkg16SpecialElements14.claim_bnd_cases' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs(whitespace := lax) in #print axioms SvelteSSR.Pkg16SpecialElements14.claim_bnd_cases

/-- info: 'SvelteSSR.Pkg16SpecialElements14.claim_hushed' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs(whitespace := lax) in #print axioms SvelteSSR.Pkg16SpecialElements14.claim_hushed

/-- info: 'SvelteSSR.Pkg16SpecialElements14.bust' depends on axioms: [propext] -/
#guard_msgs(whitespace := lax) in #print axioms SvelteSSR.Pkg16SpecialElements14.bust

/-- info: 'SvelteSSR.Pkg16SpecialElements14.Per.quiet' depends on axioms: [propext] -/
#guard_msgs(whitespace := lax) in #print axioms SvelteSSR.Pkg16SpecialElements14.Per.quiet

/-- info: 'SvelteSSR.Pkg16SpecialElements14.Per.app' depends on axioms: [propext, Quot.sound] -/
#guard_msgs(whitespace := lax) in #print axioms SvelteSSR.Pkg16SpecialElements14.Per.app

/-- info: 'SvelteSSR.Pkg16SpecialElements14.Per.mono' depends on axioms: [propext] -/
#guard_msgs(whitespace := lax) in #print axioms SvelteSSR.Pkg16SpecialElements14.Per.mono

/-- info: 'SvelteSSR.Pkg16SpecialElements14.Turn.same' depends on axioms: [propext] -/
#guard_msgs(whitespace := lax) in #print axioms SvelteSSR.Pkg16SpecialElements14.Turn.same

/-- info: 'SvelteSSR.Pkg16SpecialElements14.callOnerror_calls' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs(whitespace := lax) in #print axioms SvelteSSR.Pkg16SpecialElements14.callOnerror_calls

/-- info: 'SvelteSSR.Pkg16SpecialElements14.handle_turn' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs(whitespace := lax) in #print axioms SvelteSSR.Pkg16SpecialElements14.handle_turn

/-- info: 'SvelteSSR.Pkg16SpecialElements14.own_turn' depends on axioms: [propext] -/
#guard_msgs(whitespace := lax) in #print axioms SvelteSSR.Pkg16SpecialElements14.own_turn

/-- info: 'SvelteSSR.Pkg16SpecialElements14.round_turn' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs(whitespace := lax) in #print axioms SvelteSSR.Pkg16SpecialElements14.round_turn

/-- info: 'SvelteSSR.Pkg16SpecialElements14.own_nil' depends on axioms: [propext] -/
#guard_msgs(whitespace := lax) in #print axioms SvelteSSR.Pkg16SpecialElements14.own_nil

/-- info: 'SvelteSSR.Pkg16SpecialElements14.own_log' depends on axioms: [propext] -/
#guard_msgs(whitespace := lax) in #print axioms SvelteSSR.Pkg16SpecialElements14.own_log

/-- info: 'SvelteSSR.Pkg16SpecialElements14.calm_round' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs(whitespace := lax) in #print axioms SvelteSSR.Pkg16SpecialElements14.calm_round

/-- info: 'SvelteSSR.Pkg16SpecialElements14.round_calls' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs(whitespace := lax) in #print axioms SvelteSSR.Pkg16SpecialElements14.round_calls

/-- info: 'SvelteSSR.Pkg16SpecialElements14.round_done' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs(whitespace := lax) in #print axioms SvelteSSR.Pkg16SpecialElements14.round_done

/-- info: 'SvelteSSR.Pkg16SpecialElements14.settled_rs' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs(whitespace := lax) in #print axioms SvelteSSR.Pkg16SpecialElements14.settled_rs

/-- info: 'SvelteSSR.Pkg16SpecialElements14.ownS_sub' depends on axioms: [propext, Quot.sound] -/
#guard_msgs(whitespace := lax) in #print axioms SvelteSSR.Pkg16SpecialElements14.ownS_sub

/-- info: 'SvelteSSR.Pkg16SpecialElements14.settle_sub' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs(whitespace := lax) in #print axioms SvelteSSR.Pkg16SpecialElements14.settle_sub

/-- info: 'SvelteSSR.Pkg16SpecialElements14.Once.round' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs(whitespace := lax) in #print axioms SvelteSSR.Pkg16SpecialElements14.Once.round

/-- info: 'SvelteSSR.Pkg16SpecialElements14.Once.drain' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs(whitespace := lax) in #print axioms SvelteSSR.Pkg16SpecialElements14.Once.drain

/-- info: 'SvelteSSR.Pkg16SpecialElements14.Once.step' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs(whitespace := lax) in #print axioms SvelteSSR.Pkg16SpecialElements14.Once.step

/-- info: 'SvelteSSR.Pkg16SpecialElements14.Once.ops' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs(whitespace := lax) in #print axioms SvelteSSR.Pkg16SpecialElements14.Once.ops

/-- info: 'SvelteSSR.Pkg16SpecialElements14.asks_one' depends on axioms: [propext, Quot.sound] -/
#guard_msgs(whitespace := lax) in #print axioms SvelteSSR.Pkg16SpecialElements14.asks_one

/-- info: 'SvelteSSR.Pkg16SpecialElements14.mP_ne' does not depend on any axioms -/
#guard_msgs(whitespace := lax) in #print axioms SvelteSSR.Pkg16SpecialElements14.mP_ne

/-- info: 'SvelteSSR.Pkg16SpecialElements14.at_mis' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs(whitespace := lax) in #print axioms SvelteSSR.Pkg16SpecialElements14.at_mis

/-- info: 'SvelteSSR.Pkg16SpecialElements14.at_thr' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs(whitespace := lax) in #print axioms SvelteSSR.Pkg16SpecialElements14.at_thr

/-- info: 'SvelteSSR.Pkg16SpecialElements14.kept_ok' depends on axioms: [propext] -/
#guard_msgs(whitespace := lax) in #print axioms SvelteSSR.Pkg16SpecialElements14.kept_ok

/-- info: 'SvelteSSR.Pkg16SpecialElements14.at_asks' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs(whitespace := lax) in #print axioms SvelteSSR.Pkg16SpecialElements14.at_asks

/-- info: 'SvelteSSR.Pkg16SpecialElements14.claim_failed' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs(whitespace := lax) in #print axioms SvelteSSR.Pkg16SpecialElements14.claim_failed

/-- info: 'SvelteSSR.Pkg16SpecialElements14.callP_new' depends on axioms: [propext] -/
#guard_msgs(whitespace := lax) in #print axioms SvelteSSR.Pkg16SpecialElements14.callP_new

/-- info: 'SvelteSSR.Pkg16SpecialElements14.mk_new' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs(whitespace := lax) in #print axioms SvelteSSR.Pkg16SpecialElements14.mk_new

/-- info: 'SvelteSSR.Pkg16SpecialElements14.claim_tidy' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs(whitespace := lax) in #print axioms SvelteSSR.Pkg16SpecialElements14.claim_tidy

/-- info: 'SvelteSSR.Pkg16SpecialElements14.hydrate_ok' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs(whitespace := lax) in #print axioms SvelteSSR.Pkg16SpecialElements14.hydrate_ok

/-- info: 'SvelteSSR.Pkg16SpecialElements14.rootOf_ok' depends on axioms: [propext] -/
#guard_msgs(whitespace := lax) in #print axioms SvelteSSR.Pkg16SpecialElements14.rootOf_ok

/-- info: 'SvelteSSR.Pkg16SpecialElements14.failed_onerror_once' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs(whitespace := lax) in #print axioms SvelteSSR.Pkg16SpecialElements14.failed_onerror_once

/-- info: 'SvelteSSR.Pkg16SpecialElements14.failed_onerror' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs(whitespace := lax) in #print axioms SvelteSSR.Pkg16SpecialElements14.failed_onerror

/-- info: 'SvelteSSR.Pkg16SpecialElements14.mismatch' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs(whitespace := lax) in #print axioms SvelteSSR.Pkg16SpecialElements14.mismatch

/-- info: 'SvelteSSR.Pkg16SpecialElements14.user_exception' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs(whitespace := lax) in #print axioms SvelteSSR.Pkg16SpecialElements14.user_exception

/-- info: 'SvelteSSR.Pkg16SpecialElements14.exception_handled' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs(whitespace := lax) in #print axioms SvelteSSR.Pkg16SpecialElements14.exception_handled

/-- info: 'SvelteSSR.Pkg16SpecialElements14.claim_pending' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs(whitespace := lax) in #print axioms SvelteSSR.Pkg16SpecialElements14.claim_pending

/-- info: 'SvelteSSR.Pkg16SpecialElements14.claim_old' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs(whitespace := lax) in #print axioms SvelteSSR.Pkg16SpecialElements14.claim_old

/-- info: 'SvelteSSR.Pkg16SpecialElements14.load_step' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs(whitespace := lax) in #print axioms SvelteSSR.Pkg16SpecialElements14.load_step

/-- info: 'SvelteSSR.Pkg16SpecialElements14.still_round' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs(whitespace := lax) in #print axioms SvelteSSR.Pkg16SpecialElements14.still_round

/-- info: 'SvelteSSR.Pkg16SpecialElements14.apart_step' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs(whitespace := lax) in #print axioms SvelteSSR.Pkg16SpecialElements14.apart_step

/-- info: 'SvelteSSR.Pkg16SpecialElements14.mk_ready' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs(whitespace := lax) in #print axioms SvelteSSR.Pkg16SpecialElements14.mk_ready

/-- info: 'SvelteSSR.Pkg16SpecialElements14.handle_ready' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs(whitespace := lax) in #print axioms SvelteSSR.Pkg16SpecialElements14.handle_ready

/-- info: 'SvelteSSR.Pkg16SpecialElements14.round_ready' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs(whitespace := lax) in #print axioms SvelteSSR.Pkg16SpecialElements14.round_ready

/-- info: 'SvelteSSR.Pkg16SpecialElements14.drain_ready' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs(whitespace := lax) in #print axioms SvelteSSR.Pkg16SpecialElements14.drain_ready

/-- info: 'SvelteSSR.Pkg16SpecialElements14.pending_ready' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs(whitespace := lax) in #print axioms SvelteSSR.Pkg16SpecialElements14.pending_ready

/-- info: 'SvelteSSR.Pkg16SpecialElements14.idle_waits' depends on axioms: [propext] -/
#guard_msgs(whitespace := lax) in #print axioms SvelteSSR.Pkg16SpecialElements14.idle_waits

/-- info: 'SvelteSSR.Pkg16SpecialElements14.ready_shown' depends on axioms: [propext] -/
#guard_msgs(whitespace := lax) in #print axioms SvelteSSR.Pkg16SpecialElements14.ready_shown

/-- info: 'SvelteSSR.Pkg16SpecialElements14.settle_idle' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs(whitespace := lax) in #print axioms SvelteSSR.Pkg16SpecialElements14.settle_idle

/-- info: 'SvelteSSR.Pkg16SpecialElements14.pending_shown' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs(whitespace := lax) in #print axioms SvelteSSR.Pkg16SpecialElements14.pending_shown

/-- info: 'SvelteSSR.Pkg16SpecialElements14.new_ids' depends on axioms: [propext] -/
#guard_msgs(whitespace := lax) in #print axioms SvelteSSR.Pkg16SpecialElements14.new_ids

/-- info: 'SvelteSSR.Pkg16SpecialElements14.rs_ids' depends on axioms: [propext] -/
#guard_msgs(whitespace := lax) in #print axioms SvelteSSR.Pkg16SpecialElements14.rs_ids

/-- info: 'SvelteSSR.Pkg16SpecialElements14.tidy_due_none' depends on axioms: [propext] -/
#guard_msgs(whitespace := lax) in #print axioms SvelteSSR.Pkg16SpecialElements14.tidy_due_none

/-- info: 'SvelteSSR.Pkg16SpecialElements14.tidy_due' depends on axioms: [propext, Quot.sound] -/
#guard_msgs(whitespace := lax) in #print axioms SvelteSSR.Pkg16SpecialElements14.tidy_due

/-- info: 'SvelteSSR.Pkg16SpecialElements14.own_stays' depends on axioms: [propext] -/
#guard_msgs(whitespace := lax) in #print axioms SvelteSSR.Pkg16SpecialElements14.own_stays

/-- info: 'SvelteSSR.Pkg16SpecialElements14.handle_ids' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs(whitespace := lax) in #print axioms SvelteSSR.Pkg16SpecialElements14.handle_ids

/-- info: 'SvelteSSR.Pkg16SpecialElements14.round_stays' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs(whitespace := lax) in #print axioms SvelteSSR.Pkg16SpecialElements14.round_stays

/-- info: 'SvelteSSR.Pkg16SpecialElements14.drain_ids' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs(whitespace := lax) in #print axioms SvelteSSR.Pkg16SpecialElements14.drain_ids

/-- info: 'SvelteSSR.Pkg16SpecialElements14.ops_none' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs(whitespace := lax) in #print axioms SvelteSSR.Pkg16SpecialElements14.ops_none

/-- info: 'SvelteSSR.Pkg16SpecialElements14.failed_onerror_or_destroyed' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs(whitespace := lax) in #print axioms SvelteSSR.Pkg16SpecialElements14.failed_onerror_or_destroyed

/-- info: 'SvelteSSR.Pkg16SpecialElements14.Examples.reach' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs(whitespace := lax) in #print axioms SvelteSSR.Pkg16SpecialElements14.Examples.reach

/-- info: 'SvelteSSR.Pkg16SpecialElements14.Examples.threw' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs(whitespace := lax) in #print axioms SvelteSSR.Pkg16SpecialElements14.Examples.threw

/-- info: 'SvelteSSR.Pkg16SpecialElements14.pending_exception' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs(whitespace := lax) in #print axioms SvelteSSR.Pkg16SpecialElements14.pending_exception
