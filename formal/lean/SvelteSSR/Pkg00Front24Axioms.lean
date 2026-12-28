/-
  Annex D.7 (SvelteSSR), work package 00-front-24: the axioms that its theorems use, and those of the theorems that it adds to package 00-front-22.
-/
import SvelteSSR.Pkg00Front24Examples

/-- info: 'SvelteSSR.Pkg00Front24.sync_split' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSSR.Pkg00Front24.sync_split

/-- info: 'SvelteSSR.Pkg00Front24.mem_eraseDups' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSSR.Pkg00Front24.mem_eraseDups

/-- info: 'SvelteSSR.Pkg00Front24.fresh_mem' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSSR.Pkg00Front24.fresh_mem

/-- info: 'SvelteSSR.Pkg00Front24.sync_mem' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSSR.Pkg00Front24.sync_mem

/-- info: 'SvelteSSR.Pkg00Front24.nodup_eraseDups' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSSR.Pkg00Front24.nodup_eraseDups

/-- info: 'SvelteSSR.Pkg00Front24.sync_nodup' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSSR.Pkg00Front24.sync_nodup

/-- info: 'SvelteSSR.Pkg00Front24.mem_rs' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSSR.Pkg00Front24.mem_rs

/-- info: 'SvelteSSR.Pkg00Front24.walk_der' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSSR.Pkg00Front24.walk_der

/-- info: 'SvelteSSR.Pkg00Front24.walk_blk' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSSR.Pkg00Front24.walk_blk

/-- info: 'SvelteSSR.Pkg00Front24.walk_mono' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSSR.Pkg00Front24.walk_mono

/-- info: 'SvelteSSR.Pkg00Front24.newest_le' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSSR.Pkg00Front24.newest_le

/-- info: 'SvelteSSR.Pkg00Front24.depth_top' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSSR.Pkg00Front24.depth_top

/-- info: 'SvelteSSR.Pkg00Front24.lookup_app' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSSR.Pkg00Front24.lookup_app

/-- info: 'SvelteSSR.Pkg00Front24.key_eq' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSSR.Pkg00Front24.key_eq

/-- info: 'SvelteSSR.Pkg00Front24.has_two' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSSR.Pkg00Front24.has_two

/-- info: 'SvelteSSR.Pkg00Front24.sigs_way' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSSR.Pkg00Front24.sigs_way

/-- info: 'SvelteSSR.Pkg00Front24.eager_mem' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSSR.Pkg00Front24.eager_mem

/-- info: 'SvelteSSR.Pkg00Front24.in_app' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSSR.Pkg00Front24.in_app

/-- info: 'SvelteSSR.Pkg00Front24.mark_eag' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSSR.Pkg00Front24.mark_eag

/-- info: 'SvelteSSR.Pkg00Front24.blk_in' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSSR.Pkg00Front24.blk_in

/-- info: 'SvelteSSR.Pkg00Front24.eags_mark' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSSR.Pkg00Front24.eags_mark

/-- info: 'SvelteSSR.Pkg00Front24.eags_markL' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSSR.Pkg00Front24.eags_markL

/-- info: 'SvelteSSR.Pkg00Front24.eags_markI' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSSR.Pkg00Front24.eags_markI

/-- info: 'SvelteSSR.Pkg00Front24.skip_eags' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSSR.Pkg00Front24.skip_eags

/-- info: 'SvelteSSR.Pkg00Front24.edgesI_mem' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSSR.Pkg00Front24.edgesI_mem

/-- info: 'SvelteSSR.Pkg00Front24.eagsL_append' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSSR.Pkg00Front24.eagsL_append

/-- info: 'SvelteSSR.Pkg00Front24.eags_stp' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSSR.Pkg00Front24.eags_stp

/-- info: 'SvelteSSR.Pkg00Front24.eags_stpL' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSSR.Pkg00Front24.eags_stpL

/-- info: 'SvelteSSR.Pkg00Front24.eags_stpI' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSSR.Pkg00Front24.eags_stpI

/-- info: 'SvelteSSR.Pkg00Front24.con_ed' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSSR.Pkg00Front24.con_ed

/-- info: 'SvelteSSR.Pkg00Front24.touch_ed' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSSR.Pkg00Front24.touch_ed

/-- info: 'SvelteSSR.Pkg00Front24.edgesOf_ed' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSSR.Pkg00Front24.edgesOf_ed

/-- info: 'SvelteSSR.Pkg00Front24.edges_ed' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSSR.Pkg00Front24.edges_ed

/-- info: 'SvelteSSR.Pkg00Front24.edgesL_ed' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSSR.Pkg00Front24.edgesL_ed

/-- info: 'SvelteSSR.Pkg00Front24.edgesI_ed' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSSR.Pkg00Front24.edgesI_ed

/-- info: 'SvelteSSR.Pkg00Front24.links_sync' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSSR.Pkg00Front24.links_sync

/-- info: 'SvelteSSR.Pkg00Front24.sync_in' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSSR.Pkg00Front24.sync_in

/-- info: 'SvelteSSR.Pkg00Front24.eager_turn' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSSR.Pkg00Front24.eager_turn

/-- info: 'SvelteSSR.Pkg00Front24.eags_calm' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSSR.Pkg00Front24.eags_calm

/-- info: 'SvelteSSR.Pkg00Front24.eags_calmL' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSSR.Pkg00Front24.eags_calmL

/-- info: 'SvelteSSR.Pkg00Front24.eager_step' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSSR.Pkg00Front24.eager_step

/-- info: 'SvelteSSR.Pkg00Front24.rounds_throws' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSSR.Pkg00Front24.rounds_throws

/-- info: 'SvelteSSR.Pkg00Front24.used_mono' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSSR.Pkg00Front24.used_mono

/-- info: 'SvelteSSR.Pkg00Front24.batch_rounds' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSSR.Pkg00Front24.batch_rounds

/-- info: 'SvelteSSR.Pkg00Front24.flush_mono' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSSR.Pkg00Front24.flush_mono

/-- info: 'SvelteSSR.Pkg00Front24.flush_throws' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSSR.Pkg00Front24.flush_throws

/-- info: 'SvelteSSR.Pkg00Front24.quit_eff' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSSR.Pkg00Front24.quit_eff

/-- info: 'SvelteSSR.Pkg00Front24.used_ends' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSSR.Pkg00Front24.used_ends

/-- info: 'SvelteSSR.Pkg00Front24.throws_of' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSSR.Pkg00Front24.throws_of

/-- info: 'SvelteSSR.Pkg00Front24.flush_throws_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSSR.Pkg00Front24.flush_throws_iff

/-- info: 'SvelteSSR.Pkg00Front24.enter_same' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSSR.Pkg00Front24.enter_same

/-- info: 'SvelteSSR.Pkg00Front24.enter_sameL' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSSR.Pkg00Front24.enter_sameL

/-- info: 'SvelteSSR.Pkg00Front24.round_enters' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSSR.Pkg00Front24.round_enters

/-- info: 'SvelteSSR.Pkg00Front24.quiet_quit' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSSR.Pkg00Front24.quiet_quit

/-- info: 'SvelteSSR.Pkg00Front24.quit_ok' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSSR.Pkg00Front24.quit_ok

/-- info: 'SvelteSSR.Pkg00Front24.quit_dom' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSSR.Pkg00Front24.quit_dom

/-- info: 'SvelteSSR.Pkg00Front24.opT_ok' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSSR.Pkg00Front24.opT_ok

/-- info: 'SvelteSSR.Pkg00Front24.opsT_ok' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSSR.Pkg00Front24.opsT_ok

/-- info: 'SvelteSSR.Pkg00Front24.reachT_ok' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSSR.Pkg00Front24.reachT_ok

/-- info: 'SvelteSSR.Pkg00Front24.ops_same' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSSR.Pkg00Front24.ops_same

/-- info: 'SvelteSSR.Pkg00Front24.client_same' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSSR.Pkg00Front24.client_same

/-- info: 'SvelteSSR.Pkg00Front24.hydrate_same' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSSR.Pkg00Front24.hydrate_same

/-- info: 'SvelteSSR.Pkg00Front24.throw_flush' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSSR.Pkg00Front24.throw_flush

/-- info: 'SvelteSSR.Pkg00Front24.throw_rest' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSSR.Pkg00Front24.throw_rest

/-- info: 'SvelteSSR.Pkg00Front24.throw_wake' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSSR.Pkg00Front24.throw_wake

/-- info: 'SvelteSSR.Pkg00Front24.throw_settled' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSSR.Pkg00Front24.throw_settled

/-- info: 'SvelteSSR.Pkg00Front24.plainL_append' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSSR.Pkg00Front24.plainL_append

/-- info: 'SvelteSSR.Pkg00Front24.oldL_append' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSSR.Pkg00Front24.oldL_append

/-- info: 'SvelteSSR.Pkg00Front24.claimM_some' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSSR.Pkg00Front24.claimM_some

/-- info: 'SvelteSSR.Pkg00Front24.ends_some' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSSR.Pkg00Front24.ends_some

/-- info: 'SvelteSSR.Pkg00Front24.between_some' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSSR.Pkg00Front24.between_some

/-- info: 'SvelteSSR.Pkg00Front24.between_keeps' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSSR.Pkg00Front24.between_keeps

/-- info: 'SvelteSSR.Pkg00Front24.until_some' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSSR.Pkg00Front24.until_some

/-- info: 'SvelteSSR.Pkg00Front24.claimHtml_some' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSSR.Pkg00Front24.claimHtml_some

/-- info: 'SvelteSSR.Pkg00Front24.adoptText_keeps' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSSR.Pkg00Front24.adoptText_keeps

/-- info: 'SvelteSSR.Pkg00Front24.adopt_keeps' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSSR.Pkg00Front24.adopt_keeps

/-- info: 'SvelteSSR.Pkg00Front24.adoptL_keeps' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSSR.Pkg00Front24.adoptL_keeps

/-- info: 'SvelteSSR.Pkg00Front24.mend_client' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSSR.Pkg00Front24.mend_client

/-- info: 'SvelteSSR.Pkg00Front24.between_shows' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSSR.Pkg00Front24.between_shows

/-- info: 'SvelteSSR.Pkg00Front24.adopt_dom' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSSR.Pkg00Front24.adopt_dom

/-- info: 'SvelteSSR.Pkg00Front24.adoptL_dom' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSSR.Pkg00Front24.adoptL_dom

/-- info: 'SvelteSSR.Pkg00Front24.glue_map' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSSR.Pkg00Front24.glue_map

/-- info: 'SvelteSSR.Pkg00Front24.opens_map' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSSR.Pkg00Front24.opens_map

/-- info: 'SvelteSSR.Pkg00Front24.adopt_map' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSSR.Pkg00Front24.adopt_map

/-- info: 'SvelteSSR.Pkg00Front24.adoptL_map' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSSR.Pkg00Front24.adoptL_map

/-- info: 'SvelteSSR.Pkg00Front24.plain_cons' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSSR.Pkg00Front24.plain_cons

/-- info: 'SvelteSSR.Pkg00Front24.claimM_plain' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSSR.Pkg00Front24.claimM_plain

/-- info: 'SvelteSSR.Pkg00Front24.ends_plain' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSSR.Pkg00Front24.ends_plain

/-- info: 'SvelteSSR.Pkg00Front24.plain_take' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSSR.Pkg00Front24.plain_take

/-- info: 'SvelteSSR.Pkg00Front24.stop_com' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSSR.Pkg00Front24.stop_com

/-- info: 'SvelteSSR.Pkg00Front24.claims_between' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSSR.Pkg00Front24.claims_between

/-- info: 'SvelteSSR.Pkg00Front24.isHtml_iff' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSSR.Pkg00Front24.isHtml_iff

/-- info: 'SvelteSSR.Pkg00Front24.claims_text' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSSR.Pkg00Front24.claims_text

/-- info: 'SvelteSSR.Pkg00Front24.claims_el' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSSR.Pkg00Front24.claims_el

/-- info: 'SvelteSSR.Pkg00Front24.claims_item' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSSR.Pkg00Front24.claims_item

/-- info: 'SvelteSSR.Pkg00Front24.claims_cons' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSSR.Pkg00Front24.claims_cons

/-- info: 'SvelteSSR.Pkg00Front24.items_ok' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSSR.Pkg00Front24.items_ok

/-- info: 'SvelteSSR.Pkg00Front24.inst_nil' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSSR.Pkg00Front24.inst_nil

/-- info: 'SvelteSSR.Pkg00Front24.stops_inst' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSSR.Pkg00Front24.stops_inst

/-- info: 'SvelteSSR.Pkg00Front24.blk1_eq' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSSR.Pkg00Front24.blk1_eq

/-- info: 'SvelteSSR.Pkg00Front24.claims_branch' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSSR.Pkg00Front24.claims_branch

/-- info: 'SvelteSSR.Pkg00Front24.adopt_server' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSSR.Pkg00Front24.adopt_server

/-- info: 'SvelteSSR.Pkg00Front24.adoptL_server' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSSR.Pkg00Front24.adoptL_server

/-- info: 'SvelteSSR.Pkg00Front24.root_some' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSSR.Pkg00Front24.root_some

/-- info: 'SvelteSSR.Pkg00Front24.root_plain' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSSR.Pkg00Front24.root_plain

/-- info: 'SvelteSSR.Pkg00Front24.hydrate_keeps' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSSR.Pkg00Front24.hydrate_keeps

/-- info: 'SvelteSSR.Pkg00Front24.hydrate_dom' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSSR.Pkg00Front24.hydrate_dom

/-- info: 'SvelteSSR.Pkg00Front24.hydrate_adopts' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSSR.Pkg00Front24.hydrate_adopts

/-- info: 'SvelteSSR.Pkg00Front24.sameS_cons' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSSR.Pkg00Front24.sameS_cons

/-- info: 'SvelteSSR.Pkg00Front24.sameS_el' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSSR.Pkg00Front24.sameS_el

/-- info: 'SvelteSSR.Pkg00Front24.sameS_comp' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSSR.Pkg00Front24.sameS_comp

/-- info: 'SvelteSSR.Pkg00Front24.sameS_ifb' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSSR.Pkg00Front24.sameS_ifb

/-- info: 'SvelteSSR.Pkg00Front24.sameS_each' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSSR.Pkg00Front24.sameS_each

/-- info: 'SvelteSSR.Pkg00Front24.sameS_deep' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSSR.Pkg00Front24.sameS_deep

/-- info: 'SvelteSSR.Pkg00Front24.SameL.snoc' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSSR.Pkg00Front24.SameL.snoc

/-- info: 'SvelteSSR.Pkg00Front24.same_iter' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSSR.Pkg00Front24.same_iter

/-- info: 'SvelteSSR.Pkg00Front24.deeperS' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSSR.Pkg00Front24.deeperS

/-- info: 'SvelteSSR.Pkg00Front24.deeperSL' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSSR.Pkg00Front24.deeperSL

/-- info: 'SvelteSSR.Pkg00Front24.see_fuel' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSSR.Pkg00Front24.see_fuel

/-- info: 'SvelteSSR.Pkg00Front24.settled_fuel' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSSR.Pkg00Front24.settled_fuel

/-- info: 'SvelteSSR.Pkg00Front24.batch_fuel' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSSR.Pkg00Front24.batch_fuel

/-- info: 'SvelteSSR.Pkg00Front24.flush_fuel' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSSR.Pkg00Front24.flush_fuel

/-- info: 'SvelteSSR.Pkg00Front24.shown_dom' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSSR.Pkg00Front24.shown_dom

/-- info: 'SvelteSSR.Pkg00Front24.opT_around' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSSR.Pkg00Front24.opT_around

/-- info: 'SvelteSSR.Pkg00Front24.client_page' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSSR.Pkg00Front24.client_page

/-- info: 'SvelteSSR.Pkg00Front24.hydrate_page' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSSR.Pkg00Front24.hydrate_page

/-- info: 'SvelteSSR.Pkg00Front24.ord_place' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSSR.Pkg00Front24.ord_place

/-- info: 'SvelteSSR.Pkg00Front24.ord_placeL' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSSR.Pkg00Front24.ord_placeL

/-- info: 'SvelteSSR.Pkg00Front24.ordL_eq' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSSR.Pkg00Front24.ordL_eq

/-- info: 'SvelteSSR.Pkg00Front24.logs_fn' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSSR.Pkg00Front24.logs_fn

/-- info: 'SvelteSSR.Pkg00Front24.logs_close' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSSR.Pkg00Front24.logs_close

/-- info: 'SvelteSSR.Pkg00Front24.effs_src' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSSR.Pkg00Front24.effs_src

/-- info: 'SvelteSSR.Pkg00Front24.src_l' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSSR.Pkg00Front24.src_l

/-- info: 'SvelteSSR.Pkg00Front24.labs_script' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSSR.Pkg00Front24.labs_script

/-- info: 'SvelteSSR.Pkg00Front24.each_append' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSSR.Pkg00Front24.each_append

/-- info: 'SvelteSSR.Pkg00Front24.each_imp' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSSR.Pkg00Front24.each_imp

/-- info: 'SvelteSSR.Pkg00Front24.specs_map'' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSSR.Pkg00Front24.specs_map'

/-- info: 'SvelteSSR.Pkg00Front24.specs_mapL'' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSSR.Pkg00Front24.specs_mapL'

/-- info: 'SvelteSSR.Pkg00Front24.mark_spec' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSSR.Pkg00Front24.mark_spec

/-- info: 'SvelteSSR.Pkg00Front24.keys_create' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSSR.Pkg00Front24.keys_create

/-- info: 'SvelteSSR.Pkg00Front24.sc_specs' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSSR.Pkg00Front24.sc_specs

/-- info: 'SvelteSSR.Pkg00Front24.sc_lates' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSSR.Pkg00Front24.sc_lates

/-- info: 'SvelteSSR.Pkg00Front24.inst_create' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSSR.Pkg00Front24.inst_create

/-- info: 'SvelteSSR.Pkg00Front24.instL_create' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSSR.Pkg00Front24.instL_create

/-- info: 'SvelteSSR.Pkg00Front24.item_create' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSSR.Pkg00Front24.item_create

/-- info: 'SvelteSSR.Pkg00Front24.mark_todo' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSSR.Pkg00Front24.mark_todo

/-- info: 'SvelteSSR.Pkg00Front24.tame_mark' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSSR.Pkg00Front24.tame_mark

/-- info: 'SvelteSSR.Pkg00Front24.tame_id' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSSR.Pkg00Front24.tame_id

/-- info: 'SvelteSSR.Pkg00Front24.stop_e' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSSR.Pkg00Front24.stop_e

/-- info: 'SvelteSSR.Pkg00Front24.stop_map' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSSR.Pkg00Front24.stop_map

/-- info: 'SvelteSSR.Pkg00Front24.stop_mapL' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSSR.Pkg00Front24.stop_mapL

/-- info: 'SvelteSSR.Pkg00Front24.presR_map' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSSR.Pkg00Front24.presR_map

/-- info: 'SvelteSSR.Pkg00Front24.latesR_map' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSSR.Pkg00Front24.latesR_map

/-- info: 'SvelteSSR.Pkg00Front24.key_map' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSSR.Pkg00Front24.key_map

/-- info: 'SvelteSSR.Pkg00Front24.any_key' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSSR.Pkg00Front24.any_key

/-- info: 'SvelteSSR.Pkg00Front24.gone_map' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSSR.Pkg00Front24.gone_map

/-- info: 'SvelteSSR.Pkg00Front24.rest_map' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSSR.Pkg00Front24.rest_map

/-- info: 'SvelteSSR.Pkg00Front24.restL_map' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSSR.Pkg00Front24.restL_map

/-- info: 'SvelteSSR.Pkg00Front24.restF_map' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSSR.Pkg00Front24.restF_map

/-- info: 'SvelteSSR.Pkg00Front24.restS_map' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSSR.Pkg00Front24.restS_map

/-- info: 'SvelteSSR.Pkg00Front24.any_map' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSSR.Pkg00Front24.any_map

/-- info: 'SvelteSSR.Pkg00Front24.any_r' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSSR.Pkg00Front24.any_r

/-- info: 'SvelteSSR.Pkg00Front24.any_e' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSSR.Pkg00Front24.any_e

/-- info: 'SvelteSSR.Pkg00Front24.todo_map' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSSR.Pkg00Front24.todo_map

/-- info: 'SvelteSSR.Pkg00Front24.todo_mapL' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSSR.Pkg00Front24.todo_mapL

/-- info: 'SvelteSSR.Pkg00Front24.split_none' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSSR.Pkg00Front24.split_none

/-- info: 'SvelteSSR.Pkg00Front24.split_some' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSSR.Pkg00Front24.split_some

/-- info: 'SvelteSSR.Pkg00Front24.stp_none' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSSR.Pkg00Front24.stp_none

/-- info: 'SvelteSSR.Pkg00Front24.stp_noneL' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSSR.Pkg00Front24.stp_noneL

/-- info: 'SvelteSSR.Pkg00Front24.presR_none' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSSR.Pkg00Front24.presR_none

/-- info: 'SvelteSSR.Pkg00Front24.latesR_none' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSSR.Pkg00Front24.latesR_none

/-- info: 'SvelteSSR.Pkg00Front24.rest_none' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSSR.Pkg00Front24.rest_none

/-- info: 'SvelteSSR.Pkg00Front24.rest_noneL' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSSR.Pkg00Front24.rest_noneL

/-- info: 'SvelteSSR.Pkg00Front24.keys_quiet' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSSR.Pkg00Front24.keys_quiet

/-- info: 'SvelteSSR.Pkg00Front24.as_quiet' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSSR.Pkg00Front24.as_quiet

/-- info: 'SvelteSSR.Pkg00Front24.sc_quiet' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSSR.Pkg00Front24.sc_quiet

/-- info: 'SvelteSSR.Pkg00Front24.inst_quiet' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSSR.Pkg00Front24.inst_quiet

/-- info: 'SvelteSSR.Pkg00Front24.instL_quiet' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSSR.Pkg00Front24.instL_quiet

/-- info: 'SvelteSSR.Pkg00Front24.items_idle' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSSR.Pkg00Front24.items_idle

/-- info: 'SvelteSSR.Pkg00Front24.find_map' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSSR.Pkg00Front24.find_map

/-- info: 'SvelteSSR.Pkg00Front24.restF_of' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSSR.Pkg00Front24.restF_of

/-- info: 'SvelteSSR.Pkg00Front24.restF_to' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSSR.Pkg00Front24.restF_to

/-- info: 'SvelteSSR.Pkg00Front24.any_find' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSSR.Pkg00Front24.any_find

/-- info: 'SvelteSSR.Pkg00Front24.flat_congr'' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSSR.Pkg00Front24.flat_congr'

/-- info: 'SvelteSSR.Pkg00Front24.fmap_congr' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSSR.Pkg00Front24.fmap_congr

/-- info: 'SvelteSSR.Pkg00Front24.pick_cons' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSSR.Pkg00Front24.pick_cons

/-- info: 'SvelteSSR.Pkg00Front24.pick_rest' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSSR.Pkg00Front24.pick_rest

/-- info: 'SvelteSSR.Pkg00Front24.runB_rest' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSSR.Pkg00Front24.runB_rest

/-- info: 'SvelteSSR.Pkg00Front24.presR_app' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSSR.Pkg00Front24.presR_app

/-- info: 'SvelteSSR.Pkg00Front24.latesR_app' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSSR.Pkg00Front24.latesR_app

/-- info: 'SvelteSSR.Pkg00Front24.rest_step' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSSR.Pkg00Front24.rest_step

/-- info: 'SvelteSSR.Pkg00Front24.rest_stepL' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSSR.Pkg00Front24.rest_stepL

/-- info: 'SvelteSSR.Pkg00Front24.countP_r' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSSR.Pkg00Front24.countP_r

/-- info: 'SvelteSSR.Pkg00Front24.countP_e' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSSR.Pkg00Front24.countP_e

/-- info: 'SvelteSSR.Pkg00Front24.countP_any' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSSR.Pkg00Front24.countP_any

/-- info: 'SvelteSSR.Pkg00Front24.cnt_map' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSSR.Pkg00Front24.cnt_map

/-- info: 'SvelteSSR.Pkg00Front24.cnt_mapL' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSSR.Pkg00Front24.cnt_mapL

/-- info: 'SvelteSSR.Pkg00Front24.toNat_le' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSSR.Pkg00Front24.toNat_le

/-- info: 'SvelteSSR.Pkg00Front24.cnt_size' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSSR.Pkg00Front24.cnt_size

/-- info: 'SvelteSSR.Pkg00Front24.cnt_sizeL' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSSR.Pkg00Front24.cnt_sizeL

/-- info: 'SvelteSSR.Pkg00Front24.size_res' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSSR.Pkg00Front24.size_res

/-- info: 'SvelteSSR.Pkg00Front24.size_resL' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSSR.Pkg00Front24.size_resL

/-- info: 'SvelteSSR.Pkg00Front24.keys_cnt' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSSR.Pkg00Front24.keys_cnt

/-- info: 'SvelteSSR.Pkg00Front24.inst_cnt' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSSR.Pkg00Front24.inst_cnt

/-- info: 'SvelteSSR.Pkg00Front24.instL_cnt' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSSR.Pkg00Front24.instL_cnt

/-- info: 'SvelteSSR.Pkg00Front24.cntL_append' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSSR.Pkg00Front24.cntL_append

/-- info: 'SvelteSSR.Pkg00Front24.cnt_find' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSSR.Pkg00Front24.cnt_find

/-- info: 'SvelteSSR.Pkg00Front24.cnt_pick' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSSR.Pkg00Front24.cnt_pick

/-- info: 'SvelteSSR.Pkg00Front24.runB_cnt' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSSR.Pkg00Front24.runB_cnt

/-- info: 'SvelteSSR.Pkg00Front24.cnt_step' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSSR.Pkg00Front24.cnt_step

/-- info: 'SvelteSSR.Pkg00Front24.cnt_stepL' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSSR.Pkg00Front24.cnt_stepL

/-- info: 'SvelteSSR.Pkg00Front24.cnt_none' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSSR.Pkg00Front24.cnt_none

/-- info: 'SvelteSSR.Pkg00Front24.cnt_noneL' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSSR.Pkg00Front24.cnt_noneL

/-- info: 'SvelteSSR.Pkg00Front24.visits_rest' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSSR.Pkg00Front24.visits_rest

/-- info: 'SvelteSSR.Pkg00Front24.off_none' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSSR.Pkg00Front24.off_none

/-- info: 'SvelteSSR.Pkg00Front24.off_noneL' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSSR.Pkg00Front24.off_noneL

/-- info: 'SvelteSSR.Pkg00Front24.stop_res' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSSR.Pkg00Front24.stop_res

/-- info: 'SvelteSSR.Pkg00Front24.stop_resL' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSSR.Pkg00Front24.stop_resL

/-- info: 'SvelteSSR.Pkg00Front24.key_res' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSSR.Pkg00Front24.key_res

/-- info: 'SvelteSSR.Pkg00Front24.gone_res' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSSR.Pkg00Front24.gone_res

/-- info: 'SvelteSSR.Pkg00Front24.find_res' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSSR.Pkg00Front24.find_res

/-- info: 'SvelteSSR.Pkg00Front24.each_flat' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSSR.Pkg00Front24.each_flat

/-- info: 'SvelteSSR.Pkg00Front24.kids_rest' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSSR.Pkg00Front24.kids_rest

/-- info: 'SvelteSSR.Pkg00Front24.items_rest' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSSR.Pkg00Front24.items_rest

/-- info: 'SvelteSSR.Pkg00Front24.items_del' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSSR.Pkg00Front24.items_del

/-- info: 'SvelteSSR.Pkg00Front24.lbls_append' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSSR.Pkg00Front24.lbls_append

/-- info: 'SvelteSSR.Pkg00Front24.blk_rest' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSSR.Pkg00Front24.blk_rest

/-- info: 'SvelteSSR.Pkg00Front24.pres_order' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSSR.Pkg00Front24.pres_order

/-- info: 'SvelteSSR.Pkg00Front24.lates_all' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSSR.Pkg00Front24.lates_all

/-- info: 'SvelteSSR.Pkg00Front24.stops_sub' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSSR.Pkg00Front24.stops_sub

/-- info: 'SvelteSSR.Pkg00Front24.specs_src' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSSR.Pkg00Front24.specs_src

/-- info: 'SvelteSSR.Pkg00Front24.sel_keys' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSSR.Pkg00Front24.sel_keys

/-- info: 'SvelteSSR.Pkg00Front24.stop_del' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSSR.Pkg00Front24.stop_del

/-- info: 'SvelteSSR.Pkg00Front24.stop_delL' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSSR.Pkg00Front24.stop_delL

/-- info: 'SvelteSSR.Pkg00Front24.rest_tr' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSSR.Pkg00Front24.rest_tr

/-- info: 'SvelteSSR.Pkg00Front24.rest_trL' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSSR.Pkg00Front24.rest_trL

/-- info: 'SvelteSSR.Pkg00Front24.round_order' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSSR.Pkg00Front24.round_order

/-- info: 'SvelteSSR.Pkg00Front24.items_find' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSSR.Pkg00Front24.items_find

/-- info: 'SvelteSSR.Pkg00Front24.lates_src' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSSR.Pkg00Front24.lates_src

/-- info: 'SvelteSSR.Pkg00Front24.find_src' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSSR.Pkg00Front24.find_src

/-- info: 'SvelteSSR.Pkg00Front24.find_srcL' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSSR.Pkg00Front24.find_srcL

/-- info: 'SvelteSSR.Pkg00Front24.runB_again' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSSR.Pkg00Front24.runB_again

/-- info: 'SvelteSSR.Pkg00Front24.AgainB.mono' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSSR.Pkg00Front24.AgainB.mono

/-- info: 'SvelteSSR.Pkg00Front24.items_again' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSSR.Pkg00Front24.items_again

/-- info: 'SvelteSSR.Pkg00Front24.stp_again' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSSR.Pkg00Front24.stp_again

/-- info: 'SvelteSSR.Pkg00Front24.stp_againL' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSSR.Pkg00Front24.stp_againL

/-- info: 'SvelteSSR.Pkg00Front24.eloop_order' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSSR.Pkg00Front24.eloop_order

/-- info: 'SvelteSSR.Pkg00Front24.turn_order' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSSR.Pkg00Front24.turn_order

/-- info: 'SvelteSSR.Pkg00Front24.turns_order' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSSR.Pkg00Front24.turns_order

/-- info: 'SvelteSSR.Pkg00Front24.items_com' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSSR.Pkg00Front24.items_com

/-- info: 'SvelteSSR.Pkg00Front24.blk_com' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSSR.Pkg00Front24.blk_com

/-- info: 'SvelteSSR.Pkg00Front24.com_order' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSSR.Pkg00Front24.com_order

/-- info: 'SvelteSSR.Pkg00Front24.com_orderL' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSSR.Pkg00Front24.com_orderL

/-- info: 'SvelteSSR.Pkg00Front24.rounds_order' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSSR.Pkg00Front24.rounds_order

/-- info: 'SvelteSSR.Pkg00Front24.batch_order' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSSR.Pkg00Front24.batch_order

/-- info: 'SvelteSSR.Pkg00Front24.flush_order' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSSR.Pkg00Front24.flush_order

/-- info: 'SvelteSSR.Pkg00Front24.fire_logs' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSSR.Pkg00Front24.fire_logs

/-- info: 'SvelteSSR.Pkg00Front24.op_order' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSSR.Pkg00Front24.op_order

/-- info: 'SvelteSSR.Pkg00Front24.ops_order' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSSR.Pkg00Front24.ops_order

/-- info: 'SvelteSSR.Pkg00Front24.client_order' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSSR.Pkg00Front24.client_order

/-- info: 'SvelteSSR.Pkg00Front24.hydrate_order' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSSR.Pkg00Front24.hydrate_order

/-- info: 'SvelteSSR.Pkg00Front22.inv_step' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSSR.Pkg00Front22.inv_step

/-- info: 'SvelteSSR.Pkg00Front22.sync_step' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSSR.Pkg00Front22.sync_step

/-- info: 'SvelteSSR.Pkg00Front22.inv_sync' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSSR.Pkg00Front22.inv_sync

/-- info: 'SvelteSSR.Pkg00Front22.rounds_mono' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSSR.Pkg00Front22.rounds_mono

/-- info: 'SvelteSSR.Pkg00Front22.batch_mono' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSSR.Pkg00Front22.batch_mono
