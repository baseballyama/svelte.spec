/-
  Annex D.7 (SvelteSSR), work package 00-front-23: axiom audit of the theorems that the package adds.
-/
import SvelteSSR.Pkg00Front23Examples
import SvelteSSR.Pkg00Front19Examples
import SvelteSSR.Pkg00Front11Examples

/-- info: 'SvelteSSR.Pkg00Front11.run_fires' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSSR.Pkg00Front11.run_fires

/-- info: 'SvelteSSR.Pkg00Front11.claim_cons' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSSR.Pkg00Front11.claim_cons

/-- info: 'SvelteSSR.Pkg00Front11.live_comment' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSSR.Pkg00Front11.live_comment

/-- info: 'SvelteSSR.Pkg00Front11.head_comment' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSSR.Pkg00Front11.head_comment

/-- info: 'SvelteSSR.Pkg00Front11.cur_append' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSSR.Pkg00Front11.cur_append

/-- info: 'SvelteSSR.Pkg00Front11.claimBlk_ok' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSSR.Pkg00Front11.claimBlk_ok

/-- info: 'SvelteSSR.Pkg00Front11.hydLeaf_ok' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSSR.Pkg00Front11.hydLeaf_ok

/-- info: 'SvelteSSR.Pkg00Front11.hydTag_ok' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSSR.Pkg00Front11.hydTag_ok

/-- info: 'SvelteSSR.Pkg00Front11.noNul_join' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSSR.Pkg00Front11.noNul_join

/-- info: 'SvelteSSR.Pkg00Front11.noNul_clsx' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSSR.Pkg00Front11.noNul_clsx

/-- info: 'SvelteSSR.Pkg00Front11.mem_cut' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSSR.Pkg00Front11.mem_cut

/-- info: 'SvelteSSR.Pkg00Front11.noNul_word' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSSR.Pkg00Front11.noNul_word

/-- info: 'SvelteSSR.Pkg00Front11.app_clean' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSSR.Pkg00Front11.app_clean

/-- info: 'SvelteSSR.Pkg00Front11.srvLeaf_clean' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSSR.Pkg00Front11.srvLeaf_clean

/-- info: 'SvelteSSR.Pkg00Front11.showL_append' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSSR.Pkg00Front11.showL_append

/-- info: 'SvelteSSR.Pkg00Front11.strip_trimN' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSSR.Pkg00Front11.strip_trimN

/-- info: 'SvelteSSR.Pkg00Front11.strip_trimL' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSSR.Pkg00Front11.strip_trimL

/-- info: 'SvelteSSR.Pkg00Front11.show_raw' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSSR.Pkg00Front11.show_raw

/-- info: 'SvelteSSR.Pkg00Front11.srvLeaf_dom' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSSR.Pkg00Front11.srvLeaf_dom

/-- info: 'SvelteSSR.Pkg00Front11.inTag_dom' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSSR.Pkg00Front11.inTag_dom

/-- info: 'SvelteSSR.Pkg00Front11.wf_showN' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSSR.Pkg00Front11.wf_showN

/-- info: 'SvelteSSR.Pkg00Front11.wf_showL' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSSR.Pkg00Front11.wf_showL

/-- info: 'SvelteSSR.Pkg00Front11.no_heads' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSSR.Pkg00Front11.no_heads

/-- info: 'SvelteSSR.Pkg00Front19.SnOK.snoc' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSSR.Pkg00Front19.SnOK.snoc

/-- info: 'SvelteSSR.Pkg00Front19.iter_quiet' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSSR.Pkg00Front19.iter_quiet

/-- info: 'SvelteSSR.Pkg00Front19.readBack_of' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSSR.Pkg00Front19.readBack_of

/-- info: 'SvelteSSR.Pkg00Front23.client_page' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSSR.Pkg00Front23.client_page

/-- info: 'SvelteSSR.Pkg00Front23.client_page_quiet' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSSR.Pkg00Front23.client_page_quiet

/-- info: 'SvelteSSR.Pkg00Front23.page_dom' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSSR.Pkg00Front23.page_dom

/-- info: 'SvelteSSR.Pkg00Front23.page_unmount' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSSR.Pkg00Front23.page_unmount

/-- info: 'SvelteSSR.Pkg00Front23.hydrate_page' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSSR.Pkg00Front23.hydrate_page

/-- info: 'SvelteSSR.Pkg00Front23.attrs_ok' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSSR.Pkg00Front23.attrs_ok

/-- info: 'SvelteSSR.Pkg00Front23.el_dom' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSSR.Pkg00Front23.el_dom

/-- info: 'SvelteSSR.Pkg00Front23.html_dom' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSSR.Pkg00Front23.html_dom

/-- info: 'SvelteSSR.Pkg00Front23.head_dom' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSSR.Pkg00Front23.head_dom

/-- info: 'SvelteSSR.Pkg00Front23.global_dom' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSSR.Pkg00Front23.global_dom

/-- info: 'SvelteSSR.Pkg00Front23.el_handlers' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSSR.Pkg00Front23.el_handlers

/-- info: 'SvelteSSR.Pkg00Front23.dispatch_el' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSSR.Pkg00Front23.dispatch_el

/-- info: 'SvelteSSR.Pkg00Front23.dispatch_still' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSSR.Pkg00Front23.dispatch_still

/-- info: 'SvelteSSR.Pkg00Front23.dispatch_window' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSSR.Pkg00Front23.dispatch_window

/-- info: 'SvelteSSR.Pkg00Front23.fnsAt_type' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSSR.Pkg00Front23.fnsAt_type

/-- info: 'SvelteSSR.Pkg00Front23.rec_ok' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSSR.Pkg00Front23.rec_ok

/-- info: 'SvelteSSR.Pkg00Front23.text_str' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSSR.Pkg00Front23.text_str

/-- info: 'SvelteSSR.Pkg00Front23.spacedAll_append' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSSR.Pkg00Front23.spacedAll_append

/-- info: 'SvelteSSR.Pkg00Front23.item_ok' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSSR.Pkg00Front23.item_ok

/-- info: 'SvelteSSR.Pkg00Front23.items_ok' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSSR.Pkg00Front23.items_ok

/-- info: 'SvelteSSR.Pkg00Front23.spaced_inter' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSSR.Pkg00Front23.spaced_inter

/-- info: 'SvelteSSR.Pkg00Front23.strip_ok' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSSR.Pkg00Front23.strip_ok

/-- info: 'SvelteSSR.Pkg00Front23.lit_ok' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSSR.Pkg00Front23.lit_ok

/-- info: 'SvelteSSR.Pkg00Front23.obj_ok' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSSR.Pkg00Front23.obj_ok

/-- info: 'SvelteSSR.Pkg00Front23.over_ok' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSSR.Pkg00Front23.over_ok

/-- info: 'SvelteSSR.Pkg00Front23.base_ok' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSSR.Pkg00Front23.base_ok

/-- info: 'SvelteSSR.Pkg00Front23.baseExp_ok' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSSR.Pkg00Front23.baseExp_ok

/-- info: 'SvelteSSR.Pkg00Front23.dirs_ok' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSSR.Pkg00Front23.dirs_ok

/-- info: 'SvelteSSR.Pkg00Front23.decls_ok' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSSR.Pkg00Front23.decls_ok

/-- info: 'SvelteSSR.Pkg00Front23.shown_ofList' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSSR.Pkg00Front23.shown_ofList

/-- info: 'SvelteSSR.Pkg00Front23.cookAt_ok' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSSR.Pkg00Front23.cookAt_ok

/-- info: 'SvelteSSR.Pkg00Front23.cook_names' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSSR.Pkg00Front23.cook_names

/-- info: 'SvelteSSR.Pkg00Front23.liveL_append' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSSR.Pkg00Front23.liveL_append

/-- info: 'SvelteSSR.Pkg00Front23.headL_append' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSSR.Pkg00Front23.headL_append

/-- info: 'SvelteSSR.Pkg00Front23.live_comments' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSSR.Pkg00Front23.live_comments

/-- info: 'SvelteSSR.Pkg00Front23.head_comments' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSSR.Pkg00Front23.head_comments

/-- info: 'SvelteSSR.Pkg00Front23.live_raw' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSSR.Pkg00Front23.live_raw

/-- info: 'SvelteSSR.Pkg00Front23.head_raw' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSSR.Pkg00Front23.head_raw

/-- info: 'SvelteSSR.Pkg00Front23.claimNodes_ok' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSSR.Pkg00Front23.claimNodes_ok

/-- info: 'SvelteSSR.Pkg00Front23.safe_plain' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSSR.Pkg00Front23.safe_plain

/-- info: 'SvelteSSR.Pkg00Front23.elem_plain' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSSR.Pkg00Front23.elem_plain

/-- info: 'SvelteSSR.Pkg00Front23.wf_liveN' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSSR.Pkg00Front23.wf_liveN

/-- info: 'SvelteSSR.Pkg00Front23.wf_liveL' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSSR.Pkg00Front23.wf_liveL

/-- info: 'SvelteSSR.Pkg00Front23.unspaced_ofList' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSSR.Pkg00Front23.unspaced_ofList

/-- info: 'SvelteSSR.Pkg00Front23.noDeep_append' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSSR.Pkg00Front23.noDeep_append

/-- info: 'SvelteSSR.Pkg00Front23.noDeep_flatMap' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSSR.Pkg00Front23.noDeep_flatMap

/-- info: 'SvelteSSR.Pkg00Front23.Agree.refl' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSSR.Pkg00Front23.Agree.refl

/-- info: 'SvelteSSR.Pkg00Front23.agree_cons' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSSR.Pkg00Front23.agree_cons

/-- info: 'SvelteSSR.Pkg00Front23.agree_el' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSSR.Pkg00Front23.agree_el

/-- info: 'SvelteSSR.Pkg00Front23.agree_comp' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSSR.Pkg00Front23.agree_comp

/-- info: 'SvelteSSR.Pkg00Front23.agree_ifb' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSSR.Pkg00Front23.agree_ifb

/-- info: 'SvelteSSR.Pkg00Front23.flat_congr' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSSR.Pkg00Front23.flat_congr

/-- info: 'SvelteSSR.Pkg00Front23.any_congr' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSSR.Pkg00Front23.any_congr

/-- info: 'SvelteSSR.Pkg00Front23.agree_each' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSSR.Pkg00Front23.agree_each

/-- info: 'SvelteSSR.Pkg00Front23.agree_deep' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSSR.Pkg00Front23.agree_deep

/-- info: 'SvelteSSR.Pkg00Front23.AgreeS.snoc' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSSR.Pkg00Front23.AgreeS.snoc

/-- info: 'SvelteSSR.Pkg00Front23.agree_iter' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSSR.Pkg00Front23.agree_iter

/-- info: 'SvelteSSR.Pkg00Front23.deeper' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSSR.Pkg00Front23.deeper

/-- info: 'SvelteSSR.Pkg00Front23.deeperL' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSSR.Pkg00Front23.deeperL

/-- info: 'SvelteSSR.Pkg00Front23.fuel_enough' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSSR.Pkg00Front23.fuel_enough

/-- info: 'SvelteSSR.Pkg00Front23.fuel_shallow' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSSR.Pkg00Front23.fuel_shallow

/-- info: 'SvelteSSR.Pkg00Front23.fuel_runs' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSSR.Pkg00Front23.fuel_runs

/-- info: 'SvelteSSR.Pkg00Front23.sorted_ok' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSSR.Pkg00Front23.sorted_ok

/-- info: 'SvelteSSR.Pkg00Front23.hoisted_one' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSSR.Pkg00Front23.hoisted_one

/-- info: 'SvelteSSR.Pkg00Front23.hoist_permN' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSSR.Pkg00Front23.hoist_permN

/-- info: 'SvelteSSR.Pkg00Front23.hoist_perm' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSSR.Pkg00Front23.hoist_perm

/-- info: 'SvelteSSR.Pkg00Front23.place_plainN' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSSR.Pkg00Front23.place_plainN

/-- info: 'SvelteSSR.Pkg00Front23.place_plain' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSSR.Pkg00Front23.place_plain

/-- info: 'SvelteSSR.Pkg00Front23.sem_enough' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSSR.Pkg00Front23.sem_enough

/-- info: 'SvelteSSR.Pkg00Front23.sem_old' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSSR.Pkg00Front23.sem_old

/-- info: 'SvelteSSR.Pkg00Front23.dispatch_outer' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSSR.Pkg00Front23.dispatch_outer

/-- info: 'SvelteSSR.Pkg00Front23.view_fuel' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSSR.Pkg00Front23.view_fuel

/-- info: 'SvelteSSR.Pkg00Front23.batch_fuel' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSSR.Pkg00Front23.batch_fuel

/-- info: 'SvelteSSR.Pkg00Front23.still_fuel' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSSR.Pkg00Front23.still_fuel

/-- info: 'SvelteSSR.Pkg00Front23.flush_fuel' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSSR.Pkg00Front23.flush_fuel

/-- info: 'SvelteSSR.Pkg00Front23.runs_fuel' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSSR.Pkg00Front23.runs_fuel

/-- info: 'SvelteSSR.Pkg00Front23.client_fuel' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSSR.Pkg00Front23.client_fuel

/-- info: 'SvelteSSR.Pkg00Front23.page_fuel' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSSR.Pkg00Front23.page_fuel
