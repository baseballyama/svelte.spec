/-
  Annex D.7 (SvelteSSR), work package 00-front-25: the axioms that its theorems use.
-/
import SvelteSSR.Pkg00Front25Examples

/-- info: 'SvelteSSR.Pkg00Front25.Fld.code_ok' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSSR.Pkg00Front25.Fld.code_ok

/-- info: 'SvelteSSR.Pkg00Front25.runFn_cons' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSSR.Pkg00Front25.runFn_cons

/-- info: 'SvelteSSR.Pkg00Front25.runFn_append' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSSR.Pkg00Front25.runFn_append

/-- info: 'SvelteSSR.Pkg00Front25.exec_done' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSSR.Pkg00Front25.exec_done

/-- info: 'SvelteSSR.Pkg00Front25.logged_append' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSSR.Pkg00Front25.logged_append

/-- info: 'SvelteSSR.Pkg00Front25.visible_append' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSSR.Pkg00Front25.visible_append

/-- info: 'SvelteSSR.Pkg00Front25.exec_skip' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSSR.Pkg00Front25.exec_skip

/-- info: 'SvelteSSR.Pkg00Front25.lit_run' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSSR.Pkg00Front25.lit_run

/-- info: 'SvelteSSR.Pkg00Front25.enc_one' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSSR.Pkg00Front25.enc_one

/-- info: 'SvelteSSR.Pkg00Front25.enc_list' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSSR.Pkg00Front25.enc_list

/-- info: 'SvelteSSR.Pkg00Front25.enc_ok' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSSR.Pkg00Front25.enc_ok

/-- info: 'SvelteSSR.Pkg00Front25.hidden_prop' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSSR.Pkg00Front25.hidden_prop

/-- info: 'SvelteSSR.Pkg00Front25.stamp_noneN' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSSR.Pkg00Front25.stamp_noneN

/-- info: 'SvelteSSR.Pkg00Front25.stamp_none' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSSR.Pkg00Front25.stamp_none

/-- info: 'SvelteSSR.Pkg00Front25.eff_open' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSSR.Pkg00Front25.eff_open

/-- info: 'SvelteSSR.Pkg00Front25.only_open' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSSR.Pkg00Front25.only_open

/-- info: 'SvelteSSR.Pkg00Front25.cli_openN' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSSR.Pkg00Front25.cli_openN

/-- info: 'SvelteSSR.Pkg00Front25.cli_open' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSSR.Pkg00Front25.cli_open

/-- info: 'SvelteSSR.Pkg00Front25.cli_append' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSSR.Pkg00Front25.cli_append

/-- info: 'SvelteSSR.Pkg00Front25.props_append' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSSR.Pkg00Front25.props_append

/-- info: 'SvelteSSR.Pkg00Front25.eff_give' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSSR.Pkg00Front25.eff_give

/-- info: 'SvelteSSR.Pkg00Front25.stamp_holds' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSSR.Pkg00Front25.stamp_holds

/-- info: 'SvelteSSR.Pkg00Front25.stamp_gone' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSSR.Pkg00Front25.stamp_gone

/-- info: 'SvelteSSR.Pkg00Front25.runHs_done' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSSR.Pkg00Front25.runHs_done

/-- info: 'SvelteSSR.Pkg00Front25.runSts_done' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSSR.Pkg00Front25.runSts_done

/-- info: 'SvelteSSR.Pkg00Front25.fire_done' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSSR.Pkg00Front25.fire_done

/-- info: 'SvelteSSR.Pkg00Front25.runHs_calls' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSSR.Pkg00Front25.runHs_calls

/-- info: 'SvelteSSR.Pkg00Front25.fire_way' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSSR.Pkg00Front25.fire_way

/-- info: 'SvelteSSR.Pkg00Front25.disabled_skip' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSSR.Pkg00Front25.disabled_skip

/-- info: 'SvelteSSR.Pkg00Front25.globals_ok' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSSR.Pkg00Front25.globals_ok

/-- info: 'SvelteSSR.Pkg00Front25.keep_bound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSSR.Pkg00Front25.keep_bound

/-- info: 'SvelteSSR.Pkg00Front25.keep_number' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSSR.Pkg00Front25.keep_number

/-- info: 'SvelteSSR.Pkg00Front25.keep_plain' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSSR.Pkg00Front25.keep_plain

/-- info: 'SvelteSSR.Pkg00Front25.fire_ok' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSSR.Pkg00Front25.fire_ok

/-- info: 'SvelteSSR.Pkg00Front25.opY_ok' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSSR.Pkg00Front25.opY_ok

/-- info: 'SvelteSSR.Pkg00Front25.reachY_ok' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSSR.Pkg00Front25.reachY_ok

/-- info: 'SvelteSSR.Pkg00Front25.settled_y' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSSR.Pkg00Front25.settled_y

/-- info: 'SvelteSSR.Pkg00Front25.page_y' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSSR.Pkg00Front25.page_y

/-- info: 'SvelteSSR.Pkg00Front25.page_plain' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSSR.Pkg00Front25.page_plain

/-- info: 'SvelteSSR.Pkg00Front25.event_y' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSSR.Pkg00Front25.event_y

/-- info: 'SvelteSSR.Pkg00Front25.event_dom' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSSR.Pkg00Front25.event_dom

/-- info: 'SvelteSSR.Pkg00Front25.isStr_val' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSSR.Pkg00Front25.isStr_val

/-- info: 'SvelteSSR.Pkg00Front25.isStr_ok' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSSR.Pkg00Front25.isStr_ok

/-- info: 'SvelteSSR.Pkg00Front25.words_val' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSSR.Pkg00Front25.words_val

/-- info: 'SvelteSSR.Pkg00Front25.conv_ok' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSSR.Pkg00Front25.conv_ok

/-- info: 'SvelteSSR.Pkg00Front25.pickExp_ok' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSSR.Pkg00Front25.pickExp_ok

/-- info: 'SvelteSSR.Pkg00Front25.clsVar_ok' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSSR.Pkg00Front25.clsVar_ok

/-- info: 'SvelteSSR.Pkg00Front25.spreadVar_ok' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSSR.Pkg00Front25.spreadVar_ok

/-- info: 'SvelteSSR.Pkg00Front25.dom_cons' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSSR.Pkg00Front25.dom_cons

/-- info: 'SvelteSSR.Pkg00Front25.dom_none' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSSR.Pkg00Front25.dom_none

/-- info: 'SvelteSSR.Pkg00Front25.dom_find' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSSR.Pkg00Front25.dom_find

/-- info: 'SvelteSSR.Pkg00Front25.base_last' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSSR.Pkg00Front25.base_last

/-- info: 'SvelteSSR.Pkg00Front25.prop_value' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSSR.Pkg00Front25.prop_value

/-- info: 'SvelteSSR.Pkg00Front25.prop_names' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSSR.Pkg00Front25.prop_names

/-- info: 'SvelteSSR.Pkg00Front25.client_all_y' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSSR.Pkg00Front25.client_all_y

/-- info: 'SvelteSSR.Pkg00Front25.client_event_y' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSSR.Pkg00Front25.client_event_y

/-- info: 'SvelteSSR.Pkg00Front25.client_write_y' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSSR.Pkg00Front25.client_write_y

/-- info: 'SvelteSSR.Pkg00Front25.core_see' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSSR.Pkg00Front25.core_see

/-- info: 'SvelteSSR.Pkg00Front25.core_op' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSSR.Pkg00Front25.core_op

/-- info: 'SvelteSSR.Pkg00Front25.core_ops' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSSR.Pkg00Front25.core_ops

/-- info: 'SvelteSSR.Pkg00Front25.reached_ops' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSSR.Pkg00Front25.reached_ops

/-- info: 'SvelteSSR.Pkg00Front25.hydrate_html_y' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSSR.Pkg00Front25.hydrate_html_y

/-- info: 'SvelteSSR.Pkg00Front25.hydrate_settled_y' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSSR.Pkg00Front25.hydrate_settled_y

/-- info: 'SvelteSSR.Pkg00Front25.leafN_bare' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSSR.Pkg00Front25.leafN_bare

/-- info: 'SvelteSSR.Pkg00Front25.leafL_bare' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSSR.Pkg00Front25.leafL_bare

/-- info: 'SvelteSSR.Pkg00Front25.numbered_bare' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSSR.Pkg00Front25.numbered_bare

/-- info: 'SvelteSSR.Pkg00Front25.rows_bare' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSSR.Pkg00Front25.rows_bare

/-- info: 'SvelteSSR.Pkg00Front25.rows_bareL' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSSR.Pkg00Front25.rows_bareL

/-- info: 'SvelteSSR.Pkg00Front25.rows_bareI' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSSR.Pkg00Front25.rows_bareI

/-- info: 'SvelteSSR.Pkg00Front25.inDoc_items' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSSR.Pkg00Front25.inDoc_items

/-- info: 'SvelteSSR.Pkg00Front25.inDoc_blk' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSSR.Pkg00Front25.inDoc_blk

/-- info: 'SvelteSSR.Pkg00Front25.good_inDoc' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSSR.Pkg00Front25.good_inDoc

/-- info: 'SvelteSSR.Pkg00Front25.good_inDocL' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSSR.Pkg00Front25.good_inDocL

/-- info: 'SvelteSSR.Pkg00Front25.rows_source' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSSR.Pkg00Front25.rows_source

/-- info: 'SvelteSSR.Pkg00Front25.rows_mark' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSSR.Pkg00Front25.rows_mark

/-- info: 'SvelteSSR.Pkg00Front25.rows_markL' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSSR.Pkg00Front25.rows_markL

/-- info: 'SvelteSSR.Pkg00Front25.rows_markI' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSSR.Pkg00Front25.rows_markI

/-- info: 'SvelteSSR.Pkg00Front25.event_rows' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSSR.Pkg00Front25.event_rows

/-- info: 'SvelteSSR.Pkg00Front25.runHs_source' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSSR.Pkg00Front25.runHs_source

/-- info: 'SvelteSSR.Pkg00Front25.runSts_source' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSSR.Pkg00Front25.runSts_source

/-- info: 'SvelteSSR.Pkg00Front25.fire_source' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSSR.Pkg00Front25.fire_source

/-- info: 'SvelteSSR.Pkg00Front25.handL_mem' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSSR.Pkg00Front25.handL_mem

/-- info: 'SvelteSSR.Pkg00Front25.handL_append' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSSR.Pkg00Front25.handL_append

/-- info: 'SvelteSSR.Pkg00Front25.hnds_from' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSSR.Pkg00Front25.hnds_from

/-- info: 'SvelteSSR.Pkg00Front25.inner_hand' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSSR.Pkg00Front25.inner_hand

/-- info: 'SvelteSSR.Pkg00Front25.lower_hand' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSSR.Pkg00Front25.lower_hand

/-- info: 'SvelteSSR.Pkg00Front25.lowerY_hand' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSSR.Pkg00Front25.lowerY_hand

/-- info: 'SvelteSSR.Pkg00Front25.frontN_hand' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSSR.Pkg00Front25.frontN_hand

/-- info: 'SvelteSSR.Pkg00Front25.front_hand' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSSR.Pkg00Front25.front_hand

/-- info: 'SvelteSSR.Pkg00Front25.hoistN_hand' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSSR.Pkg00Front25.hoistN_hand

/-- info: 'SvelteSSR.Pkg00Front25.hoistL_hand' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSSR.Pkg00Front25.hoistL_hand

/-- info: 'SvelteSSR.Pkg00Front25.placeN_hand' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSSR.Pkg00Front25.placeN_hand

/-- info: 'SvelteSSR.Pkg00Front25.placeL_hand' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSSR.Pkg00Front25.placeL_hand

/-- info: 'SvelteSSR.Pkg00Front25.SnH.snoc' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSSR.Pkg00Front25.SnH.snoc

/-- info: 'SvelteSSR.Pkg00Front25.tm_hand' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSSR.Pkg00Front25.tm_hand

/-- info: 'SvelteSSR.Pkg00Front25.tm_handL' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSSR.Pkg00Front25.tm_handL

/-- info: 'SvelteSSR.Pkg00Front25.app_hand' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSSR.Pkg00Front25.app_hand

/-- info: 'SvelteSSR.Pkg00Front25.close_from' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSSR.Pkg00Front25.close_from

/-- info: 'SvelteSSR.Pkg00Front25.items_hand' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSSR.Pkg00Front25.items_hand

/-- info: 'SvelteSSR.Pkg00Front25.good_hand' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSSR.Pkg00Front25.good_hand

/-- info: 'SvelteSSR.Pkg00Front25.good_handL' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSSR.Pkg00Front25.good_handL

/-- info: 'SvelteSSR.Pkg00Front25.FromE.cons' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSSR.Pkg00Front25.FromE.cons

/-- info: 'SvelteSSR.Pkg00Front25.leafN_hand' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSSR.Pkg00Front25.leafN_hand

/-- info: 'SvelteSSR.Pkg00Front25.leafL_hand' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSSR.Pkg00Front25.leafL_hand

/-- info: 'SvelteSSR.Pkg00Front25.numbered_hand' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSSR.Pkg00Front25.numbered_hand

/-- info: 'SvelteSSR.Pkg00Front25.rows_hand' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSSR.Pkg00Front25.rows_hand

/-- info: 'SvelteSSR.Pkg00Front25.rows_handL' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSSR.Pkg00Front25.rows_handL

/-- info: 'SvelteSSR.Pkg00Front25.rows_handI' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSSR.Pkg00Front25.rows_handI

/-- info: 'SvelteSSR.Pkg00Front25.fns_from' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSSR.Pkg00Front25.fns_from

/-- info: 'SvelteSSR.Pkg00Front25.stations_from' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSSR.Pkg00Front25.stations_from

/-- info: 'SvelteSSR.Pkg00Front25.pick_fns' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSSR.Pkg00Front25.pick_fns

/-- info: 'SvelteSSR.Pkg00Front25.pick_src' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSSR.Pkg00Front25.pick_src

/-- info: 'SvelteSSR.Pkg00Front25.client_event_source' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSSR.Pkg00Front25.client_event_source

/-- info: 'SvelteSSR.Pkg00Front25.resync_ok' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSSR.Pkg00Front25.resync_ok

/-- info: 'SvelteSSR.Pkg00Front25.flush_bound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSSR.Pkg00Front25.flush_bound

/-- info: 'SvelteSSR.Pkg00Front25.client_ends_y' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSSR.Pkg00Front25.client_ends_y
