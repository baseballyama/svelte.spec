/-
  Annex D.7 (SvelteSSR): axiom audit (sec-annex-d-ssr-theorems). Each `#guard_msgs` fails the
  build if a theorem of `SvelteSSR/Parse.lean`, `SvelteSSR/RoundTrip.lean` or
  `SvelteSSR/Theorems.lean` depends on anything beyond Lean's standard axioms (`propext`,
  `Classical.choice`, `Quot.sound`), for example `sorryAx`. Every theorem of the library is
  listed here.
-/
import SvelteSSR.Theorems

/-- info: 'SvelteSSR.dropLF_length' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteSSR.dropLF_length

/-- info: 'SvelteSSR.steps_nil' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteSSR.steps_nil

/-- info: 'SvelteSSR.steps_cons' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteSSR.steps_cons

/-- info: 'SvelteSSR.steps_append' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteSSR.steps_append

/-- info: 'SvelteSSR.steps_append_of' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteSSR.steps_append_of

/-- info: 'SvelteSSR.steps_one' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteSSR.steps_one

/-- info: 'SvelteSSR.steps_single_of' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteSSR.steps_single_of

/-- info: 'SvelteSSR.steps_cons_of' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteSSR.steps_cons_of

/-- info: 'SvelteSSR.lower_of_isAttrChar' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteSSR.lower_of_isAttrChar

/-- info: 'SvelteSSR.isAttrChar_of_isNameChar' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteSSR.isAttrChar_of_isNameChar

/-- info: 'SvelteSSR.attrChar_facts' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteSSR.attrChar_facts

/-- info: 'SvelteSSR.nameChar_facts' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteSSR.nameChar_facts

/-- info: 'SvelteSSR.isAlpha_of_isLowerAlpha' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteSSR.isAlpha_of_isLowerAlpha

/-- info: 'SvelteSSR.step_data_plain' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteSSR.step_data_plain

/-- info: 'SvelteSSR.steps_data_escTextC' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteSSR.steps_data_escTextC

/-- info: 'SvelteSSR.steps_data_escText' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteSSR.steps_data_escText

/-- info: 'SvelteSSR.steps_charRef_amp' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteSSR.steps_charRef_amp

/-- info: 'SvelteSSR.steps_charRef_lt' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteSSR.steps_charRef_lt

/-- info: 'SvelteSSR.steps_charRef_quot' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteSSR.steps_charRef_quot

/-- info: 'SvelteSSR.steps_charRef_cr' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteSSR.steps_charRef_cr

/-- info: 'SvelteSSR.TagB.appValue_append' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteSSR.TagB.appValue_append

/-- info: 'SvelteSSR.TagB.appValue_nil' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteSSR.TagB.appValue_nil

/-- info: 'SvelteSSR.step_dq_amp' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteSSR.step_dq_amp

/-- info: 'SvelteSSR.steps_dq_escAttrC' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteSSR.steps_dq_escAttrC

/-- info: 'SvelteSSR.steps_dq_escAttr' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteSSR.steps_dq_escAttr

/-- info: 'SvelteSSR.steps_tagName' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteSSR.steps_tagName

/-- info: 'SvelteSSR.steps_attrName' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteSSR.steps_attrName

/-- info: 'SvelteSSR.TagB.commit_cur' does not depend on any axioms -/
#guard_msgs in #print axioms SvelteSSR.TagB.commit_cur

/-- info: 'SvelteSSR.TagB.commit_isEnd' does not depend on any axioms -/
#guard_msgs in #print axioms SvelteSSR.TagB.commit_isEnd

/-- info: 'SvelteSSR.TagB.commit_name' does not depend on any axioms -/
#guard_msgs in #print axioms SvelteSSR.TagB.commit_name

/-- info: 'SvelteSSR.steps_attr' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteSSR.steps_attr

/-- info: 'SvelteSSR.step_tagRest_space' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteSSR.step_tagRest_space

/-- info: 'SvelteSSR.step_tagRest_gt' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteSSR.step_tagRest_gt

/-- info: 'SvelteSSR.steps_attrs' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteSSR.steps_attrs

/-- info: 'SvelteSSR.foldl_addAttr' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteSSR.foldl_addAttr

/-- info: 'SvelteSSR.steps_startTag' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteSSR.steps_startTag

/-- info: 'SvelteSSR.steps_endTag' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteSSR.steps_endTag

/-- info: 'SvelteSSR.commentCharOK_facts' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteSSR.commentCharOK_facts

/-- info: 'SvelteSSR.rawCharOK_facts' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteSSR.rawCharOK_facts

/-- info: 'SvelteSSR.steps_comment_data' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteSSR.steps_comment_data

/-- info: 'SvelteSSR.steps_comment' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteSSR.steps_comment

/-- info: 'SvelteSSR.steps_raw' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteSSR.steps_raw

/-- info: 'SvelteSSR.steps_rawEnd' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteSSR.steps_rawEnd

/-- info: 'SvelteSSR.isVoid_of_isRaw' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteSSR.isVoid_of_isRaw

/-- info: 'SvelteSSR.isRaw_pre' does not depend on any axioms -/
#guard_msgs in #print axioms SvelteSSR.isRaw_pre

/-- info: 'SvelteSSR.steps_preLF' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteSSR.steps_preLF

/-- info: 'SvelteSSR.rawText_ok' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteSSR.rawText_ok

/-- info: 'SvelteSSR.wfNode_element' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteSSR.wfNode_element

/-- info: 'SvelteSSR.nameOK_of_safeName' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteSSR.nameOK_of_safeName

/-- info: 'SvelteSSR.steps_node' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteSSR.steps_node

/-- info: 'SvelteSSR.steps_list' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteSSR.steps_list

/-- info: 'SvelteSSR.feed_nil' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteSSR.feed_nil

/-- info: 'SvelteSSR.feed_cons' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteSSR.feed_cons

/-- info: 'SvelteSSR.feed_append' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteSSR.feed_append

/-- info: 'SvelteSSR.feed_chars_ext' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteSSR.feed_chars_ext

/-- info: 'SvelteSSR.feed_chars' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteSSR.feed_chars

/-- info: 'SvelteSSR.feed1_skip' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteSSR.feed1_skip

/-- info: 'SvelteSSR.toks_head' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteSSR.toks_head

/-- info: 'SvelteSSR.closeUntil_top' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteSSR.closeUntil_top

/-- info: 'SvelteSSR.feed_endTag' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteSSR.feed_endTag

/-- info: 'SvelteSSR.isParserVoid_of_safe' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteSSR.isParserVoid_of_safe

/-- info: 'SvelteSSR.feed_node' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteSSR.feed_node

/-- info: 'SvelteSSR.feed_list' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteSSR.feed_list

/-- info: 'SvelteSSR.cr_not_mem_escTextC' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteSSR.cr_not_mem_escTextC

/-- info: 'SvelteSSR.cr_not_mem_escAttrC' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteSSR.cr_not_mem_escAttrC

/-- info: 'SvelteSSR.cr_not_mem_escText' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteSSR.cr_not_mem_escText

/-- info: 'SvelteSSR.cr_not_mem_escAttr' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteSSR.cr_not_mem_escAttr

/-- info: 'SvelteSSR.cr_not_mem_attrName' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteSSR.cr_not_mem_attrName

/-- info: 'SvelteSSR.cr_not_mem_name' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteSSR.cr_not_mem_name

/-- info: 'SvelteSSR.cr_not_mem_serAttrs' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteSSR.cr_not_mem_serAttrs

/-- info: 'SvelteSSR.cr_not_mem_rawText' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteSSR.cr_not_mem_rawText

/-- info: 'SvelteSSR.cr_not_mem_preLF' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteSSR.cr_not_mem_preLF

/-- info: 'SvelteSSR.cr_not_mem_serNode' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteSSR.cr_not_mem_serNode

/-- info: 'SvelteSSR.cr_not_mem_serList' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteSSR.cr_not_mem_serList

/-- info: 'SvelteSSR.normNL_id' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteSSR.normNL_id

/-- info: 'SvelteSSR.parse_serialize' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteSSR.parse_serialize

/-- info: 'SvelteSSR.tokens_escText' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteSSR.tokens_escText

/-- info: 'SvelteSSR.tokens_startTag' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteSSR.tokens_startTag

/-- info: 'SvelteSSR.parse_element_text' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteSSR.parse_element_text

/-- info: 'SvelteSSR.bind_ok' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteSSR.bind_ok

/-- info: 'SvelteSSR.pure_ok' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteSSR.pure_ok

/-- info: 'SvelteSSR.map_ok' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteSSR.map_ok

/-- info: 'SvelteSSR.dropItems_eq_map' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteSSR.dropItems_eq_map

/-- info: 'SvelteSSR.srvNode_drop' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteSSR.srvNode_drop

/-- info: 'SvelteSSR.srvList_drop' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteSSR.srvList_drop

/-- info: 'SvelteSSR.srvItems_drop' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteSSR.srvItems_drop

/-- info: 'SvelteSSR.evalEach_map' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteSSR.evalEach_map

/-- info: 'SvelteSSR.evalEach_forall' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteSSR.evalEach_forall

/-- info: 'SvelteSSR.evalNode_server' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteSSR.evalNode_server

/-- info: 'SvelteSSR.evalList_server' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteSSR.evalList_server

/-- info: 'SvelteSSR.noNul_append' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteSSR.noNul_append

/-- info: 'SvelteSSR.evalRun_noNul' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteSSR.evalRun_noNul

/-- info: 'SvelteSSR.attrValue_noNul' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteSSR.attrValue_noNul

/-- info: 'SvelteSSR.evalAttrs_props' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteSSR.evalAttrs_props

/-- info: 'SvelteSSR.presentAttrs_sublist' does not depend on any axioms -/
#guard_msgs in #print axioms SvelteSSR.presentAttrs_sublist

/-- info: 'SvelteSSR.mem_presentAttrs' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteSSR.mem_presentAttrs

/-- info: 'SvelteSSR.attrsOK_of_eval' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteSSR.attrsOK_of_eval

/-- info: 'SvelteSSR.evalNode_isText' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteSSR.evalNode_isText

/-- info: 'SvelteSSR.evalList_head' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteSSR.evalList_head

/-- info: 'SvelteSSR.rawR_of_eval' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteSSR.rawR_of_eval

/-- info: 'SvelteSSR.radm_evalNode' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteSSR.radm_evalNode

/-- info: 'SvelteSSR.radm_evalList' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteSSR.radm_evalList

/-- info: 'SvelteSSR.headIsText_srv' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteSSR.headIsText_srv

/-- info: 'SvelteSSR.wfList_cons' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteSSR.wfList_cons

/-- info: 'SvelteSSR.rawKids_srv' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteSSR.rawKids_srv

/-- info: 'SvelteSSR.wf_srvNode' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteSSR.wf_srvNode

/-- info: 'SvelteSSR.wf_srvList' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteSSR.wf_srvList

/-- info: 'SvelteSSR.wf_srvItems' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteSSR.wf_srvItems

/-- info: 'SvelteSSR.normList_append' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteSSR.normList_append

/-- info: 'SvelteSSR.norm_srvNode' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteSSR.norm_srvNode

/-- info: 'SvelteSSR.norm_srvList' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteSSR.norm_srvList

/-- info: 'SvelteSSR.norm_srvItems' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteSSR.norm_srvItems

/-- info: 'SvelteSSR.lookup_cons_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteSSR.lookup_cons_eq

/-- info: 'SvelteSSR.lookup_cons_ne' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteSSR.lookup_cons_ne

/-- info: 'SvelteSSR.lookup_none_of_not_mem' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteSSR.lookup_none_of_not_mem

/-- info: 'SvelteSSR.lookup_present_none' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteSSR.lookup_present_none

/-- info: 'SvelteSSR.lookup_present' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteSSR.lookup_present

/-- info: 'SvelteSSR.repairStep_noop' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteSSR.repairStep_noop

/-- info: 'SvelteSSR.repairAttrs_self' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteSSR.repairAttrs_self

/-- info: 'SvelteSSR.stripList_append' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteSSR.stripList_append

/-- info: 'SvelteSSR.adoptOnly_cons_claim' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteSSR.adoptOnly_cons_claim

/-- info: 'SvelteSSR.adoptOnly_append' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteSSR.adoptOnly_append

/-- info: 'SvelteSSR.noNul_of_rawR' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteSSR.noNul_of_rawR

/-- info: 'SvelteSSR.notClose_srv' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteSSR.notClose_srv

/-- info: 'SvelteSSR.claim_srvNode' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteSSR.claim_srvNode

/-- info: 'SvelteSSR.claim_srvList' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteSSR.claim_srvList

/-- info: 'SvelteSSR.claim_srvItems' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteSSR.claim_srvItems

/-- info: 'SvelteSSR.ssr_of_mount' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteSSR.ssr_of_mount

/-- info: 'SvelteSSR.ssr_parse' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteSSR.ssr_parse

/-- info: 'SvelteSSR.hydrate_ssr' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteSSR.hydrate_ssr

/-- info: 'SvelteSSR.claim_text_repair' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteSSR.claim_text_repair

/-- info: 'SvelteSSR.claim_block_repair' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteSSR.claim_block_repair

/-- info: 'SvelteSSR.claim_block_mismatch' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteSSR.claim_block_mismatch

/-- info: 'SvelteSSR.setAttrIn_cons' does not depend on any axioms -/
#guard_msgs in #print axioms SvelteSSR.setAttrIn_cons

/-- info: 'SvelteSSR.lookup_setAttrIn_other' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteSSR.lookup_setAttrIn_other

/-- info: 'SvelteSSR.lookup_setAttrIn_self' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteSSR.lookup_setAttrIn_self

/-- info: 'SvelteSSR.lookup_removeAttrIn' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteSSR.lookup_removeAttrIn

/-- info: 'SvelteSSR.lookup_append_other' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteSSR.lookup_append_other

/-- info: 'SvelteSSR.lookup_append_self' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteSSR.lookup_append_self

/-- info: 'SvelteSSR.repairStep_self' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteSSR.repairStep_self

/-- info: 'SvelteSSR.repairStep_other' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteSSR.repairStep_other

/-- info: 'SvelteSSR.repairAttrs_lookup' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteSSR.repairAttrs_lookup

/-- info: 'SvelteSSR.claim_element_repair' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteSSR.claim_element_repair
