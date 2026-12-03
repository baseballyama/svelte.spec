/-
  Annex D.7 (SvelteSSR): axiom audit (sec-annex-d-ssr-theorems). Each `#guard_msgs` fails the
  build if a theorem of the library depends on anything beyond Lean's standard axioms
  (`propext`, `Classical.choice`, `Quot.sound`), for example `sorryAx`. Every theorem of the
  library is listed here.
-/
import SvelteSSR.Exe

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

/-- info: 'SvelteSSR.nameCharU_facts' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteSSR.nameCharU_facts

/-- info: 'SvelteSSR.isNameCharU_of_isNameChar' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteSSR.isNameCharU_of_isNameChar

/-- info: 'SvelteSSR.lower_of_isNameChar' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteSSR.lower_of_isNameChar

/-- info: 'SvelteSSR.lowerS_of_all_nameChar' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteSSR.lowerS_of_all_nameChar

/-- info: 'SvelteSSR.lowerS_of_nameOK' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteSSR.lowerS_of_nameOK

/-- info: 'SvelteSSR.nameOKU_of_nameOK' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteSSR.nameOKU_of_nameOK

/-- info: 'SvelteSSR.isAlpha_of_start' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteSSR.isAlpha_of_start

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

/-- info: 'SvelteSSR.steps_tagName' depends on axioms: [propext] -/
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

/-- info: 'SvelteSSR.steps_endTag' depends on axioms: [propext] -/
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

/-- info: 'SvelteSSR.nameOK_of_safeName' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteSSR.nameOK_of_safeName

/-- info: 'SvelteSSR.svgNames_facts' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteSSR.svgNames_facts

/-- info: 'SvelteSSR.mathNames_facts' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteSSR.mathNames_facts

/-- info: 'SvelteSSR.safe_ne' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteSSR.safe_ne

/-- info: 'SvelteSSR.isParserVoid_of_safe' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteSSR.isParserVoid_of_safe

/-- info: 'SvelteSSR.elemOK_facts' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteSSR.elemOK_facts

/-- info: 'SvelteSSR.voidIn_html' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteSSR.voidIn_html

/-- info: 'SvelteSSR.rawIn_html' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteSSR.rawIn_html

/-- info: 'SvelteSSR.attrsOK_of_In' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteSSR.attrsOK_of_In

/-- info: 'SvelteSSR.wfNode_element' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteSSR.wfNode_element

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

/-- info: 'SvelteSSR.feed1_char' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteSSR.feed1_char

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

/-- info: 'SvelteSSR.startHtml_ok' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteSSR.startHtml_ok

/-- info: 'SvelteSSR.feed_start' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteSSR.feed_start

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

/-- info: 'SvelteSSR.bind_ok_eq' does not depend on any axioms -/
#guard_msgs in #print axioms SvelteSSR.bind_ok_eq

/-- info: 'SvelteSSR.serializeAttr_plain' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteSSR.serializeAttr_plain

/-- info: 'SvelteSSR.serialize_ofString' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteSSR.serialize_ofString

/-- info: 'SvelteSSR.attr_agree' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteSSR.attr_agree

/-- info: 'SvelteSSR.srvStep_agree' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteSSR.srvStep_agree

/-- info: 'SvelteSSR.fold_agree' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteSSR.fold_agree

/-- info: 'SvelteSSR.lookup_mem' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteSSR.lookup_mem

/-- info: 'SvelteSSR.progAdmB_sound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteSSR.progAdmB_sound

/-- info: 'SvelteSSR.srvData_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteSSR.srvData_eq

/-- info: 'SvelteSSR.mapR_items_srv' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteSSR.mapR_items_srv

/-- info: 'SvelteSSR.sList_mount' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteSSR.sList_mount

/-- info: 'SvelteSSR.sNode_mount' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteSSR.sNode_mount

/-- info: 'SvelteSSR.sRender_mount' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteSSR.sRender_mount

/-- info: 'SvelteSSR.normList_append' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteSSR.normList_append

/-- info: 'SvelteSSR.dStripL_append' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteSSR.dStripL_append

/-- info: 'SvelteSSR.dSpecialsL_append' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteSSR.dSpecialsL_append

/-- info: 'SvelteSSR.stripList_append' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteSSR.stripList_append

/-- info: 'SvelteSSR.domOfL_append' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteSSR.domOfL_append

/-- info: 'SvelteSSR.normList_blk1' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteSSR.normList_blk1

/-- info: 'SvelteSSR.normList_rootOut' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteSSR.normList_rootOut

/-- info: 'SvelteSSR.normList_itemsOut' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteSSR.normList_itemsOut

/-- info: 'SvelteSSR.dSpecial_toList' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteSSR.dSpecial_toList

/-- info: 'SvelteSSR.srvOf_norm' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteSSR.srvOf_norm

/-- info: 'SvelteSSR.srvOfL_norm' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteSSR.srvOfL_norm

/-- info: 'SvelteSSR.srvItems_norm' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteSSR.srvItems_norm

/-- info: 'SvelteSSR.mapR_eok' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteSSR.mapR_eok

/-- info: 'SvelteSSR.mList_eok' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteSSR.mList_eok

/-- info: 'SvelteSSR.mNode_eok' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteSSR.mNode_eok

/-- info: 'SvelteSSR.mount_eok' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteSSR.mount_eok

/-- info: 'SvelteSSR.toList_beq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteSSR.toList_beq

/-- info: 'SvelteSSR.normList_flatMap' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteSSR.normList_flatMap

/-- info: 'SvelteSSR.dStripL_flatMap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteSSR.dStripL_flatMap

/-- info: 'SvelteSSR.domOfL_flatMap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteSSR.domOfL_flatMap

/-- info: 'SvelteSSR.norm_strip1' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteSSR.norm_strip1

/-- info: 'SvelteSSR.norm_stripL' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteSSR.norm_stripL

/-- info: 'SvelteSSR.norm_specials1' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteSSR.norm_specials1

/-- info: 'SvelteSSR.norm_specialsL' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteSSR.norm_specialsL

/-- info: 'SvelteSSR.strip_dom1' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteSSR.strip_dom1

/-- info: 'SvelteSSR.strip_domL' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteSSR.strip_domL

/-- info: 'SvelteSSR.specials_dom1' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteSSR.specials_dom1

/-- info: 'SvelteSSR.specials_domL' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteSSR.specials_domL

/-- info: 'SvelteSSR.norm_dHead' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteSSR.norm_dHead

/-- info: 'SvelteSSR.norm_dHead0' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteSSR.norm_dHead0

/-- info: 'SvelteSSR.head_dom' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteSSR.head_dom

/-- info: 'SvelteSSR.ssr_render' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteSSR.ssr_render

/-- info: 'SvelteSSR.ssr_parse' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteSSR.ssr_parse

/-- info: 'SvelteSSR.dStripL_blk1' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteSSR.dStripL_blk1

/-- info: 'SvelteSSR.dStripL_rootOut' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteSSR.dStripL_rootOut

/-- info: 'SvelteSSR.stripList_blk1' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteSSR.stripList_blk1

/-- info: 'SvelteSSR.headIsText_append' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteSSR.headIsText_append

/-- info: 'SvelteSSR.setAll_mem' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteSSR.setAll_mem

/-- info: 'SvelteSSR.repairAttrs_same' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteSSR.repairAttrs_same

/-- info: 'SvelteSSR.opening_ne_close' does not depend on any axioms -/
#guard_msgs in #print axioms SvelteSSR.opening_ne_close

/-- info: 'SvelteSSR.startsClose_blk1' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteSSR.startsClose_blk1

/-- info: 'SvelteSSR.startsClose_rootOut' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteSSR.startsClose_rootOut

/-- info: 'SvelteSSR.startsClose_srv' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteSSR.startsClose_srv

/-- info: 'SvelteSSR.startsCloseL_srv' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteSSR.startsCloseL_srv

/-- info: 'SvelteSSR.block_srv' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteSSR.block_srv

/-- info: 'SvelteSSR.skip_raw' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteSSR.skip_raw

/-- info: 'SvelteSSR.claimNode_srv' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteSSR.claimNode_srv

/-- info: 'SvelteSSR.claimItems_srv' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteSSR.claimItems_srv

/-- info: 'SvelteSSR.claimList_srv' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteSSR.claimList_srv

/-- info: 'SvelteSSR.dSpecialsL_blk1' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteSSR.dSpecialsL_blk1

/-- info: 'SvelteSSR.dSpecialsL_rootOut' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteSSR.dSpecialsL_rootOut

/-- info: 'SvelteSSR.specialsL_append' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteSSR.specialsL_append

/-- info: 'SvelteSSR.head_tag' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteSSR.head_tag

/-- info: 'SvelteSSR.head_tagT' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteSSR.head_tagT

/-- info: 'SvelteSSR.heads_srv' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteSSR.heads_srv

/-- info: 'SvelteSSR.headsL_srv' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteSSR.headsL_srv

/-- info: 'SvelteSSR.headsI_srv' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteSSR.headsI_srv

/-- info: 'SvelteSSR.heads_view' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteSSR.heads_view

/-- info: 'SvelteSSR.headsL_view' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteSSR.headsL_view

/-- info: 'SvelteSSR.eokL_mem' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteSSR.eokL_mem

/-- info: 'SvelteSSR.tsepL_mem' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteSSR.tsepL_mem

/-- info: 'SvelteSSR.tsepI_mem' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteSSR.tsepI_mem

/-- info: 'SvelteSSR.heads_ok' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteSSR.heads_ok

/-- info: 'SvelteSSR.headsL_ok' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteSSR.headsL_ok

/-- info: 'SvelteSSR.findHead_append' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteSSR.findHead_append

/-- info: 'SvelteSSR.claimHeads_missing' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteSSR.claimHeads_missing

/-- info: 'SvelteSSR.claimHeads_srv' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteSSR.claimHeads_srv

/-- info: 'SvelteSSR.findStart_append' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteSSR.findStart_append

/-- info: 'SvelteSSR.hydrate_ssr' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteSSR.hydrate_ssr

/-- info: 'SvelteSSR.ssr_hydrate' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteSSR.ssr_hydrate

/-- info: 'SvelteSSR.recoverOrFail_ne' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteSSR.recoverOrFail_ne

/-- info: 'SvelteSSR.hydrate_mount' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteSSR.hydrate_mount

/-- info: 'SvelteSSR.hydrate_update' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteSSR.hydrate_update

/-- info: 'SvelteSSR.hydrate_ssr_update' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteSSR.hydrate_ssr_update

/-- info: 'SvelteSSR.hydrate_text_repair' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteSSR.hydrate_text_repair

/-- info: 'SvelteSSR.setAttrIn_keep' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteSSR.setAttrIn_keep

/-- info: 'SvelteSSR.setAttrIn_mem' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteSSR.setAttrIn_mem

/-- info: 'SvelteSSR.setAll_keep' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteSSR.setAll_keep

/-- info: 'SvelteSSR.setAll_set' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteSSR.setAll_set

/-- info: 'SvelteSSR.repairAttrs_set' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteSSR.repairAttrs_set

/-- info: 'SvelteSSR.repairAttrs_remove' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteSSR.repairAttrs_remove

/-- info: 'SvelteSSR.repairAttrs_keep' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteSSR.repairAttrs_keep

/-- info: 'SvelteSSR.bal_nil' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteSSR.bal_nil

/-- info: 'SvelteSSR.bal_append' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteSSR.bal_append

/-- info: 'SvelteSSR.bal_plain' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteSSR.bal_plain

/-- info: 'SvelteSSR.bal_blk1' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteSSR.bal_blk1

/-- info: 'SvelteSSR.bal_rootOut' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteSSR.bal_rootOut

/-- info: 'SvelteSSR.bal_srv' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteSSR.bal_srv

/-- info: 'SvelteSSR.balL_srv' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteSSR.balL_srv

/-- info: 'SvelteSSR.balI_srv' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteSSR.balI_srv

/-- info: 'SvelteSSR.stripList_domOf' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteSSR.stripList_domOf

/-- info: 'SvelteSSR.stripList_domOfL' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteSSR.stripList_domOfL

/-- info: 'SvelteSSR.blockWith_mismatch' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteSSR.blockWith_mismatch

/-- info: 'SvelteSSR.skip_srv_block' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteSSR.skip_srv_block

/-- info: 'SvelteSSR.hydrate_if_mismatch' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteSSR.hydrate_if_mismatch

/-- info: 'SvelteSSR.block_mismatch_srv' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteSSR.block_mismatch_srv

/-- info: 'SvelteSSR.hydrate_await_mismatch' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteSSR.hydrate_await_mismatch

/-- info: 'SvelteSSR.hydrate_each_mismatch_items' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteSSR.hydrate_each_mismatch_items

/-- info: 'SvelteSSR.hydrate_each_mismatch_else' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteSSR.hydrate_each_mismatch_else

/-- info: 'SvelteSSR.srvItems_append' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteSSR.srvItems_append

/-- info: 'SvelteSSR.claimItems_prefix' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteSSR.claimItems_prefix

/-- info: 'SvelteSSR.hydrate_each_fewer' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteSSR.hydrate_each_fewer

/-- info: 'SvelteSSR.hydrate_each_more' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteSSR.hydrate_each_more

/-- info: 'SvelteSSR.hydrate_html_kept' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteSSR.hydrate_html_kept

/-- info: 'SvelteSSR.Cmd.modelMarkers_ok' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteSSR.Cmd.modelMarkers_ok

/-- info: 'SvelteSSR.Cmd.tinyS_lawful' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteSSR.Cmd.tinyS_lawful
