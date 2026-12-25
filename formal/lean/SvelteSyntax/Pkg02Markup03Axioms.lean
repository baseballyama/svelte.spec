/-
  Annex D.4 (SvelteSyntax): axiom audit of the work package 02-markup-03 (`Pkg02Markup03*.lean`), in
  the form of sec-annex-d-lean-checking. Each `#guard_msgs` fails the build if a theorem depends on
  anything beyond Lean's standard axioms (`propext`, `Classical.choice`, `Quot.sound`). Every
  theorem of the modules is listed, in file order.
-/
import SvelteSyntax.Pkg02Markup03Examples

/-- info: 'SvelteSyntax.Pkg02Markup03.bindsTag_rules' does not depend on any axioms -/
#guard_msgs in #print axioms SvelteSyntax.Pkg02Markup03.bindsTag_rules

/-- info: 'SvelteSyntax.Pkg02Markup03.SameRes.pure' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteSyntax.Pkg02Markup03.SameRes.pure

/-- info: 'SvelteSyntax.Pkg02Markup03.SameRes.weaken' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteSyntax.Pkg02Markup03.SameRes.weaken

/-- info: 'SvelteSyntax.Pkg02Markup03.SameRes.none' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteSyntax.Pkg02Markup03.SameRes.none

/-- info: 'SvelteSyntax.Pkg02Markup03.SameRes.some' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteSyntax.Pkg02Markup03.SameRes.some

/-- info: 'SvelteSyntax.Pkg02Markup03.match_env' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteSyntax.Pkg02Markup03.match_env

/-- info: 'SvelteSyntax.Pkg02Markup03.ref_env' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteSyntax.Pkg02Markup03.ref_env

/-- info: 'SvelteSyntax.Pkg02Markup03.isNameEnd_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteSyntax.Pkg02Markup03.isNameEnd_eq

/-- info: 'SvelteSyntax.Pkg02Markup03.nameStop_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteSyntax.Pkg02Markup03.nameStop_iff

/-- info: 'SvelteSyntax.Pkg02Markup03.name_unique' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteSyntax.Pkg02Markup03.name_unique

/-- info: 'SvelteSyntax.Pkg02Markup03.TagAt.unique' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteSyntax.Pkg02Markup03.TagAt.unique

/-- info: 'SvelteSyntax.Pkg02Markup03.slice_length' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteSyntax.Pkg02Markup03.slice_length

/-- info: 'SvelteSyntax.Pkg02Markup03.tagAt_of_run' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteSyntax.Pkg02Markup03.tagAt_of_run

/-- info: 'SvelteSyntax.Pkg02Markup03.endName_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteSyntax.Pkg02Markup03.endName_iff

/-- info: 'SvelteSyntax.Pkg02Markup03.litAt_ci' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteSyntax.Pkg02Markup03.litAt_ci

/-- info: 'SvelteSyntax.Pkg02Markup03.litAt_word' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteSyntax.Pkg02Markup03.litAt_word

/-- info: 'SvelteSyntax.Pkg02Markup03.words_match' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteSyntax.Pkg02Markup03.words_match

/-- info: 'SvelteSyntax.Pkg02Markup03.nameEnd_lower' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteSyntax.Pkg02Markup03.nameEnd_lower

/-- info: 'SvelteSyntax.Pkg02Markup03.word_run' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteSyntax.Pkg02Markup03.word_run

/-- info: 'SvelteSyntax.Pkg02Markup03.wordsOk_mem' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteSyntax.Pkg02Markup03.wordsOk_mem

/-- info: 'SvelteSyntax.Pkg02Markup03.wordsOk_split' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteSyntax.Pkg02Markup03.wordsOk_split

/-- info: 'SvelteSyntax.Pkg02Markup03.word_guard' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteSyntax.Pkg02Markup03.word_guard

/-- info: 'SvelteSyntax.Pkg02Markup03.regular_alts' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteSyntax.Pkg02Markup03.regular_alts

/-- info: 'SvelteSyntax.Pkg02Markup03.omitted_alts' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteSyntax.Pkg02Markup03.omitted_alts

/-- info: 'SvelteSyntax.Pkg02Markup03.void_rule' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteSyntax.Pkg02Markup03.void_rule

/-- info: 'SvelteSyntax.Pkg02Markup03.raw_rule' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteSyntax.Pkg02Markup03.raw_rule

/-- info: 'SvelteSyntax.Pkg02Markup03.excluded_rule' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteSyntax.Pkg02Markup03.excluded_rule

/-- info: 'SvelteSyntax.Pkg02Markup03.fams_ok' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteSyntax.Pkg02Markup03.fams_ok

/-- info: 'SvelteSyntax.Pkg02Markup03.closable_own' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteSyntax.Pkg02Markup03.closable_own

/-- info: 'SvelteSyntax.Pkg02Markup03.isWord_plain' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteSyntax.Pkg02Markup03.isWord_plain

/-- info: 'SvelteSyntax.Pkg02Markup03.closes_closable' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteSyntax.Pkg02Markup03.closes_closable

/-- info: 'SvelteSyntax.Pkg02Markup03.closable_isOwn' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteSyntax.Pkg02Markup03.closable_isOwn

/-- info: 'SvelteSyntax.Pkg02Markup03.tag_guard' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteSyntax.Pkg02Markup03.tag_guard

/-- info: 'SvelteSyntax.Pkg02Markup03.tag_guard_at' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteSyntax.Pkg02Markup03.tag_guard_at

/-- info: 'SvelteSyntax.Pkg02Markup03.closedBy_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteSyntax.Pkg02Markup03.closedBy_iff

/-- info: 'SvelteSyntax.Pkg02Markup03.env_ref' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteSyntax.Pkg02Markup03.env_ref

/-- info: 'SvelteSyntax.Pkg02Markup03.inv_backref' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteSyntax.Pkg02Markup03.inv_backref

/-- info: 'SvelteSyntax.Pkg02Markup03.backref_tag' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteSyntax.Pkg02Markup03.backref_tag

/-- info: 'SvelteSyntax.Pkg02Markup03.endTag_match' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteSyntax.Pkg02Markup03.endTag_match

/-- info: 'SvelteSyntax.Pkg02Markup03.mismatch_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteSyntax.Pkg02Markup03.mismatch_iff

/-- info: 'SvelteSyntax.Pkg02Markup03.star_until' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteSyntax.Pkg02Markup03.star_until

/-- info: 'SvelteSyntax.Pkg02Markup03.litAt_append' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteSyntax.Pkg02Markup03.litAt_append

/-- info: 'SvelteSyntax.Pkg02Markup03.rawEnd_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteSyntax.Pkg02Markup03.rawEnd_iff

/-- info: 'SvelteSyntax.Pkg02Markup03.open_of_not_closable' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteSyntax.Pkg02Markup03.open_of_not_closable

/-- info: 'SvelteSyntax.Pkg02Markup03.ref_none_env' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteSyntax.Pkg02Markup03.ref_none_env

/-- info: 'SvelteSyntax.Pkg02Markup03.fragment_kids' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteSyntax.Pkg02Markup03.fragment_kids

/-- info: 'SvelteSyntax.Pkg02Markup03.omitted_kids' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteSyntax.Pkg02Markup03.omitted_kids

/-- info: 'SvelteSyntax.Pkg02Markup03.env_lit' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteSyntax.Pkg02Markup03.env_lit

/-- info: 'SvelteSyntax.Pkg02Markup03.ref_vis' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteSyntax.Pkg02Markup03.ref_vis

/-- info: 'SvelteSyntax.Pkg02Markup03.opening_match' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteSyntax.Pkg02Markup03.opening_match

/-- info: 'SvelteSyntax.Pkg02Markup03.and_some' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteSyntax.Pkg02Markup03.and_some

/-- info: 'SvelteSyntax.Pkg02Markup03.star_total' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteSyntax.Pkg02Markup03.star_total

/-- info: 'SvelteSyntax.Pkg02Markup03.stop_star' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteSyntax.Pkg02Markup03.stop_star

/-- info: 'SvelteSyntax.Pkg02Markup03.closable_kids' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteSyntax.Pkg02Markup03.closable_kids

/-- info: 'SvelteSyntax.Pkg02Markup03.ext_answer' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteSyntax.Pkg02Markup03.ext_answer

/-- info: 'SvelteSyntax.Pkg02Markup03.exprAt_of' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteSyntax.Pkg02Markup03.exprAt_of

/-- info: 'SvelteSyntax.Pkg02Markup03.ws_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteSyntax.Pkg02Markup03.ws_iff

/-- info: 'SvelteSyntax.Pkg02Markup03.gt_not_ws' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteSyntax.Pkg02Markup03.gt_not_ws

/-- info: 'SvelteSyntax.Pkg02Markup03.areaEnd_tail' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteSyntax.Pkg02Markup03.areaEnd_tail

/-- info: 'SvelteSyntax.Pkg02Markup03.areaEnd_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteSyntax.Pkg02Markup03.areaEnd_iff

/-- info: 'SvelteSyntax.Pkg02Markup03.area_star' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteSyntax.Pkg02Markup03.area_star

/-- info: 'SvelteSyntax.Pkg02Markup03.selfOr_match' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteSyntax.Pkg02Markup03.selfOr_match

/-- info: 'SvelteSyntax.Pkg02Markup03.guard_at' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteSyntax.Pkg02Markup03.guard_at

/-- info: 'SvelteSyntax.Pkg02Markup03.guard_ref' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteSyntax.Pkg02Markup03.guard_ref

/-- info: 'SvelteSyntax.Pkg02Markup03.fam_facts' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteSyntax.Pkg02Markup03.fam_facts

/-- info: 'SvelteSyntax.Pkg02Markup03.fam_normal' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteSyntax.Pkg02Markup03.fam_normal

/-- info: 'SvelteSyntax.Pkg02Markup03.fam_content' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteSyntax.Pkg02Markup03.fam_content

/-- info: 'SvelteSyntax.Pkg02Markup03.closed_end' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteSyntax.Pkg02Markup03.closed_end

/-- info: 'SvelteSyntax.Pkg02Markup03.otherEnd' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteSyntax.Pkg02Markup03.otherEnd

/-- info: 'SvelteSyntax.Pkg02Markup03.ownEnd' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteSyntax.Pkg02Markup03.ownEnd

/-- info: 'SvelteSyntax.Pkg02Markup03.excluded_none' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteSyntax.Pkg02Markup03.excluded_none

/-- info: 'SvelteSyntax.Pkg02Markup03.name_of' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteSyntax.Pkg02Markup03.name_of

/-- info: 'SvelteSyntax.Pkg02Markup03.lit1_ok' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteSyntax.Pkg02Markup03.lit1_ok

/-- info: 'SvelteSyntax.Pkg02Markup03.opening_of' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteSyntax.Pkg02Markup03.opening_of

/-- info: 'SvelteSyntax.Pkg02Markup03.guard_of' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteSyntax.Pkg02Markup03.guard_of

/-- info: 'SvelteSyntax.Pkg02Markup03.alts_none' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteSyntax.Pkg02Markup03.alts_none

/-- info: 'SvelteSyntax.Pkg02Markup03.omits' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteSyntax.Pkg02Markup03.omits

/-- info: 'SvelteSyntax.Pkg02Markup03.regular_body' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteSyntax.Pkg02Markup03.regular_body

/-- info: 'SvelteSyntax.Pkg02Markup03.omitted_body' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteSyntax.Pkg02Markup03.omitted_body

/-- info: 'SvelteSyntax.Pkg02Markup03.matched_tree' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteSyntax.Pkg02Markup03.matched_tree

/-- info: 'SvelteSyntax.Pkg02Markup03.leadIn_ref' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteSyntax.Pkg02Markup03.leadIn_ref

/-- info: 'SvelteSyntax.Pkg02Markup03.lead_sound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteSyntax.Pkg02Markup03.lead_sound

/-- info: 'SvelteSyntax.Pkg02Markup03.hidden_nil' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteSyntax.Pkg02Markup03.hidden_nil

/-- info: 'SvelteSyntax.Pkg02Markup03.ends_sound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteSyntax.Pkg02Markup03.ends_sound

/-- info: 'SvelteSyntax.Pkg02Markup03.blocks_check' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteSyntax.Pkg02Markup03.blocks_check

/-- info: 'SvelteSyntax.Pkg02Markup03.tails_check' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteSyntax.Pkg02Markup03.tails_check

/-- info: 'SvelteSyntax.Pkg02Markup03.rule_lt' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteSyntax.Pkg02Markup03.rule_lt

/-- info: 'SvelteSyntax.Pkg02Markup03.part_ok' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteSyntax.Pkg02Markup03.part_ok

/-- info: 'SvelteSyntax.Pkg02Markup03.block_follow' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteSyntax.Pkg02Markup03.block_follow

/-- info: 'SvelteSyntax.Pkg02Markup03.nodeD_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteSyntax.Pkg02Markup03.nodeD_eq

/-- info: 'SvelteSyntax.Pkg02Markup03.picks_map' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteSyntax.Pkg02Markup03.picks_map

/-- info: 'SvelteSyntax.Pkg02Markup03.nodes_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteSyntax.Pkg02Markup03.nodes_eq

/-- info: 'SvelteSyntax.Pkg02Markup03.OtherAt.lt' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteSyntax.Pkg02Markup03.OtherAt.lt

/-- info: 'SvelteSyntax.Pkg02Markup03.kids_labels' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteSyntax.Pkg02Markup03.kids_labels

/-- info: 'SvelteSyntax.Pkg02Markup03.kids_listed' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteSyntax.Pkg02Markup03.kids_listed

/-- info: 'SvelteSyntax.Pkg02Markup03.fragment_listed' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteSyntax.Pkg02Markup03.fragment_listed

/-- info: 'SvelteSyntax.Pkg02Markup03.starts_slash' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteSyntax.Pkg02Markup03.starts_slash

/-- info: 'SvelteSyntax.Pkg02Markup03.name_str' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteSyntax.Pkg02Markup03.name_str

/-- info: 'SvelteSyntax.Pkg02Markup03.word_name' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteSyntax.Pkg02Markup03.word_name

/-- info: 'SvelteSyntax.Pkg02Markup03.void_words' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteSyntax.Pkg02Markup03.void_words

/-- info: 'SvelteSyntax.Pkg02Markup03.raw_words' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteSyntax.Pkg02Markup03.raw_words

/-- info: 'SvelteSyntax.Pkg02Markup03.lower_string' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteSyntax.Pkg02Markup03.lower_string

/-- info: 'SvelteSyntax.Pkg02Markup03.isVoid_name' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteSyntax.Pkg02Markup03.isVoid_name

/-- info: 'SvelteSyntax.Pkg02Markup03.isRaw_name' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteSyntax.Pkg02Markup03.isRaw_name

/-- info: 'SvelteSyntax.Pkg02Markup03.ended' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteSyntax.Pkg02Markup03.ended

/-- info: 'SvelteSyntax.Pkg02Markup03.pick_skip' does not depend on any axioms -/
#guard_msgs in #print axioms SvelteSyntax.Pkg02Markup03.pick_skip

/-- info: 'SvelteSyntax.Pkg02Markup03.pick_take' does not depend on any axioms -/
#guard_msgs in #print axioms SvelteSyntax.Pkg02Markup03.pick_take

/-- info: 'SvelteSyntax.Pkg02Markup03.tagged_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteSyntax.Pkg02Markup03.tagged_eq

/-- info: 'SvelteSyntax.Pkg02Markup03.content_nodes' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteSyntax.Pkg02Markup03.content_nodes

/-- info: 'SvelteSyntax.Pkg02Markup03.no_slash' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteSyntax.Pkg02Markup03.no_slash

/-- info: 'SvelteSyntax.Pkg02Markup03.content_area' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteSyntax.Pkg02Markup03.content_area

/-- info: 'SvelteSyntax.Pkg02Markup03.regular_case' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteSyntax.Pkg02Markup03.regular_case

/-- info: 'SvelteSyntax.Pkg02Markup03.omitted_case' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteSyntax.Pkg02Markup03.omitted_case

/-- info: 'SvelteSyntax.Pkg02Markup03.refs_some' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteSyntax.Pkg02Markup03.refs_some

/-- info: 'SvelteSyntax.Pkg02Markup03.tagged_case' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteSyntax.Pkg02Markup03.tagged_case

/-- info: 'SvelteSyntax.Pkg02Markup03.special_rules' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteSyntax.Pkg02Markup03.special_rules

/-- info: 'SvelteSyntax.Pkg02Markup03.name_options' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteSyntax.Pkg02Markup03.name_options

/-- info: 'SvelteSyntax.Pkg02Markup03.special_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteSyntax.Pkg02Markup03.special_eq

/-- info: 'SvelteSyntax.Pkg02Markup03.element_case' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteSyntax.Pkg02Markup03.element_case

/-- info: 'SvelteSyntax.Pkg02Markup03.inBlock_nodes' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteSyntax.Pkg02Markup03.inBlock_nodes

/-- info: 'SvelteSyntax.Pkg02Markup03.pick_has' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteSyntax.Pkg02Markup03.pick_has

/-- info: 'SvelteSyntax.Pkg02Markup03.else_inBlock' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteSyntax.Pkg02Markup03.else_inBlock

/-- info: 'SvelteSyntax.Pkg02Markup03.clause_inBlock' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteSyntax.Pkg02Markup03.clause_inBlock

/-- info: 'SvelteSyntax.Pkg02Markup03.alternate_inBlock' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteSyntax.Pkg02Markup03.alternate_inBlock

/-- info: 'SvelteSyntax.Pkg02Markup03.rest_inBlock' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteSyntax.Pkg02Markup03.rest_inBlock

/-- info: 'SvelteSyntax.Pkg02Markup03.block_case' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteSyntax.Pkg02Markup03.block_case

/-- info: 'SvelteSyntax.Pkg02Markup03.brace_check' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteSyntax.Pkg02Markup03.brace_check

/-- info: 'SvelteSyntax.Pkg02Markup03.brace_start' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteSyntax.Pkg02Markup03.brace_start

/-- info: 'SvelteSyntax.Pkg02Markup03.specialTag_case' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteSyntax.Pkg02Markup03.specialTag_case

/-- info: 'SvelteSyntax.Pkg02Markup03.node_refs' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteSyntax.Pkg02Markup03.node_refs

/-- info: 'SvelteSyntax.Pkg02Markup03.ext_some' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteSyntax.Pkg02Markup03.ext_some

/-- info: 'SvelteSyntax.Pkg02Markup03.node_case' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteSyntax.Pkg02Markup03.node_case

/-- info: 'SvelteSyntax.Pkg02Markup03.part_complete' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteSyntax.Pkg02Markup03.part_complete

/-- info: 'SvelteSyntax.Pkg02Markup03.kids_case' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteSyntax.Pkg02Markup03.kids_case

/-- info: 'SvelteSyntax.Pkg02Markup03.listed_case' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteSyntax.Pkg02Markup03.listed_case

/-- info: 'SvelteSyntax.Pkg02Markup03.inside_case' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteSyntax.Pkg02Markup03.inside_case

/-- info: 'SvelteSyntax.Pkg02Markup03.clash_sound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteSyntax.Pkg02Markup03.clash_sound

/-- info: 'SvelteSyntax.Pkg02Markup03.closers_check' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteSyntax.Pkg02Markup03.closers_check

/-- info: 'SvelteSyntax.Pkg02Markup03.closer_mem' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteSyntax.Pkg02Markup03.closer_mem

/-- info: 'SvelteSyntax.Pkg02Markup03.closer_clash' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteSyntax.Pkg02Markup03.closer_clash

/-- info: 'SvelteSyntax.Pkg02Markup03.TagAt.second' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteSyntax.Pkg02Markup03.TagAt.second

/-- info: 'SvelteSyntax.Pkg02Markup03.comment_start' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteSyntax.Pkg02Markup03.comment_start

/-- info: 'SvelteSyntax.Pkg02Markup03.expression_start' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteSyntax.Pkg02Markup03.expression_start

/-- info: 'SvelteSyntax.Pkg02Markup03.text_start' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteSyntax.Pkg02Markup03.text_start

/-- info: 'SvelteSyntax.Pkg02Markup03.case_span' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteSyntax.Pkg02Markup03.case_span

/-- info: 'SvelteSyntax.Pkg02Markup03.case_noEnd' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteSyntax.Pkg02Markup03.case_noEnd

/-- info: 'SvelteSyntax.Pkg02Markup03.case_closer' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteSyntax.Pkg02Markup03.case_closer

/-- info: 'SvelteSyntax.Pkg02Markup03.kids_split' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteSyntax.Pkg02Markup03.kids_split

/-- info: 'SvelteSyntax.Pkg02Markup03.case_closed' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteSyntax.Pkg02Markup03.case_closed

/-- info: 'SvelteSyntax.Pkg02Markup03.next_of_closed' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteSyntax.Pkg02Markup03.next_of_closed

/-- info: 'SvelteSyntax.Pkg02Markup03.no_closer' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteSyntax.Pkg02Markup03.no_closer

/-- info: 'SvelteSyntax.Pkg02Markup03.last_of_closed' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteSyntax.Pkg02Markup03.last_of_closed

/-- info: 'SvelteSyntax.Pkg02Markup03.items_of' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteSyntax.Pkg02Markup03.items_of

/-- info: 'SvelteSyntax.Pkg02Markup03.filterMap_same' depends on axioms: [Quot.sound] -/
#guard_msgs in #print axioms SvelteSyntax.Pkg02Markup03.filterMap_same

/-- info: 'SvelteSyntax.Pkg02Markup03.root_nodes' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteSyntax.Pkg02Markup03.root_nodes

/-- info: 'SvelteSyntax.Pkg02Markup03.construct_source' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteSyntax.Pkg02Markup03.construct_source

/-- info: 'SvelteSyntax.Pkg02Markup03.item_case' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteSyntax.Pkg02Markup03.item_case

/-- info: 'SvelteSyntax.Pkg02Markup03.occurs_sourced' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteSyntax.Pkg02Markup03.occurs_sourced

/-- info: 'SvelteSyntax.Pkg02Markup03.items_split' does not depend on any axioms -/
#guard_msgs in #print axioms SvelteSyntax.Pkg02Markup03.items_split

/-- info: 'SvelteSyntax.Pkg02Markup03.raw_start' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteSyntax.Pkg02Markup03.raw_start

/-- info: 'SvelteSyntax.Pkg02Markup03.fragment_split' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteSyntax.Pkg02Markup03.fragment_split

/-- info: 'SvelteSyntax.Pkg02Markup03.size_none' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteSyntax.Pkg02Markup03.size_none

/-- info: 'SvelteSyntax.Pkg02Markup03.root_next' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteSyntax.Pkg02Markup03.root_next

/-- info: 'SvelteSyntax.Pkg02Markup03.root_noEnd' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteSyntax.Pkg02Markup03.root_noEnd

/-- info: 'SvelteSyntax.Pkg02Markup03.Tiles.unique' does not depend on any axioms -/
#guard_msgs in #print axioms SvelteSyntax.Pkg02Markup03.Tiles.unique

/-- info: 'SvelteSyntax.Pkg02Markup03.kids_tiles' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteSyntax.Pkg02Markup03.kids_tiles

/-- info: 'SvelteSyntax.Pkg02Markup03.EndAt.ending' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteSyntax.Pkg02Markup03.EndAt.ending

/-- info: 'SvelteSyntax.Pkg02Markup03.area_texts' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteSyntax.Pkg02Markup03.area_texts

/-- info: 'SvelteSyntax.Pkg02Markup03.area_labels' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteSyntax.Pkg02Markup03.area_labels

/-- info: 'SvelteSyntax.Pkg02Markup03.area_exprs' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteSyntax.Pkg02Markup03.area_exprs

/-- info: 'SvelteSyntax.Pkg02Markup03.area_spans' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteSyntax.Pkg02Markup03.area_spans

/-- info: 'SvelteSyntax.Pkg02Markup03.regular_element' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteSyntax.Pkg02Markup03.regular_element

/-- info: 'SvelteSyntax.Pkg02Markup03.void_name_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteSyntax.Pkg02Markup03.void_name_iff

/-- info: 'SvelteSyntax.Pkg02Markup03.void_element' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteSyntax.Pkg02Markup03.void_element

/-- info: 'SvelteSyntax.Pkg02Markup03.self_closing_element' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteSyntax.Pkg02Markup03.self_closing_element

/-- info: 'SvelteSyntax.Pkg02Markup03.raw_text_element' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteSyntax.Pkg02Markup03.raw_text_element

/-- info: 'SvelteSyntax.Pkg02Markup03.textarea_element' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteSyntax.Pkg02Markup03.textarea_element

/-- info: 'SvelteSyntax.Pkg02Markup03.end_unique' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteSyntax.Pkg02Markup03.end_unique

/-- info: 'SvelteSyntax.Pkg02Markup03.end_tag' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteSyntax.Pkg02Markup03.end_tag

/-- info: 'SvelteSyntax.Pkg02Markup03.end_tag_names' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteSyntax.Pkg02Markup03.end_tag_names

/-- info: 'SvelteSyntax.Pkg02Markup03.list_case' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteSyntax.Pkg02Markup03.list_case

/-- info: 'SvelteSyntax.Pkg02Markup03.implicit_end' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteSyntax.Pkg02Markup03.implicit_end

/-- info: 'SvelteSyntax.Pkg02Markup03.closed_by_start_tag' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteSyntax.Pkg02Markup03.closed_by_start_tag

/-- info: 'SvelteSyntax.Pkg02Markup03.no_closing_child' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteSyntax.Pkg02Markup03.no_closing_child

/-- info: 'SvelteSyntax.Pkg02Markup03.kids_prefix' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteSyntax.Pkg02Markup03.kids_prefix

/-- info: 'SvelteSyntax.Pkg02Markup03.nested_whole' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteSyntax.Pkg02Markup03.nested_whole

/-- info: 'SvelteSyntax.Pkg02Markup03.closed_by_end_tag' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteSyntax.Pkg02Markup03.closed_by_end_tag

/-- info: 'SvelteSyntax.Pkg02Markup03.fragment_case' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteSyntax.Pkg02Markup03.fragment_case

/-- info: 'SvelteSyntax.Pkg02Markup03.delimiters' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteSyntax.Pkg02Markup03.delimiters

/-- info: 'SvelteSyntax.Pkg02Markup03.delimiter_reference' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteSyntax.Pkg02Markup03.delimiter_reference

/-- info: 'SvelteSyntax.Pkg02Markup03.delimiter_named' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteSyntax.Pkg02Markup03.delimiter_named

/-- info: 'SvelteSyntax.Pkg02Markup03.comment_node' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteSyntax.Pkg02Markup03.comment_node

/-- info: 'SvelteSyntax.Pkg02Markup03.no_text' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteSyntax.Pkg02Markup03.no_text

/-- info: 'SvelteSyntax.Pkg02Markup03.comment_accepted' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteSyntax.Pkg02Markup03.comment_accepted

/-- info: 'SvelteSyntax.Pkg02Markup03.text_accepted' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteSyntax.Pkg02Markup03.text_accepted

/-- info: 'SvelteSyntax.Pkg02Markup03.ws_unique' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteSyntax.Pkg02Markup03.ws_unique

/-- info: 'SvelteSyntax.Pkg02Markup03.second_check' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteSyntax.Pkg02Markup03.second_check

/-- info: 'SvelteSyntax.Pkg02Markup03.second_sound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteSyntax.Pkg02Markup03.second_sound

/-- info: 'SvelteSyntax.Pkg02Markup03.expressionTag_accepted' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteSyntax.Pkg02Markup03.expressionTag_accepted

/-- info: 'SvelteSyntax.Pkg02Markup03.ext_forest' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteSyntax.Pkg02Markup03.ext_forest

/-- info: 'SvelteSyntax.Pkg02Markup03.expressionTag_node' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteSyntax.Pkg02Markup03.expressionTag_node

/-- info: 'SvelteSyntax.Pkg02Markup03.kind_of' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteSyntax.Pkg02Markup03.kind_of

/-- info: 'SvelteSyntax.Pkg02Markup03.fams_apart' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteSyntax.Pkg02Markup03.fams_apart

/-- info: 'SvelteSyntax.Pkg02Markup03.fam_word' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteSyntax.Pkg02Markup03.fam_word

/-- info: 'SvelteSyntax.Pkg02Markup03.kind_unique' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteSyntax.Pkg02Markup03.kind_unique

/-- info: 'SvelteSyntax.Pkg02Markup03.ref_total' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteSyntax.Pkg02Markup03.ref_total

/-- info: 'SvelteSyntax.Pkg02Markup03.words_total' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteSyntax.Pkg02Markup03.words_total

/-- info: 'SvelteSyntax.Pkg02Markup03.some_of' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteSyntax.Pkg02Markup03.some_of

/-- info: 'SvelteSyntax.Pkg02Markup03.size_of' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteSyntax.Pkg02Markup03.size_of

/-- info: 'SvelteSyntax.Pkg02Markup03.word_total' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteSyntax.Pkg02Markup03.word_total

/-- info: 'SvelteSyntax.Pkg02Markup03.guard_some' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteSyntax.Pkg02Markup03.guard_some

/-- info: 'SvelteSyntax.Pkg02Markup03.guardRef_some' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteSyntax.Pkg02Markup03.guardRef_some

/-- info: 'SvelteSyntax.Pkg02Markup03.areaEnd_unique' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteSyntax.Pkg02Markup03.areaEnd_unique

/-- info: 'SvelteSyntax.Pkg02Markup03.mismatch_some' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteSyntax.Pkg02Markup03.mismatch_some

/-- info: 'SvelteSyntax.Pkg02Markup03.noEnd' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteSyntax.Pkg02Markup03.noEnd

/-- info: 'SvelteSyntax.Pkg02Markup03.endTag_some' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteSyntax.Pkg02Markup03.endTag_some

/-- info: 'SvelteSyntax.Pkg02Markup03.lit2_ok' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteSyntax.Pkg02Markup03.lit2_ok

/-- info: 'SvelteSyntax.Pkg02Markup03.lit2_no' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteSyntax.Pkg02Markup03.lit2_no

/-- info: 'SvelteSyntax.Pkg02Markup03.lit1_no' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteSyntax.Pkg02Markup03.lit1_no

/-- info: 'SvelteSyntax.Pkg02Markup03.Ends.seq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteSyntax.Pkg02Markup03.Ends.seq

/-- info: 'SvelteSyntax.Pkg02Markup03.selfOr_self' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteSyntax.Pkg02Markup03.selfOr_self

/-- info: 'SvelteSyntax.Pkg02Markup03.selfOr_body' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteSyntax.Pkg02Markup03.selfOr_body

/-- info: 'SvelteSyntax.Pkg02Markup03.opening_ends' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteSyntax.Pkg02Markup03.opening_ends

/-- info: 'SvelteSyntax.Pkg02Markup03.rawEnd_total' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteSyntax.Pkg02Markup03.rawEnd_total

/-- info: 'SvelteSyntax.Pkg02Markup03.raw_ends' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteSyntax.Pkg02Markup03.raw_ends

/-- info: 'SvelteSyntax.Pkg02Markup03.Reads.lt' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteSyntax.Pkg02Markup03.Reads.lt

/-- info: 'SvelteSyntax.Pkg02Markup03.lit_no' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteSyntax.Pkg02Markup03.lit_no

/-- info: 'SvelteSyntax.Pkg02Markup03.ownWords_split' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteSyntax.Pkg02Markup03.ownWords_split

/-- info: 'SvelteSyntax.Pkg02Markup03.word_none' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteSyntax.Pkg02Markup03.word_none

/-- info: 'SvelteSyntax.Pkg02Markup03.not_excluded' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteSyntax.Pkg02Markup03.not_excluded

/-- info: 'SvelteSyntax.Pkg02Markup03.alternative' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteSyntax.Pkg02Markup03.alternative

/-- info: 'SvelteSyntax.Pkg02Markup03.choice_ends' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteSyntax.Pkg02Markup03.choice_ends

/-- info: 'SvelteSyntax.Pkg02Markup03.regular_ends' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteSyntax.Pkg02Markup03.regular_ends

/-- info: 'SvelteSyntax.Pkg02Markup03.svelte_rules' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteSyntax.Pkg02Markup03.svelte_rules

/-- info: 'SvelteSyntax.Pkg02Markup03.element_accepted' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteSyntax.Pkg02Markup03.element_accepted

/-- info: 'SvelteSyntax.Pkg02Markup03.whole_of' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteSyntax.Pkg02Markup03.whole_of

/-- info: 'SvelteSyntax.Pkg02Markup03.whole_text' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteSyntax.Pkg02Markup03.whole_text

/-- info: 'SvelteSyntax.Pkg02Markup03.whole_comment' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteSyntax.Pkg02Markup03.whole_comment

/-- info: 'SvelteSyntax.Pkg02Markup03.whole_expression' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteSyntax.Pkg02Markup03.whole_expression

/-- info: 'SvelteSyntax.Pkg02Markup03.matchT_none' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteSyntax.Pkg02Markup03.matchT_none

/-- info: 'SvelteSyntax.Pkg02Markup03.no_node_end' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteSyntax.Pkg02Markup03.no_node_end

/-- info: 'SvelteSyntax.Pkg02Markup03.fails_out' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteSyntax.Pkg02Markup03.fails_out

/-- info: 'SvelteSyntax.Pkg02Markup03.omitted_tag' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteSyntax.Pkg02Markup03.omitted_tag

/-- info: 'SvelteSyntax.Pkg02Markup03.no_omitted' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteSyntax.Pkg02Markup03.no_omitted

/-- info: 'SvelteSyntax.Pkg02Markup03.closedBy_rule' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteSyntax.Pkg02Markup03.closedBy_rule

/-- info: 'SvelteSyntax.Pkg02Markup03.open_not' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteSyntax.Pkg02Markup03.open_not

/-- info: 'SvelteSyntax.Pkg02Markup03.read_done' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteSyntax.Pkg02Markup03.read_done

/-- info: 'SvelteSyntax.Pkg02Markup03.read_item' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteSyntax.Pkg02Markup03.read_item

/-- info: 'SvelteSyntax.Pkg02Markup03.read_content' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteSyntax.Pkg02Markup03.read_content

/-- info: 'SvelteSyntax.Pkg02Markup03.ws_ok' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteSyntax.Pkg02Markup03.ws_ok

/-- info: 'SvelteSyntax.Pkg02Markup03.expr_ok' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteSyntax.Pkg02Markup03.expr_ok

/-- info: 'SvelteSyntax.Pkg02Markup03.area_accepted' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteSyntax.Pkg02Markup03.area_accepted

/-- info: 'SvelteSyntax.Pkg02Markup03.Opens.size' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteSyntax.Pkg02Markup03.Opens.size

/-- info: 'SvelteSyntax.Pkg02Markup03.omitted_at' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteSyntax.Pkg02Markup03.omitted_at

/-- info: 'SvelteSyntax.Pkg02Markup03.read_plain' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteSyntax.Pkg02Markup03.read_plain

/-- info: 'SvelteSyntax.Pkg02Markup03.read_ended' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteSyntax.Pkg02Markup03.read_ended

/-- info: 'SvelteSyntax.Pkg02Markup03.read_closed' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteSyntax.Pkg02Markup03.read_closed

/-- info: 'SvelteSyntax.Pkg02Markup03.element_read' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteSyntax.Pkg02Markup03.element_read

/-- info: 'SvelteSyntax.Pkg02Markup03.elementAt_accepted' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteSyntax.Pkg02Markup03.elementAt_accepted

/-- info: 'SvelteSyntax.Pkg02Markup03.own_end_tag' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteSyntax.Pkg02Markup03.own_end_tag

/-- info: 'SvelteSyntax.Pkg02Markup03.raw_tag' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteSyntax.Pkg02Markup03.raw_tag

/-- info: 'SvelteSyntax.Pkg02Markup03.no_raw' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteSyntax.Pkg02Markup03.no_raw

/-- info: 'SvelteSyntax.Pkg02Markup03.component_accepted' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteSyntax.Pkg02Markup03.component_accepted

/-- info: 'SvelteSyntax.Pkg02Markup03.everywhere' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteSyntax.Pkg02Markup03.everywhere

/-- info: 'SvelteSyntax.Pkg02Markup03.nowhere' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteSyntax.Pkg02Markup03.nowhere

/-- info: 'SvelteSyntax.Pkg02Markup03.tagS' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteSyntax.Pkg02Markup03.tagS

/-- info: 'SvelteSyntax.Pkg02Markup03.accepted' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteSyntax.Pkg02Markup03.accepted

/-- info: 'SvelteSyntax.Pkg02Markup03.contentS' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteSyntax.Pkg02Markup03.contentS

/-- info: 'SvelteSyntax.Pkg02Markup03.opensS' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteSyntax.Pkg02Markup03.opensS

/-- info: 'SvelteSyntax.Pkg02Markup03.textS' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteSyntax.Pkg02Markup03.textS

/-- info: 'SvelteSyntax.Pkg02Markup03.no_tagS' does not depend on any axioms -/
#guard_msgs in #print axioms SvelteSyntax.Pkg02Markup03.no_tagS

/-- info: 'SvelteSyntax.Pkg02Markup03.onlyS' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteSyntax.Pkg02Markup03.onlyS
