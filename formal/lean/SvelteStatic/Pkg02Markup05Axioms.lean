/-
  Annex D.3 (SvelteStatic), work package 02-markup-05: the axioms that the theorems of the package depend
  on. The build fails if a theorem depends on anything other than `propext`, `Classical.choice` and
  `Quot.sound`.
-/
import SvelteStatic.Pkg02Markup05Examples

/-- info: 'SvelteStatic.Pkg02Markup05.contains_iff' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg02Markup05.contains_iff

/-- info: 'SvelteStatic.Pkg02Markup05.Within.trans' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg02Markup05.Within.trans

/-- info: 'SvelteStatic.Pkg02Markup05.trailing_iff' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg02Markup05.trailing_iff

/-- info: 'SvelteStatic.Pkg02Markup05.Gap.le' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg02Markup05.Gap.le

/-- info: 'SvelteStatic.Pkg02Markup05.gap_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg02Markup05.gap_iff

/-- info: 'SvelteStatic.Pkg02Markup05.precedes_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg02Markup05.precedes_iff

/-- info: 'SvelteStatic.Pkg02Markup05.dropWhile_append_of_all' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg02Markup05.dropWhile_append_of_all

/-- info: 'SvelteStatic.Pkg02Markup05.ignore_split' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg02Markup05.ignore_split

/-- info: 'SvelteStatic.Pkg02Markup05.isIgnoreComment_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg02Markup05.isIgnoreComment_iff

/-- info: 'SvelteStatic.Pkg02Markup05.ignoreText_unique' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg02Markup05.ignoreText_unique

/-- info: 'SvelteStatic.Pkg02Markup05.head_dropWhile' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg02Markup05.head_dropWhile

/-- info: 'SvelteStatic.Pkg02Markup05.drop_takeWhile' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg02Markup05.drop_takeWhile

/-- info: 'SvelteStatic.Pkg02Markup05.words_scan' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg02Markup05.words_scan

/-- info: 'SvelteStatic.Pkg02Markup05.words_total' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg02Markup05.words_total

/-- info: 'SvelteStatic.Pkg02Markup05.split_run' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg02Markup05.split_run

/-- info: 'SvelteStatic.Pkg02Markup05.words_unique' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg02Markup05.words_unique

/-- info: 'SvelteStatic.Pkg02Markup05.words_gap' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg02Markup05.words_gap

/-- info: 'SvelteStatic.Pkg02Markup05.whitespace_not_word' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg02Markup05.whitespace_not_word

/-- info: 'SvelteStatic.Pkg02Markup05.mem_upto' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg02Markup05.mem_upto

/-- info: 'SvelteStatic.Pkg02Markup05.ignoreCodes_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg02Markup05.ignoreCodes_eq

/-- info: 'SvelteStatic.Pkg02Markup05.mem_ignoreCodes_runes' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg02Markup05.mem_ignoreCodes_runes

/-- info: 'SvelteStatic.Pkg02Markup05.mem_ignoreCodes_legacy' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg02Markup05.mem_ignoreCodes_legacy

/-- info: 'SvelteStatic.Pkg02Markup05.replacement_of_warning' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg02Markup05.replacement_of_warning

/-- info: 'SvelteStatic.Pkg02Markup05.ignoreCodes_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg02Markup05.ignoreCodes_iff

/-- info: 'SvelteStatic.Pkg02Markup05.warning_listed' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg02Markup05.warning_listed

/-- info: 'SvelteStatic.Pkg02Markup05.muteNodes_eq' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg02Markup05.muteNodes_eq

/-- info: 'SvelteStatic.Pkg02Markup05.muteBranches_eq' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg02Markup05.muteBranches_eq

/-- info: 'SvelteStatic.Pkg02Markup05.muteOpt_eq' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg02Markup05.muteOpt_eq

/-- info: 'SvelteStatic.Pkg02Markup05.muteClause_body' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg02Markup05.muteClause_body

/-- info: 'SvelteStatic.Pkg02Markup05.toList_map' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg02Markup05.toList_map

/-- info: 'SvelteStatic.Pkg02Markup05.subFragments_mute' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg02Markup05.subFragments_mute

/-- info: 'SvelteStatic.Pkg02Markup05.fragAt_mute' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg02Markup05.fragAt_mute

/-- info: 'SvelteStatic.Pkg02Markup05.fragAt_of_mute' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg02Markup05.fragAt_of_mute

/-- info: 'SvelteStatic.Pkg02Markup05.not_ignore_empty' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg02Markup05.not_ignore_empty

/-- info: 'SvelteStatic.Pkg02Markup05.mute_comment' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg02Markup05.mute_comment

/-- info: 'SvelteStatic.Pkg02Markup05.mute_visits' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg02Markup05.mute_visits

/-- info: 'SvelteStatic.Pkg02Markup05.back_mute' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg02Markup05.back_mute

/-- info: 'SvelteStatic.Pkg02Markup05.mute_script' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg02Markup05.mute_script

/-- info: 'SvelteStatic.Pkg02Markup05.mute_scriptCodes' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg02Markup05.mute_scriptCodes

/-- info: 'SvelteStatic.Pkg02Markup05.uSt_muted' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg02Markup05.uSt_muted

/-- info: 'SvelteStatic.Pkg02Markup05.rulesRaw_no_ignores' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg02Markup05.rulesRaw_no_ignores

/-- info: 'SvelteStatic.Pkg02Markup05.rulesRaw_comments' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg02Markup05.rulesRaw_comments

/-- info: 'SvelteStatic.Pkg02Markup05.namesB_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg02Markup05.namesB_iff

/-- info: 'SvelteStatic.Pkg02Markup05.Ignoring.isIgnore' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg02Markup05.Ignoring.isIgnore

/-- info: 'SvelteStatic.Pkg02Markup05.triviaB_iff' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg02Markup05.triviaB_iff

/-- info: 'SvelteStatic.Pkg02Markup05.nodeIgnores_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg02Markup05.nodeIgnores_iff

/-- info: 'SvelteStatic.Pkg02Markup05.mem_zipIdx_split' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg02Markup05.mem_zipIdx_split

/-- info: 'SvelteStatic.Pkg02Markup05.nodeB_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg02Markup05.nodeB_iff

/-- info: 'SvelteStatic.Pkg02Markup05.commentsBefore_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg02Markup05.commentsBefore_iff

/-- info: 'SvelteStatic.Pkg02Markup05.textB_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg02Markup05.textB_iff

/-- info: 'SvelteStatic.Pkg02Markup05.scriptB_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg02Markup05.scriptB_iff

/-- info: 'SvelteStatic.Pkg02Markup05.jsB_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg02Markup05.jsB_iff

/-- info: 'SvelteStatic.Pkg02Markup05.suppressedB_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg02Markup05.suppressedB_iff

/-- info: 'SvelteStatic.Pkg02Markup05.mem_checkIgnores' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg02Markup05.mem_checkIgnores

/-- info: 'SvelteStatic.Pkg02Markup05.mem_nodesBefore' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg02Markup05.mem_nodesBefore

/-- info: 'SvelteStatic.Pkg02Markup05.nodesBefore_sorted' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg02Markup05.nodesBefore_sorted

/-- info: 'SvelteStatic.Pkg02Markup05.back_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg02Markup05.back_iff

/-- info: 'SvelteStatic.Pkg02Markup05.scriptComment_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg02Markup05.scriptComment_iff

/-- info: 'SvelteStatic.Pkg02Markup05.ignoreData_after' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg02Markup05.ignoreData_after

/-- info: 'SvelteStatic.Pkg02Markup05.ignoreData_between' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg02Markup05.ignoreData_between

/-- info: 'SvelteStatic.Pkg02Markup05.applies_unique' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg02Markup05.applies_unique

/-- info: 'SvelteStatic.Pkg02Markup05.spansNested_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg02Markup05.spansNested_iff

/-- info: 'SvelteStatic.Pkg02Markup05.sub_not_trivia' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg02Markup05.sub_not_trivia

/-- info: 'SvelteStatic.Pkg02Markup05.fragAt_up' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg02Markup05.fragAt_up

/-- info: 'SvelteStatic.Pkg02Markup05.nodeIgnored_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg02Markup05.nodeIgnored_iff

/-- info: 'SvelteStatic.Pkg02Markup05.isBidi_iff' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg02Markup05.isBidi_iff

/-- info: 'SvelteStatic.Pkg02Markup05.bidiRuns_fold' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg02Markup05.bidiRuns_fold

/-- info: 'SvelteStatic.Pkg02Markup05.fold_gap' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg02Markup05.fold_gap

/-- info: 'SvelteStatic.Pkg02Markup05.fold_run' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg02Markup05.fold_run

/-- info: 'SvelteStatic.Pkg02Markup05.fold_head' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg02Markup05.fold_head

/-- info: 'SvelteStatic.Pkg02Markup05.runs_fold' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg02Markup05.runs_fold

/-- info: 'SvelteStatic.Pkg02Markup05.runs_total' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg02Markup05.runs_total

/-- info: 'SvelteStatic.Pkg02Markup05.bidiRuns_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg02Markup05.bidiRuns_iff

/-- info: 'SvelteStatic.Pkg02Markup05.runs_pos' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg02Markup05.runs_pos

/-- info: 'SvelteStatic.Pkg02Markup05.bidiRuns_pos' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg02Markup05.bidiRuns_pos

/-- info: 'SvelteStatic.Pkg02Markup05.mem_chunkTexts' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg02Markup05.mem_chunkTexts

/-- info: 'SvelteStatic.Pkg02Markup05.mem_textValues' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg02Markup05.mem_textValues

/-- info: 'SvelteStatic.Pkg02Markup05.applies_exists' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg02Markup05.applies_exists

/-- info: 'SvelteStatic.Pkg02Markup05.mem_takeWhile_split' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg02Markup05.mem_takeWhile_split

/-- info: 'SvelteStatic.Pkg02Markup05.mem_lead' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg02Markup05.mem_lead

/-- info: 'SvelteStatic.Pkg02Markup05.mem_ignoreCommentsOf' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg02Markup05.mem_ignoreCommentsOf

/-- info: 'SvelteStatic.Pkg02Markup05.htmlIgnoreDiags_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg02Markup05.htmlIgnoreDiags_eq

/-- info: 'SvelteStatic.Pkg02Markup05.mem_commentsOf' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg02Markup05.mem_commentsOf

/-- info: 'SvelteStatic.Pkg02Markup05.sublist_flatMap' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg02Markup05.sublist_flatMap

/-- info: 'SvelteStatic.Pkg02Markup05.checkIgnoreWords_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg02Markup05.checkIgnoreWords_eq

/-- info: 'SvelteStatic.Pkg02Markup05.evaluated_of_mem' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg02Markup05.evaluated_of_mem

/-- info: 'SvelteStatic.Pkg02Markup05.evaluated_sublist' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg02Markup05.evaluated_sublist

/-- info: 'SvelteStatic.Pkg02Markup05.upto_eq' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg02Markup05.upto_eq

/-- info: 'SvelteStatic.Pkg02Markup05.upto_exists' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg02Markup05.upto_exists

/-- info: 'SvelteStatic.Pkg02Markup05.codeList_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg02Markup05.codeList_iff

/-- info: 'SvelteStatic.Pkg02Markup05.evalDiags_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg02Markup05.evalDiags_eq

/-- info: 'SvelteStatic.Pkg02Markup05.ignoreWordCode_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg02Markup05.ignoreWordCode_iff

/-- info: 'SvelteStatic.Pkg02Markup05.suppress' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg02Markup05.suppress

/-- info: 'SvelteStatic.Pkg02Markup05.suppress_between' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg02Markup05.suppress_between

/-- info: 'SvelteStatic.Pkg02Markup05.nodeIgnores_after' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg02Markup05.nodeIgnores_after

/-- info: 'SvelteStatic.Pkg02Markup05.not_siblings' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg02Markup05.not_siblings

/-- info: 'SvelteStatic.Pkg02Markup05.ordinary_comment' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg02Markup05.ordinary_comment

/-- info: 'SvelteStatic.Pkg02Markup05.script_suppress' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg02Markup05.script_suppress

/-- info: 'SvelteStatic.Pkg02Markup05.trailing_precedes_nothing' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg02Markup05.trailing_precedes_nothing

/-- info: 'SvelteStatic.Pkg02Markup05.trailing_reported' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg02Markup05.trailing_reported

/-- info: 'SvelteStatic.Pkg02Markup05.script_element_suppress' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg02Markup05.script_element_suppress

/-- info: 'SvelteStatic.Pkg02Markup05.white_split' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg02Markup05.white_split

/-- info: 'SvelteStatic.Pkg02Markup05.script_element_last' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg02Markup05.script_element_last

/-- info: 'SvelteStatic.Pkg02Markup05.parse_warnings' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg02Markup05.parse_warnings

/-- info: 'SvelteStatic.Pkg02Markup05.ownCode_iff' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg02Markup05.ownCode_iff

/-- info: 'SvelteStatic.Pkg02Markup05.bidiDiags_code' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg02Markup05.bidiDiags_code

/-- info: 'SvelteStatic.Pkg02Markup05.mem_evalDiags' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg02Markup05.mem_evalDiags

/-- info: 'SvelteStatic.Pkg02Markup05.wordWarnings_code' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg02Markup05.wordWarnings_code

/-- info: 'SvelteStatic.Pkg02Markup05.mem_rawCheck_word' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg02Markup05.mem_rawCheck_word

/-- info: 'SvelteStatic.Pkg02Markup05.word_reported' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg02Markup05.word_reported

/-- info: 'SvelteStatic.Pkg02Markup05.unknown_code' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg02Markup05.unknown_code

/-- info: 'SvelteStatic.Pkg02Markup05.legacy_code' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg02Markup05.legacy_code

/-- info: 'SvelteStatic.Pkg02Markup05.each_word' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg02Markup05.each_word

/-- info: 'SvelteStatic.Pkg02Markup05.legacy_word_suppresses_nothing' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg02Markup05.legacy_word_suppresses_nothing

/-- info: 'SvelteStatic.Pkg02Markup05.legacy_list' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg02Markup05.legacy_list

/-- info: 'SvelteStatic.Pkg02Markup05.legacy_table' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg02Markup05.legacy_table

/-- info: 'SvelteStatic.Pkg02Markup05.legacyRow_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg02Markup05.legacyRow_iff

/-- info: 'SvelteStatic.Pkg02Markup05.replacement_row' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg02Markup05.replacement_row

/-- info: 'SvelteStatic.Pkg02Markup05.replacement_other' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg02Markup05.replacement_other

/-- info: 'SvelteStatic.Pkg02Markup05.style_back' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg02Markup05.style_back

/-- info: 'SvelteStatic.Pkg02Markup05.styleComment_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg02Markup05.styleComment_iff

/-- info: 'SvelteStatic.Pkg02Markup05.legacy_table_ignores' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg02Markup05.legacy_table_ignores

/-- info: 'SvelteStatic.Pkg02Markup05.legacy_table_reported' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg02Markup05.legacy_table_reported

/-- info: 'SvelteStatic.Pkg02Markup05.no_node' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg02Markup05.no_node

/-- info: 'SvelteStatic.Pkg02Markup05.evaluatedAfter_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg02Markup05.evaluatedAfter_iff

/-- info: 'SvelteStatic.Pkg02Markup05.mem_rawCheck_bidi' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg02Markup05.mem_rawCheck_bidi

/-- info: 'SvelteStatic.Pkg02Markup05.bidiLiteral_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg02Markup05.bidiLiteral_iff

/-- info: 'SvelteStatic.Pkg02Markup05.mem_bidiDiags' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg02Markup05.mem_bidiDiags

/-- info: 'SvelteStatic.Pkg02Markup05.bidi_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg02Markup05.bidi_iff

/-- info: 'SvelteStatic.Pkg02Markup05.count_flatMap_replicate' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg02Markup05.count_flatMap_replicate

/-- info: 'SvelteStatic.Pkg02Markup05.count_literals' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg02Markup05.count_literals

/-- info: 'SvelteStatic.Pkg02Markup05.bidi_count' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg02Markup05.bidi_count

/-- info: 'SvelteStatic.Pkg02Markup05.bidi_ignored' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteStatic.Pkg02Markup05.bidi_ignored
