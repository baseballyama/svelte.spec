/-
  Annex D.4 (SvelteSyntax): axiom audit of the complete classifier of syntax errors and of the
  construction of style sheets (`SyntaxFullTrace.lean`, `SyntaxFullErrors.lean`,
  `SyntaxFullSheet.lean`), in the form of sec-annex-d-lean-checking. Each `#guard_msgs` fails the
  build if a theorem depends on anything beyond Lean's standard axioms (`propext`,
  `Classical.choice`, `Quot.sound`), for example `sorryAx`. Every theorem of the files
  `SyntaxFull*.lean` is listed here, in file order.
-/
import SvelteSyntax.SyntaxFullCommand

/-- info: 'SvelteSyntax.Full.traceLStar_agrees' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteSyntax.Full.traceLStar_agrees

/-- info: 'SvelteSyntax.Full.traceL_agrees' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteSyntax.Full.traceL_agrees

/-- info: 'SvelteSyntax.Full.traceL_ref' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteSyntax.Full.traceL_ref

/-- info: 'SvelteSyntax.Full.traceL_capture' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteSyntax.Full.traceL_capture

/-- info: 'SvelteSyntax.Full.traceL_seq' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteSyntax.Full.traceL_seq

/-- info: 'SvelteSyntax.Full.traceL_choice' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteSyntax.Full.traceL_choice

/-- info: 'SvelteSyntax.Full.traceL_opt' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteSyntax.Full.traceL_opt

/-- info: 'SvelteSyntax.Full.traceL_star' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteSyntax.Full.traceL_star

/-- info: 'SvelteSyntax.Full.traceL_plus' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteSyntax.Full.traceL_plus

/-- info: 'SvelteSyntax.Full.traceL_and' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteSyntax.Full.traceL_and

/-- info: 'SvelteSyntax.Full.traceL_not' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteSyntax.Full.traceL_not

/-- info: 'SvelteSyntax.Full.traceLStar_mono' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteSyntax.Full.traceLStar_mono

/-- info: 'SvelteSyntax.Full.traceL_succ' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteSyntax.Full.traceL_succ

/-- info: 'SvelteSyntax.Full.traceL_mono' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteSyntax.Full.traceL_mono

/-- info: 'SvelteSyntax.Full.runL_result' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteSyntax.Full.runL_result

/-- info: 'SvelteSyntax.Full.syntaxErrorFull_none_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteSyntax.Full.syntaxErrorFull_none_iff

/-- info: 'SvelteSyntax.Full.syntaxErrorFull_fuel' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteSyntax.Full.syntaxErrorFull_fuel

/-- info: 'SvelteSyntax.Full.classifyFull_conservative' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteSyntax.Full.classifyFull_conservative

/-- info: 'SvelteSyntax.Full.afterAnd_closedBy' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteSyntax.Full.afterAnd_closedBy

/-- info: 'SvelteSyntax.Full.afterRef_endTag' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteSyntax.Full.afterRef_endTag

/-- info: 'SvelteSyntax.Full.afterRef_other' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteSyntax.Full.afterRef_other

/-- info: 'SvelteSyntax.Full.refineAuto_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteSyntax.Full.refineAuto_spec

/-- info: 'SvelteSyntax.Full.refineAuto_other' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteSyntax.Full.refineAuto_other

/-- info: 'SvelteSyntax.Full.classifyFull_decl' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteSyntax.Full.classifyFull_decl

/-- info: 'SvelteSyntax.Full.declFailCode_stepOne' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteSyntax.Full.declFailCode_stepOne

/-- info: 'SvelteSyntax.Full.declFailCode_notWord' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteSyntax.Full.declFailCode_notWord

/-- info: 'SvelteSyntax.Full.wordAt_wordChar' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteSyntax.Full.wordAt_wordChar

/-- info: 'SvelteSyntax.Full.wordAt_boundary' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteSyntax.Full.wordAt_boundary

/-- info: 'SvelteSyntax.Full.declFailCode_otherStatement' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteSyntax.Full.declFailCode_otherStatement

/-- info: 'SvelteSyntax.Full.declFailCode_expressionStatement' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteSyntax.Full.declFailCode_expressionStatement

/-- info: 'SvelteSyntax.Full.declFailCode_eof' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteSyntax.Full.declFailCode_eof

/-- info: 'SvelteSyntax.Full.declFailCode_parse' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteSyntax.Full.declFailCode_parse

/-- info: 'SvelteSyntax.Full.declFailCode_mem' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteSyntax.Full.declFailCode_mem

/-- info: 'SvelteSyntax.Full.bracketScan_fail_mem' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteSyntax.Full.bracketScan_fail_mem

/-- info: 'SvelteSyntax.Full.bracketScan_mismatch' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteSyntax.Full.bracketScan_mismatch

/-- info: 'SvelteSyntax.Full.bracketScan_unterminated' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteSyntax.Full.bracketScan_unterminated

/-- info: 'SvelteSyntax.Full.bracketScan_eof' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteSyntax.Full.bracketScan_eof

/-- info: 'SvelteSyntax.Full.extCode_pattern_expected' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteSyntax.Full.extCode_pattern_expected

/-- info: 'SvelteSyntax.Full.extCode_pattern_bracket' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteSyntax.Full.extCode_pattern_bracket

/-- info: 'SvelteSyntax.Full.extCode_pattern_reserved' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteSyntax.Full.extCode_pattern_reserved

/-- info: 'SvelteSyntax.Full.extCode_snippet_noParen' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteSyntax.Full.extCode_snippet_noParen

/-- info: 'SvelteSyntax.Full.extCode_mem' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteSyntax.Full.extCode_mem

/-- info: 'SvelteSyntax.Full.lettersAt_else' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteSyntax.Full.lettersAt_else

/-- info: 'SvelteSyntax.Full.isWs_of_letter' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteSyntax.Full.isWs_of_letter

/-- info: 'SvelteSyntax.Full.ifContinuationCode_elseif' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteSyntax.Full.ifContinuationCode_elseif

/-- info: 'SvelteSyntax.Full.ifContinuationCode_noElse' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteSyntax.Full.ifContinuationCode_noElse

/-- info: 'SvelteSyntax.Full.ifContinuationCode_afterElse' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteSyntax.Full.ifContinuationCode_afterElse

/-- info: 'SvelteSyntax.Full.ifContinuationCode_notAfterElse' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteSyntax.Full.ifContinuationCode_notAfterElse

/-- info: 'SvelteSyntax.Full.ifContinuationCode_eof' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteSyntax.Full.ifContinuationCode_eof

/-- info: 'SvelteSyntax.Full.tagCode_if' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteSyntax.Full.tagCode_if

/-- info: 'SvelteSyntax.Full.fixCont_other' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteSyntax.Full.fixCont_other

/-- info: 'SvelteSyntax.Full.fixCont_ifAfterElse' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteSyntax.Full.fixCont_ifAfterElse

/-- info: 'SvelteSyntax.Full.fixCont_each' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteSyntax.Full.fixCont_each

/-- info: 'SvelteSyntax.Full.eachContinuationCode_eof' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteSyntax.Full.eachContinuationCode_eof

/-- info: 'SvelteSyntax.Full.cssReqs_check' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteSyntax.Full.cssReqs_check

/-- info: 'SvelteSyntax.Full.cssReqs_sound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteSyntax.Full.cssReqs_sound

/-- info: 'SvelteSyntax.Full.child_okC' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteSyntax.Full.child_okC

/-- info: 'SvelteSyntax.Full.reqC_has' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteSyntax.Full.reqC_has

/-- info: 'SvelteSyntax.Full.takeHex_length' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteSyntax.Full.takeHex_length

/-- info: 'SvelteSyntax.Full.identValueF_noEscape' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteSyntax.Full.identValueF_noEscape

/-- info: 'SvelteSyntax.Full.identValue_noEscape' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteSyntax.Full.identValue_noEscape

/-- info: 'SvelteSyntax.Full.identValueF_simpleEscape' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteSyntax.Full.identValueF_simpleEscape

/-- info: 'SvelteSyntax.Full.identValue_hex' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteSyntax.Full.identValue_hex

/-- info: 'SvelteSyntax.Full.assemble_length' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteSyntax.Full.assemble_length

/-- info: 'SvelteSyntax.Full.assemble_first' does not depend on any axioms -/
#guard_msgs in #print axioms SvelteSyntax.Full.assemble_first

/-- info: 'SvelteSyntax.Full.assemble_last_combinator' does not depend on any axioms -/
#guard_msgs in #print axioms SvelteSyntax.Full.assemble_last_combinator

/-- info: 'SvelteSyntax.Full.constructFull_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteSyntax.Full.constructFull_iff

/-- info: 'SvelteSyntax.Full.constructFull_same' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteSyntax.Full.constructFull_same

/-- info: 'SvelteSyntax.Full.parseForest_cssComplete' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteSyntax.Full.parseForest_cssComplete

/-- info: 'SvelteSyntax.Full.picks_val' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteSyntax.Full.picks_val

/-- info: 'SvelteSyntax.Full.pick?_isSome' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteSyntax.Full.pick?_isSome

/-- info: 'SvelteSyntax.Full.length_filterMap_ite' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteSyntax.Full.length_filterMap_ite

/-- info: 'SvelteSyntax.Full.sheetsOf_length' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteSyntax.Full.sheetsOf_length

/-- info: 'SvelteSyntax.Full.zip_map_styles' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteSyntax.Full.zip_map_styles

/-- info: 'SvelteSyntax.Full.build_some' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteSyntax.Full.build_some

/-- info: 'SvelteSyntax.Full.constructFull_styles' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteSyntax.Full.constructFull_styles

/-- info: 'SvelteSyntax.Full.constructFull_sheets' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteSyntax.Full.constructFull_sheets

/-- info: 'SvelteSyntax.Full.picks_ne_nil_of_has' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteSyntax.Full.picks_ne_nil_of_has

/-- info: 'SvelteSyntax.Full.compoundOf_ne_nil' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteSyntax.Full.compoundOf_ne_nil

/-- info: 'SvelteSyntax.Full.assemble_mem' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteSyntax.Full.assemble_mem

/-- info: 'SvelteSyntax.Full.exists_mem_picks' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteSyntax.Full.exists_mem_picks

/-- info: 'SvelteSyntax.Full.assemble_ne_nil' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteSyntax.Full.assemble_ne_nil

/-- info: 'SvelteSyntax.Full.complexOf_ne_nil' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteSyntax.Full.complexOf_ne_nil

/-- info: 'SvelteSyntax.Full.selectorListOf_ne_nil' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteSyntax.Full.selectorListOf_ne_nil
