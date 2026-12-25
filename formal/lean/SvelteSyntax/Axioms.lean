/-
  Annex D.4 (SvelteSyntax): axiom audit. Each `#guard_msgs` fails the build if a theorem of the
  library depends on anything beyond Lean's standard axioms (`propext`, `Classical.choice`,
  `Quot.sound`), for example `sorryAx`. Every theorem of the library is listed here, in file
  order.
-/
import SvelteSyntax.Parse
import SvelteSyntax.BuildFacts
import SvelteSyntax.Preprocess

open SvelteSyntax SvelteSyntax.Generated

/-- info: 'SvelteSyntax.Match.det' does not depend on any axioms -/
#guard_msgs in #print axioms Match.det

/-- info: 'SvelteSyntax.MatchT.det' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms MatchT.det

/-- info: 'SvelteSyntax.MatchT.toMatch' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms MatchT.toMatch

/-- info: 'SvelteSyntax.Match.toMatchT' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Match.toMatchT

/-- info: 'SvelteSyntax.interp_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms interp_zero

/-- info: 'SvelteSyntax.interp_lit' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms interp_lit

/-- info: 'SvelteSyntax.interp_cls' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms interp_cls

/-- info: 'SvelteSyntax.interp_any' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms interp_any

/-- info: 'SvelteSyntax.interp_ext' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms interp_ext

/-- info: 'SvelteSyntax.interp_backref' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms interp_backref

/-- info: 'SvelteSyntax.interp_ref' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms interp_ref

/-- info: 'SvelteSyntax.interp_capture' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms interp_capture

/-- info: 'SvelteSyntax.interp_seq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms interp_seq

/-- info: 'SvelteSyntax.interp_choice' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms interp_choice

/-- info: 'SvelteSyntax.interp_opt' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms interp_opt

/-- info: 'SvelteSyntax.interp_star' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms interp_star

/-- info: 'SvelteSyntax.interp_plus' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms interp_plus

/-- info: 'SvelteSyntax.interp_and' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms interp_and

/-- info: 'SvelteSyntax.interp_not' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms interp_not

/-- info: 'SvelteSyntax.starLoop_acc' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms starLoop_acc

/-- info: 'SvelteSyntax.starLoop_mono' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms starLoop_mono

/-- info: 'SvelteSyntax.mapR_some' depends on axioms: [propext] -/
#guard_msgs in #print axioms mapR_some

/-- info: 'SvelteSyntax.interp_succ' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms interp_succ

/-- info: 'SvelteSyntax.interp_mono' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms interp_mono

/-- info: 'SvelteSyntax.starLoop_sound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms starLoop_sound

/-- info: 'SvelteSyntax.interp_sound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms interp_sound

/-- info: 'SvelteSyntax.interp_pos' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms interp_pos

/-- info: 'SvelteSyntax.interp_complete' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms interp_complete

/-- info: 'SvelteSyntax.interp_sound_match' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms interp_sound_match

/-- info: 'SvelteSyntax.interp_complete_match' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms interp_complete_match

/-- info: 'SvelteSyntax.interp_agrees' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms interp_agrees

/-- info: 'SvelteSyntax.lt_of_getElem?' depends on axioms: [propext] -/
#guard_msgs in #print axioms lt_of_getElem?

/-- info: 'SvelteSyntax.litAt_bound' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms litAt_bound

/-- info: 'SvelteSyntax.litStep_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms litStep_le

/-- info: 'SvelteSyntax.litStep_bound' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms litStep_bound

/-- info: 'SvelteSyntax.clsStep_eq' depends on axioms: [propext] -/
#guard_msgs in #print axioms clsStep_eq

/-- info: 'SvelteSyntax.anyStep_eq' depends on axioms: [propext] -/
#guard_msgs in #print axioms anyStep_eq

/-- info: 'SvelteSyntax.backrefStep_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms backrefStep_le

/-- info: 'SvelteSyntax.backrefStep_bound' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms backrefStep_bound

/-- info: 'SvelteSyntax.map_pair_some' depends on axioms: [propext] -/
#guard_msgs in #print axioms map_pair_some

/-- info: 'SvelteSyntax.Match.le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Match.le

/-- info: 'SvelteSyntax.Match.bound' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms Match.bound

/-- info: 'SvelteSyntax.Match.nullable' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Match.nullable

/-- info: 'SvelteSyntax.FirstCall.lt_size' depends on axioms: [propext] -/
#guard_msgs in #print axioms FirstCall.lt_size

/-- info: 'SvelteSyntax.lt_boundBelow' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms lt_boundBelow

/-- info: 'SvelteSyntax.total_aux' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms total_aux

/-- info: 'SvelteSyntax.Match.total' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Match.total

/-- info: 'SvelteSyntax.interp_terminates' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms interp_terminates

/-- info: 'SvelteSyntax.Expr.dep_pos' depends on axioms: [propext] -/
#guard_msgs in #print axioms Expr.dep_pos

/-- info: 'SvelteSyntax.mapR_ne_none' depends on axioms: [propext] -/
#guard_msgs in #print axioms mapR_ne_none

/-- info: 'SvelteSyntax.orElseR_ne_none' depends on axioms: [propext] -/
#guard_msgs in #print axioms orElseR_ne_none

/-- info: 'SvelteSyntax.bindR_ne_none' depends on axioms: [propext] -/
#guard_msgs in #print axioms bindR_ne_none

/-- info: 'SvelteSyntax.starLoop_ne_none' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms starLoop_ne_none

/-- info: 'SvelteSyntax.fuel_aux' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms fuel_aux

/-- info: 'SvelteSyntax.interp_fuelBound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms interp_fuelBound

/-- info: 'SvelteSyntax.WellFormed.noLeftCycle' depends on axioms: [propext] -/
#guard_msgs in #print axioms WellFormed.noLeftCycle

/-- info: 'SvelteSyntax.forallRules_spec' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms forallRules_spec

/-- info: 'SvelteSyntax.nullableB_sound' depends on axioms: [propext] -/
#guard_msgs in #print axioms nullableB_sound

/-- info: 'SvelteSyntax.firstCallsB_sound' depends on axioms: [propext] -/
#guard_msgs in #print axioms firstCallsB_sound

/-- info: 'SvelteSyntax.refsOkB_sound' depends on axioms: [propext] -/
#guard_msgs in #print axioms refsOkB_sound

/-- info: 'SvelteSyntax.repOkB_sound' depends on axioms: [propext] -/
#guard_msgs in #print axioms repOkB_sound

/-- info: 'SvelteSyntax.checkWellFormed_sound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms checkWellFormed_sound

/-- info: 'SvelteSyntax.checkWellFormed_rank' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms checkWellFormed_rank

/-- info: 'SvelteSyntax.refsB_sound' depends on axioms: [propext] -/
#guard_msgs in #print axioms refsB_sound

/-- info: 'SvelteSyntax.checkReachable_sound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms checkReachable_sound

/-- info: 'SvelteSyntax.Generated.goal_name' does not depend on any axioms -/
#guard_msgs in #print axioms goal_name

/-- info: 'SvelteSyntax.Generated.names_rules_size' does not depend on any axioms -/
#guard_msgs in #print axioms names_rules_size

/-- info: 'SvelteSyntax.Generated.names_nodup' does not depend on any axioms -/
#guard_msgs in #print axioms names_nodup

/-- info: 'SvelteSyntax.Generated.certificate_checks' depends on axioms: [propext] -/
#guard_msgs in #print axioms certificate_checks

/-- info: 'SvelteSyntax.Generated.grammar_wellFormed' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms grammar_wellFormed

/-- info: 'SvelteSyntax.Generated.grammar_reachable' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms grammar_reachable

/-- info: 'SvelteSyntax.Generated.grammar_noLeftCycle' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms grammar_noLeftCycle

/-- info: 'SvelteSyntax.Generated.component_match_unique' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms component_match_unique

/-- info: 'SvelteSyntax.Generated.component_interp_terminates' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms component_interp_terminates

/-- info: 'SvelteSyntax.Generated.interp_fuel' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms interp_fuel

/-- info: 'SvelteSyntax.guardExt_sound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms guardExt_sound

/-- info: 'SvelteSyntax.parse_fuel' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms parse_fuel

-- Shape, Text, Preprocess, Build, BuildFacts: the construction of the abstract syntax

namespace SvelteSyntax.Build

/-- info: 'SvelteSyntax.MatchT.mustHave' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms MatchT.mustHave

/-- info: 'SvelteSyntax.completeL_append' depends on axioms: [propext] -/
#guard_msgs in #print axioms completeL_append

/-- info: 'SvelteSyntax.completeL_mem' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms completeL_mem

/-- info: 'SvelteSyntax.MatchT.complete' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms MatchT.complete

/-- info: 'SvelteSyntax.extOkL_append' depends on axioms: [propext] -/
#guard_msgs in #print axioms extOkL_append

/-- info: 'SvelteSyntax.MatchT.extLeaves' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms MatchT.extLeaves

/-- info: 'SvelteSyntax.cpsToString_ofValid' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms cpsToString_ofValid

/-- info: 'SvelteSyntax.decodeCharRefs_noAmp' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms decodeCharRefs_noAmp

/-- info: 'SvelteSyntax.decodeCharRefs_named_two' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms decodeCharRefs_named_two

/-- info: 'SvelteSyntax.validateCharRef_planes' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms validateCharRef_planes

/-- info: 'SvelteSyntax.Generated.cssNth_signed' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Generated.cssNth_signed

/-- info: 'SvelteSyntax.Generated.cssUrl_caseInsensitive' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Generated.cssUrl_caseInsensitive

/-- info: 'SvelteSyntax.validateCharRef_lf' does not depend on any axioms -/
#guard_msgs in #print axioms validateCharRef_lf

/-- info: 'SvelteSyntax.validateCharRef_euro' does not depend on any axioms -/
#guard_msgs in #print axioms validateCharRef_euro

/-- info: 'SvelteSyntax.angleClose_string' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteSyntax.angleClose_string

/-- info: 'SvelteSyntax.bracketScan_codes' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteSyntax.bracketScan_codes

/-- info: 'SvelteSyntax.utf16ToCps_noSurrogates' depends on axioms: [propext] -/
#guard_msgs in #print axioms utf16ToCps_noSurrogates

/-- info: 'SvelteSyntax.utf16ToCps_pair' depends on axioms: [propext] -/
#guard_msgs in #print axioms utf16ToCps_pair

/-- info: 'SvelteSyntax.utf16ToCps_loneTrail' depends on axioms: [propext] -/
#guard_msgs in #print axioms utf16ToCps_loneTrail

/-- info: 'SvelteSyntax.utf16ToCps_loneLead' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteSyntax.utf16ToCps_loneLead

/-- info: 'SvelteSyntax.preprocess_text' depends on axioms: [propext] -/
#guard_msgs in #print axioms preprocess_text

/-- info: 'SvelteSyntax.preprocess_bom_once' depends on axioms: [propext] -/
#guard_msgs in #print axioms preprocess_bom_once

/-- info: 'SvelteSyntax.preprocess_not_elsewhere' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteSyntax.preprocess_not_elsewhere

/-- info: 'SvelteSyntax.preprocess_suffix' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms preprocess_suffix

/-- info: 'SvelteSyntax.preprocess_last' depends on axioms: [propext] -/
#guard_msgs in #print axioms preprocess_last

/-- info: 'SvelteSyntax.Build.req_has' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms req_has

/-- info: 'SvelteSyntax.Build.child_ok' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms child_ok

/-- info: 'SvelteSyntax.Build.size_child' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms size_child

/-- info: 'SvelteSyntax.Build.Ctx.jsOf_within' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteSyntax.Build.Ctx.jsOf_within

/-- info: 'SvelteSyntax.Build.reqs_check' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms reqs_check

/-- info: 'SvelteSyntax.Build.reqs_sound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms reqs_sound

/-- info: 'SvelteSyntax.Build.MatchT.ref_forest' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteSyntax.Build.MatchT.ref_forest

/-- info: 'SvelteSyntax.Build.nt_table_ok' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms nt_table_ok

/-- info: 'SvelteSyntax.Build.goal_visible' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms goal_visible

/-- info: 'SvelteSyntax.Build.goal_lt' does not depend on any axioms -/
#guard_msgs in #print axioms goal_lt

/-- info: 'SvelteSyntax.Build.construct_total' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms construct_total

/-- info: 'SvelteSyntax.Build.forestOf_some' depends on axioms: [propext] -/
#guard_msgs in #print axioms forestOf_some

/-- info: 'SvelteSyntax.Build.construct_sound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms construct_sound

/-- info: 'SvelteSyntax.Build.construct_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms construct_iff

/-- info: 'SvelteSyntax.Build.parseForest_leaves' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms parseForest_leaves

end SvelteSyntax.Build
