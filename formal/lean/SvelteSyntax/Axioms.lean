/-
  Annex D.4 (SvelteSyntax): axiom audit. Each `#guard_msgs` fails the build if a theorem of the
  library depends on anything beyond Lean's standard axioms (`propext`, `Classical.choice`,
  `Quot.sound`), for example `sorryAx`. Every theorem of the library is listed here, in file
  order.
-/
import SvelteSyntax.Parse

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
