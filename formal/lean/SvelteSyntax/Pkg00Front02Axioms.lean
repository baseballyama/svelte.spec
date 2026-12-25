/-
  Annex D.4 (SvelteSyntax): axiom audit of the identifiers (`Pkg00Front02.lean`,
  `Pkg00Front02Sites.lean`), in the form of sec-annex-d-lean-checking. Each `#guard_msgs` fails the
  build if a theorem depends on anything beyond Lean's standard axioms (`propext`,
  `Classical.choice`, `Quot.sound`). Every theorem of the modules is listed, in file order.
-/
import SvelteSyntax.Pkg00Front02Sites

/-- info: 'SvelteSyntax.Pkg00Front02.identifier_rules' does not depend on any axioms -/
#guard_msgs in #print axioms SvelteSyntax.Pkg00Front02.identifier_rules

/-- info: 'SvelteSyntax.Pkg00Front02.rule5_eq' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteSyntax.Pkg00Front02.rule5_eq

/-- info: 'SvelteSyntax.Pkg00Front02.words_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteSyntax.Pkg00Front02.words_eq

/-- info: 'SvelteSyntax.Pkg00Front02.words_order' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteSyntax.Pkg00Front02.words_order

/-- info: 'SvelteSyntax.Pkg00Front02.words_lower' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteSyntax.Pkg00Front02.words_lower

/-- info: 'SvelteSyntax.Pkg00Front02.Reserved.lower' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteSyntax.Pkg00Front02.Reserved.lower

/-- info: 'SvelteSyntax.Pkg00Front02.Unicode.start_letter' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteSyntax.Pkg00Front02.Unicode.start_letter

/-- info: 'SvelteSyntax.Pkg00Front02.Unicode.part_letter' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteSyntax.Pkg00Front02.Unicode.part_letter

/-- info: 'SvelteSyntax.Pkg00Front02.letter_of_lower' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteSyntax.Pkg00Front02.letter_of_lower

/-- info: 'SvelteSyntax.Pkg00Front02.Unicode.idName_letters' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteSyntax.Pkg00Front02.Unicode.idName_letters

/-- info: 'SvelteSyntax.Pkg00Front02.Unicode.idName_reserved' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteSyntax.Pkg00Front02.Unicode.idName_reserved

/-- info: 'SvelteSyntax.Pkg00Front02.Unicode.IdName.ne_nil' does not depend on any axioms -/
#guard_msgs in #print axioms SvelteSyntax.Pkg00Front02.Unicode.IdName.ne_nil

/-- info: 'SvelteSyntax.Pkg00Front02.Unicode.backslash' does not depend on any axioms -/
#guard_msgs in #print axioms SvelteSyntax.Pkg00Front02.Unicode.backslash

/-- info: 'SvelteSyntax.Pkg00Front02.litAt_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteSyntax.Pkg00Front02.litAt_iff

/-- info: 'SvelteSyntax.Pkg00Front02.At.get' does not depend on any axioms -/
#guard_msgs in #print axioms SvelteSyntax.Pkg00Front02.At.get

/-- info: 'SvelteSyntax.Pkg00Front02.at_append' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteSyntax.Pkg00Front02.at_append

/-- info: 'SvelteSyntax.Pkg00Front02.At.prefix' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteSyntax.Pkg00Front02.At.prefix

/-- info: 'SvelteSyntax.Pkg00Front02.At.eq' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteSyntax.Pkg00Front02.At.eq

/-- info: 'SvelteSyntax.Pkg00Front02.at_mid' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteSyntax.Pkg00Front02.at_mid

/-- info: 'SvelteSyntax.Pkg00Front02.at_iff_slice' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteSyntax.Pkg00Front02.at_iff_slice

/-- info: 'SvelteSyntax.Pkg00Front02.match_lit1' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteSyntax.Pkg00Front02.match_lit1

/-- info: 'SvelteSyntax.Pkg00Front02.match_start' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteSyntax.Pkg00Front02.match_start

/-- info: 'SvelteSyntax.Pkg00Front02.match_part' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteSyntax.Pkg00Front02.match_part

/-- info: 'SvelteSyntax.Pkg00Front02.star_part' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteSyntax.Pkg00Front02.star_part

/-- info: 'SvelteSyntax.Pkg00Front02.match_choiceOf' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteSyntax.Pkg00Front02.match_choiceOf

/-- info: 'SvelteSyntax.Pkg00Front02.match_word' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteSyntax.Pkg00Front02.match_word

/-- info: 'SvelteSyntax.Pkg00Front02.find_word' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteSyntax.Pkg00Front02.find_word

/-- info: 'SvelteSyntax.Pkg00Front02.nameAt_exists' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteSyntax.Pkg00Front02.nameAt_exists

/-- info: 'SvelteSyntax.Pkg00Front02.Unicode.NameAt.unique' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteSyntax.Pkg00Front02.Unicode.NameAt.unique

/-- info: 'SvelteSyntax.Pkg00Front02.match_name' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteSyntax.Pkg00Front02.match_name

/-- info: 'SvelteSyntax.Pkg00Front02.match_no_start' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteSyntax.Pkg00Front02.match_no_start

/-- info: 'SvelteSyntax.Pkg00Front02.identifier_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteSyntax.Pkg00Front02.identifier_iff

/-- info: 'SvelteSyntax.Pkg00Front02.Unicode.ext_answers' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteSyntax.Pkg00Front02.Unicode.ext_answers

/-- info: 'SvelteSyntax.Pkg00Front02.Unicode.ext_sound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteSyntax.Pkg00Front02.Unicode.ext_sound

/-- info: 'SvelteSyntax.Pkg00Front02.at_self' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteSyntax.Pkg00Front02.at_self

/-- info: 'SvelteSyntax.Pkg00Front02.partAt_end' depends on axioms: [propext] -/
#guard_msgs in #print axioms SvelteSyntax.Pkg00Front02.partAt_end

/-- info: 'SvelteSyntax.Pkg00Front02.accepted_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteSyntax.Pkg00Front02.accepted_iff

/-- info: 'SvelteSyntax.Pkg00Front02.notAccepted_of' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteSyntax.Pkg00Front02.notAccepted_of

/-- info: 'SvelteSyntax.Pkg00Front02.not_accepted_and_notAccepted' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SvelteSyntax.Pkg00Front02.not_accepted_and_notAccepted

/-- info: 'SvelteSyntax.Pkg00Front02.identifier_start' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteSyntax.Pkg00Front02.identifier_start

/-- info: 'SvelteSyntax.Pkg00Front02.identifier_start_single' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteSyntax.Pkg00Front02.identifier_start_single

/-- info: 'SvelteSyntax.Pkg00Front02.identifier_part' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteSyntax.Pkg00Front02.identifier_part

/-- info: 'SvelteSyntax.Pkg00Front02.identifier_longest' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteSyntax.Pkg00Front02.identifier_longest

/-- info: 'SvelteSyntax.Pkg00Front02.identifier_reserved' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteSyntax.Pkg00Front02.identifier_reserved

/-- info: 'SvelteSyntax.Pkg00Front02.reserved_extension' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteSyntax.Pkg00Front02.reserved_extension

/-- info: 'SvelteSyntax.Pkg00Front02.identifier_reserved_prefix' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteSyntax.Pkg00Front02.identifier_reserved_prefix

/-- info: 'SvelteSyntax.Pkg00Front02.identifier_reserved_prefix_named' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteSyntax.Pkg00Front02.identifier_reserved_prefix_named

/-- info: 'SvelteSyntax.Pkg00Front02.identifier_contextual' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteSyntax.Pkg00Front02.identifier_contextual

/-- info: 'SvelteSyntax.Pkg00Front02.identifier_case_sensitive' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteSyntax.Pkg00Front02.identifier_case_sensitive

/-- info: 'SvelteSyntax.Pkg00Front02.identifier_case_sensitive_named' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteSyntax.Pkg00Front02.identifier_case_sensitive_named

/-- info: 'SvelteSyntax.Pkg00Front02.identifier_no_escapes' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteSyntax.Pkg00Front02.identifier_no_escapes

/-- info: 'SvelteSyntax.Pkg00Front02.utf16ToCps_utf16' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteSyntax.Pkg00Front02.utf16ToCps_utf16

/-- info: 'SvelteSyntax.Pkg00Front02.identifier_supplementary' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteSyntax.Pkg00Front02.identifier_supplementary

/-- info: 'SvelteSyntax.Pkg00Front02.identifier_supplementary_single' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteSyntax.Pkg00Front02.identifier_supplementary_single

/-- info: 'SvelteSyntax.Pkg00Front02.identifier_uses' does not depend on any axioms -/
#guard_msgs in #print axioms SvelteSyntax.Pkg00Front02.identifier_uses

/-- info: 'SvelteSyntax.Pkg00Front02.site_rules' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteSyntax.Pkg00Front02.site_rules

/-- info: 'SvelteSyntax.Pkg00Front02.seq_iff' does not depend on any axioms -/
#guard_msgs in #print axioms SvelteSyntax.Pkg00Front02.seq_iff

/-- info: 'SvelteSyntax.Pkg00Front02.ref_iff' does not depend on any axioms -/
#guard_msgs in #print axioms SvelteSyntax.Pkg00Front02.ref_iff

/-- info: 'SvelteSyntax.Pkg00Front02.match_lit' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteSyntax.Pkg00Front02.match_lit

/-- info: 'SvelteSyntax.Pkg00Front02.match_char' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteSyntax.Pkg00Front02.match_char

/-- info: 'SvelteSyntax.Pkg00Front02.match_ws' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteSyntax.Pkg00Front02.match_ws

/-- info: 'SvelteSyntax.Pkg00Front02.identifier_env' does not depend on any axioms -/
#guard_msgs in #print axioms SvelteSyntax.Pkg00Front02.identifier_env

/-- info: 'SvelteSyntax.Pkg00Front02.index_site' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteSyntax.Pkg00Front02.index_site

/-- info: 'SvelteSyntax.Pkg00Front02.shorthand_site' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteSyntax.Pkg00Front02.shorthand_site

/-- info: 'SvelteSyntax.Pkg00Front02.snippet_site' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteSyntax.Pkg00Front02.snippet_site

/-- info: 'SvelteSyntax.Pkg00Front02.reserved_sites' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteSyntax.Pkg00Front02.reserved_sites

/-- info: 'SvelteSyntax.Pkg00Front02.accepted_sites' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteSyntax.Pkg00Front02.accepted_sites

/-- info: 'SvelteSyntax.Pkg00Front02.interp_identifier' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteSyntax.Pkg00Front02.interp_identifier

/-- info: 'SvelteSyntax.Pkg00Front02.isIdentifierPartAt_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteSyntax.Pkg00Front02.isIdentifierPartAt_iff

/-- info: 'SvelteSyntax.Pkg00Front02.isIdentifierStartAt_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteSyntax.Pkg00Front02.isIdentifierStartAt_iff

/-- info: 'SvelteSyntax.Pkg00Front02.identifierEnd_go' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteSyntax.Pkg00Front02.identifierEnd_go

/-- info: 'SvelteSyntax.Pkg00Front02.identifierEnd_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteSyntax.Pkg00Front02.identifierEnd_iff

/-- info: 'SvelteSyntax.Pkg00Front02.pattern_reserved' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteSyntax.Pkg00Front02.pattern_reserved

/-- info: 'SvelteSyntax.Pkg00Front02.match_whole' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteSyntax.Pkg00Front02.match_whole

/-- info: 'SvelteSyntax.Pkg00Front02.pattern_site' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteSyntax.Pkg00Front02.pattern_site

/-- info: 'SvelteSyntax.Pkg00Front02.patternAnswers_exists' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteSyntax.Pkg00Front02.patternAnswers_exists

/-- info: 'SvelteSyntax.Pkg00Front02.accepts_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteSyntax.Pkg00Front02.accepts_iff
