/-
  Annex D.4 (SvelteSyntax): axiom audit of the white space code points (`Pkg00Front01.lean`), in
  the form of sec-annex-d-lean-checking. Each `#guard_msgs` fails the build if a theorem depends on
  anything beyond Lean's standard axioms (`propext`, `Classical.choice`, `Quot.sound`). Every
  theorem of the module is listed, in file order.
-/
import SvelteSyntax.Pkg00Front01

/-- info: 'SvelteSyntax.Pkg00Front01.optional_rule' does not depend on any axioms -/
#guard_msgs in #print axioms SvelteSyntax.Pkg00Front01.optional_rule

/-- info: 'SvelteSyntax.Pkg00Front01.required_rule' does not depend on any axioms -/
#guard_msgs in #print axioms SvelteSyntax.Pkg00Front01.required_rule

/-- info: 'SvelteSyntax.Pkg00Front01.white_space_names' does not depend on any axioms -/
#guard_msgs in #print axioms SvelteSyntax.Pkg00Front01.white_space_names

/-- info: 'SvelteSyntax.Pkg00Front01.inRanges_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteSyntax.Pkg00Front01.inRanges_iff

/-- info: 'SvelteSyntax.Pkg00Front01.WsRun.unique' does not depend on any axioms -/
#guard_msgs in #print axioms SvelteSyntax.Pkg00Front01.WsRun.unique

/-- info: 'SvelteSyntax.Pkg00Front01.WsRun.lt_iff' does not depend on any axioms -/
#guard_msgs in #print axioms SvelteSyntax.Pkg00Front01.WsRun.lt_iff

/-- info: 'SvelteSyntax.Pkg00Front01.cls_ws' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteSyntax.Pkg00Front01.cls_ws

/-- info: 'SvelteSyntax.Pkg00Front01.cls_not' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteSyntax.Pkg00Front01.cls_not

/-- info: 'SvelteSyntax.Pkg00Front01.star_run' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteSyntax.Pkg00Front01.star_run

/-- info: 'SvelteSyntax.Pkg00Front01.optional_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteSyntax.Pkg00Front01.optional_iff

/-- info: 'SvelteSyntax.Pkg00Front01.required_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteSyntax.Pkg00Front01.required_iff

/-- info: 'SvelteSyntax.Pkg00Front01.run_of_match' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteSyntax.Pkg00Front01.run_of_match

/-- info: 'SvelteSyntax.Pkg00Front01.accepted_of_whiteSpace' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteSyntax.Pkg00Front01.accepted_of_whiteSpace

/-- info: 'SvelteSyntax.Pkg00Front01.rejected_of_not' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteSyntax.Pkg00Front01.rejected_of_not

/-- info: 'SvelteSyntax.Pkg00Front01.not_accepted_and_rejected' does not depend on any axioms -/
#guard_msgs in #print axioms SvelteSyntax.Pkg00Front01.not_accepted_and_rejected

/-- info: 'SvelteSyntax.Pkg00Front01.ws_ascii' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteSyntax.Pkg00Front01.ws_ascii

/-- info: 'SvelteSyntax.Pkg00Front01.ws_nbsp' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteSyntax.Pkg00Front01.ws_nbsp

/-- info: 'SvelteSyntax.Pkg00Front01.ws_ogham' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteSyntax.Pkg00Front01.ws_ogham

/-- info: 'SvelteSyntax.Pkg00Front01.ws_general_punctuation_spaces' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteSyntax.Pkg00Front01.ws_general_punctuation_spaces

/-- info: 'SvelteSyntax.Pkg00Front01.ws_line_separators' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteSyntax.Pkg00Front01.ws_line_separators

/-- info: 'SvelteSyntax.Pkg00Front01.ws_narrow_nbsp' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteSyntax.Pkg00Front01.ws_narrow_nbsp

/-- info: 'SvelteSyntax.Pkg00Front01.ws_math_space' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteSyntax.Pkg00Front01.ws_math_space

/-- info: 'SvelteSyntax.Pkg00Front01.ws_ideographic_space' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteSyntax.Pkg00Front01.ws_ideographic_space

/-- info: 'SvelteSyntax.Pkg00Front01.ws_bom' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteSyntax.Pkg00Front01.ws_bom

/-- info: 'SvelteSyntax.Pkg00Front01.ws_not_other' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteSyntax.Pkg00Front01.ws_not_other

/-- info: 'SvelteSyntax.Pkg00Front01.ws_not_other_named' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteSyntax.Pkg00Front01.ws_not_other_named

/-- info: 'SvelteSyntax.Pkg00Front01.accepted_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteSyntax.Pkg00Front01.accepted_iff

/-- info: 'SvelteSyntax.Pkg00Front01.ws_end_of_input' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteSyntax.Pkg00Front01.ws_end_of_input

/-- info: 'SvelteSyntax.Pkg00Front01.seq_seq_iff' does not depend on any axioms -/
#guard_msgs in #print axioms SvelteSyntax.Pkg00Front01.seq_seq_iff

/-- info: 'SvelteSyntax.Pkg00Front01.accepted_in_production' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteSyntax.Pkg00Front01.accepted_in_production

/-- info: 'SvelteSyntax.Pkg00Front01.optional_in_production' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteSyntax.Pkg00Front01.optional_in_production

/-- info: 'SvelteSyntax.Pkg00Front01.required_in_production' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteSyntax.Pkg00Front01.required_in_production

/-- info: 'SvelteSyntax.Pkg00Front01.interp_required' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteSyntax.Pkg00Front01.interp_required

/-- info: 'SvelteSyntax.Pkg00Front01.interp_optional' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteSyntax.Pkg00Front01.interp_optional

/-- info: 'SvelteSyntax.Pkg00Front01.mem_points' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteSyntax.Pkg00Front01.mem_points
