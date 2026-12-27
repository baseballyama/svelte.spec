/-
  Annex D.4 (SvelteSyntax), package 00-front-12: axiom audit of the files `SvelteSyntax/Pkg00Front12*.lean`. Each `#guard_msgs`
  fails the build if a theorem depends on anything beyond the standard axioms (`propext`, `Classical.choice`,
  `Quot.sound`). Every theorem of these files is listed here (sec-annex-d-lean-checking).
-/
import SvelteSyntax.Pkg00Front12

/-- info: 'SvelteSyntax.Pkg00Front12.firstCode_none_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSyntax.Pkg00Front12.firstCode_none_iff

/-- info: 'SvelteSyntax.Pkg00Front12.syntaxCode_none_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSyntax.Pkg00Front12.syntaxCode_none_iff

/-- info: 'SvelteSyntax.Pkg00Front12.run_stops' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSyntax.Pkg00Front12.run_stops

/-- info: 'SvelteSyntax.Pkg00Front12.decls_complete' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSyntax.Pkg00Front12.decls_complete

/-- info: 'SvelteSyntax.Pkg00Front12.structure_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSyntax.Pkg00Front12.structure_iff

/-- info: 'SvelteSyntax.Pkg00Front12.code_condition' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSyntax.Pkg00Front12.code_condition

/-- info: 'SvelteSyntax.Pkg00Front12.code_only' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSyntax.Pkg00Front12.code_only

/-- info: 'SvelteSyntax.Pkg00Front12.style_code' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSyntax.Pkg00Front12.style_code

/-- info: 'SvelteSyntax.Pkg00Front12.markup_findSome' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSyntax.Pkg00Front12.markup_findSome

/-- info: 'SvelteSyntax.Pkg00Front12.clause_findSome' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSyntax.Pkg00Front12.clause_findSome

/-- info: 'SvelteSyntax.Pkg00Front12.markup_code' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSyntax.Pkg00Front12.markup_code

/-- info: 'SvelteSyntax.Pkg00Front12.block_code' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSyntax.Pkg00Front12.block_code

/-- info: 'SvelteSyntax.Pkg00Front12.irregular_code' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSyntax.Pkg00Front12.irregular_code

/-- info: 'SvelteSyntax.Pkg00Front12.rule_code' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSyntax.Pkg00Front12.rule_code

/-- info: 'SvelteSyntax.Pkg00Front12.continuation_code' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSyntax.Pkg00Front12.continuation_code

/-- info: 'SvelteSyntax.Pkg00Front12.runsOn_iff' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSyntax.Pkg00Front12.runsOn_iff

/-- info: 'SvelteSyntax.Pkg00Front12.debug_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSyntax.Pkg00Front12.debug_iff

/-- info: 'SvelteSyntax.Pkg00Front12.brace_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSyntax.Pkg00Front12.brace_iff

/-- info: 'SvelteSyntax.Pkg00Front12.reserved_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSyntax.Pkg00Front12.reserved_iff

/-- info: 'SvelteSyntax.Pkg00Front12.unknownTag_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSyntax.Pkg00Front12.unknownTag_iff

/-- info: 'SvelteSyntax.Pkg00Front12.unknownTag_applies' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSyntax.Pkg00Front12.unknownTag_applies

/-- info: 'SvelteSyntax.Pkg00Front12.default_code' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSyntax.Pkg00Front12.default_code

/-- info: 'SvelteSyntax.Pkg00Front12.weak_default' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSyntax.Pkg00Front12.weak_default

/-- info: 'SvelteSyntax.Pkg00Front12.defaults_code' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SvelteSyntax.Pkg00Front12.defaults_code
