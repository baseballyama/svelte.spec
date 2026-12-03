/-
  Annex D.4 (SvelteSyntax): axiom audit of the classifier of syntax errors with IdentifierPart in
  ExternalLexicalDeclaration and the precedence of the continuation tags
  (`SyntaxIntErrors.lean`), in the form of sec-annex-d-lean-checking. Each `#guard_msgs` fails the
  build if a theorem depends on anything beyond Lean's standard axioms (`propext`,
  `Classical.choice`, `Quot.sound`). Every theorem of `SyntaxIntErrors.lean` is listed here, in
  file order.
-/

import SvelteSyntax.SyntaxIntCommand



/-- info: 'SvelteSyntax.Int.classifyFull_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteSyntax.Int.classifyFull_eq

/-- info: 'SvelteSyntax.Int.syntaxErrorInt_none_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteSyntax.Int.syntaxErrorInt_none_iff

/-- info: 'SvelteSyntax.Int.syntaxErrorInt_fuel' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteSyntax.Int.syntaxErrorInt_fuel

/-- info: 'SvelteSyntax.Int.declStepOneInt_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteSyntax.Int.declStepOneInt_iff

/-- info: 'SvelteSyntax.Int.declWordInt_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteSyntax.Int.declWordInt_iff

/-- info: 'SvelteSyntax.Int.isIdentifierPartAt_end' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteSyntax.Int.isIdentifierPartAt_end

/-- info: 'SvelteSyntax.Int.wordBoundary_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteSyntax.Int.wordBoundary_eq

/-- info: 'SvelteSyntax.Int.wordAtInt_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteSyntax.Int.wordAtInt_eq

/-- info: 'SvelteSyntax.Int.var_dollar' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteSyntax.Int.var_dollar

/-- info: 'SvelteSyntax.Int.contPrecedence_each' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteSyntax.Int.contPrecedence_each

/-- info: 'SvelteSyntax.Int.contPrecedence_each_invalid' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteSyntax.Int.contPrecedence_each_invalid

/-- info: 'SvelteSyntax.Int.hasClause_sound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteSyntax.Int.hasClause_sound

/-- info: 'SvelteSyntax.Int.awaitContinuationCode_duplicate' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteSyntax.Int.awaitContinuationCode_duplicate

/-- info: 'SvelteSyntax.Int.awaitContinuationCode_invalid' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteSyntax.Int.awaitContinuationCode_invalid

/-- info: 'SvelteSyntax.Int.contPrecedence_sound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteSyntax.Int.contPrecedence_sound

/-- info: 'SvelteSyntax.Int.classifyInt_conservative' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteSyntax.Int.classifyInt_conservative

/-- info: 'SvelteSyntax.Int.syntaxErrorInt_eq_full' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteSyntax.Int.syntaxErrorInt_eq_full

/-- info: 'SvelteSyntax.Int.syntaxErrorInt_cont' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SvelteSyntax.Int.syntaxErrorInt_cont
