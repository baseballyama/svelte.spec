/-
  Annex D.4 (SvelteSyntax): the grammar of the specification is well formed
  (sec-grammar-notation-well-formedness), checked in the kernel on the generated grammar
  (`SvelteSyntax/Grammar.lean`), and its consequences: Match of `Component` is defined and
  unique on every input (sec-grammar-notation-goal, sec-match).
-/
import SvelteSyntax.Grammar

namespace SvelteSyntax.Generated

open SvelteSyntax SvelteCore

/-- The goal symbol is `Component` (sec-grammar-notation-goal). -/
theorem goal_name : grammar.names[goal]? = some "Component" := by decide +kernel

/-- The productions and their names correspond one to one (sec-grammar-notation-productions). -/
theorem names_rules_size : grammar.names.size = grammar.rules.size := by decide +kernel

/-- No name is defined twice (sec-grammar-notation-well-formedness condition 1: every nonterminal
    that is used is defined exactly once), checked in the kernel on the generated grammar. -/
theorem names_nodup : grammar.names.toList.Nodup := by decide +kernel

/-- The checker of conditions 1 to 3 accepts the grammar of the specification with the
    certificate of the generator (sec-grammar-notation-well-formedness), evaluated by the kernel. -/
theorem certificate_checks : checkWellFormed grammar External.mayBeEmpty certificate = true := by
  decide +kernel

/-- **Conditions 1 to 3** of sec-grammar-notation-well-formedness hold for the grammar of the
    specification: every nonterminal used is defined, no nonterminal is left-recursive, and no
    repetition has an operand that can match the empty sequence. -/
theorem grammar_wellFormed : WellFormed grammar External.mayBeEmpty :=
  checkWellFormed_sound certificate_checks

/-- **Condition 4** of sec-grammar-notation-well-formedness: every nonterminal is reachable from
    `Component`. -/
theorem grammar_reachable : ∀ n, n < grammar.rules.size → Reachable grammar goal n :=
  checkReachable_sound (c := certificate) (by decide +kernel)

/-- No nonterminal of the grammar is left-recursive (condition 2, as the absence of a cycle) (sec-grammar-notation-well-formedness). -/
theorem grammar_noLeftCycle (n : Nat) :
    ¬ Relation.TransGen (LeftCall grammar External.mayBeEmpty) n n :=
  grammar_wellFormed.noLeftCycle n

/-- **Match of `Component` is a function** (sec-grammar-notation-goal, sec-match): for every
    source text `S` and every answer of the external nonterminals that respects
    sec-external-nonterminals-conventions, Match(`Component`, 0, ∅) has exactly one result, so
    whether a source text is matched by the grammar is determined. -/
theorem component_match_unique (S : Array Nat) (X : Ext) (hX : ExtSound External.mayBeEmpty S X) :
    ∃ r, Match grammar S X (.ref goal) 0 [] r ∧ ∀ r', Match grammar S X (.ref goal) 0 [] r' → r' = r :=
  Match.total grammar_wellFormed hX (by decide +kernel) (Nat.zero_le _) []

/-- With enough fuel, the interpreter computes the result of Match(`Component`, 0, ∅), with a
    parse tree, for every source text and every answer of the external nonterminals that respects
    `ExtSound` (sec-grammar-notation-goal). This only says that some fuel suffices; `fuel` and
    `interp_fuel` below give one. -/
theorem component_interp_terminates (S : Array Nat) (X : Ext)
    (hX : ExtSound External.mayBeEmpty S X) :
    ∃ fuel r, Match grammar S X (.ref goal) 0 [] r ∧
      ∀ m, fuel ≤ m → ∃ r', interp grammar S X m (.ref goal) 0 [] = some r' ∧ strip r' = r :=
  interp_terminates grammar_wellFormed hX (by decide +kernel) (Nat.zero_le _) []

/-- A bound of the ranks of the certificate (sec-grammar-notation-well-formedness condition 2). -/
def rankBound : Nat := boundBelow (fun m => certificate.rank.getD m 0) grammar.rules.size

/-- The fuel of the interpreter for an input of length `len` (sec-match): `fuelBound` with the
    ranks of the certificate and `Grammar.depBound` of the grammar of the specification. -/
def fuel (len : Nat) : Nat := fuelBound rankBound grammar.depBound len

/-- **The fuel `fuel` suffices** (sec-grammar-notation-goal, sec-match): for every source text,
    every answer of the external nonterminals that respects `ExtSound`, every nonterminal,
    position and environment, the interpreter with `fuel |S|` (or more) has a result, which by
    `interp_sound_match` is the result of Match. -/
theorem interp_fuel (S : Array Nat) (X : Ext) (hX : ExtSound External.mayBeEmpty S X) {n : Nat}
    (hn : n < grammar.rules.size) {i : Nat} (hi : i ≤ S.size) (Γ : Env) {m : Nat}
    (hm : fuel S.size ≤ m) : interp grammar S X m (.ref n) i Γ ≠ none :=
  interp_fuelBound grammar_wellFormed _ (checkWellFormed_rank certificate_checks)
    hX hn hi Γ hm

end SvelteSyntax.Generated
