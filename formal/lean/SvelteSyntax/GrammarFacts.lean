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

/-- The end of the match of the nonterminal `n` at the start of `S`, or `none` when it does not
    match, without external nonterminals (`interp`, the result of Match by `interp_sound_match`;
    sec-match); used for the style sheet productions below, which have none. -/
def endOf (n : Nat) (S : List Nat) : Option Nat :=
  match interp grammar S.toArray (fun _ _ => none) (fuel S.length) (.ref n) 0 [] with
  | some (some (j, _, _)) => some j
  | _ => none

/-- **An+B expressions with a sign before the coefficient and with `n` in either case**
    (css.syntax.nth, sec-style-sheet-syntax-selectors): `CssNth` matches `-1`, `-2n`, `-2n-1`,
    `-2n - 1`, `2N`, `2N+1`, `-N+3` and `+3n` before a `)`, up to the `)`, and `-2n-1 of ` before
    a selector, with the white space after `of`. -/
theorem cssNth_signed :
    endOf NT.CssNth [45, 49, 41] = some 2 ∧
    endOf NT.CssNth [45, 50, 110, 41] = some 3 ∧
    endOf NT.CssNth [45, 50, 110, 45, 49, 41] = some 5 ∧
    endOf NT.CssNth [45, 50, 110, 32, 45, 32, 49, 41] = some 7 ∧
    endOf NT.CssNth [50, 78, 41] = some 2 ∧
    endOf NT.CssNth [50, 78, 43, 49, 41] = some 4 ∧
    endOf NT.CssNth [45, 78, 43, 51, 41] = some 4 ∧
    endOf NT.CssNth [43, 51, 110, 41] = some 3 ∧
    endOf NT.CssNth [45, 50, 110, 45, 49, 32, 111, 102, 32, 46, 120, 41] = some 9 := by
  decide +kernel

/-- The spellings of `url(` that differ only in ASCII case (sec-style-sheet-syntax-values). -/
def urlSpellings : List (List Nat) :=
  [85, 117].flatMap fun u => [82, 114].flatMap fun r => [76, 108].map fun l => [u, r, l, 40]

/-- **`url(` is matched ASCII case-insensitively** (css.syntax.strings-and-urls,
    sec-style-sheet-syntax-values): every spelling opens a URL, outside a string
    (`CssValueUrlOpen`) and inside one (`CssValueUrlOpenPlain`), also with the escape `\` before
    the first letter, and a `;` in the URL does not end the value: `CssValue` matches `url(;)` in
    every spelling up to the `;` after the `)`. -/
theorem cssUrl_caseInsensitive : ∀ s ∈ urlSpellings,
    endOf NT.CssValueUrlOpen s = some 4 ∧ endOf NT.CssValueUrlOpenPlain s = some 4 ∧
    endOf NT.CssValueUrlOpen (92 :: s) = some 5 ∧ endOf NT.CssValueUrlOpenPlain (92 :: s) = some 5 ∧
    endOf NT.CssValue (s ++ [59, 41, 59]) = some 6 := by
  decide +kernel

end SvelteSyntax.Generated
