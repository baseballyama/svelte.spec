/-
  Annex D.3 (SvelteStatic), rows 01 to 03 and Annex C: the early phase that the differential test
  runs.

  `early` (FromSource.lean, sec-annex-d-static-from-source) gives the code of a syntax error with
  the first classifier `Errors.syntaxError`. The command `ast`, the front end of the differential
  test (`tools/lean-check-diff.js`), now gives it with `Int.syntaxErrorInt` and the answers of the
  declaration oracle (`RowsAst.astCore`, sec-annex-d-syntax-rows-failures). `earlyInt` is the
  composition of `astCore` and `check`, which is what the differential test runs (`ast`, then
  `check` on the abstract syntax that `ast` writes). The theorems show that it accepts and checks
  exactly as `early` does, so `early_checked` and `early_rejects_iff` apply to it, and that its
  syntax errors are the source texts that the grammar does not match, each with the code of
  `syntaxErrorInt`.

  See spec/93-annex-d-formal/05-static.md (sec-annex-d-static-rows-early).
-/
import SvelteStatic.FromSource
import SvelteSyntax.RowsAst

namespace SvelteStatic

open SvelteCore SvelteSyntax SvelteSyntax.Generated

/-- The result of the early phase as the differential test runs it (sec-diagnostic-codes): a
    syntax error with the result of `Int.syntaxErrorInt` (sec-grammar-notation-syntax-errors), or
    the abstract syntax and its diagnostics. -/
inductive EarlyInt where
  | syntaxError (e : Option Errors.SyntaxError)
  | checked (c : Component) (ds : List Diagnostic)

/-- **The early phase that the differential test runs** (sec-preprocesscomponentsource,
    sec-grammar-notation-goal, sec-grammar-notation-abstract-syntax,
    sec-grammar-notation-syntax-errors, sec-diagnostic-codes): the front end of `ast`
    (`RowsAst.astCore`) on the construction context of `early`, followed by `check`. `D` is the
    declaration oracle (sec-externallexicaldeclaration); the other parameters are those of
    `early`. -/
def earlyInt (input : List Nat) (ts : Bool) (refs : NamedRefs) (X XTs : Ext) (D : Full.DeclOracle)
    (syn : JsSyntax) (st : JsStatic) (o : CheckOptions) : EarlyInt :=
  match RowsAst.astCore (buildCtx input ts refs syn) X XTs D with
  | .ok c => .checked c (check syn st o c)
  | .error e => .syntaxError e

/-- **`earlyInt` accepts and checks exactly as `early`** (sec-grammar-notation-abstract-syntax,
    sec-diagnostic-codes): the two differ only in the code of a syntax error, so the theorems
    about the accepted source texts of `early` (`early_checked`, `early_rejects_iff`) hold for
    the source texts that `earlyInt` accepts. -/
theorem earlyInt_checked_iff (input : List Nat) (ts : Bool) (refs : NamedRefs) (X XTs : Ext)
    (D : Full.DeclOracle) (syn : JsSyntax) (st : JsStatic) (o : CheckOptions) (c : Component)
    (ds : List Diagnostic) :
    earlyInt input ts refs X XTs D syn st o = .checked c ds ↔
      early input ts refs X XTs syn st o = .checked c ds := by
  unfold earlyInt early RowsAst.astCore
  cases hc : Build.construct (buildCtx input ts refs syn) X <;> simp [hc]

/-- **The syntax errors of `earlyInt` are the source texts that the grammar does not match, each
    with the code of `syntaxErrorInt`** (sec-grammar-notation-goal, notation.grammar.whole-input,
    sec-grammar-notation-syntax-errors): for answers of the external nonterminals that respect
    sec-external-nonterminals-conventions, `earlyInt` is a syntax error exactly when Match of
    `Component` at 0 does not end at the end of [[Source]], and the error is then
    `Int.syntaxErrorInt` of [[Source]] with the second match of notation.syntax-error.ts-retry
    when [TS] is false, which is a syntax error with a code. -/
theorem earlyInt_syntaxError (input : List Nat) (ts : Bool) (refs : NamedRefs) (X XTs : Ext)
    (D : Full.DeclOracle) (syn : JsSyntax) (st : JsStatic) (o : CheckOptions)
    (hX : ExtSound External.mayBeEmpty (sourceOf input) X) :
    ((∃ e, earlyInt input ts refs X XTs D syn st o = .syntaxError e) ↔
      ¬ ∃ Γ, Match grammar (sourceOf input) X (.ref goal) 0 [] (some ((sourceOf input).size, Γ))) ∧
    ∀ e, earlyInt input ts refs X XTs D syn st o = .syntaxError e →
      e = Int.syntaxErrorInt (sourceOf input) X (if ts then none else some XTs) D ∧ e.isSome := by
  have h := RowsAst.astCore_error_iff (buildCtx input ts refs syn) X XTs D hX
  have hast : ∀ e, earlyInt input ts refs X XTs D syn st o = .syntaxError e ↔
      RowsAst.astCore (buildCtx input ts refs syn) X XTs D = .error e := by
    intro e
    unfold earlyInt
    cases RowsAst.astCore (buildCtx input ts refs syn) X XTs D <;> simp
  refine ⟨⟨fun ⟨e, he⟩ => h.1.mp ⟨e, (hast e).mp he⟩,
    fun hn => let ⟨e, he⟩ := h.1.mpr hn; ⟨e, (hast e).mpr he⟩⟩, fun e he => ?_⟩
  have ha := (hast e).mp he
  refine ⟨?_, h.2 e ha⟩
  unfold RowsAst.astCore at ha
  cases hc : Build.construct (buildCtx input ts refs syn) X with
  | some c => rw [hc] at ha; cases ha
  | none =>
    rw [hc] at ha
    simp only [Except.error.injEq] at ha
    exact ha.symm

end SvelteStatic
