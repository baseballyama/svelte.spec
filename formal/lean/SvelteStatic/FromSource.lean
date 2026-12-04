/-
  Annex D.3 (SvelteStatic): the early phase from the source text. The source text is
  preprocessed (sec-preprocesscomponentsource), matched by the grammar of the specification and
  turned into the abstract syntax (`SvelteSyntax.Build.construct`,
  sec-grammar-notation-abstract-syntax); a source text that the grammar does not match is a syntax
  error (sec-grammar-notation-syntax-errors), and the abstract syntax of one that it matches is
  checked by `check` (sec-diagnostic-codes). The theorems relate the result to Match and to
  `check`. See spec/93-annex-d-formal/05-static.md (sec-annex-d-static-from-source).
-/
import SvelteStatic.Checks
import SvelteSyntax.BuildFacts
import SvelteSyntax.Preprocess
import SvelteSyntax.Errors

namespace SvelteStatic

open SvelteCore SvelteSyntax SvelteSyntax.Generated

/-- The result of the early phase (sec-diagnostic-codes): a syntax error
    (sec-grammar-notation-syntax-errors), or the abstract syntax and its diagnostics. -/
inductive Early where
  | syntaxError (e : Errors.SyntaxError)
  | checked (c : Component) (ds : List Diagnostic)

/-- [[Source]]: the code points of the preprocessed source text
    (sec-preprocesscomponentsource). -/
def sourceOf (input : List Nat) : Array Nat := (preprocess input).source.toArray

/-- The inputs of the construction: [[Source]], the parse parameter [TS], the named character
    reference table (sec-decodecharacterreferences) and the top-level statements that the syntax
    oracle gives (`JsSyntax.topLevel`, sec-script-content). [TS] is IsTypeScriptSource([[Text]])
    (sec-typescript-parameter, sec-istypescriptsource), a regular expression over the source
    text; the model does not compute it, and `ts` is a parameter like the answers of the oracles
    (sec-annex-d-static-simplifications). -/
def buildCtx (input : List Nat) (ts : Bool) (refs : NamedRefs) (syn : JsSyntax) : Build.Ctx :=
  { S := sourceOf input, ts, refs, topLevel := syn.topLevel }

/-- **The early phase of a source text** (sec-preprocesscomponentsource,
    sec-grammar-notation-goal, sec-grammar-notation-abstract-syntax,
    sec-grammar-notation-syntax-errors, sec-diagnostic-codes): `ts` is the parse parameter [TS]
    (sec-typescript-parameter, not computed by the model), `X` gives the answers of the
    external nonterminals of the grammar on [[Source]], `XTs` those for [TS] true (for the code of
    a syntax error, notation.syntax-error.ts-retry), and `syn`, `st` the answers of the
    JavaScript oracles on the fragments of the abstract syntax. The composition of the commands
    `ast` and `check` of `svelte-model` is `earlyInt` (`SvelteStatic/RowsEarly.lean`), which gives
    the code of a syntax error with `Int.syntaxErrorInt` and agrees with `early` on every source
    text it accepts (`earlyInt_checked_iff`, sec-annex-d-static-rows-early). -/
def early (input : List Nat) (ts : Bool) (refs : NamedRefs) (X XTs : Ext) (syn : JsSyntax)
    (st : JsStatic) (o : CheckOptions) : Early :=
  let C := buildCtx input ts refs syn
  match Build.construct C X with
  | some c => .checked c (check syn st o c)
  | none => .syntaxError (Errors.syntaxError C.S X (if ts then none else some XTs))

/-- A source text is rejected by the early phase when it is a syntax error or `check` reports a
    compile error for its abstract syntax (sec-diagnostic-codes). -/
def Early.rejects : Early → Prop
  | .syntaxError _ => True
  | .checked _ ds => ∃ d ∈ ds, d.severity = .error

/-- **Syntax errors are exactly the source texts that the grammar does not match**
    (sec-grammar-notation-goal, notation.grammar.whole-input), for every answer of the external
    nonterminals that respects sec-external-nonterminals-conventions. -/
theorem early_syntaxError_iff (input : List Nat) (ts : Bool) (refs : NamedRefs) (X XTs : Ext)
    (syn : JsSyntax) (st : JsStatic) (o : CheckOptions)
    (hX : ExtSound External.mayBeEmpty (sourceOf input) X) :
    (∃ e, early input ts refs X XTs syn st o = .syntaxError e) ↔
      ¬ ∃ Γ, Match grammar (sourceOf input) X (.ref goal) 0 [] (some ((sourceOf input).size, Γ)) := by
  have hiff := Build.construct_iff (buildCtx input ts refs syn) X hX
  simp only [buildCtx] at hiff
  unfold early
  constructor
  · rintro ⟨e, he⟩ hm
    have hs := hiff.mpr hm
    obtain ⟨c, hc⟩ := Option.isSome_iff_exists.mp hs
    simp only [buildCtx] at he
    rw [hc] at he
    cases he
  · intro hn
    have hnone : Build.construct (buildCtx input ts refs syn) X = none := by
      cases h : Build.construct (buildCtx input ts refs syn) X with
      | none => rfl
      | some c =>
        exact absurd (hiff.mp (by simp only [buildCtx] at h; simp [h])) hn
    simp only [hnone]
    exact ⟨_, rfl⟩

/-- **The diagnostics of an accepted source text are those of `check` on its abstract syntax**,
    and the abstract syntax is the construction from a match of the whole source text
    (sec-grammar-notation-abstract-syntax, sec-diagnostic-codes). -/
theorem early_checked (input : List Nat) (ts : Bool) (refs : NamedRefs) (X XTs : Ext)
    (syn : JsSyntax) (st : JsStatic) (o : CheckOptions) {c : Component} {ds : List Diagnostic}
    (h : early input ts refs X XTs syn st o = .checked c ds) :
    ds = check syn st o c ∧ Build.construct (buildCtx input ts refs syn) X = some c ∧
      ∃ Γ, Match grammar (sourceOf input) X (.ref goal) 0 [] (some ((sourceOf input).size, Γ)) := by
  unfold early at h
  cases hc : Build.construct (buildCtx input ts refs syn) X with
  | none => simp only [hc] at h; cases h
  | some c' =>
    simp only [hc, Early.checked.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    exact ⟨rfl, rfl, Build.construct_sound _ X hc⟩

/-- **The early phase is total on matched source texts**: for a source text that the grammar
    matches, the construction succeeds (`Build.construct_total` of SvelteSyntax) and the result is
    `check` of the constructed abstract syntax. The part about rejection then holds by the
    definition of `Early.rejects` (sec-diagnostic-codes). -/
theorem early_rejects_iff (input : List Nat) (ts : Bool) (refs : NamedRefs) (X XTs : Ext)
    (syn : JsSyntax) (st : JsStatic) (o : CheckOptions)
    (hX : ExtSound External.mayBeEmpty (sourceOf input) X) {Γ : SvelteSyntax.Env}
    (hm : Match grammar (sourceOf input) X (.ref goal) 0 [] (some ((sourceOf input).size, Γ))) :
    ∃ c, Build.construct (buildCtx input ts refs syn) X = some c ∧
      early input ts refs X XTs syn st o = .checked c (check syn st o c) ∧
      ((early input ts refs X XTs syn st o).rejects ↔ ∃ d ∈ check syn st o c, d.severity = .error) := by
  obtain ⟨c, hc⟩ := Build.construct_total (buildCtx input ts refs syn) X hX hm
  have he : early input ts refs X XTs syn st o = .checked c (check syn st o c) := by
    unfold early
    simp only [hc]
  exact ⟨c, hc, he, by rw [he]; exact Iff.rfl⟩

end SvelteStatic
