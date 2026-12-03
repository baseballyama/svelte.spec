/-
  Annex D.4 (SvelteSyntax): Match is deterministic (sec-match: "Match is deterministic: for each
  e, i and Γ there is exactly one result"). This file proves the "at most one" half for every
  grammar, input and external oracle; `SvelteSyntax/WellFormed.lean` proves the "at least one"
  half for well-formed grammars.
-/
import SvelteSyntax.Peg

namespace SvelteSyntax

variable {g : Grammar} {S : Array Nat} {X : Ext}

/-- **Determinism** (sec-match, sec-grammar-notation-semantics): Match(e, i, Γ) has at most one
    result. -/
theorem Match.det {e : Expr} {i : Nat} {Γ : Env} {r₁ r₂ : Option (Nat × Env)}
    (h₁ : Match g S X e i Γ r₁) (h₂ : Match g S X e i Γ r₂) : r₁ = r₂ := by
  induction h₁ generalizing r₂ with
  | lit => cases h₂; rfl
  | cls => cases h₂; rfl
  | any => cases h₂; rfl
  | ext => cases h₂; rfl
  | backref => cases h₂; rfl
  | ref hb _ ih =>
    cases h₂ with
    | ref hb' h' => rw [hb] at hb'; cases hb'; rw [ih h']
  | capture _ ih => cases h₂ with | capture h' => rw [ih h']
  | seqFail _ ih =>
    cases h₂ with
    | seqFail => rfl
    | seqOk h' _ => cases ih h'
  | seqOk _ _ ih₁ ih₂ =>
    cases h₂ with
    | seqFail h' => cases ih₁ h'
    | seqOk h' h'' => cases ih₁ h'; exact ih₂ h''
  | choiceOk _ ih =>
    cases h₂ with
    | choiceOk h' => exact ih h'
    | choiceNext h' _ => cases ih h'
  | choiceNext _ _ ih₁ ih₂ =>
    cases h₂ with
    | choiceOk h' => cases ih₁ h'
    | choiceNext _ h'' => exact ih₂ h''
  | optOk _ ih =>
    cases h₂ with
    | optOk h' => exact ih h'
    | optNone h' => cases ih h'
  | optNone _ ih =>
    cases h₂ with
    | optOk h' => cases ih h'
    | optNone => rfl
  | starDone _ ih =>
    cases h₂ with
    | starDone => rfl
    | starStep h' _ => cases ih h'
  | starStep _ _ ih₁ ih₂ =>
    cases h₂ with
    | starDone h' => cases ih₁ h'
    | starStep h' h'' => cases ih₁ h'; exact ih₂ h''
  | plus _ ih => cases h₂ with | plus h' => exact ih h'
  | and _ ih => cases h₂ with | and h' => rw [ih h']
  | not _ ih => cases h₂ with | not h' => rw [ih h']

/-- Determinism of Match with parse trees: the result, including the forest, is unique (sec-match). -/
theorem MatchT.det {e : Expr} {i : Nat} {Γ : Env} {r₁ r₂ : Option (Nat × Env × Forest)}
    (h₁ : MatchT g S X e i Γ r₁) (h₂ : MatchT g S X e i Γ r₂) : r₁ = r₂ := by
  induction h₁ generalizing r₂ with
  | lit => cases h₂; rfl
  | cls => cases h₂; rfl
  | any => cases h₂; rfl
  | ext => cases h₂; rfl
  | backref => cases h₂; rfl
  | ref hb _ ih =>
    cases h₂ with
    | ref hb' h' => rw [hb] at hb'; cases hb'; rw [ih h']
  | capture _ ih => cases h₂ with | capture h' => rw [ih h']
  | seqFail _ ih =>
    cases h₂ with
    | seqFail => rfl
    | seqOk h' _ => cases ih h'
  | seqOk _ _ ih₁ ih₂ =>
    cases h₂ with
    | seqFail h' => cases ih₁ h'
    | seqOk h' h'' => cases ih₁ h'; rw [ih₂ h'']
  | choiceOk _ ih =>
    cases h₂ with
    | choiceOk h' => exact ih h'
    | choiceNext h' _ => cases ih h'
  | choiceNext _ _ ih₁ ih₂ =>
    cases h₂ with
    | choiceOk h' => cases ih₁ h'
    | choiceNext _ h'' => exact ih₂ h''
  | optOk _ ih =>
    cases h₂ with
    | optOk h' => exact ih h'
    | optNone h' => cases ih h'
  | optNone _ ih =>
    cases h₂ with
    | optOk h' => cases ih h'
    | optNone => rfl
  | starDone _ ih =>
    cases h₂ with
    | starDone => rfl
    | starStep h' _ => cases ih h'
  | starStep _ _ ih₁ ih₂ =>
    cases h₂ with
    | starDone h' => cases ih₁ h'
    | starStep h' h'' => cases ih₁ h'; rw [ih₂ h'']
  | plus _ ih => cases h₂ with | plus h' => exact ih h'
  | and _ ih => cases h₂ with | and h' => rw [ih h']
  | not _ ih => cases h₂ with | not h' => rw [ih h']

/-- A match with a forest is a match (the forest is extra information) (sec-match). -/
theorem MatchT.toMatch {e : Expr} {i : Nat} {Γ : Env} {r : Option (Nat × Env × Forest)}
    (h : MatchT g S X e i Γ r) : Match g S X e i Γ (strip r) := by
  induction h with
  | lit => simpa [strip, Option.map_map, Function.comp_def] using (Match.lit (g := g) (X := X))
  | cls => simpa [strip, Option.map_map, Function.comp_def] using (Match.cls (g := g) (X := X))
  | any => simpa [strip, Option.map_map, Function.comp_def] using (Match.any (g := g) (X := X))
  | ext => simpa [strip, Option.map_map, Function.comp_def] using (Match.ext (g := g) (S := S))
  | backref => simpa [strip, Option.map_map, Function.comp_def] using (Match.backref (g := g) (X := X))
  | ref hb _ ih =>
    have := Match.ref hb ih
    simpa [strip, Option.map_map, Function.comp_def] using this
  | capture _ ih =>
    rename_i x _ _ _ _ _
    have := Match.capture (x := x) ih
    simpa [strip, Option.map_map, Function.comp_def] using this
  | seqFail _ ih => exact Match.seqFail ih
  | seqOk _ _ ih₁ ih₂ =>
    have := Match.seqOk ih₁ ih₂
    simpa [strip, Option.map_map, Function.comp_def] using this
  | choiceOk _ ih => exact Match.choiceOk ih
  | choiceNext _ _ ih₁ ih₂ => exact Match.choiceNext ih₁ ih₂
  | optOk _ ih => exact Match.optOk ih
  | optNone _ ih => exact Match.optNone ih
  | starDone _ ih => exact Match.starDone ih
  | starStep _ _ ih₁ ih₂ =>
    have := Match.starStep ih₁ ih₂
    simpa [strip, Option.map_map, Function.comp_def] using this
  | plus _ ih => exact Match.plus ih
  | and _ ih =>
    have := Match.and ih
    simpa [strip, Option.map_map, Function.comp_def] using this
  | not _ ih =>
    rename_i r _
    have := Match.not ih
    cases r <;> simpa [strip] using this

/-- Every match has a forest (sec-match). -/
theorem Match.toMatchT {e : Expr} {i : Nat} {Γ : Env} {r : Option (Nat × Env)}
    (h : Match g S X e i Γ r) : ∃ r', MatchT g S X e i Γ r' ∧ strip r' = r := by
  induction h with
  | lit => exact ⟨_, MatchT.lit, by simp [strip, Option.map_map, Function.comp_def]⟩
  | cls => exact ⟨_, MatchT.cls, by simp [strip, Option.map_map, Function.comp_def]⟩
  | any => exact ⟨_, MatchT.any, by simp [strip, Option.map_map, Function.comp_def]⟩
  | ext => exact ⟨_, MatchT.ext, by simp [strip, Option.map_map, Function.comp_def]⟩
  | backref => exact ⟨_, MatchT.backref, by simp [strip, Option.map_map, Function.comp_def]⟩
  | ref hb _ ih =>
    obtain ⟨r', h', rfl⟩ := ih
    exact ⟨_, MatchT.ref hb h', by simp [strip, Option.map_map, Function.comp_def]⟩
  | capture _ ih =>
    obtain ⟨r', h', rfl⟩ := ih
    exact ⟨_, MatchT.capture h', by simp [strip, Option.map_map, Function.comp_def]⟩
  | seqFail _ ih =>
    obtain ⟨r', h', hr⟩ := ih
    cases r' with
    | none => exact ⟨_, MatchT.seqFail h', rfl⟩
    | some _ => simp [strip] at hr
  | seqOk _ _ ih₁ ih₂ =>
    obtain ⟨r₁, h₁, hr₁⟩ := ih₁
    obtain ⟨r₂, h₂, rfl⟩ := ih₂
    match r₁, hr₁ with
    | some (j, Γ₁, ts), hr₁ =>
      simp [strip] at hr₁
      obtain ⟨rfl, rfl⟩ := hr₁
      exact ⟨_, MatchT.seqOk h₁ h₂, by simp [strip, Option.map_map, Function.comp_def]⟩
  | choiceOk _ ih =>
    obtain ⟨r', h', hr⟩ := ih
    match r', hr with
    | some p, hr => exact ⟨_, MatchT.choiceOk h', hr⟩
  | choiceNext _ _ ih₁ ih₂ =>
    obtain ⟨r₁, h₁, hr₁⟩ := ih₁
    obtain ⟨r₂, h₂, rfl⟩ := ih₂
    match r₁, hr₁ with
    | none, _ => exact ⟨_, MatchT.choiceNext h₁ h₂, rfl⟩
  | optOk _ ih =>
    obtain ⟨r', h', hr⟩ := ih
    match r', hr with
    | some p, hr => exact ⟨_, MatchT.optOk h', hr⟩
  | optNone _ ih =>
    obtain ⟨r', h', hr⟩ := ih
    match r', hr with
    | none, _ => exact ⟨_, MatchT.optNone h', rfl⟩
  | starDone _ ih =>
    obtain ⟨r', h', hr⟩ := ih
    match r', hr with
    | none, _ => exact ⟨_, MatchT.starDone h', rfl⟩
  | starStep _ _ ih₁ ih₂ =>
    obtain ⟨r₁, h₁, hr₁⟩ := ih₁
    obtain ⟨r₂, h₂, rfl⟩ := ih₂
    match r₁, hr₁ with
    | some (j, Γ₁, ts), hr₁ =>
      simp [strip] at hr₁
      obtain ⟨rfl, rfl⟩ := hr₁
      exact ⟨_, MatchT.starStep h₁ h₂, by simp [strip, Option.map_map, Function.comp_def]⟩
  | plus _ ih =>
    obtain ⟨r', h', rfl⟩ := ih
    exact ⟨_, MatchT.plus h', rfl⟩
  | and _ ih =>
    obtain ⟨r', h', rfl⟩ := ih
    exact ⟨_, MatchT.and h', by simp [strip, Option.map_map, Function.comp_def]⟩
  | not _ ih =>
    obtain ⟨r', h', rfl⟩ := ih
    refine ⟨_, MatchT.not h', ?_⟩
    cases r' <;> simp [strip]

end SvelteSyntax
