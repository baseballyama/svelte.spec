/-
  Annex D.4 (SvelteSyntax): an executable interpreter of Match (sec-match) with parse trees
  (sec-grammar-notation-goal), bounded by fuel, and its soundness and completeness with respect to
  the relations `MatchT` and `Match` of `SvelteSyntax/Peg.lean`.

  The fuel bounds the depth of the recursion and the number of repetitions of one `e*`; running
  out of fuel gives `none` ("no result"), which is distinct from failure (`some none`). The
  interpreter does no memoization: packrat parsing is an implementation technique, not part of
  the semantics.
-/
import SvelteSyntax.Determinism

namespace SvelteSyntax

open SvelteCore

/-- A result of the interpreter: `none` is failure, `some (j, Γ', ts)` a match with its forest
    (sec-match, sec-grammar-notation-goal). -/
abbrev ResT := Option (Nat × Env × Forest)

/-- Map a successful result (sec-match steps 3, 6, 12). -/
@[inline] def mapR (f : Nat × Env × Forest → Nat × Env × Forest) (x : Option ResT) : Option ResT :=
  x.map (Option.map f)

/-- Continue after a successful result; failure and lack of fuel propagate (sec-match step 7). -/
@[inline] def bindR (x : Option ResT) (k : Nat × Env × Forest → Option ResT) : Option ResT :=
  match x with
  | none => none
  | some none => some none
  | some (some p) => k p

/-- Ordered choice on results: the second alternative is tried only on failure (sec-match steps 8
    and 9). -/
@[inline] def orElseR (x : Option ResT) (y : Unit → Option ResT) : Option ResT :=
  match x with
  | none => none
  | some none => y ()
  | some (some p) => some (some p)

/-- Step 10 of Match (`e*`, sec-match) as a loop: `step` matches `e`, `b` bounds the number of repetitions, and
    `acc` is the forest so far. -/
def starLoop (step : Nat → Env → Option ResT) : Nat → Nat → Env → Forest → Option ResT
  | 0, _, _, _ => none
  | b + 1, i, Γ, acc =>
    match step i Γ with
    | none => none
    | some none => some (some (i, Γ, acc))
    | some (some (j, Γ₁, ts)) => starLoop step b j Γ₁ (acc ++ ts)

/-- The interpreter: `interp g S X fuel e i Γ` computes Match(e, i, Γ) with its parse forest
    (sec-match, sec-grammar-notation-goal), or `none` if the fuel does not suffice. -/
def interp (g : Grammar) (S : Array Nat) (X : Ext) : Nat → Expr → Nat → Env → Option ResT
  | 0, _, _, _ => none
  | n + 1, e, i, Γ =>
    match e with
    | .lit cps ci => some ((litStep S cps ci i).map (·, Γ, []))
    | .cls neg rs => some ((clsStep S neg rs i).map (·, Γ, []))
    | .any => some ((anyStep S i).map (·, Γ, []))
    | .ext x => some ((X x i).map fun j => (j, Γ, [.ext x i j]))
    | .backref x => some ((backrefStep S Γ x i).map (·, Γ, []))
    | .ref k =>
      match g.rules[k]? with
      | none => none
      | some b => mapR (fun p => (p.1, Γ, g.node k i p.1 p.2.2)) (interp g S X n b i Γ)
    | .capture x e =>
      mapR (fun p => (p.1, (x, slice S i p.1) :: p.2.1, p.2.2)) (interp g S X n e i Γ)
    | .seq e₁ e₂ =>
      bindR (interp g S X n e₁ i Γ) fun p =>
        mapR (fun q => (q.1, q.2.1, p.2.2 ++ q.2.2)) (interp g S X n e₂ p.1 p.2.1)
    | .choice e₁ e₂ => orElseR (interp g S X n e₁ i Γ) fun _ => interp g S X n e₂ i Γ
    | .opt e => orElseR (interp g S X n e i Γ) fun _ => some (some (i, Γ, []))
    | .star e => starLoop (fun j Δ => interp g S X n e j Δ) n i Γ []
    | .plus e => interp g S X n (.seq e (.star e)) i Γ
    | .and e => mapR (fun _ => (i, Γ, [])) (interp g S X n e i Γ)
    | .not e => (interp g S X n e i Γ).map fun r => if r.isSome then none else some (i, Γ, [])

variable {g : Grammar} {S : Array Nat} {X : Ext}


/-! ## Equations of the interpreter, one per form -/

section eqns
variable (n i : Nat) (Γ : Env)
/-- An equation of the interpreter: one step of Match (sec-match). -/
theorem interp_zero (e : Expr) : interp g S X 0 e i Γ = none := rfl
/-- An equation of the interpreter: one step of Match (sec-match). -/
theorem interp_lit (cps ci) :
    interp g S X (n + 1) (.lit cps ci) i Γ = some ((litStep S cps ci i).map (·, Γ, [])) := rfl
/-- An equation of the interpreter: one step of Match (sec-match). -/
theorem interp_cls (neg rs) :
    interp g S X (n + 1) (.cls neg rs) i Γ = some ((clsStep S neg rs i).map (·, Γ, [])) := rfl
/-- An equation of the interpreter: one step of Match (sec-match). -/
theorem interp_any : interp g S X (n + 1) .any i Γ = some ((anyStep S i).map (·, Γ, [])) := rfl
/-- An equation of the interpreter: one step of Match (sec-match). -/
theorem interp_ext (x) : interp g S X (n + 1) (.ext x) i Γ = some ((X x i).map fun j => (j, Γ, [.ext x i j])) := rfl
/-- An equation of the interpreter: one step of Match (sec-match). -/
theorem interp_backref (x) :
    interp g S X (n + 1) (.backref x) i Γ = some ((backrefStep S Γ x i).map (·, Γ, [])) := rfl
/-- An equation of the interpreter: one step of Match (sec-match). -/
theorem interp_ref (k) : interp g S X (n + 1) (.ref k) i Γ =
    match g.rules[k]? with
    | none => none
    | some b => mapR (fun p => (p.1, Γ, g.node k i p.1 p.2.2)) (interp g S X n b i Γ) := rfl
/-- An equation of the interpreter: one step of Match (sec-match). -/
theorem interp_capture (x e) : interp g S X (n + 1) (.capture x e) i Γ =
    mapR (fun p => (p.1, (x, slice S i p.1) :: p.2.1, p.2.2)) (interp g S X n e i Γ) := rfl
/-- An equation of the interpreter: one step of Match (sec-match). -/
theorem interp_seq (e₁ e₂) : interp g S X (n + 1) (.seq e₁ e₂) i Γ =
    bindR (interp g S X n e₁ i Γ) fun p =>
      mapR (fun q => (q.1, q.2.1, p.2.2 ++ q.2.2)) (interp g S X n e₂ p.1 p.2.1) := rfl
/-- An equation of the interpreter: one step of Match (sec-match). -/
theorem interp_choice (e₁ e₂) : interp g S X (n + 1) (.choice e₁ e₂) i Γ =
    orElseR (interp g S X n e₁ i Γ) fun _ => interp g S X n e₂ i Γ := rfl
/-- An equation of the interpreter: one step of Match (sec-match). -/
theorem interp_opt (e) : interp g S X (n + 1) (.opt e) i Γ =
    orElseR (interp g S X n e i Γ) fun _ => some (some (i, Γ, [])) := rfl
/-- An equation of the interpreter: one step of Match (sec-match). -/
theorem interp_star (e) : interp g S X (n + 1) (.star e) i Γ =
    starLoop (fun j Δ => interp g S X n e j Δ) n i Γ [] := rfl
/-- An equation of the interpreter: one step of Match (sec-match). -/
theorem interp_plus (e) : interp g S X (n + 1) (.plus e) i Γ =
    interp g S X n (.seq e (.star e)) i Γ := rfl
/-- An equation of the interpreter: one step of Match (sec-match). -/
theorem interp_and (e) : interp g S X (n + 1) (.and e) i Γ =
    mapR (fun _ => (i, Γ, [])) (interp g S X n e i Γ) := rfl
/-- An equation of the interpreter: one step of Match (sec-match). -/
theorem interp_not (e) : interp g S X (n + 1) (.not e) i Γ =
    (interp g S X n e i Γ).map fun r => if r.isSome then none else some (i, Γ, []) := rfl
end eqns

/-! ## The repetition loop -/

/-- The repetition loop of the interpreter (step 10 of Match) and its accumulator (sec-match). -/
theorem starLoop_acc (step : Nat → Env → Option ResT) (b i : Nat) (Γ : Env) (acc : Forest) :
    starLoop step b i Γ acc =
      mapR (fun p => (p.1, p.2.1, acc ++ p.2.2)) (starLoop step b i Γ []) := by
  induction b generalizing i Γ acc with
  | zero => rfl
  | succ b ih =>
    simp only [starLoop]
    split
    · rfl
    · simp [mapR]
    · rw [ih, ih (acc := [] ++ _)]
      simp [mapR, Option.map_map, Function.comp_def, List.append_assoc]

/-- More fuel does not change a result of the repetition loop (step 10 of Match) (sec-match). -/
theorem starLoop_mono {step step' : Nat → Env → Option ResT}
    (hs : ∀ j Δ r, step j Δ = some r → step' j Δ = some r) :
    ∀ {b b' i Γ acc r}, b ≤ b' → starLoop step b i Γ acc = some r →
      starLoop step' b' i Γ acc = some r := by
  intro b
  induction b with
  | zero => intro _ _ _ _ _ _ h; simp [starLoop] at h
  | succ b ih =>
    intro b' i Γ acc r hb h
    obtain ⟨b', rfl⟩ : ∃ c, b' = c + 1 := ⟨b' - 1, by omega⟩
    simp only [starLoop] at h ⊢
    split at h
    · simp at h
    · rename_i hst; rw [hs _ _ _ hst]; exact h
    · rename_i hst; rw [hs _ _ _ hst]; exact ih (by omega) h

/-! ## Monotonicity in the fuel -/

/-- A mapped result of the interpreter comes from a result (sec-match). -/
theorem mapR_some {f} {x : Option ResT} {r : ResT} (h : mapR f x = some r) :
    ∃ s, x = some s ∧ r = s.map f := by
  cases x with
  | none => simp [mapR] at h
  | some s => exact ⟨s, rfl, by simp [mapR] at h; exact h.symm⟩

/-- One more unit of fuel does not change a result of the interpreter (sec-match). -/
theorem interp_succ {n : Nat} {e : Expr} {i : Nat} {Γ : Env} {r : ResT}
    (h : interp g S X n e i Γ = some r) : interp g S X (n + 1) e i Γ = some r := by
  induction n generalizing e i Γ r with
  | zero => simp [interp_zero] at h
  | succ n ih =>
    cases e with
    | lit => rw [interp_lit] at h ⊢; exact h
    | cls => rw [interp_cls] at h ⊢; exact h
    | any => rw [interp_any] at h ⊢; exact h
    | ext => rw [interp_ext] at h ⊢; exact h
    | backref => rw [interp_backref] at h ⊢; exact h
    | ref k =>
      rw [interp_ref] at h ⊢
      split at h
      · simp at h
      · rename_i b hb
        obtain ⟨s, hs, rfl⟩ := mapR_some h
        simp [mapR, ih hs]
    | capture x e =>
      rw [interp_capture] at h ⊢
      obtain ⟨s, hs, rfl⟩ := mapR_some h
      simp [mapR, ih hs]
    | seq e₁ e₂ =>
      rw [interp_seq] at h ⊢
      unfold bindR at h ⊢
      split at h
      · simp at h
      · rename_i h₁; rw [ih h₁]; exact h
      · rename_i p h₁
        rw [ih h₁]
        obtain ⟨s, hs, rfl⟩ := mapR_some h
        simp [mapR, ih hs]
    | choice e₁ e₂ =>
      rw [interp_choice] at h ⊢
      unfold orElseR at h ⊢
      split at h
      · simp at h
      · rename_i h₁; rw [ih h₁]; exact ih h
      · rename_i p h₁; rw [ih h₁]; exact h
    | opt e =>
      rw [interp_opt] at h ⊢
      unfold orElseR at h ⊢
      split at h
      · simp at h
      · rename_i h₁; rw [ih h₁]; exact h
      · rename_i p h₁; rw [ih h₁]; exact h
    | star e =>
      rw [interp_star] at h ⊢
      exact starLoop_mono (fun _ _ _ hs => ih hs) (by omega) h
    | plus e =>
      rw [interp_plus] at h ⊢
      exact ih h
    | and e =>
      rw [interp_and] at h ⊢
      obtain ⟨s, hs, rfl⟩ := mapR_some h
      simp [mapR, ih hs]
    | not e =>
      rw [interp_not] at h ⊢
      cases hs : interp g S X n e i Γ with
      | none => rw [hs] at h; simp at h
      | some s => rw [hs] at h; rw [ih hs]; exact h

/-- **Monotonicity**: a result found with some fuel is found with more fuel (sec-match). -/
theorem interp_mono {n m : Nat} {e : Expr} {i : Nat} {Γ : Env} {r : ResT}
    (h : interp g S X n e i Γ = some r) (hnm : n ≤ m) : interp g S X m e i Γ = some r := by
  induction hnm with
  | refl => exact h
  | step _ ih => exact interp_succ ih

/-! ## Soundness -/

/-- Soundness of the repetition loop with respect to step 10 of Match (sec-match). -/
theorem starLoop_sound {e : Expr} {step : Nat → Env → Option ResT}
    (hs : ∀ j Δ r, step j Δ = some r → MatchT g S X e j Δ r) :
    ∀ {b i Γ acc r}, starLoop step b i Γ acc = some r →
      ∃ r₀, MatchT g S X (.star e) i Γ r₀ ∧ r = r₀.map (fun p => (p.1, p.2.1, acc ++ p.2.2)) := by
  intro b
  induction b with
  | zero => intro _ _ _ _ h; simp [starLoop] at h
  | succ b ih =>
    intro i Γ acc r h
    simp only [starLoop] at h
    split at h
    · simp at h
    · rename_i hst
      cases h
      exact ⟨_, .starDone (hs _ _ _ hst), by simp⟩
    · rename_i j Γ₁ ts hst
      obtain ⟨r₀, hm, rfl⟩ := ih h
      refine ⟨_, .starStep (hs _ _ _ hst) hm, ?_⟩
      simp [Option.map_map, Function.comp_def, List.append_assoc]

/-- **Soundness** of the interpreter: whatever it returns, with any fuel, is the result of Match
    with its parse forest (sec-match, sec-grammar-notation-goal). -/
theorem interp_sound {n : Nat} {e : Expr} {i : Nat} {Γ : Env} {r : ResT}
    (h : interp g S X n e i Γ = some r) : MatchT g S X e i Γ r := by
  induction n generalizing e i Γ r with
  | zero => simp [interp_zero] at h
  | succ n ih =>
    cases e with
    | lit => rw [interp_lit] at h; cases h; exact .lit
    | cls => rw [interp_cls] at h; cases h; exact .cls
    | any => rw [interp_any] at h; cases h; exact .any
    | ext => rw [interp_ext] at h; cases h; exact .ext
    | backref => rw [interp_backref] at h; cases h; exact .backref
    | ref k =>
      rw [interp_ref] at h
      split at h
      · simp at h
      · rename_i b hb
        obtain ⟨s, hs, rfl⟩ := mapR_some h
        exact .ref hb (ih hs)
    | capture x e =>
      rw [interp_capture] at h
      obtain ⟨s, hs, rfl⟩ := mapR_some h
      exact .capture (ih hs)
    | seq e₁ e₂ =>
      rw [interp_seq] at h; unfold bindR at h
      split at h
      · simp at h
      · rename_i h₁; cases h; exact .seqFail (ih h₁)
      · rename_i p h₁
        obtain ⟨s, hs, rfl⟩ := mapR_some h
        exact .seqOk (ih h₁) (ih hs)
    | choice e₁ e₂ =>
      rw [interp_choice] at h; unfold orElseR at h
      split at h
      · simp at h
      · rename_i h₁; exact .choiceNext (ih h₁) (ih h)
      · rename_i p h₁; cases h; exact .choiceOk (ih h₁)
    | opt e =>
      rw [interp_opt] at h; unfold orElseR at h
      split at h
      · simp at h
      · rename_i h₁; cases h; exact .optNone (ih h₁)
      · rename_i p h₁; cases h; exact .optOk (ih h₁)
    | star e =>
      rw [interp_star] at h
      obtain ⟨r₀, hm, rfl⟩ := starLoop_sound (fun _ _ _ hs => ih hs) h
      simpa using hm
    | plus e =>
      rw [interp_plus] at h
      exact .plus (ih h)
    | and e =>
      rw [interp_and] at h
      obtain ⟨s, hs, rfl⟩ := mapR_some h
      exact .and (ih hs)
    | not e =>
      rw [interp_not] at h
      cases hs : interp g S X n e i Γ with
      | none => rw [hs] at h; simp at h
      | some s =>
        rw [hs] at h; cases h
        exact .not (ih hs)

/-! ## Completeness -/

/-- A result of the interpreter needs fuel (sec-match). -/
theorem interp_pos {n : Nat} {e : Expr} {i : Nat} {Γ : Env} {r : ResT}
    (h : interp g S X n e i Γ = some r) : ∃ k, n = k + 1 := by
  cases n with
  | zero => simp [interp] at h
  | succ k => exact ⟨k, rfl⟩

/-- **Completeness** of the interpreter: every result of Match with its forest is computed by the
    interpreter with enough fuel, and with any larger fuel (sec-match). -/
theorem interp_complete {e : Expr} {i : Nat} {Γ : Env} {r : ResT}
    (h : MatchT g S X e i Γ r) : ∃ n, ∀ m, n ≤ m → interp g S X m e i Γ = some r := by
  suffices ∃ n, interp g S X n e i Γ = some r by
    obtain ⟨n, hn⟩ := this
    exact ⟨n, fun m hm => interp_mono hn hm⟩
  induction h with
  | lit => exact ⟨1, rfl⟩
  | cls => exact ⟨1, rfl⟩
  | any => exact ⟨1, rfl⟩
  | ext => exact ⟨1, rfl⟩
  | backref => exact ⟨1, rfl⟩
  | ref hb _ ih =>
    obtain ⟨n, hn⟩ := ih
    exact ⟨n + 1, by rw [interp_ref, hb]; simp [hn, mapR]⟩
  | capture _ ih =>
    obtain ⟨n, hn⟩ := ih
    exact ⟨n + 1, by rw [interp_capture]; simp [hn, mapR]⟩
  | seqFail _ ih =>
    obtain ⟨n, hn⟩ := ih
    exact ⟨n + 1, by rw [interp_seq]; simp [hn, bindR]⟩
  | seqOk _ _ ih₁ ih₂ =>
    obtain ⟨n₁, h₁⟩ := ih₁
    obtain ⟨n₂, h₂⟩ := ih₂
    refine ⟨max n₁ n₂ + 1, ?_⟩
    rw [interp_seq]
    simp [bindR, interp_mono h₁ (Nat.le_max_left _ _),
      interp_mono h₂ (Nat.le_max_right _ _), mapR]
  | choiceOk _ ih =>
    obtain ⟨n, hn⟩ := ih
    exact ⟨n + 1, by rw [interp_choice]; simp [hn, orElseR]⟩
  | choiceNext _ _ ih₁ ih₂ =>
    obtain ⟨n₁, h₁⟩ := ih₁
    obtain ⟨n₂, h₂⟩ := ih₂
    refine ⟨max n₁ n₂ + 1, ?_⟩
    rw [interp_choice]
    simp [orElseR, interp_mono h₁ (Nat.le_max_left _ _),
      interp_mono h₂ (Nat.le_max_right _ _)]
  | optOk _ ih =>
    obtain ⟨n, hn⟩ := ih
    exact ⟨n + 1, by rw [interp_opt]; simp [hn, orElseR]⟩
  | optNone _ ih =>
    obtain ⟨n, hn⟩ := ih
    exact ⟨n + 1, by rw [interp_opt]; simp [hn, orElseR]⟩
  | starDone _ ih =>
    obtain ⟨n, hn⟩ := ih
    obtain ⟨k, rfl⟩ := interp_pos hn
    refine ⟨k + 2, ?_⟩
    rw [interp_star]
    simp only [starLoop]
    rw [hn]
  | starStep _ _ ih₁ ih₂ =>
    obtain ⟨n₁, h₁⟩ := ih₁
    obtain ⟨n₂, h₂⟩ := ih₂
    obtain ⟨k₂, rfl⟩ := interp_pos h₂
    rw [interp_star] at h₂
    refine ⟨max n₁ k₂ + 2, ?_⟩
    rw [interp_star]
    simp only [starLoop]
    rw [interp_mono h₁ (by omega)]
    simp only
    rw [starLoop_acc]
    rw [starLoop_mono (fun _ _ _ hs => interp_mono hs (by omega)) (by omega) h₂]
    simp [mapR]
  | plus _ ih =>
    obtain ⟨n, hn⟩ := ih
    exact ⟨n + 1, by rw [interp_plus]; exact hn⟩
  | and _ ih =>
    obtain ⟨n, hn⟩ := ih
    exact ⟨n + 1, by rw [interp_and]; simp [hn, mapR]⟩
  | not _ ih =>
    obtain ⟨n, hn⟩ := ih
    exact ⟨n + 1, by rw [interp_not]; simp [hn]⟩

/-! ## With respect to Match -/

/-- Soundness with respect to Match (sec-match): with any fuel, a result of the interpreter,
    without its forest, is the result of Match. -/
theorem interp_sound_match {n : Nat} {e : Expr} {i : Nat} {Γ : Env} {r : ResT}
    (h : interp g S X n e i Γ = some r) : Match g S X e i Γ (strip r) :=
  (interp_sound h).toMatch

/-- Completeness with respect to Match (sec-match): if Match(e, i, Γ) returns `r`, the interpreter
    returns `r`, with a parse forest, for all sufficiently large fuel. -/
theorem interp_complete_match {e : Expr} {i : Nat} {Γ : Env} {r : Option (Nat × Env)}
    (h : Match g S X e i Γ r) :
    ∃ n, ∀ m, n ≤ m → ∃ r', interp g S X m e i Γ = some r' ∧ strip r' = r := by
  obtain ⟨r', h', rfl⟩ := h.toMatchT
  obtain ⟨n, hn⟩ := interp_complete h'
  exact ⟨n, fun m hm => ⟨r', hn m hm, rfl⟩⟩

/-- **Agreement**: whenever the interpreter terminates (with any fuel) and Match has a result,
    they are the same (sec-match). -/
theorem interp_agrees {n : Nat} {e : Expr} {i : Nat} {Γ : Env} {r : ResT}
    {r' : Option (Nat × Env)} (h : interp g S X n e i Γ = some r) (h' : Match g S X e i Γ r') :
    strip r = r' :=
  (interp_sound_match h).det h'

end SvelteSyntax
