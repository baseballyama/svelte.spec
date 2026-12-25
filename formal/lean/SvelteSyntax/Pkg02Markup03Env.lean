/-
  Annex D.4 (SvelteSyntax), work package 02-markup-03: what a node is does not depend on the elements
  around it (sec-grammar-notation-captures, html.autoclose.direct-only). The grammar has one capture,
  the tag name of an element; it is read only by the end tag of the element that bound it.
-/
import SvelteSyntax.Pkg02Markup02Tree

namespace SvelteSyntax.Pkg02Markup03

open SvelteCore SvelteSyntax SvelteSyntax.Generated
open SvelteSyntax.Pkg02Markup02 (inv_ref)

variable {S : Array Nat} {X : Ext}

/-- Whether the capture `tag` is bound after an expression that is matched where it is bound (`b`) or
    not, provided that the expression does not read it where it is not (sec-grammar-notation-captures);
    `none` otherwise. `$=tag` and the nonterminals `EndTag` and `RegularElementMismatchedEnd`
    (sec-elements-syntax) read it. -/
def bindsTag : Expr → Bool → Option Bool
  | .lit .., b | .cls .., b | .any, b | .ext _, b => some b
  | .ref n, b => if n = NT.EndTag ∨ n = NT.RegularElementMismatchedEnd then if b then some b else none else some b
  | .backref x, b => if x = 0 ∧ b = true then some b else none
  | .capture x e, b => (bindsTag e b).map fun b' => x == 0 || b'
  | .seq a e, b => (bindsTag a b).bind (bindsTag e)
  | .choice a e, b => (bindsTag a b).bind fun x => (bindsTag e b).map (x && ·)
  | .opt e, b => (bindsTag e b).map (b && ·)
  | .star e, b | .plus e, b => (bindsTag e b).bind fun x => if x = b then some b else none
  | .and e, b | .not e, b => (bindsTag e b).map fun _ => b

theorem bindsTag_rules : ((List.range grammar.rules.size).all fun n =>
    (bindsTag (grammar.rules[n]?.getD .any)
      (n == NT.EndTag || n == NT.RegularElementMismatchedEnd)).isSome) = true := by decide +kernel

/-- The two environments have the same capture `tag`, if it is bound. -/
def Agree (b : Bool) (Γ Δ : Env) : Prop := b = true → Γ.lookup 0 = Δ.lookup 0

/-- Two results at the same place with the same forest, in environments that agree. -/
def SameRes (b : Bool) : Option (Nat × Env × Forest) → Option (Nat × Env × Forest) → Prop
  | none, none => True
  | some p, some q => p.1 = q.1 ∧ p.2.2 = q.2.2 ∧ Agree b p.2.1 q.2.1
  | _, _ => False

theorem SameRes.pure {b : Bool} {Γ Δ : Env} (h : Agree b Γ Δ) (o : Option Nat) (ts : Nat → Forest) :
    SameRes b (o.map fun j => (j, Γ, ts j)) (o.map fun j => (j, Δ, ts j)) := by
  cases o with
  | none => trivial
  | some j => exact ⟨rfl, rfl, h⟩

theorem SameRes.weaken {b c : Bool} {r s} (h : SameRes b r s) (hb : c = true → b = true) : SameRes c r s := by
  cases r <;> cases s <;> first | trivial | exact h.elim | exact ⟨h.1, h.2.1, fun hc => h.2.2 (hb hc)⟩

theorem SameRes.none {b : Bool} {s} (h : SameRes b none s) : s = none := by
  cases s with
  | none => rfl
  | some => exact h.elim

theorem SameRes.some {b : Bool} {p s} (h : SameRes b (some p) s) :
    ∃ Δ, s = some (p.1, Δ, p.2.2) ∧ Agree b p.2.1 Δ := by
  cases s with
  | none => exact h.elim
  | some q =>
    obtain ⟨q1, q2, q3⟩ := q
    obtain ⟨h1, h2, h3⟩ := h
    simp only at h1 h2 h3
    exact ⟨q2, by rw [h1, h2], h3⟩

/-- **What an expression matches does not depend on the elements around it**
    (sec-grammar-notation-captures). -/
theorem match_env {e i Γ r} (h : MatchT grammar S X e i Γ r) : ∀ {b b' Δ}, bindsTag e b = some b' →
    Agree b Γ Δ → ∃ r', MatchT grammar S X e i Δ r' ∧ SameRes b' r r' := by
  induction h with
  | lit => intro b b' Δ hs ha; cases hs; exact ⟨_, .lit, .pure ha _ fun _ => []⟩
  | cls => intro b b' Δ hs ha; cases hs; exact ⟨_, .cls, .pure ha _ fun _ => []⟩
  | any => intro b b' Δ hs ha; cases hs; exact ⟨_, .any, .pure ha _ fun _ => []⟩
  | @ext x i Γ => intro b b' Δ hs ha; cases hs; exact ⟨_, .ext, .pure ha _ fun j => [.ext x i j]⟩
  | @backref x i Γ =>
    intro b b' Δ hs ha
    simp only [bindsTag] at hs
    split at hs
    · rename_i hb
      obtain ⟨rfl, hb⟩ := hb
      cases hs
      refine ⟨_, .backref, ?_⟩
      have : backrefStep S Γ 0 i = backrefStep S Δ 0 i := by unfold backrefStep; rw [ha hb]
      rw [this]
      exact .pure ha _ fun _ => []
    · cases hs
  | @ref n c i Γ r hc _ ih =>
    intro b b' Δ hs ha
    have hlt : n < grammar.rules.size := by
      rcases Nat.lt_or_ge n grammar.rules.size with h | h
      · exact h
      · rw [Array.getElem?_eq_none h] at hc; cases hc
    have hr := List.all_eq_true.mp bindsTag_rules n (List.mem_range.mpr hlt)
    simp only [hc, Option.getD_some] at hr
    obtain ⟨b₂, hr⟩ := Option.isSome_iff_exists.mp hr
    have hb : b' = b ∧ ((n == NT.EndTag || n == NT.RegularElementMismatchedEnd) = true → b = true) := by
      simp only [bindsTag] at hs
      split at hs
      · split at hs
        · rename_i h; cases hs; exact ⟨rfl, fun _ => h⟩
        · cases hs
      · rename_i h
        cases hs
        refine ⟨rfl, fun h' => absurd ?_ h⟩
        simpa using h'
    obtain ⟨rfl, hb⟩ := hb
    obtain ⟨r', h1, h2⟩ := ih hr (Δ := Δ) (fun h => ha (hb h))
    refine ⟨_, .ref hc h1, ?_⟩
    cases r with
    | none => rw [h2.none]; trivial
    | some p => obtain ⟨Δ', rfl, -⟩ := h2.some; exact ⟨rfl, rfl, ha⟩
  | @capture x e i Γ r _ ih =>
    intro b b' Δ hs ha
    simp only [bindsTag, Option.map_eq_some_iff] at hs
    obtain ⟨b₂, hs, rfl⟩ := hs
    obtain ⟨r', h1, h2⟩ := ih hs ha
    refine ⟨_, .capture h1, ?_⟩
    cases r with
    | none => rw [h2.none]; trivial
    | some p =>
      obtain ⟨Δ', rfl, h3⟩ := h2.some
      refine ⟨rfl, rfl, fun h => ?_⟩
      simp only [Bool.or_eq_true, beq_iff_eq] at h
      simp only [List.lookup]
      by_cases hx : x = 0
      · subst hx; rfl
      · have : (0 == x) = false := by simp; omega
        simp only [this]
        exact h3 (h.resolve_left hx)
  | seqFail _ ih =>
    intro b b' Δ hs ha
    simp only [bindsTag, Option.bind_eq_some_iff] at hs
    obtain ⟨x, h1, h2⟩ := hs
    obtain ⟨r', h3, h4⟩ := ih h1 ha
    rw [h4.none] at h3
    exact ⟨_, .seqFail h3, trivial⟩
  | @seqOk _ _ _ _ _ _ _ r _ _ ih₁ ih₂ =>
    intro b b' Δ hs ha
    simp only [bindsTag, Option.bind_eq_some_iff] at hs
    obtain ⟨x, h1, h2⟩ := hs
    obtain ⟨r', h3, h4⟩ := ih₁ h1 ha
    obtain ⟨Δ', rfl, h5⟩ := h4.some
    obtain ⟨r'', h6, h7⟩ := ih₂ h2 h5
    refine ⟨_, .seqOk h3 h6, ?_⟩
    cases r with
    | none => rw [h7.none]; trivial
    | some p => obtain ⟨Δ'', rfl, h8⟩ := h7.some; exact ⟨rfl, rfl, h8⟩
  | choiceOk _ ih =>
    intro b b' Δ hs ha
    simp only [bindsTag, Option.bind_eq_some_iff, Option.map_eq_some_iff] at hs
    obtain ⟨x, h1, y, h2, rfl⟩ := hs
    obtain ⟨r', h3, h4⟩ := ih h1 ha
    obtain ⟨Δ', rfl, h5⟩ := h4.some
    exact ⟨_, .choiceOk h3, rfl, rfl, fun h => h5 (Bool.and_eq_true_iff.mp h).1⟩
  | choiceNext _ _ ih₁ ih₂ =>
    intro b b' Δ hs ha
    simp only [bindsTag, Option.bind_eq_some_iff, Option.map_eq_some_iff] at hs
    obtain ⟨x, h1, y, h2, rfl⟩ := hs
    obtain ⟨r', h3, h4⟩ := ih₁ h1 ha
    rw [h4.none] at h3
    obtain ⟨r'', h5, h6⟩ := ih₂ h2 ha
    exact ⟨_, .choiceNext h3 h5, h6.weaken fun h => (Bool.and_eq_true_iff.mp h).2⟩
  | optOk _ ih =>
    intro b b' Δ hs ha
    simp only [bindsTag, Option.map_eq_some_iff] at hs
    obtain ⟨x, h1, rfl⟩ := hs
    obtain ⟨r', h3, h4⟩ := ih h1 ha
    obtain ⟨Δ', rfl, h5⟩ := h4.some
    exact ⟨_, .optOk h3, rfl, rfl, fun h => h5 (Bool.and_eq_true_iff.mp h).2⟩
  | optNone _ ih =>
    intro b b' Δ hs ha
    simp only [bindsTag, Option.map_eq_some_iff] at hs
    obtain ⟨x, h1, rfl⟩ := hs
    obtain ⟨r', h3, h4⟩ := ih h1 ha
    rw [h4.none] at h3
    exact ⟨_, .optNone h3, rfl, rfl, fun h => ha (Bool.and_eq_true_iff.mp h).1⟩
  | starDone _ ih =>
    intro b b' Δ hs ha
    simp only [bindsTag, Option.bind_eq_some_iff] at hs
    obtain ⟨x, h1, h2⟩ := hs
    split at h2
    · cases h2
      obtain ⟨r', h3, h4⟩ := ih h1 ha
      rw [h4.none] at h3
      exact ⟨_, .starDone h3, rfl, rfl, ha⟩
    · cases h2
  | @starStep _ _ _ _ _ _ r _ _ ih₁ ih₂ =>
    intro b b' Δ hs ha
    have hs' := hs
    simp only [bindsTag, Option.bind_eq_some_iff] at hs
    obtain ⟨x, h1, h2⟩ := hs
    split at h2
    · rename_i hx
      subst hx
      cases h2
      obtain ⟨r', h3, h4⟩ := ih₁ h1 ha
      obtain ⟨Δ', rfl, h5⟩ := h4.some
      obtain ⟨r'', h6, h7⟩ := ih₂ hs' h5
      refine ⟨_, .starStep h3 h6, ?_⟩
      cases r with
      | none => rw [h7.none]; trivial
      | some p => obtain ⟨Δ'', rfl, h8⟩ := h7.some; exact ⟨rfl, rfl, h8⟩
    · cases h2
  | plus _ ih =>
    intro b b' Δ hs ha
    simp only [bindsTag, Option.bind_eq_some_iff] at hs
    obtain ⟨x, h1, h2⟩ := hs
    split at h2
    · rename_i hx
      subst hx
      cases h2
      obtain ⟨r', h3, h4⟩ := ih (b' := b') (by simp [bindsTag, h1]) ha
      exact ⟨_, .plus h3, h4⟩
    · cases h2
  | @and _ _ _ r _ ih =>
    intro b b' Δ hs ha
    simp only [bindsTag, Option.map_eq_some_iff] at hs
    obtain ⟨x, h1, rfl⟩ := hs
    obtain ⟨r', h3, h4⟩ := ih h1 ha
    refine ⟨_, .and h3, ?_⟩
    cases r with
    | none => rw [h4.none]; trivial
    | some p => obtain ⟨Δ', rfl, -⟩ := h4.some; exact ⟨rfl, rfl, ha⟩
  | @not _ _ _ r _ ih =>
    intro b b' Δ hs ha
    simp only [bindsTag, Option.map_eq_some_iff] at hs
    obtain ⟨x, h1, rfl⟩ := hs
    obtain ⟨r', h3, h4⟩ := ih h1 ha
    refine ⟨_, .not h3, ?_⟩
    cases r with
    | none => rw [h4.none]; exact ⟨rfl, rfl, ha⟩
    | some p => obtain ⟨Δ', rfl, -⟩ := h4.some; trivial

/-- **A nonterminal other than `EndTag` and `RegularElementMismatchedEnd` matches the same text, with
    the same parse tree, whatever elements are around it** (sec-grammar-notation-captures,
    html.autoclose.direct-only). -/
theorem ref_env {n i Γ r} (hn : n ≠ NT.EndTag ∧ n ≠ NT.RegularElementMismatchedEnd)
    (h : MatchT grammar S X (.ref n) i Γ r) (Δ : Env) :
    MatchT grammar S X (.ref n) i Δ (r.map fun p => (p.1, Δ, p.2.2)) := by
  obtain ⟨r', h1, h2⟩ := match_env h (b := false) (b' := false) (Δ := Δ)
    (by simp only [bindsTag, hn.1, hn.2, or_self, ite_false]) (by intro h; cases h)
  cases r with
  | none => rw [h2.none] at h1; exact h1
  | some p =>
    obtain ⟨Δ', rfl, -⟩ := h2.some
    obtain ⟨b, r', -, -, hr⟩ := inv_ref h1
    cases r' with
    | none => cases hr
    | some q =>
      have hr' := hr
      simp only [Option.map_some, Option.some.injEq, Prod.mk.injEq] at hr'
      have h3 := hr'.2.1
      subst h3
      exact h1

end SvelteSyntax.Pkg02Markup03
