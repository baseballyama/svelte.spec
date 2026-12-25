/-
  Annex D.8 (SvelteStyle), work package 17-styling-05: whether a complex selector of a selector list might
  match an element does not depend on the other entries of the list (css.unused.list-entry), except through
  the global context of a `:has(...)` (css.analysis.has).
  See spec/93-annex-d-formal/08-style.md.
-/
import SvelteStyle.Pkg17Styling05Pseudo

namespace SvelteStyle.Pkg17Styling05

open SvelteStyle SvelteStyle.Pkg17Styling08

/-- IsGlobalForMatching (sec-everyisglobal) looks at the parent rule, not at the selector list of the rule
    itself. -/
theorem global_free (env : Env) (a b : List Cx) (rc : RCtx) : ∀ (n : Nat) (r : Rel),
    isGlobalFM env n r (a :: rc) = isGlobalFM env n r (b :: rc) := by
  intro n
  induction n with
  | zero => intro r; rw [isGlobalFM, isGlobalFM]
  | succ n ih =>
    intro r
    rw [globalFM_succ, globalFM_succ]
    have h : globS env n (a :: rc) = globS env n (b :: rc) := by
      funext s
      cases s with
      | pc x args => cases args <;> simp only [globS, ih]
      | _ => rfl
    rw [h]

theorem every_free (env : Env) (a b : List Cx) (rc : RCtx) (n : Nat) (l : List Rel) (frm to : Nat) :
    everyIsGlobal env n l frm to (a :: rc) = everyIsGlobal env n l frm to (b :: rc) := by
  unfold everyIsGlobal; simp only [global_free env a b rc n]

/-- **The selector list of the rule has no influence on the analysis of a selector**
    (css.unused.list-entry), results and marks, except through `includeSelf` (step 1.a.i of
    sec-relativeselectormightapply), which is assumed to be the same. -/
theorem list_free (P : AParams) (env : Env) (a b : List Cx) (rc : RCtx) (H : Nat)
    (hi : ∀ n, H ≤ n → includeSelf env n (a :: rc) = includeSelf env n (b :: rc)) : ∀ n : Nat,
    (∀ l e dir frm to, to ≤ l.length → 1 + cR (rCost rc) H (range l frm to) ≤ n →
      applySelectorP P env n l (a :: rc) e dir frm to = applySelectorP P env n l (b :: rc) e dir frm to) ∧
    (∀ r l frm to e dir, to ≤ l.length → 2 + cR (rCost rc) H (range l frm to) ≤ n →
      applyCombinatorP P env n r l frm to (a :: rc) e dir = applyCombinatorP P env n r l frm to (b :: rc) e dir) ∧
    (∀ r e dir, 2 + cT (rCost rc) H r.sels ≤ n →
      mightApplyP P env n r (a :: rc) e dir = mightApplyP P env n r (b :: rc) e dir) ∧
    (∀ r e dir ss, 1 + cT (rCost rc) H ss ≤ n →
      simplesApplyP P env n r (a :: rc) e dir ss = simplesApplyP P env n r (b :: rc) e dir ss) := by
  intro n
  induction n with
  | zero => refine ⟨?_, ?_, ?_, ?_⟩ <;> intros <;> omega
  | succ n ih =>
    obtain ⟨ihA, ihC, ihM, ihS⟩ := ih
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro l e dir frm to hto hn
      rw [applySelectorP.eq_def, applySelectorP.eq_def]
      by_cases hlt : to ≤ frm
      · simp only [hlt, ↓reduceIte]
      · simp only [hlt, ↓reduceIte]
        obtain ⟨x, y, hx, hrx, hy, hry⟩ := range_split l frm to (by omega) hto
        cases dir with
        | fwd =>
          simp only [hx, Option.getD_some]
          rw [hrx, cR_cons] at hn
          rw [ihM x e .fwd (by omega), ihC x l (frm + 1) to e .fwd hto (by omega)]
        | bwd =>
          simp only [hy, Option.getD_some]
          rw [hry, cR_append, cR_cons, cR, Nat.add_zero] at hn
          rw [ihM y e .bwd (by omega), ihC y l frm (to - 1) e .bwd (by omega) (by omega)]
    · intro r l frm to e dir hto hn
      have hA := fun e' => ihA l e' dir frm to hto (by omega)
      rw [applyCombinatorP.eq_def, applyCombinatorP.eq_def]
      simp only [hA, every_free env a b rc n]
    · intro r e dir hn
      rw [mightApplyP, mightApplyP]
      exact ihS r e dir r.sels (by omega)
    · intro r e dir ss hn
      cases ss with
      | nil => rw [simples_nil, simples_nil]
      | cons s ss =>
        have hrest : simplesApplyP P env n r (a :: rc) e dir ss = simplesApplyP P env n r (b :: rc) e dir ss := by
          apply ihS; simp only [cT] at hn; omega
        have full : ∀ l e' dir', 1 + cR (rCost rc) H l ≤ n →
            applySelectorP P env n l (a :: rc) e' dir' 0 l.length = applySelectorP P env n l (b :: rc) e' dir' 0 l.length := by
          intro l e' dir' h1
          exact ihA l e' dir' 0 l.length (Nat.le_refl _) (by rw [range_all]; exact h1)
        have arg : ∀ x a, s = .pc x (some a) → ∀ c ∈ a,
            H + cR (rCost rc) H (truncate env c) + 24 ≤ n ∧ H + cR (rCost rc) H c.rels + 24 ≤ n := by
          intro x a hs c hc
          have h1 := cL_mem (rCost rc) H hc
          have h2 := cR_truncate (rCost rc) H env c
          subst hs
          simp only [cT, cS] at hn
          omega
        by_cases hsp : special s = false
        · rw [simples_basic P env n r _ e dir ss s hsp, simples_basic P env n r _ e dir ss s hsp, hrest]
        cases s with
        | pc x l =>
          cases l with
          | none =>
            obtain rfl : x = "global" := by simpa [special] using hsp
            rw [simples_block, simples_block]
          | some l =>
            have harg := arg x l rfl
            simp only [special, Bool.not_eq_false, Bool.or_eq_true, beq_iff_eq] at hsp
            rcases hsp with (((rfl | rfl) | rfl) | rfl) | rfl
            · rw [simples_has, simples_has, hrest]
              congr 1
              apply List.map_congr_left
              intro c hc
              have hc1 := (harg c hc).1
              have hself := hi n (by omega)
              unfold hasArg
              cases ht : truncate env c with
              | nil => rfl
              | cons first rest =>
                rw [ht] at hc1
                have e1 := full (selfRels (first :: rest)) e .fwd (by rw [selfRels, cR_comb]; omega)
                have e2 := full (belowRels (first :: rest)) e .fwd (by
                  have h : cR (rCost rc) H (belowRels (first :: rest)) = 4 + (14 + 0 + 0) +
                    cR (rCost rc) H ({ first with comb := first.comb.orElse fun _ => some .desc } :: rest) := rfl
                  rw [h, cR_comb]; omega)
                simp only [hself, e1, e2]
            · rw [simples_global, simples_global, hrest]
              cases l with
              | nil => rfl
              | cons c cs =>
                have := (harg c (by simp)).2
                simp only [full c.rels e .bwd (by omega)]
            · rw [simples_not, simples_not, hrest]
            all_goals
              rw [simples_is _ _ _ _ _ _ _ _ _ (by simp), simples_is _ _ _ _ _ _ _ _ _ (by simp), hrest]
              congr 1
              apply List.map_congr_left
              intro c hc
              have hc1 := (harg c hc).1
              unfold argRes
              simp only [full (truncate env c) e .bwd (by omega)]
        | nest =>
          cases rc with
          | nil => rw [simples_nest_top _ _ _ _ _ _ _ _ (by simp), simples_nest_top _ _ _ _ _ _ _ _ (by simp), hrest]
          | cons parent prc => rw [simples_nest, simples_nest, hrest]
        | _ => simp [special] at hsp

section
variable {P : AParams} {env : Env}

/-- The other entries `sel` of the list do not change whether `l` might match `e`, compared with the list of
    `c` alone, if they do not change the global context (css.unused.list-entry, css.analysis.has). -/
theorem applies_alone {sel : List Cx} {c : Cx} {rc : RCtx}
    (hg : InGlobalContext env (sel :: rc) ↔ InGlobalContext env ([c] :: rc)) (l : List Rel) (e : TRef) (dir : Dir) :
    Applies P env (sel :: rc) l e dir ↔ Applies P env ([c] :: rc) l e dir := by
  have hH : ∃ H, H = gCost (sel :: rc) + gCost ([c] :: rc) := ⟨_, rfl⟩
  obtain ⟨H, hH⟩ := hH
  have h1 := cR_mono (Nat.le_refl (rCost rc)) (show gCost (sel :: rc) ≤ H by omega) l
  have h2 := cR_mono (Nat.le_refl (rCost rc)) (show gCost ([c] :: rc) ≤ H by omega) l
  have key := (list_free P env sel [c] rc H (by
    intro n hn
    rw [Bool.eq_iff_iff, includeSelf_iff (by omega), includeSelf_iff (by omega)]; exact hg) (1 + cR (rCost rc) H l)).1
    l e dir 0 l.length (Nat.le_refl _) (by rw [range_all]; exact Nat.le_refl _)
  rw [apply_fuel (by simp only [selCost, List.tail_cons]; omega), apply_fuel (by simp only [selCost, List.tail_cons]; omega)] at key
  unfold Applies; rw [key]

theorem glob_alone (sel : List Cx) (c : Cx) (rc : RCtx) (r : Rel) :
    Glob env (sel :: rc) r ↔ Glob env ([c] :: rc) r := by
  unfold Glob; rw [global_free env sel [c] rc]; exact Iff.rfl

end

end SvelteStyle.Pkg17Styling05
