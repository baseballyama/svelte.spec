/-
  Annex D.8 (SvelteStyle), work package 17-styling-05: the analysis of chapter 17 without fuel
  (sec-applyselector, sec-relativeselectormightapply, sec-everyisglobal).

  `applySelectorP` and the functions around it recurse on a number that bounds the depth of the
  recursion. This module gives the number that is enough (`selCost`, `cmpCost`): with any larger one the
  result is the same, the marks included (`all_stable`). The other modules of the package
  state the requirements for the results with enough fuel, so that none of their theorems holds only
  because the recursion was cut.
  See spec/93-annex-d-formal/08-style.md.
-/
import SvelteStyle.Pkg17Styling05Steps

namespace SvelteStyle.Pkg17Styling05

open SvelteStyle SvelteStyle.Pkg17Styling08

/-! ## The cost of selectors -/

mutual

/-- The cost of a simple selector (sec-relativeselectormightapply): `k` for the nesting selector, and for
    a selector with arguments their cost, `h` and 10. -/
def cS (k h : Nat) : Simple → Nat
  | .nest => k
  | .pc _ (some a) => 10 + h + cL k h a
  | _ => 0

/-- The cost of the complex selectors of a list (sec-relativeselectormightapply). -/
def cL (k h : Nat) : List Cx → Nat
  | [] => 0
  | ⟨_, rels⟩ :: cs => cR k h rels + cL k h cs

/-- The cost of the relative selectors of a complex selector (sec-applyselector). -/
def cR (k h : Nat) : List Rel → Nat
  | [] => 0
  | ⟨_, _, sels⟩ :: rs => 4 + cT k h sels + cR k h rs

/-- The cost of the simple selectors of a relative selector (sec-relativeselectormightapply). -/
def cT (k h : Nat) : List Simple → Nat
  | [] => 0
  | s :: ss => 14 + cS k h s + cT k h ss

end

/-- The cost of IsGlobalForMatching for the rules of a rule context (sec-everyisglobal). -/
def gCost : RCtx → Nat
  | [] => 0
  | sel :: rest => 20 + gCost rest + cL (gCost rest) 0 sel

/-- The cost of the selectors of the rules of a rule context (sec-relativeselectormightapply). -/
def rCost : RCtx → Nat
  | [] => 0
  | sel :: rest => 20 + rCost rest + cL (rCost rest) (gCost (sel :: rest)) sel

/-- The fuel that is enough for ApplySelector with the selectors `l` in a rule with the context `rc`
    (sec-applyselector). -/
def selCost (rc : RCtx) (l : List Rel) : Nat := 1 + cR (rCost rc.tail) (gCost rc) l

/-- The fuel that is enough for RelativeSelectorMightApply (sec-relativeselectormightapply). -/
def cmpCost (rc : RCtx) (ss : List Simple) : Nat := 1 + cT (rCost rc.tail) (gCost rc) ss

theorem cR_cons (k h : Nat) (r : Rel) (l : List Rel) : cR k h (r :: l) = 4 + cT k h r.sels + cR k h l := by
  obtain ⟨i, c, s⟩ := r; rfl

theorem cR_append (k h : Nat) (a b : List Rel) : cR k h (a ++ b) = cR k h a + cR k h b := by
  induction a with
  | nil => simp [cR]
  | cons r rs ih => obtain ⟨i, c, s⟩ := r; simp [cR, ih]; omega

theorem cR_mem (k h : Nat) {l : List Rel} {r : Rel} (hr : r ∈ l) : 4 + cT k h r.sels ≤ cR k h l := by
  induction l with
  | nil => simp at hr
  | cons x xs ih =>
    obtain ⟨i, c, s⟩ := x
    rcases List.mem_cons.mp hr with rfl | hr
    · simp only [cR]; omega
    · have := ih hr; simp only [cR]; omega

theorem cL_mem (k h : Nat) {l : List Cx} {c : Cx} (hc : c ∈ l) : cR k h c.rels ≤ cL k h l := by
  induction l with
  | nil => simp at hc
  | cons x xs ih =>
    obtain ⟨i, r⟩ := x
    rcases List.mem_cons.mp hc with rfl | hc
    · simp only [cL]; omega
    · have := ih hc; simp only [cL]; omega

theorem cT_mem (k h : Nat) {l : List Simple} {s : Simple} (hs : s ∈ l) : 14 + cS k h s ≤ cT k h l := by
  induction l with
  | nil => simp at hs
  | cons x xs ih =>
    rcases List.mem_cons.mp hs with rfl | hs
    · simp only [cT]; omega
    · have := ih hs; simp only [cT]; omega

theorem cT_filter (k h : Nat) (p : Simple → Bool) (l : List Simple) : cT k h (l.filter p) ≤ cT k h l := by
  induction l with
  | nil => simp
  | cons x xs ih =>
    simp only [List.filter_cons]
    split <;> simp only [cT] <;> omega

mutual

theorem cS_mono {k k' h h' : Nat} (hk : k ≤ k') (hh : h ≤ h') : ∀ s : Simple, cS k h s ≤ cS k' h' s
  | .nest => by simpa [cS] using hk
  | .pc n (some a) => by have := cL_mono hk hh a; simp only [cS]; omega
  | .pc _ none | .type .. | .id _ | .cls _ | .attr .. | .pe .. | .nth _ | .pct _ | .scope => by simp [cS]

theorem cL_mono {k k' h h' : Nat} (hk : k ≤ k') (hh : h ≤ h') : ∀ l : List Cx, cL k h l ≤ cL k' h' l
  | [] => by simp [cL]
  | ⟨_, rels⟩ :: cs => by
    have := cR_mono hk hh rels; have := cL_mono hk hh cs; simp only [cL]; omega

theorem cR_mono {k k' h h' : Nat} (hk : k ≤ k') (hh : h ≤ h') : ∀ l : List Rel, cR k h l ≤ cR k' h' l
  | [] => by simp [cR]
  | ⟨_, _, sels⟩ :: rs => by
    have := cT_mono hk hh sels; have := cR_mono hk hh rs; simp only [cR]; omega

theorem cT_mono {k k' h h' : Nat} (hk : k ≤ k') (hh : h ≤ h') : ∀ l : List Simple, cT k h l ≤ cT k' h' l
  | [] => by simp [cT]
  | s :: ss => by
    have := cS_mono hk hh s; have := cT_mono hk hh ss; simp only [cT]; omega

end

theorem gCost_le (rc : RCtx) : gCost rc ≤ rCost rc := by
  induction rc with
  | nil => simp [gCost, rCost]
  | cons sel rest ih =>
    have := cL_mono ih (Nat.zero_le (gCost (sel :: rest))) sel
    rw [gCost, rCost]; omega

theorem gCost_tail (rc : RCtx) : gCost rc.tail ≤ gCost rc := by
  cases rc with
  | nil => simp
  | cons s r => simp only [List.tail_cons, gCost]; omega

theorem gCost_drop (rc : RCtx) (i : Nat) : gCost (rc.drop i) ≤ gCost rc := by
  induction i generalizing rc with
  | zero => simp
  | succ i ih =>
    cases rc with
    | nil => simp
    | cons s r => have := ih r; simp only [List.drop_succ_cons, gCost]; omega

/-- Truncate does not add selectors (sec-matchingselectors). -/
theorem cR_truncate (k h : Nat) (env : Env) (c : Cx) : cR k h (truncate env c) ≤ cR k h c.rels := by
  have map_le : ∀ (f : Rel → Rel) (l : List Rel), (∀ r ∈ l, cT k h (f r).sels ≤ cT k h r.sels) →
      cR k h (l.map f) ≤ cR k h l := by
    intro f l
    induction l with
    | nil => intro _; simp
    | cons x xs ih =>
      intro hf
      have h1 := hf x (by simp)
      have h2 := ih (fun r hr => hf r (by simp [hr]))
      rw [List.map_cons]
      rcases hx : f x with ⟨i, c, s⟩
      rw [hx] at h1
      obtain ⟨i', c', s'⟩ := x
      simp only [cR] at h1 ⊢; omega
  have take_le : ∀ (n : Nat) (l : List Rel), cR k h (l.take n) ≤ cR k h l := by
    intro n l
    have := cR_append k h (l.take n) (l.drop n)
    rw [List.take_append_drop] at this; omega
  unfold truncate
  simp only
  split
  · simp [cR]
  · refine Nat.le_trans (map_le _ _ ?_) (take_le _ _)
    intro r _
    split
    · exact cT_filter k h _ _
    · exact Nat.le_refl _

theorem cR_comb (k h : Nat) (r : Rel) (c : Option Comb) (l : List Rel) :
    cR k h ({ r with comb := c } :: l) = cR k h (r :: l) := by
  obtain ⟨i, c', s⟩ := r; simp [cR]

/-- MatchingSelectors adds at most one nesting selector (sec-matchingselectors). -/
theorem cR_matching (k h : Nat) (env : Env) (rc : RCtx) (c : Cx) :
    cR k h (matchingSelectors env rc c) ≤ 18 + k + cR k h c.rels := by
  have ht := cR_truncate k h env c
  unfold matchingSelectors
  simp only
  split
  · split
    · rename_i r rs heq
      rw [heq] at ht
      have h1 := cR_comb k h r (r.comb.orElse fun _ => some .desc) rs
      have h2 : cR k h (nestRel :: { r with comb := r.comb.orElse fun _ => some .desc } :: rs) =
          4 + (14 + k + 0) + cR k h ({ r with comb := r.comb.orElse fun _ => some .desc } :: rs) := rfl
      omega
    · simp [cR]
  · omega

/-! ## Enough fuel -/

/-- IsGlobalForMatching (sec-everyisglobal) does not depend on the fuel, if there is enough. -/
theorem global_stable (env : Env) : ∀ (n m : Nat) (r : Rel) (rc : RCtx),
    1 + cT (gCost rc.tail) 0 r.sels ≤ n → 1 + cT (gCost rc.tail) 0 r.sels ≤ m →
    isGlobalFM env n r rc = isGlobalFM env m r rc := by
  intro n
  induction n with
  | zero => intro m r rc h; omega
  | succ n ih =>
    intro m r rc hn hm
    obtain ⟨m, rfl⟩ : ∃ M, m = M + 1 := ⟨m - 1, by omega⟩
    rw [globalFM_succ, globalFM_succ]
    have key : ∀ (l : List Cx) (owner : RCtx), (∀ c ∈ l, ∀ q ∈ c.rels,
        1 + cT (gCost owner.tail) 0 q.sels ≤ n ∧ 1 + cT (gCost owner.tail) 0 q.sels ≤ m) →
        (l.any fun c => c.rels.all fun q => isGlobalFM env n q owner) =
          (l.any fun c => c.rels.all fun q => isGlobalFM env m q owner) := by
      intro l owner hl
      rw [Bool.eq_iff_iff]
      simp only [List.any_eq_true, List.all_eq_true]
      constructor
      · rintro ⟨c, hc, h⟩
        exact ⟨c, hc, fun q hq => by rw [← ih m q owner (hl c hc q hq).1 (hl c hc q hq).2]; exact h q hq⟩
      · rintro ⟨c, hc, h⟩
        exact ⟨c, hc, fun q hq => by rw [ih m q owner (hl c hc q hq).1 (hl c hc q hq).2]; exact h q hq⟩
    have hG : ∀ s ∈ r.sels, globS env n rc s = globS env m rc s := by
      intro s hs
      have hcs := cT_mem (gCost rc.tail) 0 hs
      cases s with
      | pc x a =>
        cases a with
        | none => rfl
        | some a =>
          simp only [globS]
          rw [key a rc]
          intro c hc q hq
          have h1 := cL_mem (gCost rc.tail) 0 hc
          have h2 := cR_mem (gCost rc.tail) 0 hq
          simp only [cS] at hcs
          omega
      | nest =>
        simp only [globS]
        cases ht : rc.tail with
        | nil => rfl
        | cons parent prc =>
          simp only
          rw [key parent (parent :: prc)]
          intro c hc q hq
          have h1 := cL_mem (gCost prc) 0 hc
          have h2 := cR_mem (gCost prc) 0 hq
          rw [ht] at hcs hn hm
          simp only [cS, gCost, List.tail_cons] at hcs hn hm ⊢
          omega
      | _ => rfl
    have h1 : (r.sels.all fun s => globS env n rc s || unscopedS s) =
        (r.sels.all fun s => globS env m rc s || unscopedS s) := by
      rw [Bool.eq_iff_iff]
      simp only [List.all_eq_true]
      exact ⟨fun h s hs => by rw [← hG s hs]; exact h s hs, fun h s hs => by rw [hG s hs]; exact h s hs⟩
    have h2 : r.sels.any (globS env n rc) = r.sels.any (globS env m rc) := by
      rw [Bool.eq_iff_iff]
      simp only [List.any_eq_true]
      exact ⟨fun ⟨s, hs, h⟩ => ⟨s, hs, by rw [← hG s hs]; exact h⟩, fun ⟨s, hs, h⟩ => ⟨s, hs, by rw [hG s hs]; exact h⟩⟩
    rw [h1, h2]

theorem every_stable (env : Env) (n m : Nat) (l : List Rel) (frm to : Nat) (rc : RCtx)
    (h : ∀ r ∈ (l.drop frm).take (to - frm), 1 + cT (gCost rc.tail) 0 r.sels ≤ n ∧
      1 + cT (gCost rc.tail) 0 r.sels ≤ m) :
    everyIsGlobal env n l frm to rc = everyIsGlobal env m l frm to rc := by
  unfold everyIsGlobal
  rw [Bool.eq_iff_iff]
  simp only [List.all_eq_true]
  constructor <;> intro h' r hr
  · rw [← global_stable env n m r rc (h r hr).1 (h r hr).2]; exact h' r hr
  · rw [global_stable env n m r rc (h r hr).1 (h r hr).2]; exact h' r hr

/-- The relative selectors that a call of ApplySelector looks at (sec-applyselector). -/
def range (l : List Rel) (frm to : Nat) : List Rel := (l.drop frm).take (to - frm)

theorem range_split (l : List Rel) (frm to : Nat) (h : frm < to) (hto : to ≤ l.length) :
    ∃ a b, l[frm]? = some a ∧ range l frm to = a :: range l (frm + 1) to ∧
      l[to - 1]? = some b ∧ range l frm to = range l frm (to - 1) ++ [b] := by
  refine ⟨l[frm], l[to - 1], List.getElem?_eq_getElem (by omega), ?_, List.getElem?_eq_getElem (by omega), ?_⟩
  · unfold range
    rw [List.drop_eq_getElem_cons (by omega), show to - frm = (to - (frm + 1)) + 1 from by omega,
      List.take_succ_cons]
  · unfold range
    rw [show to - frm = (to - 1 - frm) + 1 from by omega, List.take_add_one]
    congr 1
    rw [List.getElem?_drop, show frm + (to - 1 - frm) = to - 1 from by omega,
      List.getElem?_eq_getElem (by omega)]
    rfl

theorem includeSelf_stable (env : Env) (n m : Nat) (rc : RCtx) (hn : gCost rc ≤ n) (hm : gCost rc ≤ m) :
    includeSelf env n rc = includeSelf env m rc := by
  unfold includeSelf
  congr 1
  have key : ∀ q i, (q, i) ∈ rc.zipIdx → ∀ c ∈ q, ∀ p ∈ c.rels,
      isGlobalFM env n p (rc.drop i) = isGlobalFM env m p (rc.drop i) := by
    intro q i hqi c hc p hp
    have hget := List.mem_zipIdx_iff_getElem?.mp hqi
    have hdrop : rc.drop i = q :: rc.drop (i + 1) := by
      obtain ⟨hlt, he⟩ := List.getElem?_eq_some_iff.mp hget
      rw [List.drop_eq_getElem_cons hlt, he]
    have h1 := gCost_drop rc i
    have h2 := cL_mem (gCost (rc.drop (i + 1))) 0 hc
    have h3 := cR_mem (gCost (rc.drop (i + 1))) 0 hp
    rw [hdrop] at h1 ⊢
    rw [gCost] at h1
    exact global_stable env n m p _ (by simp only [List.tail_cons]; omega) (by simp only [List.tail_cons]; omega)
  rw [Bool.eq_iff_iff]
  simp only [List.any_eq_true, Prod.exists]
  constructor
  · rintro ⟨q, i, hqi, c, hc, p, hp, h⟩
    exact ⟨q, i, hqi, c, hc, p, hp, by rw [← key q i hqi c hc p hp]; exact h⟩
  · rintro ⟨q, i, hqi, c, hc, p, hp, h⟩
    exact ⟨q, i, hqi, c, hc, p, hp, by rw [key q i hqi c hc p hp]; exact h⟩

/-- **The analysis does not depend on the fuel, if there is enough** (sec-applyselector,
    sec-applycombinator, sec-relativeselectormightapply): neither the results nor the marks. -/
theorem all_stable (P : AParams) (env : Env) : ∀ n m : Nat,
    (∀ l rc e dir frm to, to ≤ l.length → selCost rc (range l frm to) ≤ n → selCost rc (range l frm to) ≤ m →
      applySelectorP P env n l rc e dir frm to = applySelectorP P env m l rc e dir frm to) ∧
    (∀ r l frm to rc e dir, to ≤ l.length → 1 + selCost rc (range l frm to) ≤ n →
      1 + selCost rc (range l frm to) ≤ m →
      applyCombinatorP P env n r l frm to rc e dir = applyCombinatorP P env m r l frm to rc e dir) ∧
    (∀ r rc e dir, 1 + cmpCost rc r.sels ≤ n → 1 + cmpCost rc r.sels ≤ m →
      mightApplyP P env n r rc e dir = mightApplyP P env m r rc e dir) ∧
    (∀ r rc e dir ss, cmpCost rc ss ≤ n → cmpCost rc ss ≤ m →
      simplesApplyP P env n r rc e dir ss = simplesApplyP P env m r rc e dir ss) := by
  intro n
  induction n with
  | zero =>
    intro m
    refine ⟨?_, ?_, ?_, ?_⟩ <;> intros <;> simp only [selCost, cmpCost] at * <;> omega
  | succ n ih =>
    intro m
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro l rc e dir frm to hto hn hm
      obtain ⟨m, rfl⟩ : ∃ M, m = M + 1 := ⟨m - 1, by simp only [selCost] at hm; omega⟩
      obtain ⟨-, ihC, ihM, -⟩ := ih m
      rw [applySelectorP.eq_def, applySelectorP.eq_def]
      by_cases hlt : to ≤ frm
      · simp only [hlt, ↓reduceIte]
      · simp only [hlt, ↓reduceIte]
        obtain ⟨a, b, ha, hra, hb, hrb⟩ := range_split l frm to (by omega) hto
        cases dir with
        | fwd =>
          simp only [ha, Option.getD_some]
          have hc : cR (rCost rc.tail) (gCost rc) (range l frm to) =
              4 + cT (rCost rc.tail) (gCost rc) a.sels + cR (rCost rc.tail) (gCost rc) (range l (frm + 1) to) := by
            rw [hra, cR_cons]
          simp only [selCost, hc] at hn hm
          rw [ihM a rc e .fwd (by simp only [cmpCost]; omega) (by simp only [cmpCost]; omega),
            ihC a l (frm + 1) to rc e .fwd hto (by simp only [selCost]; omega) (by simp only [selCost]; omega)]
        | bwd =>
          simp only [hb, Option.getD_some]
          have hc : cR (rCost rc.tail) (gCost rc) (range l frm to) =
              cR (rCost rc.tail) (gCost rc) (range l frm (to - 1)) + (4 + cT (rCost rc.tail) (gCost rc) b.sels) := by
            rw [hrb, cR_append, cR_cons, cR, Nat.add_zero]
          simp only [selCost, hc] at hn hm
          rw [ihM b rc e .bwd (by simp only [cmpCost]; omega) (by simp only [cmpCost]; omega),
            ihC b l frm (to - 1) rc e .bwd (by omega) (by simp only [selCost]; omega) (by simp only [selCost]; omega)]
    · intro r l frm to rc e dir hto hn hm
      obtain ⟨m, rfl⟩ : ∃ M, m = M + 1 := ⟨m - 1, by simp only [selCost] at hm; omega⟩
      obtain ⟨ihA, -, -, -⟩ := ih m
      have hA := fun e' => ihA l rc e' dir frm to hto (by omega) (by omega)
      have hE : everyIsGlobal env n l frm to rc = everyIsGlobal env m l frm to rc := by
        apply every_stable
        intro r hr
        have h1 := cR_mem (gCost rc.tail) 0 hr
        have h2 := cR_mono (gCost_le rc.tail) (Nat.zero_le (gCost rc)) ((l.drop frm).take (to - frm))
        simp only [selCost, range] at hn hm
        omega
      rw [applyCombinatorP.eq_def, applyCombinatorP.eq_def]
      simp only [hA, hE]
    · intro r rc e dir hn hm
      obtain ⟨m, rfl⟩ : ∃ M, m = M + 1 := ⟨m - 1, by omega⟩
      rw [mightApplyP, mightApplyP]
      exact (ih m).2.2.2 r rc e dir r.sels (by omega) (by omega)
    · intro r rc e dir ss hn hm
      obtain ⟨m, rfl⟩ : ∃ M, m = M + 1 := ⟨m - 1, by simp only [cmpCost] at hm; omega⟩
      obtain ⟨ihA, -, -, ihS⟩ := ih m
      cases ss with
      | nil => rw [simples_nil, simples_nil]
      | cons s ss =>
        have hrest : simplesApplyP P env n r rc e dir ss = simplesApplyP P env m r rc e dir ss := by
          apply ihS <;> simp only [cmpCost, cT] at hn hm ⊢ <;> omega
        have full : ∀ l rc' e' dir', selCost rc' l ≤ n → selCost rc' l ≤ m →
            applySelectorP P env n l rc' e' dir' 0 l.length = applySelectorP P env m l rc' e' dir' 0 l.length := by
          intro l rc' e' dir' h1 h2
          have hr : range l 0 l.length = l := by simp [range]
          exact ihA l rc' e' dir' 0 l.length (Nat.le_refl _) (by rw [hr]; exact h1) (by rw [hr]; exact h2)
        have arg : ∀ x a, s = .pc x (some a) → ∀ c ∈ a,
            gCost rc + cR (rCost rc.tail) (gCost rc) (truncate env c) + 25 ≤ cmpCost rc (s :: ss) ∧
            gCost rc + cR (rCost rc.tail) (gCost rc) c.rels + 25 ≤ cmpCost rc (s :: ss) := by
          intro x a hs c hc
          have h1 := cL_mem (rCost rc.tail) (gCost rc) hc
          have h2 := cR_truncate (rCost rc.tail) (gCost rc) env c
          subst hs
          simp only [cmpCost, cT, cS]
          omega
        by_cases hsp : special s = false
        · rw [simples_basic P env n r rc e dir ss s hsp, simples_basic P env m r rc e dir ss s hsp, hrest]
        cases s with
        | pc x a =>
          cases a with
          | none =>
            obtain rfl : x = "global" := by simpa [special] using hsp
            rw [simples_block, simples_block]
          | some a =>
            have harg := arg x a rfl
            simp only [special, Bool.not_eq_false, Bool.or_eq_true, beq_iff_eq] at hsp
            rcases hsp with (((rfl | rfl) | rfl) | rfl) | rfl
            · rw [simples_has, simples_has, hrest]
              congr 1
              apply List.map_congr_left
              intro c hc
              have hc1 := (harg c hc).1
              have hself := includeSelf_stable env n m rc (by omega) (by omega)
              unfold hasArg
              cases ht : truncate env c with
              | nil => rfl
              | cons first rest =>
                rw [ht] at hc1
                have e1 := full (selfRels (first :: rest)) rc e .fwd
                  (by rw [selfRels, selCost, cR_comb]; omega) (by rw [selfRels, selCost, cR_comb]; omega)
                have hb : selCost rc (belowRels (first :: rest)) = 19 + cR (rCost rc.tail) (gCost rc) (first :: rest) := by
                  have h : cR (rCost rc.tail) (gCost rc) (belowRels (first :: rest)) = 4 + (14 + 0 + 0) +
                    cR (rCost rc.tail) (gCost rc) ({ first with comb := first.comb.orElse fun _ => some .desc } :: rest) := rfl
                  rw [selCost, h, cR_comb]; omega
                have e2 := full (belowRels (first :: rest)) rc e .fwd (by rw [hb]; omega) (by rw [hb]; omega)
                simp only [hself, e1, e2]
            · rw [simples_global, simples_global, hrest]
              cases a with
              | nil => rfl
              | cons c cs =>
                have := (harg c (by simp)).2
                simp only [full c.rels rc e .bwd (by rw [selCost]; omega) (by rw [selCost]; omega)]
            · rw [simples_not, simples_not, hrest]
            all_goals
              rw [simples_is _ _ _ _ _ _ _ _ _ (by simp), simples_is _ _ _ _ _ _ _ _ _ (by simp), hrest]
              congr 1
              apply List.map_congr_left
              intro c hc
              have hc1 := (harg c hc).1
              unfold argRes
              simp only [full (truncate env c) rc e .bwd (by rw [selCost]; omega) (by rw [selCost]; omega)]
        | nest =>
          match rc, hn, hm, hrest with
          | [], hn, hm, hrest => rw [simples_nest_top _ _ _ _ _ _ _ _ (by simp), simples_nest_top _ _ _ _ _ _ _ _ (by simp), hrest]
          | [_], hn, hm, hrest => rw [simples_nest_top _ _ _ _ _ _ _ _ (by simp), simples_nest_top _ _ _ _ _ _ _ _ (by simp), hrest]
          | q :: parent :: prc, hn, hm, hrest =>
            rw [simples_nest, simples_nest, hrest]
            congr 1
            apply List.map_congr_left
            intro c hc
            have h1 := cL_mem (rCost prc) (gCost (parent :: prc)) hc
            have h2 := cR_matching (rCost prc) (gCost (parent :: prc)) env (parent :: prc) c
            simp only [cmpCost, cT, cS, List.tail_cons, rCost] at hn hm
            have hg : (c.rels.all fun q => isGlobalFM env n q (parent :: prc)) =
                (c.rels.all fun q => isGlobalFM env m q (parent :: prc)) := by
              have := every_stable env n m c.rels 0 c.rels.length (parent :: prc) (by
                intro r hr
                simp only [List.drop_zero, Nat.sub_zero, List.take_length] at hr
                have h3 := cR_mem (gCost prc) 0 hr
                have h4 := cR_mono (gCost_le prc) (Nat.zero_le (gCost (parent :: prc))) c.rels
                simp only [List.tail_cons]; omega)
              simpa [everyIsGlobal] using this
            unfold nestArg
            simp only [full (matchingSelectors env (parent :: prc) c) (parent :: prc) e dir
              (by simp only [selCost, List.tail_cons]; omega) (by simp only [selCost, List.tail_cons]; omega), hg]
        | _ => simp [special] at hsp

end SvelteStyle.Pkg17Styling05
