/-
  Annex D.8 (SvelteStyle), work package 17-styling-07: `:root:has(p)` gains no specificity from scoping
  (css.global.root), and selectors without marks have no scope requirement anywhere (`scC_clean`).
  See spec/93-annex-d-formal/08-style.md.
-/
import SvelteStyle.Pkg17Styling07Global

namespace SvelteStyle.Pkg17Styling07

open SvelteStyle SvelteStyle.Pkg17Styling08

/-! ## Specificity -/

section
variable (P : Spc)

theorem sSels_app (a b : List Simple) : sSels P [] (a ++ b) = (sSels P [] a).add (sSels P [] b) := by
  induction a with
  | nil => rw [sSels, Spc.zero_add]; rfl
  | cons s ss ih => rw [List.cons_append, sSels, sSels, ih, Spc.add_assoc]

theorem sRels_app (a b : List Rel) : sRels P [] (a ++ b) = (sRels P [] a).add (sRels P [] b) := by
  induction a with
  | nil => rw [sRels, Spc.zero_add]; rfl
  | cons r rs ih => obtain ⟨_, _, _⟩ := r; rw [List.cons_append, sRels, sRels, ih, Spc.add_assoc]

theorem sRels_rev (a : List Rel) : sRels P [] a.reverse = sRels P [] a := by
  induction a with
  | nil => rfl
  | cons r rs ih =>
    obtain ⟨_, _, _⟩ := r
    rw [List.reverse_cons, sRels_app, ih, sRels, sRels, sRels, Spc.add_zero, Spc.add_comm]

theorem sRels_one (i : Nat) (k : Option Comb) (l : List Simple) (acc : List Rel) :
    sRels P [] (⟨i, k, l⟩ :: acc) = (sSels P [] l).add (sRels P [] acc) := by rw [sRels]

theorem addTo_spc (ss : List Simple) {acc : List Rel} (h : acc ≠ []) :
    sRels P [] (addTo ss acc) = (sSels P [] ss).add (sRels P [] acc) ∧ addTo ss acc ≠ [] := by
  cases acc with
  | nil => exact absurd rfl h
  | cons r rs =>
    obtain ⟨_, _, _⟩ := r
    refine ⟨?_, by simp [addTo]⟩
    rw [addTo, sRels_one, sRels_one, sSels_app, Spc.add_comm (sSels P [] _) (sSels P [] ss), Spc.add_assoc]

/-- What a simple selector adds is what is written, with `:global(` and `)` read as if they were absent. -/
theorem view_spc (s : Simple) : (viewOf s = .bare → sS P [] s = .zero) ∧
    (∀ f r, viewOf s = .arg f r → sS P [] s = sRels P [] (f :: r)) ∧ sS P [] (flat s) = sS P [] s := by
  cases s with
  | pc n a =>
    cases a with
    | none =>
      refine ⟨?_, ?_, rfl⟩
      · intro h; simp only [viewOf] at h
        split at h
        · rename_i hn; obtain rfl : n = "global" := by simpa using hn
          rw [sS]; rfl
        · simp at h
      · intro f r h; simp only [viewOf] at h; split at h <;> simp at h
    | some a =>
      refine ⟨?_, ?_, ?_⟩
      · intro h; simp only [viewOf] at h
        split at h
        · split at h
          · rename_i heq; simp at heq
          · simp at h
          · simp at h
        · simp at h
      · intro f r h; simp only [viewOf] at h
        split at h
        · rename_i hn; obtain rfl : n = "global" := by simpa using hn
          split at h
          · rename_i heq; simp at heq
          · rename_i heq; cases h; cases heq
            rw [sS, sList, sList]
            simp [pcKind, Spc.zero_add, Spc.max_zero]
          · simp at h
        · simp at h
      · simp only [flat]; split
        · rename_i hn; obtain rfl : n = "global" := by simpa using hn
          rw [sS, sS]; rfl
        · rfl
  | pe n a => cases a <;> exact ⟨by simp [viewOf], by simp [viewOf], rfl⟩
  | _ => exact ⟨by simp [viewOf], by simp [viewOf], rfl⟩

theorem putS_spc (s : Simple) {acc : List Rel} (h : acc ≠ []) :
    sRels P [] (putS acc s) = (sS P [] s).add (sRels P [] acc) ∧ putS acc s ≠ [] := by
  obtain ⟨h1, h2, h3⟩ := view_spc P s
  unfold putS
  cases hv : viewOf s with
  | bare => simp only [h1 hv, Spc.zero_add]; exact ⟨trivial, h⟩
  | arg f r =>
    obtain ⟨_, k, sels⟩ := f
    simp only [h2 _ r hv]
    constructor
    · rw [sRels_app, sRels_rev, sRels_one]
      split
      · rw [(addTo_spc P sels h).1, ← Spc.add_assoc, Spc.add_comm (sRels P [] r)]
      · rw [sRels_one, ← Spc.add_assoc, Spc.add_comm (sRels P [] r)]
    · split
      · simp [(addTo_spc P _ h).2]
      · simp
  | other =>
    have := addTo_spc P [flat s] h
    refine ⟨?_, this.2⟩
    rw [this.1, sSels, sSels, h3, Spc.add_zero]

theorem put_spc (ss : List Simple) : ∀ {acc : List Rel}, acc ≠ [] →
    sRels P [] (ss.foldl putS acc) = (sSels P [] ss).add (sRels P [] acc) := by
  induction ss with
  | nil => intro acc _; rw [sSels, Spc.zero_add]; rfl
  | cons s ss ih =>
    intro acc h
    obtain ⟨h1, h2⟩ := putS_spc P s h
    rw [List.foldl_cons, ih h2, h1, sSels, ← Spc.add_assoc, Spc.add_comm (sSels P [] ss)]

theorem putRel_spc (hp : Bool) (acc : List Rel) (r : Rel) :
    sRels P [] (putRel hp acc r) =
      ((if hp && r.comb.isNone && r.startsBlock then P else .zero).add (sSels P [] r.sels)).add (sRels P [] acc) := by
  obtain ⟨i, comb, sels⟩ := r
  unfold putRel
  cases sels with
  | nil => simp [sRels_one, sSels, Rel.startsBlock, Spc.zero_add]
  | cons s ss =>
    obtain ⟨h1, h2, h3⟩ := view_spc P s
    have hb := @bare_starts s ss i comb
    simp only
    cases hv : viewOf s with
    | bare =>
      simp only [hb.mpr hv, Bool.and_true, sSels, h1 hv, Spc.zero_add]
      split
      · rename_i h
        simp only [Bool.and_eq_true, Bool.not_eq_true', List.isEmpty_eq_false_iff] at h
        obtain ⟨hd, h⟩ := h
        obtain rfl := isDesc hd
        rw [put_spc P ss h]; simp [Spc.zero_add]
      · split
        · rename_i h
          rw [Bool.and_comm] at h
          rw [put_spc P ss (by simp), h, sRels_one, sSels, sS, sSels, Spc.add_zero]
          simp only [↓reduceIte]
          rw [← Spc.add_assoc, Spc.add_comm P]
        · rename_i h
          have h : (hp && comb.isNone) = false := by rw [Bool.and_comm]; simpa using h
          rw [h]
          simp only [Bool.false_eq_true, ↓reduceIte, Spc.zero_add]
          split
          · rename_i he
            obtain rfl : ss = [] := by simpa using he
            rw [sSels, Spc.zero_add]
          · rw [put_spc P ss (by simp), sRels_one, sSels, Spc.zero_add]
    | arg f rest =>
      have hs : Rel.startsBlock ⟨i, comb, s :: ss⟩ = false := by
        cases h : Rel.startsBlock ⟨i, comb, s :: ss⟩ with
        | false => rfl
        | true => rw [hb.mp h] at hv; simp at hv
      obtain ⟨_, fk, fs⟩ := f
      simp only [hs, Bool.and_false, Bool.false_eq_true, ↓reduceIte, Spc.zero_add]
      rw [put_spc P ss (by simp), sRels_app, sRels_rev, sRels_one, sSels, h2 _ rest hv, sRels_one]
      generalize sSels P [] ss = a; generalize sRels P [] rest = b; generalize sSels P [] fs = c; generalize sRels P [] acc = d
      simp only [Spc.add, Spc.mk.injEq]; omega
    | other =>
      have hs : Rel.startsBlock ⟨i, comb, s :: ss⟩ = false := by
        cases h : Rel.startsBlock ⟨i, comb, s :: ss⟩ with
        | false => rfl
        | true => rw [hb.mp h] at hv; simp at hv
      simp only [hs, Bool.and_false, Bool.false_eq_true, ↓reduceIte, Spc.zero_add]
      rw [put_spc P (s :: ss) (by simp), sRels_one, sSels, sSels, Spc.zero_add]

theorem addScope_spc (l : List Simple) : sSels P [] (addScope (scopeMod true) l) = sSels P [] l := by
  have hm : sS P [] (scopeMod true) = .zero := by
    simp [scopeMod, sS, pcKind, Spc.add_zero]
  rcases addScope_split (scopeMod true) l with ⟨_, h⟩ | ⟨_, A, B, h, h' | h'⟩
  · rw [h]
  · rw [h, h', sSels_app, sSels_app, sSels, hm, Spc.zero_add]
  · have hs : sS P [] (.type "*" none) = .zero := by rw [sS]; rfl
    rw [h, h', sSels_app, sSels_app, sSels, sSels, hm, hs]

/-- Scoping a compound selector does not change whether it starts with a bare `:global`. -/
theorem starts_scoped (sc D : List Nat) (hp b st : Bool) (i : Nat) (k : Option Comb) (sels : List Simple) :
    Rel.startsBlock ⟨i, k, if receives sc ⟨i, k, sels⟩ then addScope (scopeMod b) (scSs sc D hp st sels) else scSs sc D hp st sels⟩ =
      Rel.startsBlock ⟨i, k, sels⟩ := by
  have hb : Rel.startsBlock ⟨i, k, scSs sc D hp st sels⟩ = Rel.startsBlock ⟨i, k, sels⟩ := by
    cases sels with
    | nil => rw [scSs]
    | cons s ss => rw [scSs, Bool.eq_iff_iff, bare_starts, bare_starts, (same_scS sc D hp st s).view]
  split
  · rename_i h
    have hf : Rel.startsBlock ⟨i, k, sels⟩ = false := by
      simp only [receives, Rel.getsScope, Bool.and_eq_true, Bool.not_eq_true'] at h
      exact startsBlock_false h.1.1.1.1
    rw [hf]
    rw [hf] at hb
    cases h2 : Rel.startsBlock ⟨i, k, addScope (scopeMod b) (scSs sc D hp st sels)⟩ with
    | false => rfl
    | true =>
      exfalso
      have hv := viewOf_scopeMod b
      rcases addScope_split (scopeMod b) (scSs sc D hp st sels) with ⟨_, h3⟩ | ⟨_, A, B, h3, h4⟩
      · rw [h3, hb] at h2; simp at h2
      · rw [h3] at h2
        cases A with
        | nil => rw [List.nil_append, bare_starts, hv] at h2; simp at h2
        | cons x xs =>
          rw [List.cons_append, bare_starts] at h2
          rcases h4 with h4 | h4 <;> (rw [h4, List.cons_append] at hb; rw [bare_starts.mpr h2] at hb; simp at hb)
  · exact hb

variable (sc D : List Nat) (hp : Bool)

mutual

/-- When the (0,1,0) has been given (state true), what is scoped after that and inside adds nothing: the
    specificities are those without marks (steps 2.c and 3 of sec-scopecomplexselector). -/
theorem bumped_S : ∀ s : Simple, sS P [] (scS sc D hp true s) = sS P [] (scS [] D hp true s)
  | .pc n (some a) => by
    rw [scS, scS]
    split
    · rw [sS, sS, bumped_L a]
    · rfl
  | .pc _ none | .pe _ _ | .nest | .type .. | .id _ | .cls _ | .attr .. | .nth _ | .pct _ | .scope => by rw [scS, scS] <;> simp

theorem bumped_L : ∀ l : List Cx, sList P [] (scL sc D hp true l) = sList P [] (scL [] D hp true l)
  | [] => by rw [scL, scL]
  | ⟨i, rels⟩ :: cs => by
    have h1 := bumped_L cs
    have h2 : ∀ l l' m m' : List Cx, sList P [] l = sList P [] l' → sList P [] m = sList P [] m' → sList P [] (l ++ m) = sList P [] (l' ++ m') := by
      have happ : ∀ l m : List Cx, sList P [] (l ++ m) = (sList P [] l).max (sList P [] m) := by
        have hassoc : ∀ x y z : Spc, (x.max y).max z = x.max (y.max z) := by
          intro x y z
          apply Spc.le_antisymm
          · exact Spc.max_le (Spc.max_le (Spc.le_max_left _ _) (Spc.le_trans (Spc.le_max_left _ _) (Spc.le_max_right _ _)))
              (Spc.le_trans (Spc.le_max_right _ _) (Spc.le_max_right _ _))
          · exact Spc.max_le (Spc.le_trans (Spc.le_max_left _ _) (Spc.le_max_left _ _))
              (Spc.max_le (Spc.le_trans (Spc.le_max_right _ _) (Spc.le_max_left _ _)) (Spc.le_max_right _ _))
        have hz : ∀ x : Spc, Spc.zero.max x = x := by
          intro x
          apply Spc.le_antisymm
          · refine Spc.max_le ?_ (Spc.le_refl _)
            simp only [Spc.le, Spc.zero]; omega
          · exact Spc.le_max_right _ _
        intro l m
        induction l with
        | nil => rw [sList, hz]; rfl
        | cons c cs ih => obtain ⟨_, _⟩ := c; rw [List.cons_append, sList, sList, ih]; simp [hassoc]
      intro l l' m m' e1 e2
      rw [happ, happ, e1, e2]
    rw [scL, scL]
    refine h2 _ _ _ _ ?_ h1
    split
    · rfl
    · split
      · rfl
      · have hb : bumpedAfter sc true rels = true := by simp [bumpedAfter]
        have hb' : bumpedAfter [] true rels = true := by simp [bumpedAfter]
        rw [hb, hb', sList, sList, sList, sList, sRels_rev, sRels_rev, bumped_R rels [] [] true rfl]

theorem bumped_R : ∀ (l acc acc' : List Rel) (b' : Bool), sRels P [] acc = sRels P [] acc' →
    sRels P [] (scR sc D hp true true l acc) = sRels P [] (scR [] D hp b' true l acc')
  | [], acc, acc', b', h => by rw [scR, scR]; exact h
  | ⟨i, k, sels⟩ :: rs, acc, acc', b', h => by
    rw [scR, scR]
    simp only [Bool.true_or]
    apply bumped_R rs
    rw [putRel_spc, putRel_spc, h]
    have h0 := starts_scoped [] D hp true true i k sels
    simp only [receives_nil, Bool.false_eq_true, ↓reduceIte] at h0
    simp only [starts_scoped, receives_nil, Bool.false_eq_true, ↓reduceIte, h0]
    congr 2
    split
    · rw [addScope_spc]; exact bumped_Ss sels
    · exact bumped_Ss sels

theorem bumped_Ss : ∀ l : List Simple, sSels P [] (scSs sc D hp true l) = sSels P [] (scSs [] D hp true l)
  | [] => by rw [scSs, scSs]
  | s :: ss => by rw [scSs, scSs, sSels, sSels, bumped_S s, bumped_Ss ss]

end

end

/-- **css.global.root, the specificity.** Let a complex selector start with a relative selector `r` that has `:root` or
    `:host`, or that begins with a view-transition pseudo-element and has only pseudo-classes and pseudo-elements, and that the analysis marked (`:root:has(p)`, whose `:has(...)` might
    match). The effective selector has, whatever is scoped in the arguments of `r` and after it, and whatever the
    state is, the specificity that it has with no scope requirement at all: scoping adds nothing. -/
theorem root_specificity (Q : Option (List Cx)) (D sc : List Nat) (b : Bool) (i : Nat) (r : Rel) (B : List Rel)
    (hr : noScope r.sels = true) (hg : r.getsScope sc = true) (hl : loneArgs (r :: B) = none) :
    (effSel Q D sc b ⟨i, r :: B⟩).map effSpc = (effSel Q D [] true ⟨i, r :: B⟩).map effSpc := by
  have hrec : receives sc r = false := by simp [receives, hr]
  -- the state is true from the arguments of `r` on
  have h1 : effSel Q D sc b ⟨i, r :: B⟩ = effSel Q D sc true ⟨i, r :: B⟩ := by
    obtain ⟨j, k, sels⟩ := r
    unfold effSel scC
    simp only [hl]
    have hb : ∀ b, bumpedAfter sc b (⟨j, k, sels⟩ :: B) = true := by intro b; simp [bumpedAfter, hg]
    rw [hb, hb, scR, scR, hrec, hg]
    simp
  rw [h1]
  unfold effSel scC
  simp only [hl, List.map_cons, List.map_nil, List.cons.injEq, and_true]
  have hb : ∀ sc, bumpedAfter sc true (r :: B) = true := by intro sc; simp [bumpedAfter]
  rw [hb, hb]
  have hN : ∀ sc, nRels [] (scR sc D Q.isSome true true (r :: B) []).reverse = nestR D Q.isSome (r :: B) := by
    intro sc
    rw [(nest_rels [] _).2, relsHasNest_any, N_reverse, nest_scR]; simp [N]
  have hne : ∀ sc, (scR sc D Q.isSome true true (r :: B) []).reverse ≠ [] := by
    intro sc h
    have h : scR sc D Q.isSome true true (r :: B) [] = [] := by simpa using h
    have hden : ∀ start : Option (Pos Nat → Bool), den Opq.none Q start (scR sc D Q.isSome true true (r :: B) []) = none := by
      intro start; rw [h]; rfl
    have h2 := hden none
    rw [den_scR] at h2
    have hsb : r.startsBlock = false := by
      simp only [Rel.getsScope, Bool.and_eq_true, Bool.not_eq_true'] at hg
      exact startsBlock_false hg.1.1.1
    obtain ⟨g, hg'⟩ := dR_isSome (α := Nat) Opq.none Q sc D Q.isSome none r B hsb none
    rw [show den Opq.none Q none [] = (none : Option (Pos Nat → Bool)) from rfl, hg'] at h2
    simp at h2
  rw [desugar_specificity _ _ fun _ => hne sc, desugar_specificity _ _ fun _ => hne []]
  simp only [hN]
  congr 1
  rw [sRels_rev, sRels_rev, bumped_R _ sc D Q.isSome (r :: B) [] [] true rfl]

/-! ## No scope requirement without marks -/

mutual

/-- The simple selector contains the scope requirement, at any depth. -/
def scopedS : Simple → Bool
  | .scope => true
  | .pc _ (some a) => scopedL a
  | .pe _ (some a) => scopedL a
  | _ => false

/-- `scopedS` for complex selectors. -/
def scopedL : List Cx → Bool
  | [] => false
  | ⟨_, rels⟩ :: cs => scopedR rels || scopedL cs

/-- `scopedS` for relative selectors. -/
def scopedR : List Rel → Bool
  | [] => false
  | ⟨_, _, sels⟩ :: rs => scopedSs sels || scopedR rs

/-- `scopedS` for a compound selector. -/
def scopedSs : List Simple → Bool
  | [] => false
  | s :: ss => scopedS s || scopedSs ss

end

theorem scopedSs_app (a b : List Simple) : scopedSs (a ++ b) = (scopedSs a || scopedSs b) := by
  induction a with
  | nil => rw [scopedSs]; rfl
  | cons s ss ih => rw [List.cons_append, scopedSs, scopedSs, ih, Bool.or_assoc]

theorem scopedR_app (a b : List Rel) : scopedR (a ++ b) = (scopedR a || scopedR b) := by
  induction a with
  | nil => rw [scopedR]; rfl
  | cons r rs ih => obtain ⟨_, _, _⟩ := r; rw [List.cons_append, scopedR, scopedR, ih, Bool.or_assoc]

theorem scopedR_rev (a : List Rel) : scopedR a.reverse = scopedR a := by
  induction a with
  | nil => rfl
  | cons r rs ih => obtain ⟨_, _, _⟩ := r; rw [List.reverse_cons, scopedR_app, ih, scopedR, scopedR, scopedR, Bool.or_false, Bool.or_comm]

theorem scopedL_app (a b : List Cx) : scopedL (a ++ b) = (scopedL a || scopedL b) := by
  induction a with
  | nil => rw [scopedL]; rfl
  | cons r rs ih => obtain ⟨_, _⟩ := r; rw [List.cons_append, scopedL, scopedL, ih, Bool.or_assoc]

theorem addTo_clean {ss : List Simple} {acc : List Rel} (h1 : scopedSs ss = false) (h2 : scopedR acc = false) : scopedR (addTo ss acc) = false := by
  cases acc with
  | nil => exact h2
  | cons r rs =>
    obtain ⟨_, _, _⟩ := r
    rw [scopedR, Bool.or_eq_false_iff] at h2
    rw [addTo, scopedR, scopedSs_app, h2.1, h1, h2.2]; rfl

theorem view_clean {s : Simple} (h : scopedS s = false) : (∀ f r, viewOf s = .arg f r → scopedSs f.sels = false ∧ scopedR r = false) ∧
    scopedS (flat s) = false := by
  cases s with
  | pc n a =>
    cases a with
    | none => exact ⟨by intro f r h; simp only [viewOf] at h; split at h <;> simp at h, h⟩
    | some a =>
      constructor
      · intro f r hv; simp only [viewOf] at hv
        split at hv
        · split at hv
          · rename_i heq; simp at heq
          · rename_i heq; cases hv; cases heq
            obtain ⟨_, _, _⟩ := f
            simpa [scopedS, scopedL, scopedR] using h
          · simp at hv
        · simp at hv
      · simp only [flat]; rw [scopedS] at h; split <;> rw [scopedS] <;> exact h
  | pe n a => cases a <;> exact ⟨by simp [viewOf], h⟩
  | _ => exact ⟨by simp [viewOf], h⟩

theorem putS_clean {acc : List Rel} {s : Simple} (h1 : scopedR acc = false) (h2 : scopedS s = false) : scopedR (putS acc s) = false := by
  obtain ⟨h3, h4⟩ := view_clean h2
  unfold putS
  cases hv : viewOf s with
  | bare => exact h1
  | arg f r =>
    obtain ⟨_, _, _⟩ := f
    have := h3 _ r hv
    simp only [scopedR_app, scopedR_rev, this.2, Bool.false_or]
    split
    · exact addTo_clean this.1 h1
    · rw [scopedR, this.1, h1]; rfl
  | other => exact addTo_clean (by rw [scopedSs, scopedSs, h4]; rfl) h1

theorem put_clean : ∀ {ss : List Simple} {acc : List Rel}, scopedR acc = false → scopedSs ss = false → scopedR (ss.foldl putS acc) = false
  | [], _, h, _ => h
  | s :: ss, acc, h1, h2 => by
    rw [scopedSs, Bool.or_eq_false_iff] at h2
    rw [List.foldl_cons]
    exact put_clean (acc := putS acc s) (putS_clean h1 h2.1) h2.2

theorem putRel_clean (hp : Bool) {acc : List Rel} {r : Rel} (h1 : scopedR acc = false) (h2 : scopedSs r.sels = false) :
    scopedR (putRel hp acc r) = false := by
  obtain ⟨i, k, sels⟩ := r
  unfold putRel
  cases sels with
  | nil => simp [scopedR, scopedSs, h1]
  | cons s ss =>
    have h2' := h2
    simp only [scopedSs, Bool.or_eq_false_iff] at h2'
    have he : ∀ k, scopedR (⟨i, k, []⟩ :: acc) = false := by intro k; rw [scopedR, scopedSs, h1]; rfl
    simp only
    split
    · split
      · exact put_clean h1 h2'.2
      · split
        · exact put_clean (by rw [scopedR, scopedSs, scopedS, scopedSs, h1] <;> simp) h2'.2
        · split
          · exact h1
          · exact put_clean (he _) h2'.2
    · rename_i f rest hv
      have := (view_clean h2'.1).1 f rest hv
      exact put_clean (by rw [scopedR_app, scopedR_rev, scopedR, this.1, this.2, h1]; rfl) h2'.2
    · exact put_clean (he _) h2

mutual

theorem clean_S (D : List Nat) (hp st : Bool) : ∀ s : Simple, scopedS s = false → scopedS (scS [] D hp st s) = false
  | .pc n (some a), h => by
    rw [scS]
    split
    · rw [scopedS] at h ⊢; exact clean_L D hp st a h
    · exact h
  | .pc _ none, h | .pe _ _, h | .nest, h | .type .., h | .id _, h | .cls _, h | .attr .., h | .nth _, h | .pct _, h | .scope, h => by
    rw [scS] <;> first | exact h | simp

theorem clean_L (D : List Nat) (hp st : Bool) : ∀ l : List Cx, scopedL l = false → scopedL (scL [] D hp st l) = false
  | [], h => by rw [scL]; exact h
  | ⟨i, rels⟩ :: cs, h => by
    rw [scopedL, Bool.or_eq_false_iff] at h
    rw [scL, scopedL_app, clean_L D hp st cs h.2, Bool.or_false]
    split
    · rw [scopedL]
    · split
      · rename_i r args hl
        obtain ⟨rfl, hs⟩ := loneArgs_some hl
        obtain ⟨j, k, _⟩ := r
        cases hs
        have ha : scopedL args = false := by simpa [scopedR, scopedSs, scopedS] using h.1
        exact args_clean hp i ⟨j, k, [.pc "global" (some args)]⟩ args ha
      · rw [scopedL, scopedL, scopedR_rev, clean_R D hp _ rels [] _ (by rw [scopedR]) h.1]; rfl

theorem clean_R (D : List Nat) (hp st : Bool) : ∀ (l acc : List Rel) (b : Bool), scopedR acc = false → scopedR l = false →
    scopedR (scR [] D hp b st l acc) = false
  | [], acc, b, h, _ => by rw [scR]; exact h
  | ⟨i, k, sels⟩ :: rs, acc, b, h, h2 => by
    rw [scopedR, Bool.or_eq_false_iff] at h2
    rw [scR]
    simp only [receives_nil, Bool.false_eq_true, ↓reduceIte]
    exact clean_R D hp st rs _ _ (putRel_clean hp h (clean_Ss D hp st sels h2.1)) h2.2

theorem clean_Ss (D : List Nat) (hp st : Bool) : ∀ l : List Simple, scopedSs l = false → scopedSs (scSs [] D hp st l) = false
  | [], h => by rw [scSs]; exact h
  | s :: ss, h => by
    rw [scopedSs, Bool.or_eq_false_iff] at h
    rw [scSs, scopedSs, clean_S D hp st s h.1, clean_Ss D hp st ss h.2]; rfl

theorem args_clean (hp : Bool) (i : Nat) (r : Rel) : ∀ args : List Cx, scopedL args = false →
    scopedL (args.map fun a => ⟨i, (putRel hp [] (oneArg r a)).reverse⟩) = false
  | [], h => h
  | ⟨ai, rels⟩ :: as, h => by
    rw [scopedL, Bool.or_eq_false_iff] at h
    rw [List.map_cons, scopedL, args_clean hp i r as h.2, scopedR_rev, putRel_clean hp (by rw [scopedR])]
    · rfl
    · simp [oneArg, scopedSs, scopedS, scopedL, h.1]

end

/-- **Without marks a selector gets no scope requirement**, at any depth, whatever `:global`s it has
    (css.global.block, css.global.block-prefixed). -/
theorem scC_clean (D : List Nat) (hp b : Bool) (c : Cx) (h : scopedR c.rels = false) : scopedL (scC [] D hp b c) = false := by
  obtain ⟨i, rels⟩ := c
  have := clean_L [] hp b [⟨i, rels⟩] (by rw [scopedL, scopedL, Bool.or_false]; exact h)
  unfold scC
  simp only
  split
  · rename_i r args hl
    obtain ⟨rfl, hs⟩ := loneArgs_some hl
    obtain ⟨j, k, _⟩ := r
    cases hs
    exact args_clean hp i _ args (by simpa [scopedR, scopedSs, scopedS] using h)
  · rw [scopedL, scopedL, scopedR_rev, clean_R D hp _ rels [] _ (by rw [scopedR]) h]; rfl

end SvelteStyle.Pkg17Styling07
