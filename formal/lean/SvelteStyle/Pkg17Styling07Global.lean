/-
  Annex D.8 (SvelteStyle), work package 17-styling-07: `:global`, `:root` and nesting in a scoped
  selector (css.global.fn, css.global.fn-compound, css.global.fn-list, css.global.block-inline,
  css.global.block-nested, css.global.root, css.nesting.scope, css.nesting.implicit), for every set of
  marks. `Pkg17Styling07Marks` adds which relative selectors the analysis marks.
  See spec/93-annex-d-formal/08-style.md.
-/
import SvelteStyle.Pkg17Styling07Req

namespace SvelteStyle.Pkg17Styling07

open SvelteStyle SvelteStyle.Pkg17Styling08

/-! ## What the marks can change -/

mutual

/-- The numbers of the relative selectors in the arguments of a simple selector, at any depth
    (sec-style-sheet-abstract-syntax). -/
def idsS : Simple → List Nat
  | .pc _ (some a) => idsL a
  | .pe _ (some a) => idsL a
  | _ => []

/-- `idsS` for complex selectors. -/
def idsL : List Cx → List Nat
  | [] => []
  | ⟨_, rels⟩ :: cs => idsR rels ++ idsL cs

/-- `idsS` for relative selectors, with their own numbers. -/
def idsR : List Rel → List Nat
  | [] => []
  | ⟨i, _, sels⟩ :: rs => i :: idsSs sels ++ idsR rs

/-- `idsS` for a compound selector. -/
def idsSs : List Simple → List Nat
  | [] => []
  | s :: ss => idsS s ++ idsSs ss

end

section
variable {α : Type} (o : Opq α) (Q : Option (List Cx)) (sc D : List Nat) (hp : Bool)

theorem receives_free {r : Rel} (h : r.id ∉ sc) : receives sc r = false := by
  have : sc.contains r.id = false := by simpa using h
  simp only [receives, Rel.getsScope, this, Bool.and_false, Bool.false_and]

mutual

/-- Selectors of which no relative selector is marked and no argument is unused denote what they denote without
    marks (step 2.c and 3 of sec-scopecomplexselector). -/
theorem free_S : ∀ s : Simple, (∀ i ∈ idsS s, i ∉ sc) → (∀ j ∈ argIdsS s, j ∉ D) → dS o Q sc D hp s = dS o Q [] [] hp s
  | .pc n (some a), h1, h2 => by
    funext p
    rw [idsS] at h1
    rw [argIdsS] at h2
    rw [dS, dS]
    by_cases hl : (n == "is" || n == "where" || n == "has" || n == "not") = true
    · rw [ite_eq_left hl] at h2
      have := free_L a h1 h2 p
      rw [this.1, this.2]
    · simp only [Bool.or_eq_true, not_or, Bool.not_eq_true] at hl
      simp only [hl.1.1.1, hl.1.1.2, hl.1.2, hl.2, Bool.or_self, Bool.false_eq_true, ↓reduceIte]
  | .pc _ none, _, _ | .pe _ _, _, _ | .nest, _, _ | .type .., _, _ | .id _, _, _ | .cls _, _, _ | .attr .., _, _ | .nth _, _, _
  | .pct _, _, _ | .scope, _, _ => by funext p; rw [dS, dS] <;> simp

theorem free_L : ∀ l : List Cx, (∀ i ∈ idsL l, i ∉ sc) → (∀ j ∈ argIds l, j ∉ D) → ∀ p,
    dL o Q sc D hp l p = dL o Q [] [] hp l p ∧ dH o Q sc D hp l p = dH o Q [] [] hp l p
  | [], _, _, p => by rw [dL, dL, dH, dH]; exact ⟨rfl, rfl⟩
  | ⟨i, rels⟩ :: cs, h1, h2, p => by
    rw [idsL] at h1
    rw [argIds] at h2
    have hc := free_L cs (fun i hi => h1 i (List.mem_append_right _ hi)) (fun j hj => h2 j (List.mem_append_right _ hj)) p
    have hr := fun start => free_R start rels (fun i hi => h1 i (List.mem_append_left _ hi))
      (fun j hj => h2 j (List.mem_append_left _ (List.mem_cons_of_mem _ hj)))
    have hi : D.contains i = false := by simpa using h2 i (by simp)
    rw [dL, dL, dH, dH, hc.1, hc.2]
    simp only [hi, hr, List.contains_nil]
    exact ⟨trivial, trivial⟩

theorem free_R (start : Option (Pos α → Bool)) : ∀ l : List Rel, (∀ i ∈ idsR l, i ∉ sc) → (∀ j ∈ argIdsRels l, j ∉ D) → ∀ s,
    dR o Q sc D hp start l s = dR o Q [] [] hp start l s
  | [], _, _, s => by rw [dR, dR]
  | ⟨i, k, sels⟩ :: rs, h1, h2, s => by
    rw [idsR] at h1
    rw [argIdsRels] at h2
    rw [dR, dR, free_Ss sels (fun i hi => h1 i (List.mem_append_left _ (List.mem_cons_of_mem _ hi)))
      (fun j hj => h2 j (List.mem_append_left _ hj)), receives_nil, receives_free sc (r := ⟨i, k, sels⟩) (h1 i (by simp)),
      free_R start rs (fun i hi => h1 i (List.mem_append_right _ hi)) (fun j hj => h2 j (List.mem_append_right _ hj))]

theorem free_Ss : ∀ l : List Simple, (∀ i ∈ idsSs l, i ∉ sc) → (∀ j ∈ argIdsSels l, j ∉ D) →
    dSs o Q sc D hp l = dSs o Q [] [] hp l
  | [], _, _ => by rw [dSs, dSs]
  | s :: ss, h1, h2 => by
    rw [idsSs] at h1
    rw [argIdsSels] at h2
    rw [dSs, dSs, free_S s (fun i hi => h1 i (List.mem_append_left _ hi)) (fun j hj => h2 j (List.mem_append_left _ hj)),
      free_Ss ss (fun i hi => h1 i (List.mem_append_right _ hi)) (fun j hj => h2 j (List.mem_append_right _ hj))]

end

/-! ## Global relative selectors -/

mutual

/-- The relative selectors that the analysis never marks, because they are in the arguments of `:not(...)` with
    one relative selector, or deeper in an argument of `:not(...)` (step 1.c.iv of sec-relativeselectormightapply,
    css.analysis.not). -/
def silentS : Simple → List Nat
  | .pc n (some a) => if n == "not" then silentN a else silentL a
  | _ => []

/-- The arguments of `:not(...)`. -/
def silentN : List Cx → List Nat
  | [] => []
  | ⟨_, rels⟩ :: cs => (if rels.length == 1 then idsR rels else rels.flatMap fun r => idsSs r.sels) ++ silentN cs

/-- `silentS` for complex selectors. -/
def silentL : List Cx → List Nat
  | [] => []
  | ⟨_, rels⟩ :: cs => silentR rels ++ silentL cs

/-- `silentS` for relative selectors. -/
def silentR : List Rel → List Nat
  | [] => []
  | ⟨_, _, sels⟩ :: rs => silentSs sels ++ silentR rs

/-- `silentS` for a compound selector. -/
def silentSs : List Simple → List Nat
  | [] => []
  | s :: ss => silentS s ++ silentSs ss

end

theorem receives_global {r : Rel} (h : r.isGlobal = true) : receives sc r = false := by simp [receives, Rel.getsScope, h]

theorem single_N {a : List Cx} (h : cxsAllSingle a = true) : silentN a = idsL a := by
  induction a with
  | nil => rw [silentN, idsL]
  | cons c cs ih =>
    obtain ⟨i, rels⟩ := c
    rw [cxsAllSingle, Bool.and_eq_true] at h
    rw [silentN, idsL, ih h.2, ite_eq_left h.1]

mutual

theorem silent_S : ∀ s : Simple, ∀ i ∈ silentS s, i ∈ idsS s
  | .pc n (some a), i, h => by
    rw [silentS] at h
    rw [idsS]
    split at h
    · exact (silent_L a i).2 h
    · exact (silent_L a i).1 h |> fun h => h.1
  | .pc _ none, i, h | .pe _ _, i, h | .nest, i, h | .type .., i, h | .id _, i, h | .cls _, i, h | .attr .., i, h | .nth _, i, h
  | .pct _, i, h | .scope, i, h => by simp [silentS] at h

theorem silent_L : ∀ (l : List Cx) (i : Nat), (i ∈ silentL l → i ∈ idsL l ∧ i ∈ silentN l) ∧ (i ∈ silentN l → i ∈ idsL l)
  | [], i => by rw [silentL, silentN]; simp
  | ⟨j, rels⟩ :: cs, i => by
    have h1 := silent_L cs i
    have h2 := silent_R rels i
    have h3 : ∀ l : List Rel, i ∈ l.flatMap (fun r => idsSs r.sels) → i ∈ idsR l := by
      intro l
      induction l with
      | nil => simp
      | cons r rs ih =>
        obtain ⟨_, _, _⟩ := r
        rw [List.flatMap_cons, List.mem_append, idsR]
        simp only [List.mem_append, List.mem_cons]
        rintro (h | h)
        · exact Or.inl (Or.inr h)
        · exact Or.inr (ih h)
    rw [silentL, silentN, idsL]
    simp only [List.mem_append]
    constructor
    · rintro (h | h)
      · refine ⟨Or.inl (h2 h).1, Or.inl ?_⟩
        split
        · exact (h2 h).1
        · exact (h2 h).2
      · exact ⟨Or.inr (h1.1 h).1, Or.inr (h1.1 h).2⟩
    · rintro (h | h)
      · left
        split at h
        · exact h
        · exact h3 _ h
      · exact Or.inr (h1.2 h)

theorem silent_R : ∀ (l : List Rel) (i : Nat), i ∈ silentR l → i ∈ idsR l ∧ i ∈ l.flatMap fun r => idsSs r.sels
  | [], i, h => by rw [silentR] at h; simp at h
  | ⟨j, k, sels⟩ :: rs, i, h => by
    rw [silentR, List.mem_append] at h
    rw [idsR, List.flatMap_cons]
    simp only [List.mem_append, List.mem_cons]
    rcases h with h | h
    · have := silent_Ss sels i h; exact ⟨Or.inl (Or.inr this), Or.inl this⟩
    · have := silent_R rs i h; exact ⟨Or.inr this.1, Or.inr this.2⟩

theorem silent_Ss : ∀ (l : List Simple) (i : Nat), i ∈ silentSs l → i ∈ idsSs l
  | [], i, h => by rw [silentSs] at h; simp at h
  | s :: ss, i, h => by
    rw [silentSs, List.mem_append] at h
    rw [idsSs, List.mem_append]
    exact h.imp (silent_S s i) (silent_Ss ss i)

end

mutual

/-- The simple selector is or contains a bare `:global` (sec-global-blocks). -/
def bareS : Simple → Bool
  | .pc n none => n == "global"
  | .pc _ (some a) => bareL a
  | _ => false

/-- `bareS` for complex selectors. -/
def bareL : List Cx → Bool
  | [] => false
  | ⟨_, rels⟩ :: cs => bareR rels || bareL cs

/-- `bareS` for relative selectors. -/
def bareR : List Rel → Bool
  | [] => false
  | ⟨_, _, sels⟩ :: rs => bareSs sels || bareR rs

/-- `bareS` for a compound selector. -/
def bareSs : List Simple → Bool
  | [] => false
  | s :: ss => bareS s || bareSs ss

end

/-- A global relative selector without a bare `:global` starts with `:global(...)`
    (sec-isglobalrelativeselector). -/
theorem global_head {s : Simple} {ss : List Simple} (h : selsGlobal (s :: ss) = true) (hb : bareSs (s :: ss) = false) :
    ∃ a, s = .pc "global" (some a) ∧ selsUnscopedOrPE ss = true := by
  unfold selsGlobal at h
  split at h
  · simp at h
  · rename_i heq; cases heq; rw [bareSs, bareS] at hb; simp at hb
  · rename_i heq; cases heq; exact ⟨_, rfl, h⟩
  · simp at h

mutual

/-- What follows `:global(...)` in a global relative selector denotes what it denotes without marks: its
    arguments are global too, or are single arguments of `:not(...)` (sec-isunscopedpseudoclass). -/
theorem glob_S : ∀ s : Simple, (s.isPE || s.unscopedPC) = true → bareS s = false → (∀ i ∈ silentS s, i ∉ sc) →
    (∀ j ∈ argIdsS s, j ∉ D) → dS o Q sc D hp s = dS o Q [] [] hp s
  | .pc n (some a), hu, hb, h1, h2 => by
    simp only [Simple.isPE, Bool.false_or, Simple.unscopedPC, Bool.or_eq_true, Bool.and_eq_true, bne_iff_ne] at hu
    rw [bareS] at hb
    by_cases hall : cxsAllGlobal a = true
    · funext p
      rw [dS, dS]
      by_cases hl : (n == "is" || n == "where" || n == "has" || n == "not") = true
      · rw [argIdsS, ite_eq_left hl] at h2
        have hs : ∀ i ∈ silentL a, i ∉ sc := by
          intro i hi
          apply h1
          rw [silentS]
          split
          · exact ((silent_L a i).1 hi).2
          · exact hi
        have := glob_L a hall hb hs h2 p
        rw [this.1, this.2]
      · simp only [Bool.or_eq_true, not_or, Bool.not_eq_true] at hl
        simp only [hl.1.1.1, hl.1.1.2, hl.1.2, hl.2, Bool.or_self, Bool.false_eq_true, ↓reduceIte]
    · obtain ⟨⟨⟨g1, g2⟩, g3⟩, g4⟩ := hu.resolve_left hall
      by_cases hn : n = "not"
      · subst hn
        have hs := single_N (g4.resolve_left (by simp))
        refine free_S o Q sc D hp _ ?_ h2
        intro i hi
        rw [idsS, ← hs] at hi
        exact h1 i (by rw [silentS]; exact hi)
      · funext p
        rw [dS, dS]
        have e1 : (n == "is") = false := by simpa using g2
        have e2 : (n == "where") = false := by simpa using g3
        have e3 : (n == "has") = false := by simpa using g1
        have e4 : (n == "not") = false := by simpa using hn
        simp only [e1, e2, e3, e4, Bool.or_self, Bool.false_eq_true, ↓reduceIte]
  | .pc _ none, _, _, _, _ | .pe _ _, _, _, _, _ | .nest, _, _, _, _ | .type .., _, _, _, _ | .id _, _, _, _, _ | .cls _, _, _, _, _
  | .attr .., _, _, _, _ | .nth _, _, _, _, _ | .pct _, _, _, _, _ | .scope, _, _, _, _ => by funext p; rw [dS, dS] <;> simp

theorem glob_L : ∀ l : List Cx, cxsAllGlobal l = true → bareL l = false → (∀ i ∈ silentL l, i ∉ sc) → (∀ j ∈ argIds l, j ∉ D) → ∀ p,
    dL o Q sc D hp l p = dL o Q [] [] hp l p ∧ dH o Q sc D hp l p = dH o Q [] [] hp l p
  | [], _, _, _, _, p => by rw [dL, dL, dH, dH]; exact ⟨rfl, rfl⟩
  | ⟨i, rels⟩ :: cs, hu, hb, h1, h2, p => by
    rw [cxsAllGlobal, Bool.and_eq_true] at hu
    rw [bareL, Bool.or_eq_false_iff] at hb
    rw [silentL] at h1
    rw [argIds] at h2
    have hc := glob_L cs hu.2 hb.2 (fun i hi => h1 i (List.mem_append_right _ hi)) (fun j hj => h2 j (List.mem_append_right _ hj)) p
    have hr := fun start => glob_R start rels hu.1 hb.1 (fun i hi => h1 i (List.mem_append_left _ hi))
      (fun j hj => h2 j (List.mem_append_left _ (List.mem_cons_of_mem _ hj)))
    have hi : D.contains i = false := by simpa using h2 i (by simp)
    rw [dL, dL, dH, dH, hc.1, hc.2]
    simp only [hi, hr, List.contains_nil]
    exact ⟨trivial, trivial⟩

/-- Global relative selectors denote what they denote without marks (css.global.fn). -/
theorem glob_R (start : Option (Pos α → Bool)) : ∀ l : List Rel, relsAllGlobal l = true → bareR l = false → (∀ i ∈ silentR l, i ∉ sc) →
    (∀ j ∈ argIdsRels l, j ∉ D) → ∀ s, dR o Q sc D hp start l s = dR o Q [] [] hp start l s
  | [], _, _, _, _, s => by rw [dR, dR]
  | ⟨i, k, sels⟩ :: rs, hu, hb, h1, h2, s => by
    rw [relsAllGlobal, Bool.and_eq_true] at hu
    rw [bareR, Bool.or_eq_false_iff] at hb
    rw [silentR] at h1
    rw [argIdsRels] at h2
    rw [dR, dR, receives_nil, receives_global sc (r := ⟨i, k, sels⟩) hu.1,
      glob_R start rs hu.2 hb.2 (fun i hi => h1 i (List.mem_append_right _ hi)) (fun j hj => h2 j (List.mem_append_right _ hj))]
    have : dSs o Q sc D hp sels = dSs o Q [] [] hp sels := by
      match sels, hu.1, hb.1, h1, h2 with
      | [], hu, _, _, _ => simp [selsGlobal] at hu
      | s :: ss, hu, hb, h1, h2 =>
        obtain ⟨a, rfl, hu⟩ := global_head hu hb
        rw [bareSs, Bool.or_eq_false_iff] at hb
        rw [silentSs] at h1
        rw [argIdsSels] at h2
        rw [dSs, dSs, glob_Ss ss hu hb.2 (fun i hi => h1 i (List.mem_append_left _ (List.mem_append_right _ hi)))
          (fun j hj => h2 j (List.mem_append_left _ (List.mem_append_right _ hj)))]
        have : dS o Q sc D hp (.pc "global" (some a)) = dS o Q [] [] hp (.pc "global" (some a)) := by
          funext p; rw [dS, dS]; simp
        rw [this]
    rw [this]

theorem glob_Ss : ∀ l : List Simple, selsUnscopedOrPE l = true → bareSs l = false → (∀ i ∈ silentSs l, i ∉ sc) → (∀ j ∈ argIdsSels l, j ∉ D) →
    dSs o Q sc D hp l = dSs o Q [] [] hp l
  | [], _, _, _, _ => by rw [dSs, dSs]
  | s :: ss, hu, hb, h1, h2 => by
    rw [selsUnscopedOrPE, Bool.and_eq_true] at hu
    rw [bareSs, Bool.or_eq_false_iff] at hb
    rw [silentSs] at h1
    rw [argIdsSels] at h2
    rw [dSs, dSs, glob_S s hu.1 hb.1 (fun i hi => h1 i (List.mem_append_left _ hi)) (fun j hj => h2 j (List.mem_append_left _ hj)),
      glob_Ss ss hu.2 hb.2 (fun i hi => h1 i (List.mem_append_right _ hi)) (fun j hj => h2 j (List.mem_append_right _ hj))]

end

theorem dR_cons (start s : Option (Pos α → Bool)) (r : Rel) (B : List Rel) :
    dR o Q sc D hp start (r :: B) s = dR o Q sc D hp start B (dR o Q sc D hp start [r] s) := by
  have := dR_append o Q sc D hp start [r] B s
  simpa using this

/-- A relative selector that starts with `:global(X)`, `X` one complex selector, without marks: the relative
    selectors of `X` in its place, as they are written, and then the simple selectors after it on the last
    one. -/
theorem fn_step (start s : Option (Pos α → Bool)) (r f : Rel) (j : Nat) (rest : List Rel) (others : List Simple)
    (hr : r.sels = .pc "global" (some [⟨j, f :: rest⟩]) :: others) (hs : others.all single = true) :
    dR o Q [] [] hp start [r] s =
      andS (plain o Q start s ({ f with comb := f.comb.or r.comb } :: rest)) fun p => others.all fun x => allows o Q [] [] hp x p := by
  obtain ⟨i, k, sels⟩ := r
  cases hr
  rw [dR, dR, receives_nil, withScope, dSs]
  simp only [Bool.false_eq_true, ↓reduceIte]
  have hv : viewOf (.pc "global" (some [⟨j, f :: rest⟩])) = .arg f rest := rfl
  unfold enter
  simp only [hv]
  rw [foldl_plug o Q [] [] hp start _ _ hs]
  rfl

/-- **css.global.fn.** Let `r` be a relative selector that satisfies IsGlobalRelativeSelector, at any place of a
    complex selector `A r B`, `:global(X)` followed by pseudo-elements and unscoped pseudo-classes. The
    elements that `A r` denotes are those that match, after `A`, the selector `X` as it is written (`plain`: no
    scope requirement) and then what follows it, as if `:global(` and `)` were not there. This is so whatever the
    marks are, if the relative selectors in single arguments of `:not(...)` are not marked and the arguments are
    used, which holds for the marks of the analysis (`Pkg17Styling07Marks`). -/
theorem global_fn (start s : Option (Pos α → Bool)) (A B : List Rel) (r f : Rel) (j : Nat) (rest : List Rel) (others : List Simple)
    (hr : r.sels = .pc "global" (some [⟨j, f :: rest⟩]) :: others) (hg : r.isGlobal = true) (hb : bareSs r.sels = false)
    (hs : others.all single = true) (h1 : ∀ i ∈ silentSs r.sels, i ∉ sc) (h2 : ∀ j ∈ argIdsSels r.sels, j ∉ D) :
    dR o Q sc D hp start (A ++ r :: B) s =
      dR o Q sc D hp start B (andS (plain o Q start (dR o Q sc D hp start A s) ({ f with comb := f.comb.or r.comb } :: rest))
        fun p => others.all fun x => allows o Q [] [] hp x p) := by
  rw [dR_append, dR_cons, ← fn_step o Q hp start _ r f j rest others hr hs]
  congr 1
  obtain ⟨i, k, sels⟩ := r
  apply glob_R
  · rw [relsAllGlobal, relsAllGlobal, Bool.and_true]; exact hg
  · rw [bareR, bareR, Bool.or_false]; exact hb
  · intro i hi; rw [silentR, silentR, List.append_nil] at hi; exact h1 i hi
  · intro i hi; rw [argIdsRels, argIdsRels, List.append_nil] at hi; exact h2 i hi

/-- **css.global.fn-compound.** A compound selector `r` with `:global(X)` in it, `X` a compound selector, that
    receives the scope requirement (`p:global(.x)`, `:global(.x).y`): an element `q` is matched by `r` if and only
    if it matches `X` as it is written, is allowed by every other simple selector, and bears the scope. -/
theorem global_fn_compound (start s : Option (Pos α → Bool)) (r f : Rel) (j : Nat) (pre post : List Simple) (p : Pos α)
    (hr : r.sels = pre ++ .pc "global" (some [⟨j, [f]⟩]) :: post) (hf : f.comb = none) (hrec : receives sc r = true)
    (hs : pre.all single = true ∧ post.all single = true) :
    fin (dR o Q sc D hp start [r] s) p = true ↔
      p.info.bears = true ∧ Vs o Q f.sels p = true ∧ (∀ x ∈ pre ++ post, allows o Q sc D hp x p = true) ∧ Related start s r.comb p := by
  have hsg : single (.pc "global" (some [⟨j, [f]⟩])) = true := by simp [single, viewOf, hf]
  have := scope_descendant o Q sc D hp start s [] [] r p hrec (by rw [hr, List.all_append, List.all_cons, hs.1, hs.2, hsg]; rfl)
  rw [List.nil_append, dR] at this
  rw [this]
  have hal : ∀ q, allows o Q sc D hp (.pc "global" (some [⟨j, [f]⟩])) q = Vs o Q f.sels q := fun q => rfl
  simp only [leads_nil, hr, List.mem_append, List.mem_cons]
  constructor
  · rintro ⟨q, h1, h2, h3, rfl⟩
    exact ⟨h1, by rw [← hal]; exact h3 _ (Or.inr (Or.inl rfl)), fun x hx => h3 x (hx.imp id Or.inr), h2⟩
  · rintro ⟨h1, h2, h3, h4⟩
    refine ⟨p, h1, h4, ?_, rfl⟩
    rintro x (hx | rfl | hx)
    · exact h3 x (Or.inl hx)
    · rw [hal]; exact h2
    · exact h3 x (Or.inr hx)

end

/-- **css.global.fn-list.** The effective selectors of a complex selector that is a single `:global(...)` are the
    arguments, each a complex selector of its own, as they are written (a combinator before `:global(...)` in a
    nested rule stands before each argument), whatever the marks are. So an element is matched if and only if
    it matches one of the arguments. -/
theorem global_fn_list (Q : Option (List Cx)) (D sc : List Nat) (b : Bool) (i j : Nat) (k : Option Comb) (args : List Cx)
    (hne : ∀ a ∈ args, a.rels ≠ []) :
    effSel Q D sc b ⟨i, [⟨j, k, [.pc "global" (some args)]⟩]⟩ = args.map (fun a => desugar Q ⟨i,
      (match a.rels with | [] => [] | f :: rest => ⟨j, f.comb.or k, f.sels⟩ :: rest)⟩) ∧
    ∀ {α : Type} (o : Opq α) (p : Pos α), Q = none → k = none →
      ((effSel Q D sc b ⟨i, [⟨j, k, [.pc "global" (some args)]⟩]⟩).any (fun x => matchCx o x p) = true ↔
        ∃ a ∈ args, matchCx o a p = true) := by
  have key : effSel Q D sc b ⟨i, [⟨j, k, [.pc "global" (some args)]⟩]⟩ = args.map (fun a => desugar Q ⟨i,
      (match a.rels with | [] => [] | f :: rest => ⟨j, f.comb.or k, f.sels⟩ :: rest)⟩) := by
    have hl : loneArgs [⟨j, k, [.pc "global" (some args)]⟩] = some (⟨j, k, [.pc "global" (some args)]⟩, args) := by simp [loneArgs]
    unfold effSel scC
    simp only [hl, List.map_map]
    apply List.map_congr_left
    intro a ha
    obtain ⟨ai, rels⟩ := a
    cases rels with
    | nil => exact absurd rfl (hne _ ha)
    | cons f rest => simp [Function.comp, oneArg, putRel, viewOf]
  refine ⟨key, ?_⟩
  intro α o p hQ hk
  subst hQ; subst hk
  rw [key, List.any_map, List.any_eq_true]
  refine exists_congr fun a => and_congr_right fun ha => ?_
  obtain ⟨ai, rels⟩ := a
  cases rels with
  | nil => exact absurd rfl (hne _ ha)
  | cons f rest =>
    simp only [Function.comp, desugar, Option.or_none]
    have : ∀ (x y : List Rel), x.map (fun r => (r.comb, r.sels)) = y.map (fun r => (r.comb, r.sels)) →
        matchCx o ⟨i, x⟩ p = matchCx o ⟨ai, y⟩ p := by
      intro x y h
      have hlen : x.length = y.length := by simpa using congrArg List.length h
      simp only [matchCx, matchesWith, hlen]
      have : ∀ k q, mRels o (fun _ _ => true) x k q none = mRels o (fun _ _ => true) y k q none := by
        intro k
        induction k with
        | zero => intro q; rw [mRels_zero, mRels_zero]
        | succ k ih =>
          intro q
          have hk : (x[k]?).map (fun r => (r.comb, r.sels)) = (y[k]?).map (fun r => (r.comb, r.sels)) := by
            rw [← List.getElem?_map, ← List.getElem?_map, h]
          rw [mRels_succ, mRels_succ]
          cases hx : x[k]? <;> cases hy : y[k]? <;> rw [hx, hy] at hk <;> simp at hk
          all_goals first | rfl | simp only [hk.1, hk.2, ih]
      rw [this]
    rw [this (⟨j, f.comb, f.sels⟩ :: rest) (f :: rest) rfl]

section
variable {α : Type} (o : Opq α) (Q : Option (List Cx)) (sc D : List Nat) (hp : Bool)

theorem dR_isSome (start : Option (Pos α → Bool)) (r : Rel) (X : List Rel) (hb : r.startsBlock = false) (s : Option (Pos α → Bool)) :
    ∃ g, dR o Q sc D hp start (r :: X) s = some g := by
  have h : ∃ g, dR o Q sc D hp start [r] s = some g := by
    obtain ⟨i, k, sels⟩ := r
    rw [dR, dR]
    have hf := fun ts => (lin_foldl (plug o Q start) ts fun t _ => lin_plug o Q start t).1
    have hbare : ∀ t ∈ (withScope (receives sc ⟨i, k, sels⟩) sels (dSs o Q sc D hp sels)).head?, t.1 ≠ .bare := by
      have hhead : ∀ x ∈ sels.head?, viewOf x ≠ .bare := by
        intro x hx h
        cases sels with
        | nil => simp at hx
        | cons z zs =>
          simp only [List.head?_cons, Option.mem_def, Option.some.injEq] at hx
          subst hx
          rw [bare_starts.mpr h] at hb; simp at hb
      intro t ht
      unfold withScope at ht
      rw [dSs_eq] at ht
      split at ht
      · cases sels with
        | nil => simp at ht; subst ht; simp
        | cons z zs =>
          cases hn : scopeAt (z :: zs) with
          | zero => rw [hn] at ht; simp at ht; subst ht; simp
          | succ n => rw [hn] at ht; simp at ht; subst ht; exact hhead z rfl
      · rw [List.head?_map, Option.mem_def, Option.map_eq_some_iff] at ht
        obtain ⟨x, hx, rfl⟩ := ht
        exact hhead x hx
    generalize withScope (receives sc ⟨i, k, sels⟩) sels (dSs o Q sc D hp sels) = ts at hbare
    cases ts with
    | nil => exact ⟨_, rfl⟩
    | cons t ts =>
      have h := hbare t (by simp)
      unfold enter
      simp only
      split
      · rename_i hv; exact absurd hv h
      · rename_i f rest _
        have hp' : ∃ g, plain o Q start (grow start s (f.comb.or k) (Vs o Q f.sels)) rest = some g := (lin_plain o Q start rest).1 _
        obtain ⟨g, hg⟩ := hp'
        rw [hg]; exact hf ts g
      · exact hf (t :: ts) _
  obtain ⟨g, hg⟩ := h
  rw [dR_cons, hg]
  exact (lin_dR o Q sc D hp start X).1 g

/-- **css.global.block-inline.** In `X :global.y Y` (also `X :global Y`, where `y` is empty) the elements before `Y` are
    the elements that `X` denotes, with its scope requirements, that `y` allows: `X :global.y` means `X.y`, and a bare
    `:global` after a descendant combinator adds nothing. -/
theorem block_inline (start : Option (Pos α → Bool)) (r : Rel) (X Y : List Rel) (i : Nat) (y : List Simple)
    (hb : r.startsBlock = false) (hs : y.all single = true) :
    dR o Q sc D hp start ((r :: X) ++ ⟨i, some .desc, .pc "global" none :: y⟩ :: Y) none =
      dR o Q sc D hp start Y (andS (dR o Q sc D hp start (r :: X) none) fun p => y.all fun x => allows o Q sc D hp x p) := by
  rw [dR_append]
  obtain ⟨g, hg⟩ := dR_isSome o Q sc D hp start r X hb none
  rw [hg, dR]
  congr 1
  have hrec : receives sc ⟨i, some .desc, .pc "global" none :: y⟩ = false := receives_global sc (by simp [Rel.isGlobal, selsGlobal])
  rw [hrec, withScope, dSs]
  simp only [Bool.false_eq_true, ↓reduceIte]
  have hv : viewOf (.pc "global" none) = .bare := rfl
  have hd : (some Comb.desc == some Comb.desc) = true := by decide
  unfold enter
  simp only [hv, hd, Option.isSome_some, Bool.and_self, ↓reduceIte]
  rw [foldl_plug o Q sc D hp start _ _ hs]

/-- **css.global.block-nested.** `:global.x` at the start of a nested rule, followed by `B`: the elements before `B`
    are the elements of the parent rule (`amp`: those that match its effective selector list) that `x` allows;
    without `x`, the elements of the parent rule. -/
theorem block_nested (r : Rel) (B : List Rel) (x : List Simple) (hr : r.sels = .pc "global" none :: x) (hk : r.comb = none)
    (hs : x.all single = true) :
    dR o Q sc D true none (r :: B) none =
      dR o Q sc D true none B (some fun p => amp o Q p && x.all fun y => allows o Q sc D true y p) := by
  obtain ⟨i, k, sels⟩ := r
  cases hr; cases hk
  rw [dR]
  congr 1
  have hrec : receives sc ⟨i, none, .pc "global" none :: x⟩ = false := receives_global sc (by simp [Rel.isGlobal, selsGlobal])
  rw [hrec, withScope, dSs]
  simp only [Bool.false_eq_true, ↓reduceIte]
  have hv : viewOf (.pc "global" none) = .bare := rfl
  have hd : (none == some Comb.desc) = false := by decide
  unfold enter
  simp only [hv, hd, Bool.false_and, Option.isNone_none, Bool.true_and, Bool.false_eq_true, ↓reduceIte]
  rw [foldl_plug o Q sc D true none _ _ hs]
  simp [grow, andS]

/-- **css.global.root.** A relative selector with `:root` or `:host`, or of pseudo-classes and pseudo-elements only that begins with
    a view-transition pseudo-element, does not receive
    the scope requirement, whatever the marks are: `q` is matched if it is allowed by each simple selector, also
    if it does not bear the scope. What follows it and its arguments (`:root p`, `:root:has(p)`) keep theirs
    (`dR_iff`, `scope_descendant`). -/
theorem global_root (start s : Option (Pos α → Bool)) (r : Rel) (B : List Rel) (p : Pos α) (hr : noScope r.sels = true)
    (hb : r.startsBlock = false) (hs : r.sels.all single = true) :
    receives sc r = false ∧ (fin (dR o Q sc D hp start (r :: B) s) p = true ↔
      ∃ q, Related start s r.comb q ∧ (∀ x ∈ r.sels, allows o Q sc D hp x q = true) ∧ Leads o Q sc D hp start B q p) := by
  have h : receives sc r = false := by simp [receives, hr]
  refine ⟨h, ?_⟩
  rw [dR_iff o Q sc D hp start s r B p hb hs, h]
  simp

/-- `&` denotes the elements of the parent rule. -/
theorem allows_nest : allows o Q sc D hp .nest = amp o Q := by
  funext p
  simp only [allows, viewOf]
  rw [dS] <;> first | rfl | simp

theorem amp_some (P : List Cx) (p : Pos α) : amp o (some P) p = P.any fun c => matchCx o c p := by
  rw [amp, V, rep, Simple.replNest, mS, ← mAny_any]; simp

/-- **css.nesting.scope.** A relative selector with `&` does not receive the scope requirement, whatever the marks
    are; `q` is matched by it if and only if it matches the effective selector list `P` of the parent rule, scoped
    or not, and is allowed by the other simple selectors. -/
theorem nesting_scope (P : List Cx) (start s : Option (Pos α → Bool)) (r : Rel) (B : List Rel) (p : Pos α) (hr : .nest ∈ r.sels)
    (hb : r.startsBlock = false) (hs : r.sels.all single = true) :
    receives sc r = false ∧ (fin (dR o (some P) sc D hp start (r :: B) s) p = true ↔
      ∃ q, Related start s r.comb q ∧ (P.any fun c => matchCx o c q) = true ∧
        (∀ x ∈ r.sels, x ≠ .nest → allows o (some P) sc D hp x q = true) ∧ Leads o (some P) sc D hp start B q p) := by
  have h : receives sc r = false := by
    cases h : receives sc r with
    | false => rfl
    | true =>
      simp only [receives, Rel.getsScope, Bool.and_eq_true, Bool.not_eq_true', List.any_eq_false] at h
      exact absurd rfl (h.1.2 _ hr)
  refine ⟨h, ?_⟩
  rw [dR_iff o (some P) sc D hp start s r B p hb hs, h]
  refine exists_congr fun q => ?_
  rw [← amp_some, ← allows_nest o (some P) sc D hp]
  constructor
  · rintro ⟨h1, _, h3, h4⟩; exact ⟨h1, h3 _ hr, fun x hx _ => h3 x hx, h4⟩
  · rintro ⟨h1, h2, h3, h4⟩
    refine ⟨h1, by simp, fun x hx => ?_, h4⟩
    by_cases hn : x = .nest
    · rw [hn]; exact h2
    · exact h3 x hx hn

/-- The elements of a complex selector that is not a single `:global(...)`. -/
theorem elems_eq (c : Cx) (h : loneArgs c.rels = none) (p : Pos α) :
    elems o Q D sc c p = fin (dR o Q sc D Q.isSome (startOf o Q (nestR D Q.isSome c.rels)) c.rels none) p := by
  rw [elems, h]

/-- **css.nesting.implicit.** A complex selector `r B` of a nested rule, without `&`: its first relative selector is
    matched by an element `q` that bears the scope if `r` receives the scope requirement, and that is a
    descendant (or what the combinator before `r` says) of an element `a` that matches the effective selector list
    `P` of the parent rule. -/
theorem nesting_implicit (P : List Cx) (i : Nat) (r : Rel) (B : List Rel) (p : Pos α) (hn : nestR D true (r :: B) = false)
    (hl : loneArgs (r :: B) = none) (hb : r.startsBlock = false) (hs : r.sels.all single = true) :
    elems o (some P) D sc ⟨i, r :: B⟩ p = true ↔
      ∃ q, (∃ a ∈ combCands r.comb q, (P.any fun c => matchCx o c a) = true) ∧ (receives sc r = true → q.info.bears = true) ∧
        (∀ x ∈ r.sels, allows o (some P) sc D true x q = true) ∧ Leads o (some P) sc D true (some (amp o (some P))) B q p := by
  rw [elems_eq o (some P) sc D _ hl]
  simp only [Option.isSome_some, hn, startOf, Bool.not_false, Bool.and_self, ↓reduceIte]
  rw [dR_iff o (some P) sc D true _ none r B p hb hs]
  refine exists_congr fun q => and_congr ?_ Iff.rfl
  simp [Related, amp_some]

end
end SvelteStyle.Pkg17Styling07
