/-
  Annex D.8 (SvelteStyle), work package 17-styling-08: PruneStyleSheet marks as scoped the relative
  selectors of a selector that might match an element, so that the theorems on specificity, which
  hold for every set of marks, apply to the marks of the analysis (css.scope.where,
  css.global.nested-rules, sec-applyselector, sec-prunestylesheet).
  See spec/93-annex-d-formal/08-style.md.
-/
import SvelteStyle.Pkg17Styling08Syntax
import SvelteStyle.FullPrune

namespace SvelteStyle.Pkg17Styling08

open SvelteStyle

/-! ## ApplySelector -/

theorem Marks.rels_append (a b : Marks) : (a ++ b).rels = a.rels ++ b.rels := rfl

theorem foldl_append_rels (l : List (Bool × Marks)) (acc : Marks) (i : Nat)
    (h : i ∈ acc.rels ∨ ∃ x ∈ l, i ∈ x.2.rels) :
    i ∈ (l.foldl (fun (acc : Marks) (x : Bool × Marks) => acc ++ x.2) acc).rels := by
  induction l generalizing acc with
  | nil => simpa using h
  | cons y ys ih =>
    rw [List.foldl_cons]
    apply ih
    rw [Marks.rels_append, List.mem_append]
    rcases h with h | ⟨x, hx, h⟩
    · exact Or.inl (Or.inl h)
    · rcases List.mem_cons.mp hx with rfl | hx
      · exact Or.inl (Or.inr h)
      · exact Or.inr ⟨x, hx, h⟩

/-- What ApplySelector does with a relative selector that takes part in a match
    (sec-applyselector): it is marked as scoped, unless it is an outer `:global` (step 4.a), or the
    match rests on EveryIsGlobal for it (sec-applycombinator), computed with a fuel of at least
    `N`. -/
def Taken (env : Env) (rc : RCtx) (N : Nat) (k : Marks) (r : Rel) : Prop :=
  r.id ∈ k.rels ∨ r.isOuterGlobal = true ∨ ∃ f, N ≤ f ∧ isGlobalFM env f r rc = true

/-- Every relative selector but the first has a combinator, which is not the column combinator
    (sec-style-sheet-abstract-syntax; Annex D simplification for `||`). -/
def Linked (sels : List Rel) : Prop :=
  ∀ i r, sels[i]? = some r → 0 < i → ∃ c, r.comb = some c ∧ c ≠ .column

/-- **Theorem (sec-applyselector).** When ApplySelector, backwards from an element, is true for the
    first `to` relative selectors of a complex selector, each of them is marked as scoped, except
    outer `:global`s and those that only the test EveryIsGlobal accepted. -/
theorem apply_marks (P : AParams) (env : Env) (rc : RCtx) (sels : List Rel) (hl : Linked sels)
    (N : Nat) : ∀ (to fuel : Nat) (e : TRef), to ≤ sels.length → 2 * to + N ≤ fuel →
      (applySelectorP P env fuel sels rc e .bwd 0 to).1 = true →
      ∀ i r, i < to → sels[i]? = some r →
        Taken env rc N (applySelectorP P env fuel sels rc e .bwd 0 to).2 r := by
  intro to
  induction to with
  | zero => intro _ _ _ _ _ i _ hi; omega
  | succ to ih =>
    intro fuel e hlen hf hm i r hi hr
    obtain ⟨fuel, rfl⟩ : ∃ F, fuel = F + 1 := ⟨fuel - 1, by omega⟩
    rw [applySelectorP] at hm ⊢
    simp only [Nat.le_zero, Nat.add_one_ne_zero, ↓reduceIte, Nat.add_sub_cancel] at hm ⊢
    obtain ⟨r0, hr0⟩ : ∃ r0, sels[to]? = some r0 :=
      ⟨sels[to], List.getElem?_eq_getElem (by omega)⟩
    rw [hr0] at hm ⊢
    simp only [Option.getD_some] at hm ⊢
    rcases hma : mightApplyP P env fuel r0 rc e .bwd with ⟨m1, k1⟩
    rw [hma] at hm
    cases m1 with
    | false => simp at hm
    | true =>
    simp only [↓reduceIte, Bool.true_and] at hm ⊢
    rw [hm]
    simp only [↓reduceIte]
    rcases Nat.lt_or_eq_of_le (Nat.lt_succ_iff.mp hi) with hlt | rfl
    · -- a relative selector before the last one
      have hin : Taken env rc N (applyCombinatorP P env fuel r0 sels 0 to rc e .bwd).2 r := by
        obtain ⟨c, hc, hcol⟩ := hl to r0 hr0 (by omega)
        obtain ⟨fuel, rfl⟩ : ∃ F, fuel = F + 1 := ⟨fuel - 1, by omega⟩
        have glob : everyIsGlobal env fuel sels 0 to rc = true →
            ∃ f, N ≤ f ∧ isGlobalFM env f r rc = true := by
          intro h
          refine ⟨fuel, by omega, ?_⟩
          unfold everyIsGlobal at h
          rw [List.all_eq_true] at h
          apply h
          simp only [List.drop_zero, Nat.sub_zero]
          rw [List.mem_iff_getElem?]
          exact ⟨i, by rw [List.getElem?_take_of_lt hlt]; exact hr⟩
        have anc : ∀ (cands : List TRef) (b : Bool),
            ((cands.map fun p => applySelectorP P env fuel sels rc p .bwd 0 to).any (·.1) ||
              (b && everyIsGlobal env fuel sels 0 to rc)) = true →
            Taken env rc N ((cands.map fun p => applySelectorP P env fuel sels rc p .bwd 0 to).foldl
              (fun (acc : Marks) (x : Bool × Marks) => acc ++ x.2) Marks.empty) r := by
          intro cands b h
          rw [Bool.or_eq_true, Bool.and_eq_true] at h
          rcases h with h | h
          · rw [List.any_eq_true] at h
            obtain ⟨x, hx, hx1⟩ := h
            obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hx
            rcases ih fuel p (by omega) (by omega) hx1 i r hlt hr with h | h
            · exact Or.inl (foldl_append_rels _ _ _ (Or.inr ⟨_, hx, h⟩))
            · exact Or.inr h
          · exact Or.inr (Or.inr (glob h.2))
        have sib : ∀ (sibs : List Entry) (b : Bool),
            ((sibs.map fun (s, _) => match s with
              | .comp => (to - 0 == 1 && (sels[0]?.map Rel.isGlobal).getD false, ({} : Marks))
              | .el p => applySelectorP P env fuel sels rc p .bwd 0 to).any (·.1) ||
              (b && everyIsGlobal env fuel sels 0 to rc)) = true →
            Taken env rc N ((sibs.map fun (s, _) => match s with
              | .comp => (to - 0 == 1 && (sels[0]?.map Rel.isGlobal).getD false, ({} : Marks))
              | .el p => applySelectorP P env fuel sels rc p .bwd 0 to).foldl
              (fun (acc : Marks) (x : Bool × Marks) => acc ++ x.2) Marks.empty) r := by
          intro sibs b h
          rw [Bool.or_eq_true, Bool.and_eq_true] at h
          rcases h with h | h
          · rw [List.any_eq_true] at h
            obtain ⟨x, hx, hx1⟩ := h
            obtain ⟨⟨s, d⟩, hp, rfl⟩ := List.mem_map.mp hx
            cases s with
            | comp =>
              simp only [Nat.sub_zero, Bool.and_eq_true, beq_iff_eq] at hx1
              obtain ⟨h1, h2⟩ := hx1
              have : i = 0 := by omega
              subst this
              rw [hr] at h2
              refine Or.inr (Or.inr ⟨N + 1, by omega, ?_⟩)
              rw [isGlobalFM]
              simp only [Option.map_some, Option.getD_some] at h2
              simp [h2]
            | el p =>
              rcases ih fuel p (by omega) (by omega) hx1 i r hlt hr with h | h
              · exact Or.inl (foldl_append_rels _ _ _ (Or.inr ⟨_, hx, h⟩))
              · exact Or.inr h
          · exact Or.inr (Or.inr (glob h.2))
        have hm' := hm
        rw [applyCombinatorP] at hm' ⊢
        simp only [hc] at hm' ⊢
        cases c with
        | column => exact absurd rfl hcol
        | desc => exact anc _ _ hm'
        | child => exact anc _ _ hm'
        | next => exact sib _ _ hm'
        | sub => exact sib _ _ hm'
      rcases hin with h | h
      · left
        rw [Marks.rels_append, Marks.rels_append]
        simp [h]
      · exact Or.inr h
    · -- the last relative selector: step 4.a
      rw [hr] at hr0
      cases hr0
      cases ho : r.isOuterGlobal with
      | true => exact Or.inr (Or.inl ho)
      | false =>
        left
        rw [Marks.rels_append]
        simp

/-! ## Truncate and MatchingSelectors -/

theorem zipIdx_filter_last {α : Type} (p : α × Nat → Bool) (l : List α) (n : Nat) (x : α) (j : Nat)
    (hx : (x, j) ∈ (l.zipIdx n).filter p) :
    ∃ y m, ((l.zipIdx n).filter p).getLast? = some (y, m) ∧ j ≤ m := by
  have hp : ((l.zipIdx n).filter p).Pairwise (fun a b => a.2 < b.2) := by
    apply List.Pairwise.filter
    clear hx
    induction l generalizing n with
    | nil => simp
    | cons a as ih =>
      rw [List.zipIdx_cons, List.pairwise_cons]
      refine ⟨?_, ih _⟩
      intro b hb
      have := List.le_snd_of_mem_zipIdx hb
      simp only
      omega
  generalize (l.zipIdx n).filter p = L at hx hp
  induction L generalizing x j with
  | nil => simp at hx
  | cons a as ih =>
    rw [List.pairwise_cons] at hp
    cases as with
    | nil =>
      simp only [List.mem_singleton] at hx
      subst hx
      exact ⟨x, j, rfl, Nat.le_refl _⟩
    | cons b bs =>
      rcases List.mem_cons.mp hx with rfl | hx
      · obtain ⟨y, m, h1, h2⟩ := ih b.1 b.2 (List.mem_cons_self ..) hp.2
        refine ⟨y, m, by rw [List.getLast?_cons_cons]; exact h1, ?_⟩
        have := hp.1 b (List.mem_cons_self ..)
        simp only at this
        omega
      · obtain ⟨y, m, h1, h2⟩ := ih x j hx hp.2
        exact ⟨y, m, by rw [List.getLast?_cons_cons]; exact h1, h2⟩

/-- The combinators of a complex selector: every relative selector but the first has one, and none
    is the column combinator (sec-style-sheet-abstract-syntax; Annex D simplification for `||`). -/
def combsOk : List Rel → Bool
  | [] => true
  | r :: rs => r.comb != some .column && rs.all (fun r => r.comb.isSome && r.comb != some .column)

theorem combsOk_get {l : List Rel} (h : combsOk l = true) {i : Nat} {r : Rel} (hr : l[i]? = some r) :
    r.comb ≠ some .column ∧ (0 < i → r.comb.isSome = true) := by
  cases l with
  | nil => simp at hr
  | cons x xs =>
    rw [combsOk, Bool.and_eq_true] at h
    cases i with
    | zero =>
      simp only [List.getElem?_cons_zero, Option.some.injEq] at hr
      subst hr
      refine ⟨?_, fun h => absurd h (by omega)⟩
      intro hc; rw [hc] at h; exact absurd h.1 (by decide)
    | succ i =>
      rw [List.getElem?_cons_succ] at hr
      have := List.all_eq_true.mp h.2 r (List.mem_of_getElem? hr)
      rw [Bool.and_eq_true] at this
      refine ⟨?_, fun _ => this.1⟩
      intro hc; rw [hc] at this; exact absurd this.2 (by decide)

/-- A relative selector that takes part in the match against the elements of the component and that
    is not global in any of the senses of the analysis: it does not satisfy
    IsGlobalRelativeSelector, IsGlobalLikeRelativeSelector or, with a fuel of at least `N`,
    IsGlobalForMatching; it is not an outer `:global`; and it contains no `:root`
    (sec-applyselector, sec-everyisglobal, sec-matchingselectors). -/
structure Ordinary (env : Env) (rc : RCtx) (N : Nat) (r : Rel) : Prop where
  notGlobal : r.isGlobal = false
  notLike : env.globalLike r = false
  notOuter : r.isOuterGlobal = false
  notRoot : r.sels.any (Simple.isPC "root") = false
  notFM : ∀ f, N ≤ f → isGlobalFM env f r rc = false

theorem startsBlock_false {r : Rel} (h : r.isGlobal = false) : r.startsBlock = false := by
  cases hb : r.startsBlock with
  | false => rfl
  | true => rw [startsBlock_global hb] at h; exact absurd h (by simp)

theorem truncate_spec (env : Env) (c : Cx) (hc : combsOk c.rels = true) :
    (truncate env c).length ≤ c.rels.length ∧
    (∀ i r, (truncate env c)[i]? = some r →
      r.comb ≠ some .column ∧ (0 < i → r.comb.isSome = true)) ∧
    ∀ r ∈ c.rels, r.isGlobal = false → env.globalLike r = false →
      r.sels.any (Simple.isPC "root") = false → r ∈ truncate env c := by
  unfold truncate
  simp only
  refine ⟨?_, ?_, ?_⟩
  · split
    · simp
    · rw [List.length_map, List.length_take]; omega
  · intro i r hr
    split at hr
    · simp at hr
    · rw [List.getElem?_map, Option.map_eq_some_iff] at hr
      obtain ⟨x, hx, rfl⟩ := hr
      have hx' := combsOk_get hc (List.mem_of_getElem? hx |> fun _ => by
        rw [List.getElem?_take] at hx
        split at hx
        · exact hx
        · simp at hx)
      split <;> exact hx'
  · intro r hr h1 h2 h3
    obtain ⟨j, hj⟩ := List.mem_iff_getElem?.mp hr
    have hmem : (r, j) ∈ c.rels.zipIdx.filter (fun (x : Rel × Nat) =>
        !env.globalLike x.1 && !x.1.startsBlock && !x.1.isGlobal) := by
      rw [List.mem_filter]
      exact ⟨List.mem_zipIdx_iff_getElem?.mpr hj, by simp [h1, h2, startsBlock_false h1]⟩
    obtain ⟨y, m, h4, h5⟩ := zipIdx_filter_last _ _ _ _ _ hmem
    rw [h4]
    simp only [Option.map_some]
    rw [List.mem_map]
    refine ⟨r, ?_, by simp [h3]⟩
    rw [List.mem_iff_getElem?]
    exact ⟨j, by rw [List.getElem?_take_of_lt (by omega)]; exact hj⟩

theorem isGlobalFM_comb (env : Env) (f : Nat) (r : Rel) (k : Option Comb) (rc : RCtx) :
    isGlobalFM env f ⟨r.id, k, r.sels⟩ rc = isGlobalFM env f r rc := by
  obtain ⟨i, c, sels⟩ := r
  cases f with
  | zero => rw [isGlobalFM, isGlobalFM]
  | succ f => rw [isGlobalFM, isGlobalFM]; rfl

/-- MatchingSelectors keeps every relative selector that is not global and has no `:root`, up to
    the combinator of the first one (sec-matchingselectors). -/
theorem matching_spec (env : Env) (rc : RCtx) (c : Cx) (hc : combsOk c.rels = true) :
    (matchingSelectors env rc c).length ≤ c.rels.length + 1 ∧ Linked (matchingSelectors env rc c) ∧
    ∀ r ∈ c.rels, r.isGlobal = false → env.globalLike r = false →
      r.sels.any (Simple.isPC "root") = false →
      ∃ k, (⟨r.id, k, r.sels⟩ : Rel) ∈ matchingSelectors env rc c := by
  obtain ⟨h1, h2, h3⟩ := truncate_spec env c hc
  have plain : Linked (truncate env c) := by
    intro i r hr hi
    have := h2 i r hr
    cases hcb : r.comb with
    | none => rw [hcb] at this; exact absurd (this.2 hi) (by simp)
    | some k => exact ⟨k, rfl, by rintro rfl; exact this.1 hcb⟩
  unfold matchingSelectors
  simp only
  split
  · split
    · rename_i r rs heq
      rw [heq] at h1 h2 h3
      refine ⟨by simp at h1 ⊢; omega, ?_, ?_⟩
      · intro i x hx hi
        match i with
        | 0 => omega
        | 1 =>
          simp only [List.getElem?_cons_succ, List.getElem?_cons_zero, Option.some.injEq] at hx
          subst hx
          have := (h2 0 r (by simp)).1
          cases hcb : r.comb with
          | none => exact ⟨.desc, by simp, by simp⟩
          | some k => exact ⟨k, by simp, by rintro rfl; exact this hcb⟩
        | i + 2 =>
          simp only [List.getElem?_cons_succ] at hx
          have := h2 (i + 1) x (by simpa using hx)
          cases hcb : x.comb with
          | none => rw [hcb] at this; exact absurd (this.2 (by omega)) (by simp)
          | some k => exact ⟨k, rfl, by rintro rfl; exact this.1 hcb⟩
      · intro x hx g1 g2 g3
        rcases List.mem_cons.mp (h3 x hx g1 g2 g3) with rfl | hm
        · exact ⟨_, List.mem_cons_of_mem _ (List.mem_cons_self ..)⟩
        · obtain ⟨xi, xc, xs⟩ := x
          exact ⟨xc, List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hm)⟩
    · exact ⟨by simp, by intro i r hr; simp at hr, by
        rename_i heq
        intro x hx g1 g2 g3
        have := h3 x hx g1 g2 g3
        rw [heq] at this
        simp at this⟩
  · exact ⟨by omega, plain, fun ⟨xi, xc, xs⟩ hx g1 g2 g3 => ⟨xc, h3 _ hx g1 g2 g3⟩⟩

/-- **Theorem (sec-prunestylesheet, sec-applyselector).** When ApplySelector is true for the matching
    selectors of a complex selector and an element, every ordinary relative selector of the complex
    selector is marked as scoped. -/
theorem matching_marks (P : AParams) (env : Env) (rc rc' : RCtx) (c : Cx)
    (hc : combsOk c.rels = true) (N fuel : Nat) (hf : 2 * (c.rels.length + 1) + N ≤ fuel) (e : TRef)
    (h : (applySelectorP P env fuel (matchingSelectors env rc' c) rc e .bwd 0
      (matchingSelectors env rc' c).length).1 = true)
    (r : Rel) (hr : r ∈ c.rels) (ho : Ordinary env rc N r) :
    r.id ∈ (applySelectorP P env fuel (matchingSelectors env rc' c) rc e .bwd 0
      (matchingSelectors env rc' c).length).2.rels := by
  obtain ⟨h1, h2, h3⟩ := matching_spec env rc' c hc
  obtain ⟨k, hk⟩ := h3 r hr ho.notGlobal ho.notLike ho.notRoot
  obtain ⟨i, hi⟩ := List.mem_iff_getElem?.mp hk
  have hlt : i < (matchingSelectors env rc' c).length := (List.getElem?_eq_some_iff.mp hi).1
  rcases apply_marks P env rc _ h2 N _ fuel e (Nat.le_refl _) (by omega) h i _ hlt hi with h | h | h
  · exact h
  · have h : r.isOuterGlobal = true := h
    rw [ho.notOuter] at h
    exact absurd h (by simp)
  · obtain ⟨f, hf, h⟩ := h
    rw [isGlobalFM_comb, ho.notFM f hf] at h
    exact absurd h (by simp)

theorem mapM_none {α β : Type} (g : α → Option β) (l : List α) (s : α) (hs : s ∈ l) (h : g s = none) :
    l.mapM g = none := by
  induction l with
  | nil => simp at hs
  | cons x xs ih =>
    rw [List.mapM_cons]
    rcases List.mem_cons.mp hs with rfl | hs
    · rw [h]; rfl
    · rw [ih hs]; cases g x <;> rfl

/-- A relative selector with a type, universal, class, id or attribute selector is ordinary if it is
    not global or global-like and has no `:root` (sec-everyisglobal). -/
theorem ordinary_named (env : Env) (rc : RCtx) (r : Rel) (s : Simple) (hs : s ∈ r.sels)
    (hn : s.isPseudo = false) (hne : s ≠ .nest) (h1 : r.isGlobal = false)
    (h2 : env.globalLike r = false) (h3 : r.sels.any (Simple.isPC "root") = false) :
    Ordinary env rc 1 r := by
  refine ⟨h1, h2, ?_, h3, ?_⟩
  · unfold Rel.isOuterGlobal
    split
    · rw [List.all_eq_false]; exact ⟨s, hs, by simp [hn]⟩
    · rfl
  · intro f hf
    obtain ⟨f, rfl⟩ : ∃ F, f = F + 1 := ⟨f - 1, by omega⟩
    rw [isGlobalFM, h1, h2]
    simp only [Bool.or_self, Bool.false_or]
    rw [mapM_none _ _ s hs]
    cases s <;> simp_all [Simple.isPseudo]

/-! ## The arguments of `:where(...)` -/

/-- What RelativeSelectorMightApply does with one argument `c` of `:is(...)` or `:where(...)`:
    whether it makes the pseudo-class match, and its marks (step 1.c of
    sec-relativeselectormightapply). -/
def argRes (P : AParams) (env : Env) (fuel : Nat) (rc : RCtx) (e : TRef) (c : Cx) : Bool × Marks :=
  let t := truncate env c
  if t.isEmpty then (true, ({ used := [c.id] } : Marks))
  else
    let (b, k) := applySelectorP P env fuel t rc e .bwd 0 t.length
    if b then (true, k ++ { used := [c.id] })
    else if c.rels.length > 1 then (true, k ++ { used := [c.id], rels := t.map (·.id) })
    else (false, k)

/-- **Theorem (css.scope.where, css.analysis.is-where, step 1.c of
    sec-relativeselectormightapply).** When the analysis comes to a relative selector consisting
    only of `:where(a)` for an element, it marks as scoped every ordinary relative selector of each
    argument for whose sake the `:where(...)` is treated as matching: the argument might match the
    element, or has more than one relative selector. (For every other argument that is not
    global nothing is marked as used, and the effective style sheet does not have it.) -/
theorem where_args_marked (P : AParams) (env : Env) (rc : RCtx) (e : TRef) (dir : Dir) (i : Nat)
    (comb : Option Comb) (a : List Cx) (c : Cx) (hc : c ∈ a) (hcomb : combsOk c.rels = true)
    (N fuel : Nat) (hf : 2 * c.rels.length + N ≤ fuel)
    (hu : (applySelectorP P env fuel (truncate env c) rc e .bwd 0 (truncate env c).length).1 = true ∨
      1 < c.rels.length)
    (r : Rel) (hr : r ∈ c.rels) (ho : Ordinary env rc N r) :
    r.id ∈ (mightApplyP P env (fuel + 2) ⟨i, comb, [.pc "where" (some a)]⟩ rc e dir).2.rels := by
  obtain ⟨h1, h2, h3⟩ := truncate_spec env c hcomb
  have hmem := h3 r hr ho.notGlobal ho.notLike ho.notRoot
  have hlink : Linked (truncate env c) := by
    intro i r hr hi
    have := h2 i r hr
    cases hcb : r.comb with
    | none => rw [hcb] at this; exact absurd (this.2 hi) (by simp)
    | some k => exact ⟨k, rfl, by rintro rfl; exact this.1 hcb⟩
  have key : r.id ∈ (argRes P env fuel rc e c).2.rels := by
    unfold argRes
    simp only
    have hne : (truncate env c).isEmpty = false := by
      cases h : truncate env c with
      | nil => rw [h] at hmem; simp at hmem
      | cons => rfl
    rw [hne]
    simp only [Bool.false_eq_true, ↓reduceIte]
    cases hb : (applySelectorP P env fuel (truncate env c) rc e .bwd 0 (truncate env c).length).1 with
    | true =>
      simp only [↓reduceIte]
      rw [Marks.rels_append, List.mem_append]
      left
      obtain ⟨j, hj⟩ := List.mem_iff_getElem?.mp hmem
      have hlt : j < (truncate env c).length := (List.getElem?_eq_some_iff.mp hj).1
      rcases apply_marks P env rc _ hlink N _ fuel e (Nat.le_refl _) (by omega) hb j r hlt hj with
        h | h | ⟨f, hf, h⟩
      · exact h
      · exact absurd h (by rw [ho.notOuter]; simp)
      · exact absurd h (by rw [ho.notFM f hf]; simp)
    | false =>
      have hlen : c.rels.length > 1 := by
        rcases hu with hu | hu
        · rw [hb] at hu; exact absurd hu (by simp)
        · exact hu
      simp only [Bool.false_eq_true, ↓reduceIte, hlen]
      rw [Marks.rels_append, List.mem_append]
      exact Or.inr (List.mem_map_of_mem hmem)
  rw [mightApplyP, simplesApplyP.eq_def]
  have := foldl_append_rels (a.map (argRes P env fuel rc e)) Marks.empty r.id
    (Or.inr ⟨_, List.mem_map_of_mem hc, key⟩)
  change r.id ∈ (if (a.map (argRes P env fuel rc e)).any (·.1) = true then
      ((simplesApplyP P env fuel ⟨i, comb, [.pc "where" (some a)]⟩ rc e dir []).1,
        (a.map (argRes P env fuel rc e)).foldl
          (fun (acc : Marks) (x : Bool × Marks) => acc ++ x.2) Marks.empty ++
        (simplesApplyP P env fuel ⟨i, comb, [.pc "where" (some a)]⟩ rc e dir []).2)
    else (false, (a.map (argRes P env fuel rc e)).foldl
      (fun (acc : Marks) (x : Bool × Marks) => acc ++ x.2) Marks.empty)).2.rels
  split
  · rw [Marks.rels_append, List.mem_append]; exact Or.inl this
  · exact this

/-! ## Rules at any depth -/

/-- `RuleAt rc items rc' sel block`: the items, in the block of a rule with the rule context `rc`,
    have at some depth, also inside at-rules other than keyframes, the rule with the selector list
    `sel` and the block `block`, whose ancestor rules have the rule context `rc'`; none of the
    rules between is a global block rule (sec-prunestylesheet). -/
inductive RuleAt : RCtx → List Item → RCtx → List Cx → List Item → Prop
  | here {rc items sel block} : (sel, block) ∈ rulesIn items → RuleAt rc items rc sel block
  | nested {rc items sel block rc' sel' block'} : (sel, block) ∈ rulesIn items →
      isGlobalBlockRule sel = false → RuleAt (sel :: rc) block rc' sel' block' →
      RuleAt rc items rc' sel' block'

theorem foldl_mono {β : Type} (g : Marks → List Nat) (f : Marks → β → Marks) (z : Nat)
    (hf : ∀ acc y, z ∈ g acc → z ∈ g (f acc y)) :
    ∀ (l : List β) (acc : Marks), z ∈ g acc → z ∈ g (l.foldl f acc) := by
  intro l
  induction l with
  | nil => intro acc hz; exact hz
  | cons y ys ih => intro acc hz; exact ih _ (hf acc y hz)

theorem foldl_of {β : Type} (g : Marks → List Nat) (f : Marks → β → Marks) (z : Nat)
    (hf : ∀ acc y, z ∈ g acc → z ∈ g (f acc y)) (y : β) (hy : ∀ acc, z ∈ g (f acc y)) :
    ∀ (l : List β), y ∈ l → ∀ acc, z ∈ g (l.foldl f acc) := by
  intro l
  induction l with
  | nil => intro h; simp at h
  | cons x xs ih =>
    intro h acc
    rcases List.mem_cons.mp h with rfl | h
    · exact foldl_mono g f z hf xs _ (hy acc)
    · exact ih h _

/-- PruneStyleSheet collects the marks of ApplySelector for each complex selector of a rule and each
    element, and marks the complex selector as used if ApplySelector is true (step 2.a.iv of
    sec-prunestylesheet). -/
theorem prune_here (P : AParams) (env : Env) (fuel : Nat) (els : List TRef) (rc : RCtx)
    (sel : List Cx) (block : List Item) (c : Cx) (hc : c ∈ sel) (e : TRef) (he : e ∈ els)
    (items : List Item) (h : (sel, block) ∈ rulesIn items) :
    let A := applySelectorP P env fuel (matchingSelectors env (sel :: rc) c) (sel :: rc) e .bwd 0
      (matchingSelectors env (sel :: rc) c).length
    (∀ i ∈ A.2.rels, i ∈ (pruneItemsP P env fuel els rc items).rels) ∧
    (A.1 = true → c.id ∈ (pruneItemsP P env fuel els rc items).used) := by
  intro A
  match items with
  | [] => rw [rulesIn] at h; exact absurd h (by simp)
  | .rule sel' block' :: is =>
    rw [rulesIn, List.mem_cons] at h
    rw [pruneItemsP]
    rcases h with h | h
    · cases h
      constructor
      · intro i hi
        rw [Marks.rels_append, Marks.rels_append, List.mem_append, List.mem_append]
        left; left
        refine foldl_of Marks.rels _ i ?_ c ?_ sel hc _
        · intro acc c' hz
          apply foldl_mono Marks.rels
          · intro acc' y hz'
            simp only [Marks.rels_append, List.mem_append]
            exact Or.inl (Or.inl hz')
          · rw [Marks.rels_append, List.mem_append]; exact Or.inl hz
        · intro acc
          refine foldl_of Marks.rels _ i ?_ e ?_ els he _
          · intro acc' y hz'
            simp only [Marks.rels_append, List.mem_append]
            exact Or.inl (Or.inl hz')
          · intro acc'
            simp only [Marks.rels_append, List.mem_append]
            exact Or.inl (Or.inr hi)
      · intro hA
        rw [Marks.used_append, Marks.used_append, List.mem_append, List.mem_append]
        left; left
        refine foldl_of Marks.used _ c.id ?_ c ?_ sel hc _
        · intro acc c' hz
          apply foldl_mono Marks.used
          · intro acc' y hz'
            simp only [Marks.used_append, List.mem_append]
            exact Or.inl (Or.inl hz')
          · rw [Marks.used_append, List.mem_append]; exact Or.inl hz
        · intro acc
          refine foldl_of Marks.used _ c.id ?_ e ?_ els he _
          · intro acc' y hz'
            simp only [Marks.used_append, List.mem_append]
            exact Or.inl (Or.inl hz')
          · intro acc'
            simp only [Marks.used_append, List.mem_append]
            right
            have hA' := hA
            simp only [A] at hA'
            simp [hA']
    · have ih := prune_here P env fuel els rc sel block c hc e he is h
      exact ⟨fun i hi => List.mem_append_right _ (ih.1 i hi),
        fun hA => List.mem_append_right _ (ih.2 hA)⟩
  | .at n p (some b) :: is =>
    rw [rulesIn, List.mem_append] at h
    rw [pruneItemsP]
    rcases h with h | h
    · split at h
      · exact absurd h (by simp)
      · have ih := prune_here P env fuel els rc sel block c hc e he b h
        exact ⟨fun i hi => List.mem_append_left _ (ih.1 i hi),
          fun hA => List.mem_append_left _ (ih.2 hA)⟩
    · have ih := prune_here P env fuel els rc sel block c hc e he is h
      exact ⟨fun i hi => List.mem_append_right _ (ih.1 i hi),
        fun hA => List.mem_append_right _ (ih.2 hA)⟩
  | .at n p none :: is =>
    rw [rulesIn] at h
    · rw [pruneItemsP]
      · exact prune_here P env fuel els rc sel block c hc e he is h
      all_goals simp
    all_goals simp
  | .decl p v :: is =>
    rw [rulesIn] at h
    · rw [pruneItemsP]
      · exact prune_here P env fuel els rc sel block c hc e he is h
      all_goals simp
    all_goals simp

theorem prune_nested (P : AParams) (env : Env) (fuel : Nat) (els : List TRef) (rc : RCtx)
    (sel : List Cx) (block : List Item) (hg : isGlobalBlockRule sel = false) (items : List Item)
    (h : (sel, block) ∈ rulesIn items) :
    (∀ i ∈ (pruneItemsP P env fuel els (sel :: rc) block).rels,
      i ∈ (pruneItemsP P env fuel els rc items).rels) ∧
    (∀ i ∈ (pruneItemsP P env fuel els (sel :: rc) block).used,
      i ∈ (pruneItemsP P env fuel els rc items).used) := by
  match items with
  | [] => rw [rulesIn] at h; exact absurd h (by simp)
  | .rule sel' block' :: is =>
    rw [rulesIn, List.mem_cons] at h
    rw [pruneItemsP]
    rcases h with h | h
    · cases h
      rw [hg]
      exact ⟨fun i hi => List.mem_append_left _ (List.mem_append_right _ hi),
        fun i hi => List.mem_append_left _ (List.mem_append_right _ hi)⟩
    · have ih := prune_nested P env fuel els rc sel block hg is h
      exact ⟨fun i hi => List.mem_append_right _ (ih.1 i hi),
        fun i hi => List.mem_append_right _ (ih.2 i hi)⟩
  | .at n p (some b) :: is =>
    rw [rulesIn, List.mem_append] at h
    rw [pruneItemsP]
    rcases h with h | h
    · split at h
      · exact absurd h (by simp)
      · have ih := prune_nested P env fuel els rc sel block hg b h
        exact ⟨fun i hi => List.mem_append_left _ (ih.1 i hi),
          fun i hi => List.mem_append_left _ (ih.2 i hi)⟩
    · have ih := prune_nested P env fuel els rc sel block hg is h
      exact ⟨fun i hi => List.mem_append_right _ (ih.1 i hi),
        fun i hi => List.mem_append_right _ (ih.2 i hi)⟩
  | .at n p none :: is =>
    rw [rulesIn] at h
    · rw [pruneItemsP]
      · exact prune_nested P env fuel els rc sel block hg is h
      all_goals simp
    all_goals simp
  | .decl p v :: is =>
    rw [rulesIn] at h
    · rw [pruneItemsP]
      · exact prune_nested P env fuel els rc sel block hg is h
      all_goals simp
    all_goals simp

/-- The marks of a rule at any depth are marks of the style sheet (sec-prunestylesheet). -/
theorem prune_at (P : AParams) (env : Env) (fuel : Nat) (els : List TRef) {rc rc' : RCtx}
    {items : List Item} {sel : List Cx} {block : List Item} (h : RuleAt rc items rc' sel block)
    (c : Cx) (hc : c ∈ sel) (e : TRef) (he : e ∈ els) :
    let A := applySelectorP P env fuel (matchingSelectors env (sel :: rc') c) (sel :: rc') e .bwd 0
      (matchingSelectors env (sel :: rc') c).length
    (∀ i ∈ A.2.rels, i ∈ (pruneItemsP P env fuel els rc items).rels) ∧
    (A.1 = true → c.id ∈ (pruneItemsP P env fuel els rc items).used) := by
  induction h with
  | here h => exact prune_here P env fuel els _ _ _ c hc e he _ h
  | @nested rc items sel block _ _ _ h hg _ ih =>
    have h1 := ih hc
    have h2 := prune_nested P env fuel els rc sel block hg items h
    exact ⟨fun i hi => h2.1 i (h1.1 i hi), fun hA => h2.2 _ (h1.2 hA)⟩

/-! ## The requirements, for the marks of PruneStyleSheet -/

/-- An ordinary relative selector that is marked as scoped, has no `&`, is not a single `:is(...)` or
    `:where(...)` and does not begin a compound of pseudo-classes with `:host` receives the scope
    requirement (step 2.c of sec-scopecomplexselector). -/
def plainRel (r : Rel) : Bool :=
  !(match r.sels with
    | [.pc "is" (some _)] | [.pc "where" (some _)] => true
    | _ => false) &&
  !r.sels.any (fun s => match s with | .nest => true | _ => false) && !rootHostOnly r.sels

theorem plainRel_needs {sc : List Nat} {r : Rel} (hg : r.isGlobal = false) (hp : plainRel r = true)
    (hm : r.id ∈ sc) : needsScopeFix sc r = true := by
  simp only [plainRel, Bool.and_eq_true] at hp
  simp only [needsScopeFix, Rel.getsScope, Bool.and_eq_true, hg, List.contains_iff_mem]
  exact ⟨⟨⟨⟨rfl, hm⟩, hp.1.1⟩, hp.1.2⟩, hp.2⟩

/-- MatchingSelectors of a complex selector with one relative selector ends with that relative
    selector, up to its combinator (sec-matchingselectors). -/
theorem matching_lone (env : Env) (rc : RCtx) (ci : Nat) (r : Rel) (h1 : r.isGlobal = false)
    (h2 : env.globalLike r = false) (h3 : r.sels.any (Simple.isPC "root") = false) :
    ∃ L k, matchingSelectors env rc ⟨ci, [r]⟩ = L ++ [⟨r.id, k, r.sels⟩] := by
  have ht : truncate env ⟨ci, [r]⟩ = [r] := by
    simp [truncate, List.zipIdx_cons, h1, h2, startsBlock_false h1]
    intro x hx hr
    exact absurd hr (by simpa using List.any_eq_false.mp h3 x hx)
  obtain ⟨i, c, sels⟩ := r
  unfold matchingSelectors
  simp only [ht]
  split
  · exact ⟨[nestRel], _, rfl⟩
  · exact ⟨[], _, rfl⟩

/-- ApplySelector keeps the marks of RelativeSelectorMightApply for the last relative selector,
    whether or not the selector matches (step 4 of sec-applyselector). -/
theorem apply_last (P : AParams) (env : Env) (fuel : Nat) (L : List Rel) (r : Rel) (rc : RCtx)
    (e : TRef) (i : Nat) (h : i ∈ (mightApplyP P env fuel r rc e .bwd).2.rels) :
    i ∈ (applySelectorP P env (fuel + 1) (L ++ [r]) rc e .bwd 0 (L ++ [r]).length).2.rels := by
  rw [applySelectorP]
  have hlen : (L ++ [r]).length = L.length + 1 := by simp
  have hget : (L ++ [r])[L.length + 1 - 1]? = some r := by simp
  simp only [hlen, Nat.le_zero, Nat.add_one_ne_zero, ↓reduceIte, hget, Option.getD_some,
    Marks.rels_append, List.mem_append]
  exact Or.inl (Or.inl h)

/-- **Theorem (css.scope.where), for the marks of the analysis.** Let a rule at any depth of a style
    sheet, not in a global block rule, have a complex selector that consists only of `:where(a)`.
    Let `c` be an argument for whose sake the analysis treats the `:where(...)` as matching some
    element of the template (it might match the element, or has more than one relative selector).
    Then every ordinary relative selector of `c` receives the scope requirement in the effective
    selector, as `.S` or `:where(.S)`. -/
theorem where_args_scoped (P : AParams) (sheet : List Item) (t : List Node) (fuel : Nat) (sx : Bool)
    {rc : RCtx} {sel : List Cx} {block : List Item} (hat : RuleAt [] sheet rc sel block)
    (ci j : Nat) (comb : Option Comb) (a : List Cx)
    (hc : ⟨ci, [⟨j, comb, [.pc "where" (some a)]⟩]⟩ ∈ sel)
    (hj : (envOf sheet sx).globalLike ⟨j, comb, [.pc "where" (some a)]⟩ = false)
    (e : TRef) (he : e ∈ elements t) (c : Cx) (hca : c ∈ a) (hcomb : combsOk c.rels = true)
    (N : Nat) (hf : 2 * c.rels.length + N ≤ fuel)
    (hu : (applySelectorP P (envOf sheet sx) fuel (truncate (envOf sheet sx) c) (sel :: rc) e .bwd 0
        (truncate (envOf sheet sx) c).length).1 = true ∨ 1 < c.rels.length)
    (r : Rel) (hr : r ∈ c.rels) (ho : Ordinary (envOf sheet sx) (sel :: rc) N r)
    (hp : plainRel r = true) (hasParent b : Bool) :
    ∃ r' ∈ (scopeCxFix (pruneP P sheet t (fuel + 3) sx).rels hasParent b c).rels,
      r'.id = r.id ∧ r'.comb = r.comb ∧ ∃ m, scopeMod m ∈ r'.sels := by
  apply scope_receives _ _ _ c r hr
  apply plainRel_needs ho.notGlobal hp
  apply (prune_at P (envOf sheet sx) (fuel + 3) (elements t) hat _ hc e he).1
  obtain ⟨L, k, hL⟩ := matching_lone (envOf sheet sx) (sel :: rc) ci
    ⟨j, comb, [.pc "where" (some a)]⟩ (by simp [Rel.isGlobal, selsGlobal]) hj
    (by simp [Simple.isPC])
  rw [hL]
  exact apply_last P _ (fuel + 2) L _ _ e _
    (where_args_marked P _ _ e .bwd j k a c hca hcomb N fuel hf hu r hr ho)

/-! ## Rules nested in rules with a global selector list -/

/-- `GlobalAt env m Q rc items Q' rc' sel block`: the items, in the block of a rule with the effective
    selector list `Q` and the rule context `rc`, have at some depth, also inside at-rules other than
    keyframes, the rule with the selector list `sel` and the block `block`; every rule between
    has a global selector list (no local selectors), is not a global block rule and is used; `Q'` and
    `rc'` are the effective selector list of the parent rule and the rule context of the ancestor
    rules (css.global.nested-rules, sec-effective-style-sheet). -/
inductive GlobalAt (env : Env) (m : Marks) : Option (List Cx) → RCtx → List Item →
    Option (List Cx) → RCtx → List Cx → List Item → Prop
  | here {Q rc items sel block} : (sel, block) ∈ rulesIn items →
      GlobalAt env m Q rc items Q rc sel block
  | nested {Q rc items sel block Q' rc' sel' block'} : (sel, block) ∈ rulesIn items →
      hasLocal env sel = false → isGlobalBlockRule sel = false →
      (usedOf m.used sel).isEmpty = false →
      GlobalAt env m (some ((usedOf m.used sel).map (effCx Q (unusedArgs m.used sel) m.rels false)))
        (sel :: rc) block Q' rc' sel' block' →
      GlobalAt env m Q rc items Q' rc' sel' block'

theorem GlobalAt.ruleAt {env : Env} {m : Marks} {Q Q' : Option (List Cx)} {rc rc' : RCtx}
    {items block : List Item} {sel : List Cx} (h : GlobalAt env m Q rc items Q' rc' sel block) :
    RuleAt rc items rc' sel block := by
  induction h with
  | here h => exact .here h
  | nested h _ hg _ _ ih => exact .nested h hg ih

theorem lone_not_block {sel : List Cx} (h : isGlobalBlockRule sel = false) :
    isLoneGlobal sel = false := by
  cases hl : isLoneGlobal sel with
  | false => rfl
  | true =>
    obtain ⟨_, _, _, rfl⟩ := lone_head hl
    exact absurd h (by simp [isGlobalBlockRule, Rel.startsBlock, Simple.isBareGlobal])

/-- The effective rules of the block of a rule with a global selector list are in the effective style
    sheet, with the state false (sec-effective-style-sheet). -/
theorem sub_effItemsU (env : Env) (m : Marks) (Q : Option (List Cx)) (sel : List Cx)
    (bl : List Item) (hu : (usedOf m.used sel).isEmpty = false) (hloc : hasLocal env sel = false)
    (hg : isGlobalBlockRule sel = false) (x : FlatRule)
    (hx : x ∈ effItemsU env m (some ((usedOf m.used sel).map
      (effCx Q (unusedArgs m.used sel) m.rels false))) false false bl)
    (items : List Item) (h : (sel, bl) ∈ rulesIn items) :
    x ∈ effItemsU env m Q false false items := by
  match items with
  | [] => rw [rulesIn] at h; exact absurd h (by simp)
  | .rule sel' block :: is =>
    rw [rulesIn, List.mem_cons] at h
    rw [effItemsU]
    simp only [Bool.false_eq_true, ↓reduceIte]
    rcases h with h | h
    · cases h
      simp only [hu, lone_not_block hg, hloc, hg, Bool.false_eq_true, ↓reduceIte, Bool.or_false]
      exact List.mem_append_left _ (List.mem_cons_of_mem _ hx)
    · have := sub_effItemsU env m Q sel bl hu hloc hg x hx is h
      split
      · exact this
      · split
        · exact List.mem_append_right _ this
        · exact List.mem_append_right _ this
  | .at n p (some bk) :: is =>
    rw [rulesIn, List.mem_append] at h
    rw [effItemsU, List.mem_append]
    rcases h with h | h
    · left
      split at h
      · exact absurd h (by simp)
      · rename_i hk
        rw [ite_eq_right hk]
        exact sub_effItemsU env m Q sel bl hu hloc hg x hx bk h
    · exact Or.inr (sub_effItemsU env m Q sel bl hu hloc hg x hx is h)
  | .at n p none :: is =>
    rw [rulesIn] at h
    · rw [effItemsU]
      · exact sub_effItemsU env m Q sel bl hu hloc hg x hx is h
      all_goals simp
    all_goals simp
  | .decl p v :: is =>
    rw [rulesIn] at h
    · rw [effItemsU]
      · exact sub_effItemsU env m Q sel bl hu hloc hg x hx is h
      all_goals simp
    all_goals simp

theorem GlobalAt.effective {env : Env} {m : Marks} {Q Q' : Option (List Cx)} {rc rc' : RCtx}
    {items block : List Item} {sel : List Cx} (h : GlobalAt env m Q rc items Q' rc' sel block)
    (hu : (usedOf m.used sel).isEmpty = false) (hl : isLoneGlobal sel = false) :
    ⟨(usedOf m.used sel).map (effCx Q' (unusedArgs m.used sel) m.rels false), propsOf block⟩ ∈
      effItemsU env m Q false false items := by
  induction h with
  | here h => exact mem_effItemsU env m _ false _ _ hu hl _ h
  | nested h h1 h2 h3 _ ih => exact sub_effItemsU env m _ _ _ h3 h1 h2 _ (ih hu hl) _ h

theorem wf_rulesIn (used : List Nat) (sel : List Cx) (bl : List Item) (items : List Item)
    (hwf : wfItems used items = true) (h : (sel, bl) ∈ rulesIn items) :
    (∀ c ∈ sel, wfCx (unusedArgs used sel) c = true ∧ headOk c = true) ∧ wfItems used bl = true := by
  match items with
  | [] => rw [rulesIn] at h; exact absurd h (by simp)
  | .rule sel' block :: is =>
    rw [rulesIn, List.mem_cons] at h
    rw [wfItems, Bool.and_eq_true, Bool.and_eq_true] at hwf
    rcases h with h | h
    · cases h
      refine ⟨fun c hc => ?_, hwf.1.2⟩
      have := List.all_eq_true.mp hwf.1.1 c hc
      simp only [Bool.and_eq_true] at this
      exact ⟨this.1.2, this.2⟩
    · exact wf_rulesIn used sel bl is hwf.2 h
  | .at n p (some bk) :: is =>
    rw [rulesIn, List.mem_append] at h
    rw [wfItems, Bool.and_eq_true] at hwf
    rcases h with h | h
    · split at h
      · exact absurd h (by simp)
      · exact wf_rulesIn used sel bl bk hwf.1 h
    · exact wf_rulesIn used sel bl is hwf.2 h
  | .at n p none :: is =>
    rw [rulesIn] at h
    · rw [wfItems] at hwf
      · exact wf_rulesIn used sel bl is hwf h
      all_goals simp
    all_goals simp
  | .decl p v :: is =>
    rw [rulesIn] at h
    · rw [wfItems] at hwf
      · exact wf_rulesIn used sel bl is hwf h
      all_goals simp
    all_goals simp

theorem GlobalAt.wf {env : Env} {m : Marks} {Q Q' : Option (List Cx)} {rc rc' : RCtx}
    {items block : List Item} {sel : List Cx} (h : GlobalAt env m Q rc items Q' rc' sel block)
    (hwf : wfItems m.used items = true) :
    ∀ c ∈ sel, wfCx (unusedArgs m.used sel) c = true ∧ headOk c = true := by
  induction h with
  | here h => exact (wf_rulesIn _ _ _ _ hwf h).1
  | nested h _ _ _ _ ih => exact ih (wf_rulesIn _ _ _ _ hwf h).2

/-- **Theorem (css.global.nested-rules, css.scope.specificity), for whole style sheets and the marks
    of the analysis.** Let a style sheet without early errors have, at any depth and also inside
    `@media` and the like, a rule whose ancestor rules all have global selector lists and are not
    global block rules (`:global(.x) { p { ... } }`), and let the analysis find that its complex
    selector `c` might match an element of the template. Then `c` is used and its effective selector is
    in the effective style sheet; every ordinary relative selector `r` of it receives the scope
    requirement; and if there is one, and no relative selector of `c` is a compound of
    pseudo-classes that begins with `:root` or `:host`, the effective selector has the specificity
    of CSS nesting plus (0,1,0). -/
theorem global_nested_scoped (P : AParams) (sheet : List Item) (t : List Node) (fuel : Nat)
    (hsyn : synItems sheet = true) (herr : sheetErrors sheet = [])
    {Q : Option (List Cx)} {rc : RCtx} {sel : List Cx} {block : List Item}
    (hat : GlobalAt (envOf sheet) (pruneP P sheet t fuel) none [] sheet Q rc sel block)
    (hlone : isLoneGlobal sel = false) (c : Cx) (hc : c ∈ sel) (hcomb : combsOk c.rels = true)
    (e : TRef) (he : e ∈ elements t) (N : Nat) (hf : 2 * (c.rels.length + 1) + N ≤ fuel)
    (happ : (applySelectorP P (envOf sheet) fuel (matchingSelectors (envOf sheet) (sel :: rc) c)
      (sel :: rc) e .bwd 0 (matchingSelectors (envOf sheet) (sel :: rc) c).length).1 = true) :
    let m := pruneP P sheet t fuel
    let D := unusedArgs m.used sel
    (∃ R ∈ effectiveU sheet m, R.props = propsOf block ∧ effCx Q D m.rels false c ∈ R.sel) ∧
    (∀ r ∈ c.rels, Ordinary (envOf sheet) (sel :: rc) N r → plainRel r = true →
      needsScopeFix m.rels r = true ∧
      ((∀ x ∈ c.rels, rootHostOnly x.sels = false) →
        effSpc (effCx Q D m.rels false c) =
          (written (Q.map (sList .zero [])) D c).add ⟨0, 1, 0⟩)) := by
  intro m D
  have hp := prune_at P (envOf sheet) fuel (elements t) hat.ruleAt c hc e he
  have hused : c ∈ usedOf m.used sel :=
    List.mem_filter.mpr ⟨hc, by rw [List.contains_iff_mem]; exact hp.2 happ⟩
  have hne : (usedOf m.used sel).isEmpty = false := by
    cases h : usedOf m.used sel with
    | nil => rw [h] at hused; simp at hused
    | cons => rfl
  refine ⟨⟨_, hat.effective hne hlone, rfl, List.mem_map_of_mem hused⟩, ?_⟩
  intro r hr ho hplain
  have hm : r.id ∈ m.rels := hp.1 _ (matching_marks P _ _ _ c hcomb N fuel hf e happ r hr ho)
  have hn := plainRel_needs ho.notGlobal hplain hm
  refine ⟨hn, fun hroot => ?_⟩
  have hw := hat.wf (wf_of_sheetErrors m.used sheet hsyn herr) c hc
  apply scope_specificity Q D m.rels c hw.1 (fun _ => hw.2)
  unfold scopedAsClass
  simp only [needsScopeFix, Bool.and_eq_true] at hn
  cases hfind : c.rels.find? (Rel.getsScope m.rels) with
  | none => exact absurd hn.1 (by simpa using List.find?_eq_none.mp hfind r hr)
  | some x => simp only [hroot x (List.mem_of_find?_eq_some hfind)]; rfl

end SvelteStyle.Pkg17Styling08
