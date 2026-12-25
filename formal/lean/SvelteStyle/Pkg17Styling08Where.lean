/-
  Annex D.8 (SvelteStyle), work package 17-styling-08: a relative selector consisting only of
  `:where(...)` (css.scope.where): where the scope requirement goes, what the effective selector
  matches, and its specificity.
  See spec/93-annex-d-formal/08-style.md.
-/
import SvelteStyle.Pkg17Styling08Scope

namespace SvelteStyle.Pkg17Styling08

open SvelteStyle

/-- `extra` comes from relative selectors of `l` that begin with a bare `:global`: the only simple
    selectors that ScopeComplexSelector appends to a preceding compound selector (step 2.a.iii of
    sec-scopecomplexselector). -/
def FromGlobal (l : List Rel) (extra : List Simple) : Prop :=
  ∀ s ∈ extra, ∃ r ∈ l, r.startsBlock = true ∧ s ∈ r.sels

theorem scopeGlobalRel_keep (hp : Bool) (r x : Rel) (acc : List Rel) :
    ∃ L extra, scopeGlobalRel hp r (x :: acc) = L ++ ⟨x.id, x.comb, x.sels ++ extra⟩ :: acc ∧
      FromGlobal [r] extra := by
  obtain ⟨i, comb, sels⟩ := r
  obtain ⟨xi, xc, xs⟩ := x
  have triv : ∀ L, ∃ L' extra, L ++ (⟨xi, xc, xs⟩ : Rel) :: acc =
      L' ++ ⟨xi, xc, xs ++ extra⟩ :: acc ∧ FromGlobal [⟨i, comb, sels⟩] extra :=
    fun L => ⟨L, [], by simp, by intro s hs; simp at hs⟩
  unfold scopeGlobalRel
  split
  · split
    · exact triv []
    · exact triv _
  · exact triv [_]
  · rename_i others heq
    simp only at heq
    subst heq
    split
    · refine ⟨[], others, rfl, ?_⟩
      intro s hs
      exact ⟨_, List.mem_singleton.mpr rfl, rfl, by simp [hs]⟩
    · split
      · exact triv [_]
      · split
        · exact triv []
        · exact triv [_]
  · exact triv [_]

theorem scopeRelsFix_keep (sc : List Nat) (hp b st : Bool) (l : List Rel) (x : Rel)
    (acc : List Rel) :
    ∃ L extra, scopeRelsFix sc hp b st l (x :: acc) =
      L ++ ⟨x.id, x.comb, x.sels ++ extra⟩ :: acc ∧ FromGlobal l extra := by
  have key : ∀ (l : List Rel) (b : Bool) (L : List Rel) (x : Rel),
      ∃ L' extra, scopeRelsFix sc hp b st l (L ++ x :: acc) =
        L' ++ ⟨x.id, x.comb, x.sels ++ extra⟩ :: acc ∧ FromGlobal l extra := by
    intro l
    induction l with
    | nil =>
      intro b L x
      rw [scopeRelsFix]
      obtain ⟨xi, xc, xs⟩ := x
      exact ⟨L, [], by simp, by intro s hs; simp at hs⟩
    | cons r rs ih =>
      intro b L x
      obtain ⟨i, comb, sels⟩ := r
      have mono : ∀ extra, FromGlobal rs extra → FromGlobal (⟨i, comb, sels⟩ :: rs) extra :=
        fun extra h s hs => by
          obtain ⟨r, hr, h1, h2⟩ := h s hs
          exact ⟨r, List.mem_cons_of_mem _ hr, h1, h2⟩
      rw [scopeRelsFix]
      split
      · cases L with
        | nil =>
          obtain ⟨L1, e1, h1, h2⟩ := scopeGlobalRel_keep hp ⟨i, comb, sels⟩ x acc
          rw [List.nil_append, h1]
          obtain ⟨L2, e2, h3, h4⟩ := ih b L1 ⟨x.id, x.comb, x.sels ++ e1⟩
          refine ⟨L2, e1 ++ e2, by rw [h3]; simp, ?_⟩
          intro s hs
          rcases List.mem_append.mp hs with hs | hs
          · obtain ⟨r, hr, h5, h6⟩ := h2 s hs
            rw [List.mem_singleton] at hr
            exact ⟨r, by rw [hr]; exact List.mem_cons_self .., h5, h6⟩
          · exact mono _ h4 s hs
        | cons y ys =>
          obtain ⟨L1, e1, h1, _⟩ := scopeGlobalRel_keep hp ⟨i, comb, sels⟩ y (ys ++ x :: acc)
          rw [List.cons_append, h1]
          obtain ⟨L2, e2, h3, h4⟩ := ih b (L1 ++ ⟨y.id, y.comb, y.sels ++ e1⟩ :: ys) x
          refine ⟨L2, e2, ?_, mono _ h4⟩
          rw [← h3]; simp
      · split
        · obtain ⟨L2, e2, h3, h4⟩ := ih true (⟨i, comb, unwrapGlobals (addScope (scopeMod b)
            (scopeSimplesFix sc hp st sels))⟩ :: L) x
          exact ⟨L2, e2, h3, mono _ h4⟩
        · obtain ⟨L2, e2, h3, h4⟩ := ih b (⟨i, comb, unwrapGlobals
            (scopeSimplesFix sc hp st sels)⟩ :: L) x
          exact ⟨L2, e2, h3, mono _ h4⟩
  exact key l b [] x

/-- **Theorem (css.scope.where).** In every complex selector, a relative selector that consists
    only of `:where(...)` stays that `:where(...)`, without a scope requirement beside it: its
    arguments are replaced by their effective selectors. (Only the simple selectors after a bare
    `:global` that follows, as in `:where(p) :global.x`, are appended to it; they are unchanged
    parts of the selector as written.) -/
theorem scope_where_shape (sc : List Nat) (hp b : Bool) (ci j : Nat) (pre post : List Rel)
    (comb : Option Comb) (a : List Cx) :
    ∃ L R extra, (scopeCxFix sc hp b ⟨ci, pre ++ ⟨j, comb, [.pc "where" (some a)]⟩ :: post⟩).rels =
        L ++ ⟨j, comb, .pc "where" (some (scopeListFix sc hp
          (bumpedAfter sc b (pre ++ ⟨j, comb, [.pc "where" (some a)]⟩ :: post)) a)) :: extra⟩ :: R ∧
      FromGlobal post extra := by
  rw [scopeCxFix_rels]
  simp only
  generalize bumpedAfter sc b (pre ++ ⟨j, comb, [.pc "where" (some a)]⟩ :: post) = st
  rw [scopeRelsFix_append, scopeRelsFix]
  have hg : selsGlobal [.pc "where" (some a)] = false := by simp [selsGlobal]
  have hs : Rel.getsScope sc ⟨j, comb, [.pc "where" (some a)]⟩ = false := by simp [Rel.getsScope]
  simp only [hg, hs, Bool.false_eq_true, ↓reduceIte]
  obtain ⟨L, extra, h1, h2⟩ := scopeRelsFix_keep sc hp (bumpedAfter sc b pre) st post
    ⟨j, comb, unwrapGlobals (scopeSimplesFix sc hp st [.pc "where" (some a)])⟩
    (scopeRelsFix sc hp b st pre [])
  refine ⟨(scopeRelsFix sc hp b st pre []).reverse, L.reverse, extra, ?_, h2⟩
  rw [h1]
  simp [scopeSimplesFix, scopeSimpleFix_logical, unwrapGlobals]

theorem mem_unwrap (b : Bool) (l : List Simple) (h : scopeMod b ∈ l) :
    scopeMod b ∈ unwrapGlobals l := by
  unfold unwrapGlobals
  rw [List.mem_flatMap]
  refine ⟨_, h, ?_⟩
  cases b <;> simp [scopeMod]

/-- **Theorem (css.scope.where, css.scope.specificity-is).** Every relative selector that needs the
    scope requirement (`needsScopeFix`: marked as scoped, not global, not a single `:is(...)` or
    `:where(...)`, without `&`, and not a `:root` or `:host` compound) has it in its effective
    selector, as `.S` or as `:where(.S)`. With `scope_where_shape` this applies to the arguments of
    a `:where(...)`. -/
theorem scope_receives (sc : List Nat) (hp b : Bool) (c : Cx) (r : Rel) (hr : r ∈ c.rels)
    (h : needsScopeFix sc r = true) :
    ∃ r' ∈ (scopeCxFix sc hp b c).rels, r'.id = r.id ∧ r'.comb = r.comb ∧
      ∃ m, scopeMod m ∈ r'.sels := by
  rw [scopeCxFix_rels]
  obtain ⟨pre, post, hc⟩ := List.append_of_mem hr
  rw [hc]
  generalize bumpedAfter sc b (pre ++ r :: post) = st
  obtain ⟨i, comb, sels⟩ := r
  simp only [needsScopeFix, Bool.and_eq_true, Bool.not_eq_true'] at h
  have hg : selsGlobal sels = false := by
    have := h.1
    simp only [Rel.getsScope, Bool.and_eq_true, Bool.not_eq_true'] at this
    exact this.1.1.1
  rw [scopeRelsFix_append, scopeRelsFix]
  simp only [hg, h.1, Bool.false_eq_true, ↓reduceIte]
  obtain ⟨L, extra, h1, _⟩ := scopeRelsFix_keep sc hp true st post
    ⟨i, comb, unwrapGlobals (addScope (scopeMod (bumpedAfter sc b pre))
      (scopeSimplesFix sc hp st sels))⟩ (scopeRelsFix sc hp b st pre [])
  rw [h1]
  refine ⟨⟨i, comb, unwrapGlobals (addScope (scopeMod (bumpedAfter sc b pre))
    (scopeSimplesFix sc hp st sels)) ++ extra⟩, by simp, rfl, rfl, bumpedAfter sc b pre, ?_⟩
  apply List.mem_append_left
  apply mem_unwrap
  rcases addScope_split (scopeMod (bumpedAfter sc b pre)) (scopeSimplesFix sc hp st sels) with
    ⟨h', _⟩ | ⟨_, A, B, h', _⟩
  · rw [rootHostOnly_scope, h.2] at h'; exact absurd h' (by simp)
  · rw [h']; simp

/-! ## What the effective selector matches -/

theorem scopeListFix_eq_map (sc : List Nat) (hp b : Bool) (a : List Cx) :
    scopeListFix sc hp b a = a.map (scopeCxFix sc hp b) := by
  induction a with
  | nil => rw [scopeListFix]; rfl
  | cons c cs ih =>
    obtain ⟨i, rels⟩ := c
    rw [scopeListFix, ih]
    simp [scopeCxFix, scopeListFix]

/-- Whether the rule is nested matters only for a relative selector that begins with a bare
    `:global` (step 2.a.iii of sec-scopecomplexselector). -/
theorem scopeRelsFix_parent (sc : List Nat) (b st : Bool) (l acc : List Rel)
    (hf : ∀ r ∈ l, r.scopeFrag = true) (h : l.all (fun r => !r.startsBlock) = true) :
    scopeRelsFix sc true b st l acc = scopeRelsFix sc false b st l acc := by
  induction l generalizing b acc with
  | nil => rw [scopeRelsFix, scopeRelsFix]
  | cons r rs ih =>
    obtain ⟨i, comb, sels⟩ := r
    simp only [List.all_cons, Bool.and_eq_true, Bool.not_eq_true'] at h
    have ih := fun b acc => ih b acc (fun x hx => hf x (List.mem_cons_of_mem _ hx)) h.2
    have hr := hf _ (List.mem_cons_self ..)
    rw [scopeRelsFix, scopeRelsFix]
    by_cases hg : selsGlobal sels = true
    · simp only [hg, ↓reduceIte]
      rw [ih]
      congr 1
      unfold scopeGlobalRel
      split
      · rfl
      · rfl
      · rename_i heq
        simp only at heq
        subst heq
        exact absurd h.1 (by simp [Rel.startsBlock, Simple.isBareGlobal])
      · rfl
    · have hlog : sels.any Simple.logical = false := by
        have hg' : selsGlobal sels = false := by simpa using hg
        simpa [Rel.scopeFrag, Rel.isGlobal, hg'] using hr
      simp only [hg, Bool.false_eq_true, ↓reduceIte, scopeSimplesFix_id sc _ st sels hlog, ih]

theorem mAny_any {α : Type} (o : Opq α) (p : Pos α) (l : List Cx) :
    mAny o p l = l.any (fun c => matchCx o c p) := by
  induction l with
  | nil => rw [mAny]; rfl
  | cons c cs ih => obtain ⟨i, rels⟩ := c; rw [mAny, ih]; rfl

/-- **Theorem (css.scope.where, css.scope.descendant).** The argument selectors of a `:where(...)`
    do receive the scope requirement: the effective selector of `:where(a)` matches an element
    exactly when some complex selector of `a` matches it with every relative selector that needs the
    scope requirement matched by an element that bears the component scope. For arguments in the
    fragment of `scope_matches_fix`, whatever the state and whether or not the rule is nested. -/
theorem scope_where_matches {α : Type} (o : Opq α) (sc : List Nat) (hp b : Bool) (ci j : Nat)
    (comb : Option Comb) (a : List Cx) (hf : ∀ c ∈ a, ∀ r ∈ c.rels, r.scopeFrag = true)
    (hns : ∀ c ∈ a, c.rels.all (fun r => !r.startsBlock) = true) (p : Pos α) :
    matchCx o (scopeCxFix sc hp b ⟨ci, [⟨j, comb, [.pc "where" (some a)]⟩]⟩) p =
      a.any (fun c => matchesWith o (scopeReqFix sc) c p) := by
  have hb : bumpedAfter sc b [⟨j, comb, [.pc "where" (some a)]⟩] = b := by
    simp [bumpedAfter, Rel.getsScope]
  have he : (scopeCxFix sc hp b ⟨ci, [⟨j, comb, [.pc "where" (some a)]⟩]⟩).rels =
      [⟨j, comb, [.pc "where" (some (scopeListFix sc hp b a))]⟩] := by
    rw [scopeCxFix_rels]
    simp only
    rw [hb, scopeRelsFix]
    have hg : selsGlobal [.pc "where" (some a)] = false := by simp [selsGlobal]
    have hs : Rel.getsScope sc ⟨j, comb, [.pc "where" (some a)]⟩ = false := by simp [Rel.getsScope]
    simp only [hg, hs, Bool.false_eq_true, ↓reduceIte]
    rw [scopeRelsFix]
    simp [scopeSimplesFix, scopeSimpleFix_logical, unwrapGlobals]
  have hm : matchCx o (scopeCxFix sc hp b ⟨ci, [⟨j, comb, [.pc "where" (some a)]⟩]⟩) p =
      mAny o p (scopeListFix sc hp b a) := by
    simp only [matchCx, matchesWith]
    rw [he]
    rw [show [(⟨j, comb, [.pc "where" (some (scopeListFix sc hp b a))]⟩ : Rel)].length = 1 from rfl, mRels]
    split
    · rename_i h; simp at h
    · rename_i r h
      simp only [List.getElem?_cons_zero, Option.some.injEq] at h
      subst h
      simp [mCmp, mS]
  rw [hm, mAny_any, scopeListFix_eq_map, List.any_map]
  clear hm he hb
  induction a with
  | nil => rfl
  | cons c cs ih =>
    have ih := ih (fun c hc => hf c (List.mem_cons_of_mem _ hc))
      (fun c hc => hns c (List.mem_cons_of_mem _ hc))
    rw [List.any_cons, List.any_cons, ih]
    congr 1
    have hc := hf c (List.mem_cons_self ..)
    have hn := hns c (List.mem_cons_self ..)
    rw [← scope_matches_fix o sc b c hc p]
    simp only [Function.comp]
    cases hp with
    | false => rfl
    | true =>
      have : (scopeCxFix sc true b c).rels = (scopeCxFix sc false b c).rels := by
        rw [scopeCxFix_rels, scopeCxFix_rels, scopeRelsFix_parent _ _ _ _ _ hc hn]
      simp only [matchCx, matchesWith, this]

/-! ## Specificity -/

/-- **Theorem (css.scope.where).** The effective selector of a complex selector that consists only
    of `:where(...)` has the specificity of the selector as written, whatever is scoped inside:
    (0,0,0) in a rule without a parent rule; in a nested rule, that of the implied `&`, unless `&`
    is written inside the `:where(...)`. -/
theorem scope_where_specificity (Q : Option (List Cx)) (D sc : List Nat) (b : Bool) (ci j : Nat)
    (comb : Option Comb) (a : List Cx) (hwf : wfCx D ⟨ci, [⟨j, comb, [.pc "where" (some a)]⟩]⟩ = true) :
    effSpc (effCx Q D sc b ⟨ci, [⟨j, comb, [.pc "where" (some a)]⟩]⟩) =
        written (Q.map (sList .zero [])) D ⟨ci, [⟨j, comb, [.pc "where" (some a)]⟩]⟩ ∧
    effSpc (effCx Q D sc b ⟨ci, [⟨j, comb, [.pc "where" (some a)]⟩]⟩) =
        if Q.isSome && !nList D a then nestSpc Q else .zero := by
  have h := scope_specificity_unscoped Q D sc b ⟨ci, [⟨j, comb, [.pc "where" (some a)]⟩]⟩ hwf
    (fun _ => by simp [headOk, Rel.startsBlock, Simple.isBareGlobal])
    (by simp [outRels, outSels, outS, Rel.getsScope])
  refine ⟨h, ?_⟩
  rw [h]
  have hs : ∀ hp, startsNest hp ⟨j, comb, [.pc "where" (some a)]⟩ = false := by
    intro hp; simp [startsNest, Rel.startsBlock, Simple.isBareGlobal]
  cases Q <;>
    simp [written, wRels, hs, sSels, sS, pcKind_where, nRels, nSels, nS, nestSpc, Spc.add_zero]

end SvelteStyle.Pkg17Styling08
