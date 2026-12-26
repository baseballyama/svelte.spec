/-
  Annex D.8 (SvelteStyle), work package 17-styling-06: the requirements on the template
  (sec-css-analysis-template) and on the elements that rules apply to (sec-scoped-styles).

  - `used_iff`: a plain selector of a rule is used exactly when ApplySelector succeeds at a compared element;
    `unused_reported`: if its last compound selector fits no compared element, it is unused and reported.
  - css.analysis.child-component, css.analysis.html-tag: `page_elements`, `foreign_render`,
    `unused_reported`, and for selectors and pages of any shape `Pkg17Styling06Unfit.lean` and `Pkg17Styling06Any.lean`; css.analysis.snippet: `snippet_analyzed`, `fit_marked`; css.analysis.svelte-head:
    `head_not_compared`, `head_unmarked`, `head_no_match`.
  - css.analysis.descendant: `descendant_iff` with `ancestors_iff` and `page_ancestors`;
    css.analysis.sibling: `sibling_iff` with `siblings_iff` and `page_siblings`.
  - css.scope.own-elements: `own_elements`; css.scope.only-own-elements: `only_own_elements`;
    css.nested-style.element: `nested_style`.
  See spec/93-annex-d-formal/08-style.md.
-/
import SvelteStyle.Pkg17Styling06Page

namespace SvelteStyle.Pkg17Styling06

open SvelteStyle
open SvelteStyle.Pkg17Styling05 (Occ occL occItems occR occS Distinct Visits stepOne itemsCost isGlobalish)
open SvelteStyle.Pkg17Styling08 (effectiveU rulesIn effCx usedOf unusedArgs propsOf argIdsRels RuleAt mem_effItemsU drop_nil_rels)

/-! ## Plain selectors -/

/-- A simple selector without arguments: a type, id, class or attribute selector, An+B, a percentage, or a
    pseudo-class or pseudo-element that the analysis does not interpret
    (sec-relativeselectormightapply). -/
def plainS : Simple → Bool
  | .type .. | .id _ | .cls _ | .attr .. | .nth _ | .pct _ => true
  | .pc n none => n != "global" && n != "root" && n != "host"
  | .pe n none => !viewTransitionNames.contains n
  | _ => false

/-- **A plain complex selector**: compound selectors of plain simple selectors with descendant, child,
    next-sibling and subsequent-sibling combinators between them (sec-applyselector). -/
def Plain (c : Cx) : Prop :=
  c.rels ≠ [] ∧ ∀ i r, c.rels[i]? = some r → r.sels ≠ [] ∧ r.sels.all plainS = true ∧
    (if i = 0 then r.comb = none
     else r.comb = some .desc ∨ r.comb = some .child ∨ r.comb = some .next ∨ r.comb = some .sub)

theorem plain_ok {s : Simple} (h : plainS s = true) : okSimple 0 s = true ∧ s.isPC "global" = false ∧ s.logical = false := by
  cases s with
  | pc n a => cases a <;> simp_all [plainS, okSimple, Simple.isPC, Simple.logical]
  | pe n a => cases a <;> simp_all [plainS, okSimple, Simple.isPC, Simple.logical]
  | _ => simp_all [plainS, okSimple, Simple.isPC, Simple.logical]

theorem plain_okD {r : Rel} (h1 : r.sels ≠ []) (h2 : r.sels.all plainS = true) : r.okD 0 = true := by
  rw [List.all_eq_true] at h2
  simp only [Rel.okD, Bool.and_eq_true, List.all_eq_true]
  refine ⟨?_, fun s hs => (plain_ok (h2 s hs)).1⟩
  unfold okFirst
  split
  · rename_i s _ he
    simp [(plain_ok (h2 s (by rw [he]; simp))).2.1]
  · contradiction

theorem Plain.rel {c : Cx} (h : Plain c) {r : Rel} (hr : r ∈ c.rels) : r.sels ≠ [] ∧ r.sels.all plainS = true := by
  obtain ⟨i, hi⟩ := List.mem_iff_getElem?.mp hr
  exact ⟨(h.2 i r hi).1, (h.2 i r hi).2.1⟩

theorem Plain.okRels {c : Cx} (h : Plain c) : OkRels c.rels := fun i r hi => by
  obtain ⟨h1, h2, h3⟩ := h.2 i r hi
  exact ⟨⟨0, plain_okD h1 h2⟩, h3⟩

theorem Plain.frag {c : Cx} (h : Plain c) : ∀ r ∈ c.rels, r.scopeFrag = true := by
  intro r hr
  obtain ⟨h1, h2⟩ := h.rel hr
  have hg := (ok_rel 0 r (plain_okD h1 h2)).2.1
  simp only [Rel.scopeFrag, hg, Bool.false_eq_true, ↓reduceIte, Bool.not_eq_true', List.any_eq_false]
  intro s hs
  simp [(plain_ok (List.all_eq_true.mp h2 s hs)).2.2]

/-- No relative selector of the complex selector follows a global block (sec-global-blocks). -/
def NoBlock (sheet : List Item) (c : Cx) : Prop := ∀ r ∈ c.rels, (afterBlockItems sheet).contains r.id = false

theorem matching_plain {sheet : List Item} {sel : List Cx} {c : Cx} (h : Plain c) (hb : NoBlock sheet c) :
    matchingSelectors (envOf sheet false) [sel] c = c.rels := by
  unfold matchingSelectors
  simp only [List.length_cons, List.length_nil, Nat.zero_add, Nat.lt_irrefl, decide_false, Bool.false_and, Bool.false_eq_true, ↓reduceIte]
  exact truncate_ok (envOf sheet false) c h.1 (fun r hr => ⟨0, plain_okD (h.rel hr).1 (h.rel hr).2⟩) hb

/-! ## Rules of a style sheet -/

theorem ctxs_of_rules : ∀ (items : List Item) (rc : RCtx) (sel : List Cx) (bl : List Item), (sel, bl) ∈ rulesIn items →
    sel :: rc ∈ ctxs rc items
  | [], _, _, _, h => by rw [rulesIn] at h; simp at h
  | .rule sel' block :: is, rc, sel, bl, h => by
    rw [rulesIn, List.mem_cons] at h
    simp only [ctxs, List.cons_append, List.mem_cons, List.mem_append]
    rcases h with h | h
    · cases h; exact .inl rfl
    · exact .inr (.inr (ctxs_of_rules is rc sel bl h))
  | .at _ _ (some b) :: is, rc, sel, bl, h => by
    rw [rulesIn, List.mem_append] at h
    simp only [ctxs, List.mem_append]
    refine h.imp (fun h => ctxs_of_rules b rc sel bl ?_) (ctxs_of_rules is rc sel bl)
    split at h
    · simp at h
    · exact h
  | .at _ _ none :: is, rc, sel, bl, h => by
    rw [rulesIn] at h
    · simp only [ctxs]; exact ctxs_of_rules is rc sel bl h
    all_goals simp
  | .decl _ _ :: is, rc, sel, bl, h => by
    rw [rulesIn] at h
    · simp only [ctxs]; exact ctxs_of_rules is rc sel bl h
    all_goals simp

theorem ctxs_occ (env : Env) : ∀ (items : List Item) (rc rc' : RCtx) (l : List Cx), l :: rc' ∈ ctxs rc items →
    ∀ o ∈ occL env (l :: rc') [] false l, o ∈ occItems env rc items
  | [], _, _, _, h => by simp [ctxs] at h
  | .rule sel block :: is, rc, rc', l, h => by
    simp only [ctxs, List.cons_append, List.mem_cons, List.mem_append] at h
    intro o ho
    simp only [occItems, List.mem_append]
    rcases h with h | h | h
    · simp only [List.cons.injEq] at h; obtain ⟨rfl, rfl⟩ := h; exact .inl (.inl ho)
    · split at h
      · simp at h
      · exact .inl (.inr (ctxs_occ env block (sel :: rc) rc' l h o ho))
    · exact .inr (ctxs_occ env is rc rc' l h o ho)
  | .at _ _ (some b) :: is, rc, rc', l, h => by
    simp only [ctxs, List.mem_append] at h
    intro o ho
    simp only [occItems, List.mem_append]
    exact h.imp (fun h => ctxs_occ env b rc rc' l h o ho) (fun h => ctxs_occ env is rc rc' l h o ho)
  | .at _ _ none :: is, rc, rc', l, h => by
    simp only [ctxs] at h; simp only [occItems]; exact ctxs_occ env is rc rc' l h
  | .decl _ _ :: is, rc, rc', l, h => by
    simp only [ctxs] at h; simp only [occItems]; exact ctxs_occ env is rc rc' l h

/-- The rule around a visited rule is visited. -/
theorem ctxs_parent : ∀ (items : List Item) (rc rc' : RCtx) (l : List Cx), l :: rc' ∈ ctxs rc items →
    rc' = rc ∨ rc' ∈ ctxs rc items
  | [], _, _, _, h => by simp [ctxs] at h
  | .rule sel block :: is, rc, rc', l, h => by
    simp only [ctxs, List.cons_append, List.mem_cons, List.mem_append] at h ⊢
    rcases h with h | h | h
    · simp only [List.cons.injEq] at h; exact .inl h.2
    · split at h
      · simp at h
      · rename_i hg
        simp only [hg, Bool.false_eq_true, ↓reduceIte]
        exact .inr ((ctxs_parent block (sel :: rc) rc' l h).imp id .inl)
    · exact (ctxs_parent is rc rc' l h).imp id fun h => .inr (.inr h)
  | .at _ _ (some b) :: is, rc, rc', l, h => by
    simp only [ctxs, List.mem_append] at h ⊢
    rcases h with h | h
    · exact (ctxs_parent b rc rc' l h).imp id .inl
    · exact (ctxs_parent is rc rc' l h).imp id .inr
  | .at _ _ none :: is, rc, rc', l, h => by simp only [ctxs] at h ⊢; exact ctxs_parent is rc rc' l h
  | .decl _ _ :: is, rc, rc', l, h => by simp only [ctxs] at h ⊢; exact ctxs_parent is rc rc' l h

theorem ctxs_around (sheet : List Item) (l' : List Cx) (rc'' : RCtx) : ∀ (d : RCtx) (l : List Cx), l :: (d ++ l' :: rc'') ∈ ctxs [] sheet →
    l' :: rc'' ∈ ctxs [] sheet ∧ ∃ s, s :: l' :: rc'' ∈ ctxs [] sheet
  | [], l, h => ⟨(ctxs_parent sheet [] _ l h).elim (fun h => by simp at h) id, l, h⟩
  | x :: d, l, h => ctxs_around sheet l' rc'' d x ((ctxs_parent sheet [] _ l h).elim (fun h => by simp at h) id)

mutual

/-- Every complex selector in the arguments has a place (sec-style-sheet-abstract-syntax). -/
theorem occ_deep (env : Env) (rc : RCtx) (i : Nat) : ∀ (l : List Cx) (path : List String) (x : Bool), i ∈ usedDeep l →
    ∃ o ∈ occL env rc path x l, o.c.id = i ∧ o.rc = rc ∧ path.length ≤ o.path.length
  | [], _, _, h => by simp [usedDeep] at h
  | ⟨j, rels⟩ :: cs, path, x, h => by
    simp only [usedDeep, List.cons_append, List.mem_cons, List.mem_append] at h
    simp only [occL, List.cons_append, List.mem_cons, List.mem_append]
    rcases h with rfl | h | h
    · exact ⟨_, .inl rfl, rfl, rfl, Nat.le_refl _⟩
    · obtain ⟨o, h1, h2, h3, h4⟩ := occ_rels env rc i rels path x h
      exact ⟨o, .inr (.inl h1), h2, h3, Nat.le_of_lt h4⟩
    · obtain ⟨o, h1, h2⟩ := occ_deep env rc i cs path x h
      exact ⟨o, .inr (.inr h1), h2⟩

theorem occ_rels (env : Env) (rc : RCtx) (i : Nat) : ∀ (l : List Rel) (path : List String) (x : Bool), i ∈ usedDeep.usedRels l →
    ∃ o ∈ occR env rc path x l, o.c.id = i ∧ o.rc = rc ∧ path.length < o.path.length
  | [], _, _, h => by simp [usedDeep.usedRels] at h
  | ⟨j, k, sels⟩ :: rs, path, x, h => by
    simp only [usedDeep.usedRels, List.mem_append] at h
    simp only [occR, List.mem_append]
    rcases h with h | h
    · obtain ⟨o, h1, h2⟩ := occ_sels env rc i sels path _ h
      exact ⟨o, .inl h1, h2⟩
    · obtain ⟨o, h1, h2⟩ := occ_rels env rc i rs path x h
      exact ⟨o, .inr h1, h2⟩

theorem occ_sels (env : Env) (rc : RCtx) (i : Nat) : ∀ (l : List Simple) (path : List String) (x : Bool), i ∈ usedDeep.usedSels l →
    ∃ o ∈ occS env rc path x l, o.c.id = i ∧ o.rc = rc ∧ path.length < o.path.length
  | [], _, _, h => by simp [usedDeep.usedSels] at h
  | .pc n (some a) :: ss, path, x, h => by
    simp only [usedDeep.usedSels, List.mem_append] at h
    simp only [occS, List.mem_append]
    rcases h with h | h
    · obtain ⟨o, h1, h2, h3, h4⟩ := occ_deep env rc i a (n :: path) (x || n == "not") h
      exact ⟨o, .inl h1, h2, h3, by simp at h4; omega⟩
    · obtain ⟨o, h1, h2⟩ := occ_sels env rc i ss path x h
      exact ⟨o, .inr h1, h2⟩
  | .pe n (some a) :: ss, path, x, h => by
    simp only [usedDeep.usedSels, List.mem_append] at h
    simp only [occS, List.mem_append]
    rcases h with h | h
    · obtain ⟨o, h1, h2, h3, h4⟩ := occ_deep env rc i a (("::" ++ n) :: path) x h
      exact ⟨o, .inl h1, h2, h3, by simp at h4; omega⟩
    · obtain ⟨o, h1, h2⟩ := occ_sels env rc i ss path x h
      exact ⟨o, .inr h1, h2⟩
  | .pc _ none :: ss, path, x, h | .pe _ none :: ss, path, x, h | .nest :: ss, path, x, h | .type _ _ :: ss, path, x, h
  | .id _ :: ss, path, x, h | .cls _ :: ss, path, x, h | .attr _ _ _ _ :: ss, path, x, h | .nth _ :: ss, path, x, h
  | .pct _ :: ss, path, x, h | .scope :: ss, path, x, h => by
    simp only [usedDeep.usedSels] at h
    simp only [occS]
    exact occ_sels env rc i ss path x h

end

/-- No rule is nested in the rule with the selector list `sel` (sec-style-sheet-abstract-syntax). -/
def NoNested (sheet : List Item) (sel : List Cx) : Prop := ∀ s, [s, sel] ∉ ctxs [] sheet

/-- **A selector of the style sheet to which the theorems on the analysis apply**: a plain complex selector
    of a rule with the block `bl` that is not nested in another rule (at-rules around it are allowed)
    (sec-prunestylesheet). -/
structure Top (sheet : List Item) (sel : List Cx) (bl : List Item) (c : Cx) : Prop where
  rule : (sel, bl) ∈ rulesIn sheet
  mem : c ∈ sel
  plain : Plain c
  noBlock : NoBlock sheet c

/-! ## Fuel -/

theorem cost_rule : ∀ (items : List Item) (rc rc' : RCtx) (l : List Cx), l :: rc' ∈ ctxs rc items →
    Pkg17Styling05.rCost (l :: rc') ≤ itemsCost rc items
  | [], _, _, _, h => by simp [ctxs] at h
  | .rule sel block :: is, rc, rc', l, h => by
    simp only [ctxs, List.cons_append, List.mem_cons, List.mem_append] at h
    simp only [itemsCost]
    rcases h with h | h | h
    · simp only [List.cons.injEq] at h; obtain ⟨rfl, rfl⟩ := h; omega
    · split at h
      · simp at h
      · have := cost_rule block _ _ _ h; omega
    · have := cost_rule is _ _ _ h; omega
  | .at _ _ (some b) :: is, rc, rc', l, h => by
    simp only [ctxs, List.mem_append] at h
    simp only [itemsCost]
    rcases h with h | h
    · have := cost_rule b _ _ _ h; omega
    · have := cost_rule is _ _ _ h; omega
  | .at _ _ none :: is, rc, rc', l, h => by simp only [ctxs] at h; simp only [itemsCost]; exact cost_rule is _ _ _ h
  | .decl _ _ :: is, rc, rc', l, h => by simp only [ctxs] at h; simp only [itemsCost]; exact cost_rule is _ _ _ h

theorem cT_length (k h : Nat) : ∀ ss : List Simple, ss.length ≤ Pkg17Styling05.cT k h ss
  | [] => Nat.zero_le _
  | s :: ss => by have := cT_length k h ss; simp only [List.length_cons, Pkg17Styling05.cT]; omega

theorem cR_length (k h : Nat) : ∀ l : List Rel, 4 * l.length ≤ Pkg17Styling05.cR k h l
  | [] => Nat.zero_le _
  | r :: l => by have := cR_length k h l; rw [Pkg17Styling05.cR_cons, List.length_cons]; omega

/-- The fuel of `prune` is enough for a selector of the style sheet (sec-applyselector). -/
theorem fuel_enough {sheet : List Item} {sel : List Cx} {rc : RCtx} (h : sel :: rc ∈ ctxs [] sheet) {c : Cx} (hc : c ∈ sel) :
    20 + 4 * c.rels.length ≤ fuelOf sheet ∧ ∀ r ∈ c.rels, r.sels.length + 24 ≤ fuelOf sheet := by
  have h1 := cost_rule sheet [] rc sel h
  simp only [Pkg17Styling05.rCost] at h1
  have h2 := Pkg17Styling05.cL_mem (Pkg17Styling05.rCost rc) (Pkg17Styling05.gCost (sel :: rc)) hc
  unfold fuelOf
  refine ⟨?_, fun r hr => ?_⟩
  · have := cR_length (Pkg17Styling05.rCost rc) (Pkg17Styling05.gCost (sel :: rc)) c.rels; omega
  · have h3 := Pkg17Styling05.cR_mem (Pkg17Styling05.rCost rc) (Pkg17Styling05.gCost (sel :: rc)) hr
    have := cT_length (Pkg17Styling05.rCost rc) (Pkg17Styling05.gCost (sel :: rc)) r.sels; omega

/-! ## Which plain selectors are used -/

/-- The element might be one that the plain simple selector matches (steps 1.d to 1.f of
    sec-relativeselectormightapply): its name, or it is a `svelte:element`; its attributes. -/
def fits (pav : Bool → List Chunk → Option (List String)) (e : At) : Simple → Bool
  | .type n _ => n == "*" || e.isDyn || e.tagIs n
  | .id n => ammP pav "id" (some n) (some .eq) false e.node.attrs
  | .cls n => ammP pav "class" (some n) (some .incl) false e.node.attrs
  | .attr name m v flags => ((e.tagIs "details" || e.tagIs "dialog") && ciEq name "open") ||
      ammP pav name v m (htmlAttrCi name flags) e.node.attrs
  | _ => true

theorem simples_fits (S : Search) (env : Env) (r : Rel) (rc : RCtx) (e : At) (dir : Dir) : ∀ (ss : List Simple) (fuel : Nat),
    ss.all plainS = true → ss.length < fuel → (simplesApply S env fuel r rc e dir ss).1 = ss.all (fits S.pav e)
  | [], fuel, _, hf => by cases fuel <;> simp [simplesApply]
  | s :: ss, fuel, hp, hf => by
    obtain ⟨fuel, rfl⟩ : ∃ n, fuel = n + 1 := ⟨fuel - 1, by simp at hf; omega⟩
    simp only [List.all_cons, Bool.and_eq_true] at hp
    have ih := simples_fits S env r rc e dir ss fuel hp.2 (by simp at hf; omega)
    rw [List.all_cons, ← ih]
    cases s with
    | pc n a =>
      cases a with
      | none =>
        have h1 := hp.1
        simp only [plainS, Bool.and_eq_true, bne_iff_ne, ne_eq] at h1
        simp only [simplesApply, fits, Bool.true_and]
        simp only [beq_iff_eq, h1.1.1, h1.1.2, h1.2, ↓reduceIte, or_self, Bool.or_eq_true]
        split <;> (try split) <;> rfl
      | some a => simp [plainS] at hp
    | nest => simp [plainS] at hp
    | scope => simp [plainS] at hp
    | type n ns => simp only [simplesApply, fits]; split <;> simp_all
    | id n => simp only [simplesApply, fits]; split <;> simp_all
    | cls n => simp only [simplesApply, fits]; split <;> simp_all
    | attr n m v f =>
      simp only [simplesApply, fits]
      split
      · rename_i h; simp only [Bool.and_eq_true] at h ⊢; simp [h]
      · rename_i h; split <;> simp_all
    | _ => simp only [simplesApply, fits, Bool.true_and]

/-- If every simple selector fits, the element might match, whatever the fuel. -/
theorem simples_fit (S : Search) (env : Env) (r : Rel) (rc : RCtx) (e : At) (dir : Dir) {ss : List Simple} (hp : ss.all plainS = true)
    (hf : ss.all (fits S.pav e) = true) : ∀ fuel, (simplesApply S env fuel r rc e dir ss).1 = true := by
  induction ss with
  | nil => intro fuel; cases fuel <;> simp [simplesApply]
  | cons s ss ih =>
    intro fuel
    simp only [List.all_cons, Bool.and_eq_true] at hp hf
    cases fuel with
    | zero => rw [simplesApply]
    | succ fuel =>
      have ih := ih hp.2 hf.2 fuel
      have h1 := hp.1
      have h2 := hf.1
      cases s with
      | pc n a =>
        cases a with
        | none =>
          simp only [plainS, Bool.and_eq_true, bne_iff_ne, ne_eq] at h1
          simp only [simplesApply]
          simp only [beq_iff_eq, h1.1.1, h1.1.2, h1.2, ↓reduceIte, or_self, Bool.or_eq_true]
          split <;> (try split) <;> exact ih
        | some a => simp [plainS] at h1
      | nest => simp [plainS] at h1
      | scope => simp [plainS] at h1
      | type n ns => simp only [simplesApply]; simp only [fits] at h2; simp only [h2, ↓reduceIte]; exact ih
      | id n => simp only [simplesApply]; simp only [fits] at h2; simp only [h2, ↓reduceIte]; exact ih
      | cls n => simp only [simplesApply]; simp only [fits] at h2; simp only [h2, ↓reduceIte]; exact ih
      | attr n m v f =>
        simp only [simplesApply]
        split
        · exact ih
        · rename_i h
          simp only [fits, Bool.or_eq_true] at h2
          rcases h2 with h2 | h2
          · exact absurd h2 h
          · simp only [h2, ↓reduceIte]; exact ih
      | _ => simp only [simplesApply]; exact ih

theorem mapM_none_some {f : Simple → Option Bool} : ∀ {ss : List Simple} {gs : List Bool}, (∀ s ∈ ss, f s ≠ some true) →
    ss.mapM f = some gs → gs.any id = false
  | [], gs, _, h => by simp at h; subst h; rfl
  | s :: ss, gs, hf, h => by
    rw [List.mapM_cons] at h
    cases hs : f s with
    | none => simp [hs] at h
    | some b =>
      cases hr : ss.mapM f with
      | none => simp [hs, hr] at h
      | some gs' =>
        simp only [hs, hr, Option.pure_def, Option.bind_eq_bind, Option.bind_some, Option.some.injEq] at h
        subst h
        have hb : b = false := by
          cases b with
          | true => exact absurd hs (hf s List.mem_cons_self)
          | false => rfl
        subst hb
        rw [List.any_cons, mapM_none_some (fun x hx => hf x (List.mem_cons_of_mem _ hx)) hr]; rfl

theorem plain_not_global {sheet : List Item} {r : Rel} (h1 : r.sels ≠ []) (h2 : r.sels.all plainS = true)
    (h3 : (afterBlockItems sheet).contains r.id = false) :
    isGlobalish (envOf sheet false) r = false ∧ ∀ fuel rc, isGlobalFM (envOf sheet false) (fuel + 1) r rc = false := by
  obtain ⟨_, g1, g2, _⟩ := ok_rel 0 r (plain_okD h1 h2)
  have g3 : (envOf sheet false).globalLike r = false := by
    unfold Env.globalLike
    rw [g2, Bool.or_false]; exact h3
  refine ⟨by simp [isGlobalish, g1, g3], fun fuel rc => ?_⟩
  rw [isGlobalFM]
  simp only [g1, g3, Bool.or_self, Bool.false_or]
  split
  · rfl
  · rename_i gs hgs
    refine mapM_none_some (fun s hs => ?_) hgs
    have := List.all_eq_true.mp h2 s hs
    cases s with
    | pc n a => cases a <;> simp_all [plainS]
    | nest => simp [plainS] at this
    | _ => simp

/-- **Which selectors are used** (sec-prunestylesheet): a plain selector of a rule without nested rules is used
    exactly when ApplySelector succeeds for it at an element of the template that is not inside
    `svelte:head`. -/
theorem used_iff {sheet : List Item} {t : List Node} {sel : List Cx} {bl : List Item} {c : Cx} (hd : Distinct sheet) (h : Top sheet sel bl c)
    (hn : NoNested sheet sel) : c.id ∈ (prune sheet t).used ↔ ∃ e ∈ subjects t,
      (applySelector (searchOf t) (envOf sheet false) (fuelOf sheet) c.rels [sel] e .bwd 0 c.rels.length).1 = true := by
  have hr := ctxs_of_rules sheet [] sel bl h.rule
  have hms := matching_plain (sel := sel) h.plain h.noBlock
  have ho0 : (⟨[sel], [], false, c⟩ : Occ) ∈ occItems (envOf sheet false) [] sheet :=
    ctxs_occ _ sheet [] [] sel hr _ (Pkg17Styling05.mem_occL.mpr ⟨c, h.mem, .inl rfl⟩)
  obtain ⟨r0, hr0⟩ := List.exists_mem_of_ne_nil _ h.plain.1
  have hg := plain_not_global (h.plain.rel hr0).1 (h.plain.rel hr0).2 (h.noBlock r0 hr0)
  constructor
  · intro hu
    rcases (mem_prune sheet t .used c.id).mp hu with ⟨sel', rc', hr', c', hc', he⟩ | hu
    · have same : c'.id = c.id → sel' = sel ∧ rc' = [] ∧ c' = c := fun hid => by
        have := hd.inj (ctxs_occ _ sheet [] rc' sel' hr' _ (Pkg17Styling05.mem_occL.mpr ⟨c', hc', .inl rfl⟩)) ho0 hid
        simp only [Pkg17Styling05.Occ.mk.injEq, List.cons.injEq] at this
        exact ⟨this.1.1, this.1.2, this.2.2.2⟩
      have hin : ∀ {l : Marks}, c.id ∈ Part.used.of l → c.id ∈ l.used := fun h => h
      rcases he with ⟨hx, hid⟩ | ⟨e, he, hx | ⟨hx, hid⟩⟩
      · have hid : c.id = c'.id := by simpa [Part.of] using hid
        obtain ⟨rfl, rfl, rfl⟩ := same hid.symm
        rw [hms] at hx
        rcases hx with hx | hx
        · unfold everyIsGlobal at hx
          simp only [List.drop_zero, Nat.sub_zero, List.take_length, List.all_eq_true] at hx
          have hf := (fuel_enough hr h.mem).1
          obtain ⟨n, hn⟩ : ∃ n, fuelOf sheet = n + 1 := ⟨fuelOf sheet - 1, by omega⟩
          have := hx r0 hr0
          rw [hn, hg.2] at this; simp at this
        · simp [isNestedInGlobalParent] at hx
      · exfalso
        have hw := (apply_from (searchOf t) (envOf sheet false) (fun i => i ≠ c.id) (fun _ => True)
          ⟨fun _ _ _ _ _ => trivial, fun _ _ _ _ => trivial, fun _ _ _ _ _ => trivial, fun _ _ _ _ _ _ => trivial⟩ (fuelOf sheet)).1
          (matchingSelectors (envOf sheet false) (sel' :: rc') c') (sel' :: rc') e .bwd 0
          (matchingSelectors (envOf sheet false) (sel' :: rc') c').length ?_ ?_ trivial
        · exact hw.1 _ hx rfl
        · intro i hi hic
          subst hic
          obtain ⟨o, h1, h2, h3, h4⟩ := occ_rels (envOf sheet false) (sel' :: rc') _ c'.rels [] false (matching_deep _ hi)
          have := hd.inj (ctxs_occ _ sheet [] rc' sel' hr' o (Pkg17Styling05.mem_occL.mpr ⟨c', hc', .inr h1⟩)) ho0 h2
          subst this; simp at h4
        · intro l hl i hi hic
          subst hic
          simp only [List.tail_cons] at hl
          obtain ⟨d, rc'', rfl⟩ := List.append_of_mem hl
          obtain ⟨p1, s, p2⟩ := ctxs_around sheet l rc'' d sel' hr'
          obtain ⟨o, h1, h2, h3, h4⟩ := occ_deep (envOf sheet false) (l :: rc'') _ l [] false hi
          have := hd.inj (ctxs_occ _ sheet [] rc'' l p1 o h1) ho0 h2
          subst this
          simp only [List.cons.injEq] at h3
          obtain ⟨rfl, rfl⟩ := h3
          exact hn s p2
      · have hid : c.id = c'.id := by simpa [Part.of] using hid
        obtain ⟨rfl, rfl, rfl⟩ := same hid.symm
        rw [hms] at hx
        exact ⟨e, he, hx⟩
    · exfalso
      simp only [Part.of, stepOne, List.mem_map, List.mem_filter] at hu
      obtain ⟨o, ⟨ho, hx⟩, hid⟩ := hu
      have := hd.inj ho ho0 hid
      subst this
      simp only [Bool.false_or, List.all_eq_true] at hx
      have := hx r0 hr0
      rw [hg.1] at this; simp at this
  · rintro ⟨e, he, hx⟩
    refine (mem_prune sheet t .used c.id).mpr (.inl ⟨sel, [], hr, c, h.mem, .inr ⟨e, he, .inr ⟨?_, by simp [Part.of]⟩⟩⟩)
    rw [hms]; exact hx

/-- What ApplySelector marks for a selector of a rule is marked (step 2.a of sec-prunestylesheet). -/
theorem entry_marked {sheet : List Item} {t : List Node} {sel : List Cx} {bl : List Item} {c : Cx} (h : Top sheet sel bl c) {e : At}
    (he : e ∈ subjects t) (g : Part) {i : Nat}
    (hi : i ∈ g.of (applySelector (searchOf t) (envOf sheet false) (fuelOf sheet) c.rels [sel] e .bwd 0 c.rels.length).2) :
    i ∈ g.of (prune sheet t) :=
  (mem_prune sheet t g i).mpr (.inl ⟨sel, [], ctxs_of_rules sheet [] sel bl h.rule, c, h.mem, .inr ⟨e, he, .inl (by
    rw [matching_plain (sel := sel) h.plain h.noBlock]; exact hi)⟩⟩)

/-- As `used_iff`, in the direction that needs neither different numbers nor the absence of nested rules. -/
theorem used_of {sheet : List Item} {t : List Node} {sel : List Cx} {bl : List Item} {c : Cx} (h : Top sheet sel bl c) {e : At}
    (he : e ∈ subjects t) (hx : (applySelector (searchOf t) (envOf sheet false) (fuelOf sheet) c.rels [sel] e .bwd 0 c.rels.length).1 = true) :
    c.id ∈ (prune sheet t).used :=
  (mem_prune sheet t .used c.id).mpr (.inl ⟨sel, [], ctxs_of_rules sheet [] sel bl h.rule, c, h.mem, .inr ⟨e, he, .inr ⟨by
    rw [matching_plain (sel := sel) h.plain h.noBlock]; exact hx, by simp [Part.of]⟩⟩⟩)

/-- What ApplySelector says about the last compound selector (sec-applyselector). -/
theorem last_step {S : Search} {env : Env} {fuel : Nat} {rels : List Rel} {rc : RCtx} {e : At} {r : Rel} (hr : rels.getLast? = some r)
    (hp : r.sels.all plainS = true) (hf : r.sels.length + 2 < fuel)
    (h : (applySelector S env fuel rels rc e .bwd 0 rels.length).1 = true) :
    r.sels.all (fits S.pav e) = true ∧ e.id ∈ (applySelector S env fuel rels rc e .bwd 0 rels.length).2.els ∧
      r.id ∈ (applySelector S env fuel rels rc e .bwd 0 rels.length).2.rels := by
  obtain ⟨fuel, rfl⟩ : ∃ n, fuel = n + 2 := ⟨fuel - 2, by omega⟩
  have hlen : 0 < rels.length := List.length_pos_iff.mpr fun h0 => by simp [h0] at hr
  have hget : rels[rels.length - 1]? = some r := by rwa [List.getLast?_eq_getElem?] at hr
  have hog : r.isOuterGlobal = false := by
    unfold Rel.isOuterGlobal
    split
    · rename_i a _ he
      have := List.all_eq_true.mp hp (.pc "global" a) (by rw [he]; simp)
      cases a <;> simp [plainS] at this
    · rfl
  rw [applySelector.eq_def] at h ⊢
  simp only [Nat.not_le.mpr hlen, ↓reduceIte, hget, Option.getD_some, Bool.and_eq_true] at h ⊢
  obtain ⟨h1, h2⟩ := h
  have h3 := h1
  rw [mightApply, simples_fits S env r rc e .bwd r.sels fuel hp (by omega)] at h3
  refine ⟨h3, ?_⟩
  simp only [h1, ↓reduceIte] at h2 ⊢
  simp only [h2, hog, and_self, ↓reduceIte, Bool.false_eq_true]
  exact ⟨List.mem_append_right _ (by simp), List.mem_append_right _ (by simp)⟩

/-- **css.analysis.child-component, css.analysis.html-tag** (sec-css-analysis-template): if the last compound
    selector of a plain selector fits no element of the template (outside `svelte:head`), the selector is
    unused and reported with `css_unused_selector`. The analysis receives the template only: which elements
    other components and `{@html ...}` tags render on a page, and whether the selector matches them there,
    plays no part. -/
theorem unused_reported {sheet : List Item} {t : List Node} {sel : List Cx} {bl : List Item} {c : Cx} (hd : Distinct sheet)
    (h : Top sheet sel bl c) (hn : NoNested sheet sel) {r : Rel} (hr : c.rels.getLast? = some r)
    (hno : ∀ e ∈ subjects t, r.sels.all (fits possibleValuesFix e) = false) :
    c.id ∉ (prune sheet t).used ∧ c.id ∈ warnings sheet t := by
  have hu : c.id ∉ (prune sheet t).used := fun hu => by
    obtain ⟨e, he, hx⟩ := (used_iff hd h hn).mp hu
    have hrm := List.mem_of_getLast? hr
    have hf := (fuel_enough (ctxs_of_rules sheet [] sel bl h.rule) h.mem).2 r hrm
    have := (last_step hr (h.plain.rel hrm).2 (by omega) hx).1
    rw [show (searchOf t).pav = possibleValuesFix from rfl, hno e he] at this
    simp at this
  refine ⟨hu, (Pkg17Styling05.reported_iff _ sheet c.id).mpr ⟨none, _, .rule (.here h.rule) h.mem, rfl, hu, by simp⟩⟩

/-- **css.analysis.snippet, css.nested-style.element** (sec-css-analysis-matching): a single plain compound
    selector that fits an element of the template (outside `svelte:head`) is used, and the element is
    marked. -/
theorem fit_marked {sheet : List Item} {t : List Node} {sel : List Cx} {bl : List Item} {i : Nat} {r : Rel} (h : Top sheet sel bl ⟨i, [r]⟩)
    {e : At} (he : e ∈ subjects t) (hf : r.sels.all (fits possibleValuesFix e) = true) :
    i ∈ (prune sheet t).used ∧ e.id ∈ (prune sheet t).els := by
  have hp := (h.plain.rel (r := r) (by simp)).2
  have hch : Chain (searchOf t) (envOf sheet false) [sel] [r] 0 e := .first rfl (by have := (h.plain.2 0 r rfl).2.2; simpa using this) fun fuel => by
    cases fuel with
    | zero => rw [mightApply]
    | succ fuel => rw [mightApply]; exact simples_fit _ _ r _ e .bwd hp hf fuel
  have hx := chain_apply _ _ _ [r] 0 e hch (fuelOf sheet)
  have hfu := (fuel_enough (ctxs_of_rules sheet [] sel bl h.rule) h.mem).2 r (by simp)
  exact ⟨used_of h he hx, entry_marked h he .els (last_step (r := r) (rels := [r]) rfl hp (by omega) hx).2.1⟩

/-! ## css.analysis.snippet, css.analysis.child-component, css.analysis.html-tag -/

/-- **css.analysis.snippet.** Every element inside a snippet block, at any depth and wherever the block is, is an
    analyzed element. Nothing is asked about render sites: the snippet may never be rendered. -/
theorem snippet_analyzed {t : List Node} {s : Nat} {nm : String} {k : List Node} {c : List Fr} (hs : InT t ⟨.snippet s nm k, c⟩)
    {e : At} (he : Below (.snippet s nm k) c e) (hel : e.node.isElement = true) : e ∈ elements t :=
  (elements_iff t e).mpr ⟨he.trans hs, hel⟩

/-- The element gets the scope class (sec-css-scoped-elements): it is marked. -/
def marked (sheet : List Item) (t : List Node) (e : At) : Bool := (prune sheet t).els.contains e.id

/-- **css.analysis.child-component, css.analysis.html-tag, css.analysis.snippet**, on a page: every element is an
    element instance of an analyzed element, which bears the scope exactly if its element is marked, in every
    instance of the component; or it is not an element instance (`fr`), such as an element of another
    component or one created by an `{@html ...}` tag, and stands for no analyzed element. -/
theorem page_elements {t : List Node} {O : AttrOracle} {sheet : List Item} {fr : Info At → Prop} (hfr : ∀ i, fr i → i.src = none)
    {D : Tree At} (h : Page t O (marked sheet t) fr D) {p : Pos At} (hp : p ∈ treePos [] D) :
    (∃ e ∈ elements t, p.info.src = some e ∧ p.info.bears = marked sheet t e) ∨ (p.info.src = none ∧ fr p.info) := by
  have hf := (fine_page hfr h p hp).loc
  rcases hs : p.info.src with _ | e
  · exact .inr ⟨rfl, hf.2 hs⟩
  · have := hf.1 e hs
    exact .inl ⟨e, (elements_iff t e).mpr ⟨this.inT, this.isEl⟩, rfl, this.bears⟩

/-- A tree without element instances
    (sec-css-analysis-template). -/
inductive Foreign (fr : Info At → Prop) : Tree At → Prop where
  | mk {i : Info At} {ks : List (Tree At)} : i.src = none → fr i → (∀ k ∈ ks, Foreign fr k) → Foreign fr (.mk i ks)

/-- **css.analysis.html-tag, css.analysis.child-component** (sec-css-analysis-template): what an `{@html ...}` tag
    renders contains no element instance, at any depth; nor does what a component, a render tag or a `slot`
    element renders if the template gives it neither children nor a snippet of the component. -/
theorem foreign_render {t : List Node} {O : AttrOracle} {mk : At → Bool} {fr : Info At → Prop} (hfr : ∀ i, fr i → i.src = none)
    {c : List Fr} {i : Nat} {k : WKind} {r : List Callee} (hk : k = .html ∨ mayRender t (.wrap i k [] r) = []) {F : List (Tree At)}
    (h : Rend t O mk fr (.node c (.wrap i k [] r)) F) : ∀ x ∈ F, Foreign fr x := by
  have hm : mayRender t (.wrap i k [] r) = [] := by
    rcases hk with rfl | h
    · rfl
    · exact h
  have key : ∀ g F, Rend t O mk fr g F → (∃ c', g = .lay c' (.wrap i k [] r) ∨ g = .deco c' (.wrap i k [] r) ∨ g = .grp c' (.wrap i k [] r)) →
      ∀ x ∈ F, Foreign fr x := by
    intro g F h
    induction h with
    | layDeco _ ih => rintro ⟨c', h | h | h⟩ <;> cases h; exact ih ⟨_, .inr (.inl rfl)⟩
    | layGrp _ _ _ ih1 ih2 ih3 =>
      rintro ⟨c', h | h | h⟩ <;> cases h
      intro x hx
      rcases List.mem_append.mp hx with hx | hx
      · exact ih1 ⟨_, .inr (.inl rfl)⟩ x hx
      · exact (List.mem_append.mp hx).elim (ih2 ⟨_, .inr (.inr rfl)⟩ x) (ih3 ⟨_, .inr (.inl rfl)⟩ x)
    | decoNil => rintro _ x hx; simp at hx
    | decoCons hw _ _ ih1 ih2 =>
      rintro ⟨c', h | h | h⟩ <;> cases h
      intro x hx
      rcases List.mem_cons.mp hx with rfl | hx
      · exact .mk (hfr _ hw) hw (ih1 ⟨_, .inl rfl⟩)
      · exact ih2 ⟨_, .inr (.inl rfl)⟩ x hx
    | grpKids h _ => rintro ⟨c', h' | h' | h'⟩ <;> cases h'; cases h; intro x hx; simp at hx
    | grpSnip hs _ _ _ => rintro ⟨c', h | h | h⟩ <;> cases h; rw [hm] at hs; simp at hs
    | _ => rintro ⟨c', h | h | h⟩ <;> cases h
  cases h with
  | wrap h => exact key _ _ h ⟨c, .inl rfl⟩

end SvelteStyle.Pkg17Styling06
