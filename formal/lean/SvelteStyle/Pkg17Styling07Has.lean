/-
  Annex D.8 (SvelteStyle), work package 17-styling-07: `p` in `:root:has(p)` is scoped (css.global.root), for the
  marks that PruneStyleSheet gives (`pruneU`).
  See spec/93-annex-d-formal/08-style.md.
-/
import SvelteStyle.Pkg17Styling07Sheet

namespace SvelteStyle.Pkg17Styling07

open SvelteStyle SvelteStyle.Pkg17Styling08 SvelteStyle.Pkg17Styling05

variable {P : AParams} {env : Env} {sheet : List Item} {t : List Node}

/-- When ApplySelector, forwards from an element, is true for the relative selectors from `frm` on, each of them is
    marked as scoped, except outer `:global`s and global ones (sec-applyselector, sec-applycombinator). -/
theorem fwd_marks (P : AParams) (env : Env) (rc : RCtx) (sels : List Rel) : ∀ (n fuel : Nat) (e : TRef) (frm to : Nat), to - frm ≤ n →
    to ≤ sels.length → 2 * n ≤ fuel → (∀ i r, sels[i]? = some r → frm < i → ∃ k, r.comb = some k ∧ k ≠ .column) →
    (applySelectorP P env fuel sels rc e .fwd frm to).1 = true →
    ∀ i r, frm ≤ i → i < to → sels[i]? = some r → r.isOuterGlobal = false → r.isGlobal = false →
      r.id ∈ (applySelectorP P env fuel sels rc e .fwd frm to).2.rels := by
  intro n
  induction n with
  | zero => intro _ _ _ _ _ _ _ _ _ i _ _ _; omega
  | succ n ih =>
    intro fuel e frm to hn hlen hf hl hm i r h1 h2 hr ho hg
    obtain ⟨F, rfl⟩ : ∃ F, fuel = F + 1 + 1 := ⟨fuel - 2, by omega⟩
    obtain ⟨r0, hr0⟩ : ∃ r0, sels[frm]? = some r0 := ⟨sels[frm], List.getElem?_eq_getElem (by omega)⟩
    rw [applySelectorP] at hm ⊢
    simp only [show ¬ to ≤ frm by omega, ↓reduceIte, hr0, Option.getD_some] at hm ⊢
    rcases hma : mightApplyP P env (F + 1) r0 rc e .fwd with ⟨m1, k1⟩
    rw [hma] at hm
    cases m1 with
    | false => simp at hm
    | true =>
    simp only [↓reduceIte, Bool.true_and] at hm ⊢
    rw [hm]
    simp only [↓reduceIte, Marks.rels_append, List.mem_append]
    rcases Nat.eq_or_lt_of_le h1 with rfl | hlt
    · rw [hr0] at hr; cases hr
      right; simp [ho]
    · left; right
      obtain ⟨r1, hr1⟩ : ∃ r1, sels[frm + 1]? = some r1 := ⟨sels[frm + 1], List.getElem?_eq_getElem (by omega)⟩
      obtain ⟨k, hk, hkc⟩ := hl _ _ hr1 (by omega)
      have step : ∀ p, (applySelectorP P env F sels rc p .fwd (frm + 1) to).1 = true →
          r.id ∈ (applySelectorP P env F sels rc p .fwd (frm + 1) to).2.rels := fun p hp =>
        ih F p (frm + 1) to (by omega) hlen (by omega) (fun i r h h' => hl i r h (by omega)) hp i r hlt h2 hr ho hg
      rw [applyCombinatorP] at hm ⊢
      simp only [show frm + 1 < to by omega, ↓reduceIte, hr1, Option.map_some, Option.getD_some, hk] at hm ⊢
      cases k with
      | column => exact absurd rfl hkc
      | desc | child =>
        simp only [show (Dir.fwd == Dir.bwd) = false from rfl, Bool.false_and, Bool.or_false, List.any_map, List.any_eq_true] at hm ⊢
        obtain ⟨p, hp, hp1⟩ := hm
        exact foldl_append_rels _ _ _ (Or.inr ⟨_, List.mem_map_of_mem hp, step p hp1⟩)
      | next | sub =>
        simp only [show (Dir.fwd == Dir.bwd) = false from rfl, Bool.false_and, Bool.or_false, List.any_map, List.any_eq_true] at hm ⊢
        obtain ⟨⟨s, b⟩, hp, hp1⟩ := hm
        cases s with
        | el p => exact foldl_append_rels _ _ _ (Or.inr ⟨_, List.mem_map_of_mem hp, step p hp1⟩)
        | comp =>
          simp only [Function.comp_apply, Bool.and_eq_true, beq_iff_eq] at hp1
          have : i = frm + 1 := by omega
          subst this
          rw [hr1] at hr; cases hr
          rw [hg] at hp1; simp at hp1

theorem cR_length (k h : Nat) : ∀ l : List Rel, 4 * l.length ≤ cR k h l
  | [] => by simp
  | r :: l => by rw [cR_cons, List.length_cons]; have := cR_length k h l; omega

/-- An argument of `:has(...)` for whose sake the pseudo-class matches: its relative selectors are marked. -/
theorem hasArg_marks {rc : RCtx} {n : Nat} {e : TRef} {c : Cx} (hc : combsOk c.rels = true)
    (hn : 2 * (c.rels.length + 1) ≤ n) (h : (hasArg P env n rc e c).1 = true) {q : Rel} (hq : q ∈ truncate env c)
    (ho : q.isOuterGlobal = false) (hg : q.isGlobal = false) : q.id ∈ (hasArg P env n rc e c).2.rels := by
  obtain ⟨h1, h2, _⟩ := truncate_spec env c hc
  unfold hasArg at h ⊢
  cases ht : truncate env c with
  | nil => rw [ht] at hq; simp at hq
  | cons first rest =>
    rw [ht] at hq h1 h2 h
    simp only at h ⊢
    simp only [Marks.rels_append, List.mem_append]
    left
    obtain ⟨i, hi⟩ := List.mem_iff_getElem?.mp hq
    have hil := (List.getElem?_eq_some_iff.mp hi).1
    simp only [List.length_cons] at h1 hil
    have get : ∀ j r, (first :: rest)[j + 1]? = some r → ∃ k, r.comb = some k ∧ k ≠ .column := by
      intro j r hr
      have := h2 _ r hr
      cases hcb : r.comb with
      | none => rw [hcb] at this; exact absurd (this.2 (by omega)) (by simp)
      | some k => exact ⟨k, rfl, by rintro rfl; exact this.1 hcb⟩
    rw [Bool.or_eq_true] at h
    rcases h with h | h
    · left
      split at h
      · rename_i hs
        rw [ite_eq_left hs]
        have := fwd_marks P env rc (selfRels (first :: rest)) _ n e 0 _ (Nat.le_refl _) (Nat.le_refl _)
          (by simp only [selfRels, List.length_cons]; omega)
          (fun j r hr hj => by
            obtain ⟨j, rfl⟩ : ∃ J, j = J + 1 := ⟨j - 1, by omega⟩
            exact get j r (by simpa [selfRels] using hr)) h
        cases i with
        | zero =>
          simp only [List.getElem?_cons_zero, Option.some.injEq] at hi
          subst hi
          exact this 0 { first with comb := none } (Nat.le_refl _) (by simp [selfRels]) (by simp [selfRels]) ho hg
        | succ i => exact this (i + 1) q (by omega) (by simp only [selfRels, List.length_cons]; omega) (by simpa [selfRels] using hi) ho hg
      · simp at h
    · right
      have := fwd_marks P env rc (belowRels (first :: rest)) _ n e 0 _ (Nat.le_refl _) (Nat.le_refl _)
        (by simp only [belowRels, List.length_cons]; omega)
        (fun j r hr hj => by
          obtain ⟨j, rfl⟩ : ∃ J, j = J + 1 := ⟨j - 1, by omega⟩
          cases j with
          | zero =>
            simp only [belowRels, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.some.injEq] at hr
            subst hr
            have h0 := (h2 0 first rfl).1
            cases hcb : first.comb with
            | none => exact ⟨.desc, by simp, by simp⟩
            | some k => exact ⟨k, by simp, by rintro rfl; exact h0 hcb⟩
          | succ j => exact get j r (by simpa [belowRels] using hr)) h
      cases i with
      | zero =>
        simp only [List.getElem?_cons_zero, Option.some.injEq] at hi
        subst hi
        exact this 1 { first with comb := first.comb.orElse fun _ => some .desc } (by omega) (by simp [belowRels]) (by simp [belowRels]) ho hg
      | succ i => exact this (i + 2) q (by omega) (by simp only [belowRels, List.length_cons]; omega) (by simpa [belowRels] using hi) ho hg

/-- The same for a compound selector of only `:has(...)`s, which is what Truncate leaves of `:root:has(...)`
    (step 1.a of sec-relativeselectormightapply). -/
theorem has_marks {rc : RCtx} {r : Rel} {e : TRef} {dir : Dir} {a : List Cx} {c : Cx} (hca : c ∈ a) (hc : combsOk c.rels = true)
    (hok : HasOk P env rc e c) {q : Rel} (hq : q ∈ truncate env c) (ho : q.isOuterGlobal = false) (hg : q.isGlobal = false) :
    ∀ (ss : List Simple), (∀ s ∈ ss, ∃ b, s = .pc "has" b) → .pc "has" (some a) ∈ ss → ∀ n, cmpCost rc ss ≤ n →
      (simplesApplyP P env n r rc e dir ss).1 = true → q.id ∈ (simplesApplyP P env n r rc e dir ss).2.rels := by
  intro ss
  induction ss with
  | nil => intro _ h; simp at h
  | cons s ss ih =>
    intro hall hmem n hn hm
    obtain ⟨n, rfl⟩ : ∃ N, n = N + 1 := ⟨n - 1, by simp only [cmpCost] at hn; omega⟩
    have ih := ih (fun s hs => hall s (List.mem_cons_of_mem _ hs))
    obtain ⟨b, rfl⟩ := hall s (by simp)
    cases b with
    | none =>
      rw [simples_basic P env n r rc e dir ss _ (by simp [special])] at hm ⊢
      split at hm
      · rename_i hb
        rw [ite_eq_left hb]
        exact ih (by simpa using hmem) n (by simp only [cmpCost, cT] at hn ⊢; omega) hm
      · simp at hm
    | some b =>
      rw [simples_has] at hm ⊢
      unfold someOf at hm ⊢
      split at hm
      · rename_i hb
        rw [ite_eq_left hb]
        simp only [Marks.rels_append, List.mem_append]
        rcases List.mem_cons.mp hmem with h | h
        · left
          cases h
          have h1 := cL_mem (rCost rc.tail) (gCost rc) hca
          have h2 := cR_truncate (rCost rc.tail) (gCost rc) env c
          have h3 := cR_length (rCost rc.tail) (gCost rc) c.rels
          simp only [cmpCost, cT, cS] at hn
          refine foldl_append_rels _ _ _ (Or.inr ⟨_, List.mem_map_of_mem hca, ?_⟩)
          exact hasArg_marks hc (by omega) ((hasArg_iff (by omega) e).mpr hok) hq ho hg
        · exact Or.inr (ih h n (by simp only [cmpCost, cT] at hn ⊢; omega) hm)
      · simp at hm

/-- **css.global.root: `p` in `:root:has(p)` is scoped.** Let a rule of the style sheet, at any depth, have the selector
    `r`, one relative selector with `:root` that is not global-like, and let `r` possibly match when the analysis is at an
    element `e` of the component. For every `:has(a)` in `r` and every argument `c` that might match there, every ordinary
    relative selector `q` of `c` with a type, class, id or attribute selector receives the scope requirement. So
    `:root:has(p)` matches only if there is a `p` that bears the scope (`global_root`, with `allows` for `:has(...)`). -/
theorem root_has_scoped {rc : RCtx} {sel : List Cx} {block : List Item} (hat : RuleAt [] sheet rc sel block) {i : Nat} {r : Rel}
    (hc : ⟨i, [r]⟩ ∈ sel) (hroot : r.sels.any (Simple.isPC "root") = true) (hkeep : keeps (envOf sheet false) r = true)
    {e : TRef} (he : e ∈ elements t) {a : List Cx} (ha : .pc "has" (some a) ∈ r.sels)
    (hm : Might P (envOf sheet false) (sel :: rc) (rootHas (envOf sheet false) r) e .bwd)
    {c : Cx} (hca : c ∈ a) (hk : combsOk c.rels = true) (hok : HasOk P (envOf sheet false) (sel :: rc) e c)
    {q : Rel} (hq : q ∈ c.rels) (h1 : q.isGlobal = false) (h2 : (envOf sheet false).globalLike q = false)
    (ho : q.sels.any isOutside = false) (hn : .nest ∉ q.sels) {s : Simple} (hs : s ∈ q.sels) (hp : s.isPseudo = false) :
    receives (pruneU P sheet t).rels q = true := by
  have hqroot : q.sels.any (Simple.isPC "root") = false := by
    rw [List.any_eq_false] at ho ⊢
    intro x hx h
    refine ho x hx ?_
    cases x <;> simp [Simple.isPC, isOutside] at h ⊢
    simp [h]
  have hO := ordinary_named (envOf sheet false) (sel :: rc) q s hs hp (by rintro rfl; exact hn hs) h1 h2 hqroot
  have hlike : (envOf sheet false).globalLike r = false := by
    simp only [keeps, Bool.and_eq_true, Bool.not_eq_true'] at hkeep; exact hkeep.1.1
  have hsels : (rootHas (envOf sheet false) r).sels = r.sels.filter (Simple.isPC "has") := by
    unfold rootHas; simp [hroot, hlike]
  have hid : (rootHas (envOf sheet false) r).id = r.id := by unfold rootHas; split <;> rfl
  have ht : truncate (envOf sheet false) ⟨i, [r]⟩ = [rootHas (envOf sheet false) r] := by
    rw [truncate_eq]; simp [List.zipIdx_cons, hkeep]
  obtain ⟨L, k, hL⟩ : ∃ L k, matchingSelectors (envOf sheet false) (sel :: rc) ⟨i, [r]⟩ =
      L ++ [⟨r.id, k, (rootHas (envOf sheet false) r).sels⟩] := by
    unfold matchingSelectors
    simp only [ht]
    split
    · exact ⟨[nestRel], _, by rw [← hid]; rfl⟩
    · exact ⟨[], (rootHas (envOf sheet false) r).comb, by rw [← hid]; generalize rootHas _ r = x; cases x; rfl⟩
  have hmark : q.id ∈ (pruneU P sheet t).rels := by
    have c1 := ruleAt_cost hat
    have c2 := matching_cost (env := envOf sheet false) (rc := rc) hc
    rw [hL] at c2
    simp only [selCost, cR_append, List.tail_cons] at c2
    have c3 : cmpCost (sel :: rc) (rootHas (envOf sheet false) r).sels + 4 ≤ itemsCost [] sheet := by
      simp only [cR, cmpCost, List.tail_cons] at c2 ⊢; omega
    obtain ⟨F, hF⟩ : ∃ F, itemsCost [] sheet = F + 1 + 1 := ⟨itemsCost [] sheet - 2, by omega⟩
    refine List.mem_append_left _ ((prune_at P (envOf sheet false) (itemsCost [] sheet) (elements t) hat _ hc e he).1 _ ?_)
    rw [hL, hF]
    refine apply_last P _ (F + 1) L _ _ e _ ?_
    rw [mightApplyP]
    refine has_marks hca hk hok ((truncate_spec _ c hk).2.2 q hq h1 h2 hqroot) hO.notOuter h1 (rootHas (envOf sheet false) r).sels ?_ ?_ F (by omega) ?_
    · intro s hs
      rw [hsels] at hs
      have := (List.mem_filter.mp hs).2
      cases s <;> simp [Simple.isPC] at this
      exact ⟨_, by rw [this]⟩
    · rw [hsels]; exact List.mem_filter.mpr ⟨ha, by simp [Simple.isPC]⟩
    · have h := (might_fuel (P := P) (n := F + 1) (r := ⟨r.id, k, (rootHas (envOf sheet false) r).sels⟩) (rc := sel :: rc)
        (env := envOf sheet false) (by simp only; omega) e .bwd).mpr (hid ▸ (might_comb _ (rootHas (envOf sheet false) r) k e .bwd).mpr hm)
      rwa [mightApplyP] at h
  simp only [receives, Rel.getsScope, h1, noScope_named ho hs hp, Bool.not_false, Bool.true_and, Bool.and_true, Bool.and_eq_true, List.contains_iff_mem]
  refine ⟨⟨hmark, ?_⟩, ?_⟩
  · split
    · rename_i heq; rw [heq, List.mem_singleton] at hs; subst hs; simp [Simple.isPseudo] at hp
    · rename_i heq; rw [heq, List.mem_singleton] at hs; subst hs; simp [Simple.isPseudo] at hp
    · rfl
  · rw [Bool.not_eq_true', List.any_eq_false]
    intro x hx h
    cases x <;> simp at h
    exact hn hx

end SvelteStyle.Pkg17Styling07
