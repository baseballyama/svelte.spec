/-
  Annex D.8 (SvelteStyle), work package 17-styling-07: the rules of the effective style sheet that nested rules give
  (css.nesting.scope, css.nesting.implicit, css.global.block-nested, css.global.block): the list that `&` stands for in
  them is the selector list of the rule that the parent rule gives. Also `p` in `:root:has(p) q` (css.global.root), and
  `:global(...)` in the arguments of pseudo-classes (css.global.fn), for the marks that PruneStyleSheet gives.
  See spec/93-annex-d-formal/08-style.md.
-/
import SvelteStyle.Pkg17Styling07Has

namespace SvelteStyle.Pkg17Styling07

open SvelteStyle SvelteStyle.Pkg17Styling08 SvelteStyle.Pkg17Styling05

/-! ## Nested rules in the effective style sheet -/

section
variable {m : Marks} {rc rc1 : RCtx} {items block1 block : List Item} {sel1 sel : List Cx}

/-- A kept rule that is no global block rule gives a rule with the selector list `Pr`, and `Pr` is the list for `&` with which
    the rules of its block are computed: they are all in the effective style sheet (sec-effective-style-sheet). -/
theorem kept_block (env : Env) (h : KeptAt m.used rc items rc1 sel1 block1) (hu : (usedOf m.used sel1).isEmpty = false)
    (hg : isGlobalBlockRule sel1 = false) : ∀ (Q : Option (List Cx)) (b : Bool), ∃ Pr b1,
      ⟨Pr, propsOf block1⟩ ∈ effItemsG env m Q b false items ∧
      ∀ x ∈ effItemsG env m (some Pr) b1 false block1, x ∈ effItemsG env m Q b false items := by
  induction h with
  | here h =>
    intro Q b
    exact ⟨_, _, effItemsG_here env m Q b _ _ hu (lone_not_block hg) _ h, fun x hx => effItemsG_sub env m Q b _ _ hu hg x hx _ h⟩
  | nested h hg2 hu2 _ ih =>
    intro Q b
    obtain ⟨Pr, b1, h1, h2⟩ := ih hu hg _ _
    exact ⟨Pr, b1, effItemsG_sub env m Q b _ _ hu2 hg2 _ h1 _ h, fun x hx => effItemsG_sub env m Q b _ _ hu2 hg2 _ (h2 x hx) _ h⟩

/-- **A nested rule is matched through the rule that its parent rule gives** (css.nesting.scope, css.nesting.implicit,
    css.global.block-nested): for a rule in the block of a kept rule at any depth, the effective style sheet has a rule for the parent,
    with a selector list `Pr`, and a rule for the nested rule, which applies to the elements that `elems` gives with this same
    `Pr` as the parent rule. -/
theorem nested_applies (env : Env) (h : KeptAt m.used rc items rc1 sel1 block1) (hu1 : (usedOf m.used sel1).isEmpty = false)
    (hg : isGlobalBlockRule sel1 = false) (hin : (sel, block) ∈ rulesIn block1) (hu : (usedOf m.used sel).isEmpty = false)
    (hl : isLoneGlobal sel = false) (Q : Option (List Cx)) (b : Bool) :
    ∃ Pr, ⟨Pr, propsOf block1⟩ ∈ effItemsG env m Q b false items ∧ ∃ R ∈ effItemsG env m Q b false items, R.props = propsOf block ∧
      ∀ {α : Type} (o : Opq α) (p : Pos α), (R.sel.any fun x => matchCx o x p) = true ↔
        ∃ c ∈ usedOf m.used sel, elems o (some Pr) (unusedArgs m.used sel) m.rels c p = true := by
  obtain ⟨Pr, b1, h1, h2⟩ := kept_block env h hu1 hg Q b
  refine ⟨Pr, h1, _, h2 _ (effItemsG_here env m (some Pr) b1 _ _ hu hl _ hin), rfl, ?_⟩
  intro α o p
  rw [List.any_flatMap, List.any_eq_true]
  simp only [eff_matches]

/-- The contents of a used lone global block are in the effective style sheet. -/
theorem effItemsG_lone (env : Env) (m : Marks) (Q : Option (List Cx)) (b : Bool) (sel : List Cx) (bl : List Item)
    (hu : (usedOf m.used sel).isEmpty = false) (hl : isLoneGlobal sel = true) (x : FlatRule) (hx : x ∈ effItemsG env m Q b true bl) :
    ∀ (items : List Item), (sel, bl) ∈ rulesIn items → x ∈ effItemsG env m Q b false items
  | [], h => by rw [rulesIn] at h; simp at h
  | .rule sel' block :: is, h => by
    rw [rulesIn, List.mem_cons] at h
    rw [effItemsG]
    simp only [Bool.false_eq_true, ↓reduceIte]
    rcases h with h | h
    · cases h
      simp only [hu, hl, Bool.false_eq_true, ↓reduceIte]
      exact List.mem_append_left _ hx
    · have := effItemsG_lone env m Q b sel bl hu hl x hx is h
      split
      · exact this
      · split
        · exact List.mem_append_right _ this
        · exact List.mem_append_right _ this
  | .at n p (some bk) :: is, h => by
    rw [rulesIn, List.mem_append] at h
    rw [effItemsG, List.mem_append]
    rcases h with h | h
    · left
      split at h
      · simp at h
      · rename_i hk
        rw [ite_eq_right hk]
        exact effItemsG_lone env m Q b sel bl hu hl x hx bk h
    · exact Or.inr (effItemsG_lone env m Q b sel bl hu hl x hx is h)
  | .at n p none :: is, h => by
    simp only [rulesIn] at h
    simp only [effItemsG]; exact effItemsG_lone env m Q b sel bl hu hl x hx is h
  | .decl p v :: is, h => by
    simp only [rulesIn] at h
    simp only [effItemsG]; exact effItemsG_lone env m Q b sel bl hu hl x hx is h

theorem ruleAt_in (h : KeptAt m.used rc items rc1 sel1 block1) (hg : isGlobalBlockRule sel1 = false) (hin : (sel, block) ∈ rulesIn block1) :
    RuleAt rc items (sel1 :: rc1) sel block := by
  induction h with
  | here h => exact .nested h hg (.here hin)
  | nested h hg2 _ _ ih => exact .nested h hg2 (ih hg hin)

variable {P : AParams} {sheet : List Item} {t : List Node}

/-- **css.global.block-nested, `div { :global { ... } }`,** and css.global.block at the top level. The rules in a lone
    global block apply as plain CSS gives them, for the marks of the analysis: at the top level as they are; in the block of a
    kept rule at any depth as rules nested in the rule, with the selector list `Pr`, that the effective style sheet has for the
    parent rule. -/
theorem lone_applies (hl : isLoneGlobal sel = true) (Q : Option (List Cx)) (b : Bool) :
    ((sel, block) ∈ rulesIn sheet → ∀ x ∈ cssItems Q (unwrapI Q.isSome b block),
      x ∈ effItemsG (envOf sheet) (pruneU P sheet t) Q b false sheet) ∧
    (KeptAt (pruneU P sheet t).used [] sheet rc1 sel1 block1 → (usedOf (pruneU P sheet t).used sel1).isEmpty = false →
      isGlobalBlockRule sel1 = false → (sel, block) ∈ rulesIn block1 →
      ∃ Pr b1, ⟨Pr, propsOf block1⟩ ∈ effItemsG (envOf sheet) (pruneU P sheet t) Q b false sheet ∧
        ∀ x ∈ cssItems (some Pr) (unwrapI true b1 block), x ∈ effItemsG (envOf sheet) (pruneU P sheet t) Q b false sheet) := by
  constructor
  · intro hin x hx
    rw [← inGlobal_css (envOf sheet) (pruneU P sheet t)] at hx
    exact effItemsG_lone _ _ Q b sel block (lone_used (.here hin) hl) hl x hx _ hin
  · intro h hu hg hin
    obtain ⟨Pr, b1, h1, h2⟩ := kept_block (envOf sheet) h hu hg Q b
    refine ⟨Pr, b1, h1, fun x hx => h2 x ?_⟩
    have hx : x ∈ cssItems (some Pr) (unwrapI (some Pr).isSome b1 block) := hx
    rw [← inGlobal_css (envOf sheet) (pruneU P sheet t)] at hx
    exact effItemsG_lone _ _ (some Pr) b1 sel block (lone_used (ruleAt_in h hg hin) hl) hl x hx _ hin

end

/-! ## `:root:has(p)` anywhere in a selector -/

/-- What ApplySelector did with a relative selector that takes part in a match: it might match some element, and the marks
    of that comparison are among those of the whole; or the match rests on EveryIsGlobal for it (sec-applycombinator).
    The fuels are at least `N`. -/
def Reached (P : AParams) (env : Env) (rc : RCtx) (N : Nat) (k : Marks) (r : Rel) : Prop :=
  (∃ f e, N ≤ f ∧ (mightApplyP P env f r rc e .bwd).1 = true ∧ ∀ j ∈ (mightApplyP P env f r rc e .bwd).2.rels, j ∈ k.rels) ∨
    ∃ f, N ≤ f ∧ isGlobalFM env f r rc = true

theorem Reached.mono {P : AParams} {env : Env} {rc : RCtx} {N : Nat} {k k' : Marks} {r : Rel} (h : Reached P env rc N k r)
    (hk : ∀ j ∈ k.rels, j ∈ k'.rels) : Reached P env rc N k' r := by
  rcases h with ⟨f, e, h1, h2, h3⟩ | h
  · exact Or.inl ⟨f, e, h1, h2, fun j hj => hk j (h3 j hj)⟩
  · exact Or.inr h

/-- When ApplySelector, backwards from an element, is true for the first `to` relative selectors of a complex selector, each of
    them is `Reached` (sec-applyselector, sec-applycombinator). -/
theorem apply_reached (P : AParams) (env : Env) (rc : RCtx) (sels : List Rel) (hl : Linked sels)
    (N : Nat) : ∀ (to fuel : Nat) (e : TRef), to ≤ sels.length → 2 * to + N ≤ fuel →
      (applySelectorP P env fuel sels rc e .bwd 0 to).1 = true →
      ∀ i r, i < to → sels[i]? = some r →
        Reached P env rc N (applySelectorP P env fuel sels rc e .bwd 0 to).2 r := by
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
      have hin : Reached P env rc N (applyCombinatorP P env fuel r0 sels 0 to rc e .bwd).2 r := by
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
            Reached P env rc N ((cands.map fun p => applySelectorP P env fuel sels rc p .bwd 0 to).foldl
              (fun (acc : Marks) (x : Bool × Marks) => acc ++ x.2) Marks.empty) r := by
          intro cands b h
          rw [Bool.or_eq_true, Bool.and_eq_true] at h
          rcases h with h | h
          · rw [List.any_eq_true] at h
            obtain ⟨x, hx, hx1⟩ := h
            obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hx
            exact (ih fuel p (by omega) (by omega) hx1 i r hlt hr).mono fun j hj => foldl_append_rels _ _ _ (Or.inr ⟨_, hx, hj⟩)
          · exact Or.inr (glob h.2)
        have sib : ∀ (sibs : List Entry) (b : Bool),
            ((sibs.map fun (s, _) => match s with
              | .comp => (to - 0 == 1 && (sels[0]?.map Rel.isGlobal).getD false, ({} : Marks))
              | .el p => applySelectorP P env fuel sels rc p .bwd 0 to).any (·.1) ||
              (b && everyIsGlobal env fuel sels 0 to rc)) = true →
            Reached P env rc N ((sibs.map fun (s, _) => match s with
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
              refine Or.inr ⟨N + 1, by omega, ?_⟩
              rw [isGlobalFM]
              simp only [Option.map_some, Option.getD_some] at h2
              simp [h2]
            | el p =>
              exact (ih fuel p (by omega) (by omega) hx1 i r hlt hr).mono fun j hj => foldl_append_rels _ _ _ (Or.inr ⟨_, hx, hj⟩)
          · exact Or.inr (glob h.2)
        have hm' := hm
        rw [applyCombinatorP] at hm' ⊢
        simp only [hc] at hm' ⊢
        cases c with
        | column => exact absurd rfl hcol
        | desc => exact anc _ _ hm'
        | child => exact anc _ _ hm'
        | next => exact sib _ _ hm'
        | sub => exact sib _ _ hm'
      refine hin.mono fun j hj => ?_
      rw [Marks.rels_append, Marks.rels_append]
      simp [hj]
    · -- the last relative selector
      rw [hr] at hr0
      cases hr0
      refine Or.inl ⟨fuel, e, by omega, by rw [hma], fun j hj => ?_⟩
      rw [hma] at hj
      rw [Marks.rels_append, Marks.rels_append]
      simp [show j ∈ k1.rels from hj]

theorem takeWhile_all {β : Type} {f : β → Bool} : ∀ {l : List β}, (∀ x ∈ l, f x = true) → l.takeWhile f = l
  | [], _ => rfl
  | x :: xs, h => by rw [List.takeWhile_cons, h x (by simp), takeWhile_all fun y hy => h y (List.mem_cons_of_mem _ hy)]; rfl

section
variable {P : AParams} {sheet : List Item} {t : List Node}

/-- **css.global.root: `p` in `:root:has(p)` is scoped, wherever this stands** (`:root:has(p) q`, `:root:has(p) > :global(body)`).
    Let the selector `c` of a rule at any depth possibly match an element of the component (so that it is used), and let `r` be a
    relative selector of it with `:root` that is not global-like. In every `:has(a)` of `r` there is an argument of which every ordinary
    relative selector with a type, class, id or attribute selector receives the scope requirement; so `p` in `:root:has(p)` does. (An
    argument of a list that matches nothing in the component is unused and removed; `root_has_scoped` is about each argument.) -/
theorem root_has_anywhere {rc : RCtx} {sel : List Cx} {block : List Item} (hat : RuleAt [] sheet rc sel block) {c : Cx} (hc : c ∈ sel)
    (hk : combsOk c.rels = true) {e : TRef} (he : e ∈ elements t)
    (ha : Applies P (envOf sheet false) (sel :: rc) (matchingSelectors (envOf sheet false) (sel :: rc) c) e .bwd)
    {r : Rel} (hr : r ∈ c.rels) (hroot : r.sels.any (Simple.isPC "root") = true) (hkeep : keeps (envOf sheet false) r = true)
    {a : List Cx} (hm : .pc "has" (some a) ∈ r.sels) (hka : ∀ c ∈ a, combsOk c.rels = true) :
    ∃ c' ∈ a, ∀ q ∈ c'.rels, q.isGlobal = false → (envOf sheet false).globalLike q = false → q.sels.any isOutside = false →
      .nest ∉ q.sels → (∃ s ∈ q.sels, s.isPseudo = false) → receives (pruneU P sheet t).rels q = true := by
  obtain ⟨k, hq⟩ := matching_keeps (envOf sheet false) (sel :: rc) c hr hkeep
  have hlike : (envOf sheet false).globalLike r = false := by
    simp only [keeps, Bool.and_eq_true, Bool.not_eq_true'] at hkeep; exact hkeep.1.1
  have hsels : (rootHas (envOf sheet false) r).sels = r.sels.filter (Simple.isPC "has") := by
    unfold rootHas; simp [hroot, hlike]
  rw [hsels] at hq
  have hall : ∀ s ∈ r.sels.filter (Simple.isPC "has"), ∃ b, s = .pc "has" b := by
    intro s hs
    have := (List.mem_filter.mp hs).2
    cases s <;> simp [Simple.isPC] at this
    exact ⟨_, by rw [this]⟩
  have hmem : .pc "has" (some a) ∈ r.sels.filter (Simple.isPC "has") := List.mem_filter.mpr ⟨hm, by simp [Simple.isPC]⟩
  have hab : (envOf sheet false).afterBlock.contains r.id = false := by
    simp only [Env.globalLike, Bool.or_eq_false_iff] at hlike; exact hlike.1
  generalize r.sels.filter (Simple.isPC "has") = l at hq hall hmem
  have hng : ¬ Glob (envOf sheet false) (sel :: rc) ⟨r.id, k, l⟩ := by
    unfold Glob
    rw [Nat.add_comm, globalFM_succ]
    have h1 : Rel.isGlobal ⟨r.id, k, l⟩ = false := by
      cases l with
      | nil => simp at hmem
      | cons s ss => obtain ⟨b, rfl⟩ := hall s (by simp); simp [Rel.isGlobal, selsGlobal]
    have h2 : (envOf sheet false).globalLike ⟨r.id, k, l⟩ = false := by
      have h0 : l.any (Simple.isPC "root") = false := by
        rw [List.any_eq_false]
        intro x hx h
        obtain ⟨b, rfl⟩ := hall x hx
        simp [Simple.isPC] at h
      cases l with
      | nil => simp at hmem
      | cons s ss =>
        obtain ⟨b, rfl⟩ := hall s (by simp)
        simp only [Env.globalLike, hab, Rel.globalLikeOwn, h0, Bool.false_and, Bool.or_false, Bool.false_or]
        simp
    have h3 : l.any (Pkg17Styling05.globS (envOf sheet false) (cT (gCost (sel :: rc).tail) 0 l) (sel :: rc)) = false := by
      rw [List.any_eq_false]
      intro x hx h
      obtain ⟨b, rfl⟩ := hall x hx
      cases b <;> simp [Pkg17Styling05.globS] at h
    simp only [h1, h2, h3, Bool.and_false, Bool.or_self, Bool.false_eq_true, not_false_eq_true]
  obtain ⟨_, h2, _⟩ := matching_spec (envOf sheet false) (sel :: rc) c hk
  generalize hL : matchingSelectors (envOf sheet false) (sel :: rc) c = L at ha hq h2
  let N := 1 + cT (gCost rc) 0 l + (1 + cmpCost (sel :: rc) l)
  let F := selCost (sel :: rc) L + 2 * L.length + N
  have hf : applySelectorP P (envOf sheet false) F L (sel :: rc) e .bwd 0 L.length = applyC P (envOf sheet false) (sel :: rc) L e .bwd :=
    apply_fuel (by omega) e .bwd
  obtain ⟨i, hi⟩ := List.mem_iff_getElem?.mp hq
  have hlt : i < L.length := (List.getElem?_eq_some_iff.mp hi).1
  have hT := apply_reached P (envOf sheet false) (sel :: rc) L h2 N L.length F e (Nat.le_refl _) (by omega) (by rw [hf]; exact ha) i _ hlt hi
  rcases hT with ⟨f, e', hNf, hm1, hsub⟩ | ⟨f, hNf, h⟩
  · obtain ⟨f, rfl⟩ : ∃ G, f = G + 1 := ⟨f - 1, by omega⟩
    rw [mightApplyP] at hm1 hsub
    have hcost : cmpCost (sel :: rc) l ≤ f := by omega
    have hok := (simples_iff (P := P) ⟨r.id, k, l⟩ (sel :: rc) e' .bwd l (by
      intro _ a ha; obtain ⟨b, hb⟩ := hall _ ha; simp at hb) f hcost).mp hm1 (.pc "has" (some a)) (by
        have : l.takeWhile (fun s => !s.isBareGlobal) = l := by
          refine takeWhile_all fun s hs => ?_
          obtain ⟨b, rfl⟩ := hall s hs; cases b <;> simp [Simple.isBareGlobal]
        rw [this]; exact hmem)
    simp only [SimpleOk, ↓reduceIte] at hok
    obtain ⟨c', hc', hok⟩ := hok
    refine ⟨c', hc', ?_⟩
    intro q hq' g1 g2 ho hn ⟨s, hs, hp⟩
    have hqroot : q.sels.any (Simple.isPC "root") = false := by
      rw [List.any_eq_false] at ho ⊢
      intro x hx h
      refine ho x hx ?_
      cases x <;> simp [Simple.isPC, isOutside] at h ⊢
      simp [h]
    have hO := ordinary_named (envOf sheet false) (sel :: rc) q s hs hp (by rintro rfl; exact hn hs) g1 g2 hqroot
    have hmark : q.id ∈ (pruneU P sheet t).rels := by
      have hin := hsub _ (has_marks hc' (hka c' hc') hok ((truncate_spec _ c' (hka c' hc')).2.2 q hq' g1 g2 hqroot) hO.notOuter g1 l hall hmem f hcost hm1)
      rw [hf] at hin
      have h1 := ruleAt_cost hat
      have h3 := matching_cost (env := envOf sheet false) (rc := rc) hc
      refine List.mem_append_left _ ((prune_at P (envOf sheet false) (itemsCost [] sheet) (elements t) hat c hc e he).1 _ ?_)
      rw [apply_fuel (by omega), hL]; exact hin
    simp only [receives, Rel.getsScope, g1, noScope_named ho hs hp, Bool.not_false, Bool.true_and, Bool.and_true, Bool.and_eq_true, List.contains_iff_mem]
    refine ⟨⟨hmark, ?_⟩, ?_⟩
    · split
      · rename_i heq; rw [heq, List.mem_singleton] at hs; subst hs; simp [Simple.isPseudo] at hp
      · rename_i heq; rw [heq, List.mem_singleton] at hs; subst hs; simp [Simple.isPseudo] at hp
      · rfl
    · rw [Bool.not_eq_true', List.any_eq_false]
      intro x hx h
      cases x <;> simp at h
      exact hn hx
  · exact absurd ((glob_fuel (rc := sel :: rc) (r := ⟨r.id, k, l⟩) (show _ ≤ f by simp only [List.tail_cons]; omega)).mp h) hng

/-! ## `:global(...)` in arguments -/

/-- The complex selector is in the arguments of a pseudo-class of the relative selectors, at any depth
    (sec-style-sheet-abstract-syntax). -/
inductive InArgs (c : Cx) : List Rel → Prop
  | here {l r n a} : r ∈ l → .pc n (some a) ∈ r.sels → c ∈ a → InArgs c l
  | deep {l r n a c1} : r ∈ l → .pc n (some a) ∈ r.sels → c1 ∈ a → InArgs c c1.rels → InArgs c l

theorem mem_idsL {i : Nat} : ∀ {a : List Cx}, i ∈ idsL a ↔ ∃ c ∈ a, i ∈ idsR c.rels
  | [] => by simp [idsL]
  | ⟨_, rels⟩ :: cs => by rw [idsL, List.mem_append, mem_idsL]; simp

theorem mem_idsSs {i : Nat} : ∀ {l : List Simple}, i ∈ idsSs l ↔ ∃ s ∈ l, i ∈ idsS s
  | [] => by simp [idsSs]
  | s :: ss => by rw [idsSs, List.mem_append, mem_idsSs]; simp

theorem mem_idsR {i : Nat} : ∀ {l : List Rel}, i ∈ idsR l ↔ ∃ r ∈ l, i = r.id ∨ i ∈ idsSs r.sels
  | [] => by simp [idsR]
  | ⟨_, _, _⟩ :: rs => by rw [idsR, List.mem_append, mem_idsR]; simp

theorem mem_silentL {i : Nat} : ∀ {a : List Cx}, i ∈ silentL a ↔ ∃ c ∈ a, i ∈ silentR c.rels
  | [] => by simp [silentL]
  | ⟨_, rels⟩ :: cs => by rw [silentL, List.mem_append, mem_silentL]; simp

theorem mem_silentSs {i : Nat} : ∀ {l : List Simple}, i ∈ silentSs l ↔ ∃ s ∈ l, i ∈ silentS s
  | [] => by simp [silentSs]
  | s :: ss => by rw [silentSs, List.mem_append, mem_silentSs]; simp

theorem mem_silentR {i : Nat} : ∀ {l : List Rel}, i ∈ silentR l ↔ ∃ r ∈ l, i ∈ silentSs r.sels
  | [] => by simp [silentR]
  | ⟨_, _, _⟩ :: rs => by rw [silentR, List.mem_append, mem_silentR]; simp

theorem mem_silentN {i : Nat} : ∀ {a : List Cx}, (∃ c ∈ a, ∃ r ∈ c.rels, i ∈ idsSs r.sels) → i ∈ silentN a
  | [], h => by simp at h
  | ⟨_, rels⟩ :: cs, h => by
    obtain ⟨c, hc, r, hr, hi⟩ := h
    rw [silentN, List.mem_append]
    rcases List.mem_cons.mp hc with rfl | hc
    · left
      split
      · exact mem_idsR.mpr ⟨r, hr, Or.inr hi⟩
      · exact List.mem_flatMap.mpr ⟨r, hr, hi⟩
    · exact Or.inr (mem_silentN ⟨c, hc, r, hr, hi⟩)

theorem silent_idsSs {i : Nat} {r : Rel} (h : i ∈ silentSs r.sels) : i ∈ idsSs r.sels := silent_Ss r.sels i h

/-- What the analysis never marks in an argument, it never marks in the whole selector. -/
theorem silent_args {c : Cx} {l : List Rel} (h : InArgs c l) {i : Nat} (hi : i ∈ silentR c.rels) : i ∈ silentR l := by
  have up : ∀ {l : List Rel} {r : Rel} {n : String} {a : List Cx} {c : Cx}, r ∈ l → .pc n (some a) ∈ r.sels → c ∈ a →
      i ∈ silentR c.rels → i ∈ silentR l := by
    intro l r n a c hr hs hc hi
    refine mem_silentR.mpr ⟨r, hr, mem_silentSs.mpr ⟨_, hs, ?_⟩⟩
    rw [silentS]
    split
    · obtain ⟨q, hq, hi⟩ := mem_silentR.mp hi
      exact mem_silentN ⟨c, hc, q, hq, silent_idsSs hi⟩
    · exact mem_silentL.mpr ⟨c, hc, hi⟩
  induction h with
  | here hr hs hc => exact up hr hs hc hi
  | deep hr hs hc _ ih => exact up hr hs hc ih

theorem inArgs_occ {env : Env} {rc : RCtx} {c : Cx} {l : List Rel} (h : InArgs c l) : ∀ path x, ∃ o ∈ occR env rc path x l, o.c = c := by
  induction h with
  | here hr hs hc =>
    intro path x
    exact ⟨_, mem_occR.mpr ⟨_, hr, mem_occS.mpr ⟨_, hs, _, _, _, rfl, mem_occL.mpr ⟨_, hc, Or.inl rfl⟩⟩⟩, rfl⟩
  | deep hr hs hc _ ih =>
    intro path x
    obtain ⟨o, ho, h⟩ := ih _ _
    exact ⟨o, mem_occR.mpr ⟨_, hr, mem_occS.mpr ⟨_, hs, _, _, _, rfl, mem_occL.mpr ⟨_, hc, Or.inr ho⟩⟩⟩, h⟩

variable {α : Type} (o : Opq α) (Q : Option (List Cx))

/-- **css.global.fn in the arguments of a pseudo-class,** for the marks of the analysis (`p:is(:global(.a) b)`,
    `p:has(> :global(i))`): `global_fn_marks` for a complex selector `c'` in arguments, at any depth, of a selector of a rule.
    `dL` and `dH` give the elements of the arguments by the same `dR`, from any `start`. -/
theorem global_fn_args (hu : Unique sheet) {rc : RCtx} {sel : List Cx} {block : List Item} (hat : RuleAt [] sheet rc sel block)
    {c c' : Cx} (hc : c ∈ sel) (hin : InArgs c' c.rels) {A B : List Rel} {r f : Rel} {j : Nat} {rest : List Rel} {others : List Simple}
    (hr : c'.rels = A ++ r :: B) (hs : r.sels = .pc "global" (some [⟨j, f :: rest⟩]) :: others) (hg : r.isGlobal = true)
    (hb : bareSs r.sels = false) (ho : others.all single = true) (hp : Bool) (start : Option (Pos α → Bool)) :
    let m := pruneU P sheet t
    let D := unusedArgs m.used sel
    dR o Q m.rels D hp start c'.rels none =
      dR o Q m.rels D hp start B
        (andS (plain o Q start (dR o Q m.rels D hp start A none) ({ f with comb := f.comb.or r.comb } :: rest))
          fun p => others.all fun x => allows o Q [] [] hp x p) := by
  intro m D
  have hrc : r ∈ c'.rels := by rw [hr]; simp
  rw [hr, global_fn o Q m.rels D hp start none A B r f j rest others hs hg hb ho]
  · intro i hi
    exact silent_unmarked (P := P) (t := t) hu (ruleAt_all hat c hc) i (silent_args hin (mem_silentR.mpr ⟨r, hrc, hi⟩))
  · intro j hj h
    obtain ⟨oc, hoc, he⟩ := inArgs_occ (env := envOf sheet false) (rc := sel :: rc) hin [] false
    have hocc := ruleAt_occ (envOf sheet false) hat _ (mem_occL.mpr ⟨c, hc, Or.inr hoc⟩)
    have hu := (global_arguments (P := P) (t := t) hocc (he ▸ hrc) (Or.inl hg) j ((argIds_deep _).2.2 r.sels (Nat.lt_succ_self _) j hj)).1
    have h := (List.mem_filter.mp h).2
    simp [m, hu] at h

/-- One argument of a lone `:global(...)` denotes what it denotes as it is written, in plain CSS. -/
theorem argElems_plain (hp : Bool) (start : Option (Pos α → Bool)) (r f : Rel) (i : Nat) (rest : List Rel) (p : Pos α) :
    argElems o Q hp start r ⟨i, f :: rest⟩ p = fin (plain o Q start none ({ f with comb := f.comb.or r.comb } :: rest)) p := rfl

/-- **css.global.fn-list in the arguments of a pseudo-class** (`p:is(:global(.a, .b c))`, `p:has(:global(.a, .b))`): an entry that
    is a single `:global(...)` stands for each of its arguments, as it is written, whatever the marks are: in `:is(...)`, `:where(...)`
    and `:not(...)` for the element itself, in `:has(...)` for an element related to it. -/
theorem global_fn_list_args (sc D : List Nat) (hp : Bool) (i j : Nat) (args : List Cx) (p : Pos α) (hi : i ∉ D) (hne : ∀ a ∈ args, a.rels ≠ []) :
    (dL o Q sc D hp [⟨i, [⟨j, none, [.pc "global" (some args)]⟩]⟩] p = true ↔ ∃ a ∈ args, fin (plain o Q none none a.rels) p = true) ∧
    (dH o Q sc D hp [⟨i, [⟨j, none, [.pc "global" (some args)]⟩]⟩] p = true ↔
      ∃ q ∈ p.all, ∃ a ∈ args, fin (plain o Q (some fun x => x.path == p.path) none a.rels) q = true) := by
  have hl : loneArgs [⟨j, none, [.pc "global" (some args)]⟩] = some (⟨j, none, [.pc "global" (some args)]⟩, args) := rfl
  have hD : D.contains i = false := by simpa using hi
  have key : ∀ (start : Option (Pos α → Bool)) (q : Pos α), (args.any fun a => argElems o Q hp start ⟨j, none, [.pc "global" (some args)]⟩ a q) = true ↔
      ∃ a ∈ args, fin (plain o Q start none a.rels) q = true := by
    intro start q
    rw [List.any_eq_true]
    refine exists_congr fun a => and_congr_right fun ha => ?_
    obtain ⟨k, rels⟩ := a
    cases rels with
    | nil => exact absurd rfl (hne _ ha)
    | cons f rest => rw [argElems_plain]; obtain ⟨_, k, _⟩ := f; cases k <;> exact Iff.rfl
  constructor
  · rw [dL, dL, hl, hD]; simpa using key none p
  · rw [dH, dH, hl, hD]
    simp only [Bool.not_false, Bool.true_and, Bool.or_false]
    rw [List.any_eq_true]
    exact exists_congr fun q => and_congr_right fun _ => key _ q

end
end SvelteStyle.Pkg17Styling07
