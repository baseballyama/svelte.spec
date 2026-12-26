/-
  Annex D.8 (SvelteStyle), work package 17-styling-07: which relative selectors PruneStyleSheet marks as
  scoped (sec-prunestylesheet). The relative selectors after a bare `:global` (css.global.block-inline) and
  those in single arguments of `:not(...)` never are; every ordinary relative selector of a complex selector
  that might match an element is (`Pkg17Styling08Marks`).
  See spec/93-annex-d-formal/08-style.md.
-/
import SvelteStyle.Pkg17Styling07Global

namespace SvelteStyle.Pkg17Styling07

open SvelteStyle SvelteStyle.Pkg17Styling08 SvelteStyle.Pkg17Styling05

/-! ## The relative selectors that a call can mark -/

mutual

/-- The relative selectors in the arguments of a simple selector that the analysis can mark: at any depth, but
    of the arguments of `:not(...)` only those of an argument with several relative selectors, themselves
    (step 1.c.iv of sec-relativeselectormightapply). -/
def canS : Simple → List Nat
  | .pc n (some a) => if n == "not" then canN a else canL a
  | _ => []

/-- `canS` for the arguments of `:not(...)`. -/
def canN : List Cx → List Nat
  | [] => []
  | ⟨_, rels⟩ :: cs => (if rels.length > 1 then rels.map (·.id) else []) ++ canN cs

/-- `canS` for complex selectors. -/
def canL : List Cx → List Nat
  | [] => []
  | ⟨_, rels⟩ :: cs => canR rels ++ canL cs

/-- `canS` for relative selectors, with their own numbers. -/
def canR : List Rel → List Nat
  | [] => []
  | ⟨i, _, sels⟩ :: rs => i :: canSs sels ++ canR rs

/-- `canS` for a compound selector. -/
def canSs : List Simple → List Nat
  | [] => []
  | s :: ss => canS s ++ canSs ss

end

theorem mem_canR {i : Nat} : ∀ {l : List Rel}, i ∈ canR l ↔ ∃ r ∈ l, i = r.id ∨ i ∈ canSs r.sels
  | [] => by simp [canR]
  | ⟨j, k, s⟩ :: rs => by rw [canR]; simp [@mem_canR i rs, or_assoc]

theorem mem_canSs {i : Nat} : ∀ {l : List Simple}, i ∈ canSs l ↔ ∃ s ∈ l, i ∈ canS s
  | [] => by simp [canSs]
  | s :: ss => by rw [canSs]; simp [@mem_canSs i ss]

theorem mem_canL {i : Nat} : ∀ {l : List Cx}, i ∈ canL l ↔ ∃ c ∈ l, i ∈ canR c.rels
  | [] => by simp [canL]
  | ⟨j, r⟩ :: cs => by rw [canL]; simp [@mem_canL i cs]

theorem mem_canN {i : Nat} : ∀ {l : List Cx}, i ∈ canN l ↔ ∃ c ∈ l, c.rels.length > 1 ∧ ∃ r ∈ c.rels, i = r.id
  | [] => by simp [canN]
  | ⟨j, r⟩ :: cs => by
    rw [canN]; simp only [List.mem_append, @mem_canN i cs, List.mem_cons, exists_eq_or_imp]
    refine or_congr ?_ Iff.rfl
    split
    · rename_i h; simp only [List.mem_map, h, true_and]; exact ⟨fun ⟨a, h1, h2⟩ => ⟨a, h1, h2.symm⟩, fun ⟨a, h1, h2⟩ => ⟨a, h1, h2.symm⟩⟩
    · rename_i h; simp [h]

/-- Truncate keeps relative selectors of the list, perhaps with fewer simple selectors. -/
theorem truncate_sub {env : Env} {c : Cx} {r : Rel} (h : r ∈ truncate env c) :
    ∃ q ∈ c.rels, r.id = q.id ∧ ∀ s ∈ r.sels, s ∈ q.sels := by
  unfold truncate at h
  simp only at h
  split at h
  · simp at h
  · obtain ⟨q, hq, rfl⟩ := List.mem_map.mp h
    refine ⟨q, List.mem_of_mem_take hq, ?_⟩
    split
    · exact ⟨rfl, fun s hs => (List.mem_filter.mp hs).1⟩
    · exact ⟨rfl, fun s hs => hs⟩

theorem can_sub {l l' : List Rel} (h : ∀ r ∈ l, ∃ q ∈ l', r.id = q.id ∧ ∀ s ∈ r.sels, s ∈ q.sels) : ∀ i ∈ canR l, i ∈ canR l' := by
  intro i hi
  obtain ⟨r, hr, hi⟩ := mem_canR.mp hi
  obtain ⟨q, hq, h1, h2⟩ := h r hr
  refine mem_canR.mpr ⟨q, hq, ?_⟩
  rcases hi with hi | hi
  · exact Or.inl (hi.trans h1)
  · obtain ⟨s, hs, hi⟩ := mem_canSs.mp hi
    exact Or.inr (mem_canSs.mpr ⟨s, h2 s hs, hi⟩)

section
variable {P : AParams} {env : Env} {V : Nat → Prop}

/-- Every relative selector that is marked is one of `V`. -/
def InV (V : Nat → Prop) (m : Marks) : Prop := ∀ i ∈ m.rels, V i

theorem inV_append {a b : Marks} (ha : InV V a) (hb : InV V b) : InV V (a ++ b) := by
  intro i hi
  rcases List.mem_append.mp (show i ∈ a.rels ++ b.rels from hi) with h | h
  · exact ha i h
  · exact hb i h

theorem inV_none {els used : List Nat} : InV V { els := els, used := used } := by intro i h; simp at h

theorem inV_foldl {β : Type} (f : Marks → β → Marks) (l : List β) (hf : ∀ acc, InV V acc → ∀ x ∈ l, InV V (f acc x)) :
    ∀ acc, InV V acc → InV V (l.foldl f acc) := by
  induction l with
  | nil => intro acc h; exact h
  | cons x xs ih => intro acc h; exact ih (fun acc h y hy => hf acc h y (List.mem_cons_of_mem _ hy)) _ (hf acc h x (by simp))

theorem inV_collect {l : List (Bool × Marks)} (h : ∀ x ∈ l, InV V x.2) : InV V (collect l) :=
  inV_foldl _ l (fun _ hacc x hx => inV_append hacc (h x hx)) _ inV_none

theorem inV_someOf {l : List (Bool × Marks)} {x : Bool × Marks} (h : ∀ x ∈ l, InV V x.2) (hx : InV V x.2) : InV V (someOf l x).2 := by
  unfold someOf
  split
  · exact inV_append (inV_collect h) hx
  · exact inV_collect h

theorem inV_ite {b : Bool} {m : Marks} (h : InV V m) : InV V (if b then m else {}) := by
  split
  · exact h
  · exact inV_none

/-- The relative selectors of the rules of a rule context that the analysis compares are in `V`. -/
def RcV (env : Env) (V : Nat → Prop) (rc : RCtx) : Prop :=
  ∀ k sel rest, rc.drop k = sel :: rest → ∀ c ∈ sel, ∀ i ∈ canR (truncate env c), V i

theorem can_matching (h0 : V 0) {rc : RCtx} {c : Cx} (h : ∀ i ∈ canR (truncate env c), V i) : ∀ i ∈ canR (matchingSelectors env rc c), V i := by
  unfold matchingSelectors
  simp only
  split
  · split
    · rename_i r rs heq
      rw [heq] at h
      obtain ⟨j, k, sels⟩ := r
      intro i hi
      rw [nestRel, canR, canR] at hi
      rw [canR] at h
      simp only [canSs, canS, List.append_nil, List.singleton_append, List.mem_cons] at hi
      rcases hi with rfl | hi
      · exact h0
      · exact h i (by simpa using hi)
    · intro i hi; simp [canR] at hi
  · exact h

/-- What ApplySelector, ApplyCombinator and RelativeSelectorMightApply mark is among the relative selectors that they
    are called with, those in the arguments, and those of the rules around (sec-applyselector,
    sec-applycombinator, sec-relativeselectormightapply). -/
theorem marks_in (h0 : V 0) : ∀ n : Nat,
    (∀ l rc e dir frm to, (∀ i ∈ canR l, V i) → RcV env V rc → InV V (applySelectorP P env n l rc e dir frm to).2) ∧
    (∀ r l frm to rc e dir, (∀ i ∈ canR l, V i) → RcV env V rc → InV V (applyCombinatorP P env n r l frm to rc e dir).2) ∧
    (∀ r rc e dir, (∀ i ∈ canSs r.sels, V i) → RcV env V rc → InV V (mightApplyP P env n r rc e dir).2) ∧
    (∀ r rc e dir ss, (∀ i ∈ canSs ss, V i) → RcV env V rc → InV V (simplesApplyP P env n r rc e dir ss).2) := by
  intro n
  induction n with
  | zero =>
    refine ⟨?_, ?_, ?_, ?_⟩ <;> intros
    · rw [applySelectorP]; exact inV_none
    · rw [applyCombinatorP]; exact inV_none
    · rw [mightApplyP]; exact inV_none
    · rw [simplesApplyP]; exact inV_none
  | succ n ih =>
    obtain ⟨ihA, ihC, ihM, ihS⟩ := ih
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro l rc e dir frm to hl hrc
      rw [applySelectorP.eq_def]
      by_cases hlt : to ≤ frm
      · simp only [hlt, ↓reduceIte]; exact inV_none
      · simp only [hlt, ↓reduceIte]
        have hget : ∀ idx : Nat, V (l[idx]?.getD univRel).id ∧ ∀ i ∈ canSs (l[idx]?.getD univRel).sels, V i := by
          intro idx
          cases hx : l[idx]? with
          | none => exact ⟨h0, by intro i hi; simp [univRel, canSs, canS] at hi⟩
          | some r =>
            have hr := List.mem_of_getElem? hx
            exact ⟨hl _ (mem_canR.mpr ⟨r, hr, Or.inl rfl⟩), fun i hi => hl i (mem_canR.mpr ⟨r, hr, Or.inr hi⟩)⟩
        have cut : ∀ (b : Bool) (y : Bool × Marks), InV V y.2 → InV V (if b = true then y else (false, {})).2 := by
          intro b y hy; split
          · exact hy
          · exact inV_none
        have k3 : ∀ (b : Bool) (idx : Nat), InV V (if b = true then
            ({ els := [e.id], rels := if (l[idx]?.getD univRel).isOuterGlobal then [] else [(l[idx]?.getD univRel).id] } : Marks) else {}) := by
          intro b idx
          refine inV_ite ?_
          intro i hi
          simp only at hi
          split at hi
          · simp at hi
          · simp only [List.mem_singleton] at hi; rw [hi]; exact (hget idx).1
        cases dir with
        | fwd => exact inV_append (inV_append (ihM _ rc e .fwd (hget _).2 hrc) (cut _ _ (ihC _ l _ _ rc e .fwd hl hrc))) (k3 _ _)
        | bwd => exact inV_append (inV_append (ihM _ rc e .bwd (hget _).2 hrc) (cut _ _ (ihC _ l _ _ rc e .bwd hl hrc))) (k3 _ _)
    · intro r l frm to rc e dir hl hrc
      rw [applyCombinatorP.eq_def]
      simp only
      split
      · exact inV_none
      · refine inV_collect ?_
        intro x hx
        obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hx
        exact ihA l rc p dir frm to hl hrc
      · refine inV_collect ?_
        intro x hx
        obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hx
        exact ihA l rc p dir frm to hl hrc
      · refine inV_collect ?_
        intro x hx
        obtain ⟨⟨s, b⟩, hp, rfl⟩ := List.mem_map.mp hx
        cases s with
        | comp => exact inV_none
        | el p => exact ihA l rc p dir frm to hl hrc
      · refine inV_collect ?_
        intro x hx
        obtain ⟨⟨s, b⟩, hp, rfl⟩ := List.mem_map.mp hx
        cases s with
        | comp => exact inV_none
        | el p => exact ihA l rc p dir frm to hl hrc
      · exact inV_none
    · intro r rc e dir hr hrc
      rw [mightApplyP]
      exact ihS r rc e dir r.sels hr hrc
    · intro r rc e dir ss hss hrc
      cases ss with
      | nil => rw [simples_nil]; exact inV_none
      | cons s ss =>
        have hrest := ihS r rc e dir ss (fun i hi => hss i (by rw [canSs]; exact List.mem_append_right _ hi)) hrc
        have hs : ∀ i ∈ canS s, V i := fun i hi => hss i (by rw [canSs]; exact List.mem_append_left _ hi)
        by_cases hsp : special s = false
        · rw [simples_basic P env n r rc e dir ss s hsp]
          split
          · exact hrest
          · exact inV_none
        cases s with
        | pc x a =>
          cases a with
          | none =>
            obtain rfl : x = "global" := by simpa [special] using hsp
            rw [simples_block]; exact inV_none
          | some a =>
            simp only [special, Bool.not_eq_false, Bool.or_eq_true, beq_iff_eq] at hsp
            have harg : x ≠ "not" → ∀ c ∈ a, ∀ i ∈ canR c.rels, V i := by
              intro hx c hc i hi
              apply hs
              rw [canS, ite_eq_right (by simpa using hx)]
              exact mem_canL.mpr ⟨c, hc, hi⟩
            have htr : x ≠ "not" → ∀ c ∈ a, ∀ i ∈ canR (truncate env c), V i := fun hx c hc i hi =>
              harg hx c hc i (can_sub (fun r hr => truncate_sub hr) i hi)
            rcases hsp with (((hx | hx) | hx) | hx) | hx
            · subst hx
              rw [simples_has]
              refine inV_someOf ?_ hrest
              intro y hy
              obtain ⟨c, hc, rfl⟩ := List.mem_map.mp hy
              have ht := htr (by decide) c hc
              unfold hasArg
              split
              · exact inV_none
              · rename_i first rest heq
                rw [heq] at ht
                obtain ⟨j, k, sels⟩ := first
                rw [canR] at ht
                have e1 := ihA (selfRels (⟨j, k, sels⟩ :: rest)) rc e .fwd 0 (selfRels (⟨j, k, sels⟩ :: rest)).length
                  (by rw [selfRels, canR]; exact ht) hrc
                have e2 := ihA (belowRels (⟨j, k, sels⟩ :: rest)) rc e .fwd 0 (belowRels (⟨j, k, sels⟩ :: rest)).length
                  (by
                    intro i hi
                    rw [belowRels, univRel, canR, canR] at hi
                    simp only [canSs, canS, List.append_nil, List.singleton_append, List.mem_cons] at hi
                    rcases hi with rfl | hi
                    · exact h0
                    · exact ht i (by simpa using hi)) hrc
                refine inV_append (inV_append ?_ e2) (inV_ite inV_none)
                split
                · exact e1
                · exact inV_none
            · subst hx
              rw [simples_global]
              split
              · cases a with
                | nil => exact inV_none
                | cons c cs => exact ihA c.rels rc e .bwd 0 c.rels.length (harg (by decide) c (by simp)) hrc
              · exact hrest
            · subst hx
              rw [simples_not]
              refine inV_append ?_ hrest
              unfold notMarks
              refine inV_foldl _ _ ?_ _ inV_none
              intro acc hacc c hc
              refine inV_append hacc ?_
              split
              · rename_i hlen
                intro i hi
                obtain ⟨r, hr, rfl⟩ := List.mem_map.mp hi
                obtain ⟨q, hq, hid, _⟩ := truncate_sub hr
                apply hs
                rw [canS]
                exact mem_canN.mpr ⟨c, hc, hlen, q, hq, hid⟩
              · exact inV_none
            all_goals
              have hx' : x = "is" ∨ x = "where" := by simp [hx]
              rw [simples_is _ _ _ _ _ _ _ _ _ hx']
              refine inV_someOf ?_ hrest
              intro y hy
              obtain ⟨c, hc, rfl⟩ := List.mem_map.mp hy
              have ht := htr (by rcases hx' with rfl | rfl <;> decide) c hc
              have e1 := ihA (truncate env c) rc e .bwd 0 (truncate env c).length ht hrc
              have e2 : InV V { used := [c.id], rels := (truncate env c).map (·.id) } := by
                intro i hi
                obtain ⟨r, hr, rfl⟩ := List.mem_map.mp hi
                exact ht _ (mem_canR.mpr ⟨r, hr, Or.inl rfl⟩)
              unfold argRes
              simp only
              split
              · exact inV_none
              · split
                · exact inV_append e1 inV_none
                · split
                  · exact inV_append e1 e2
                  · exact e1
        | nest =>
          match rc, hrest, hrc with
          | [], hrest, hrc => rw [simples_nest_top _ _ _ _ _ _ _ _ (by simp)]; exact hrest
          | [_], hrest, hrc => rw [simples_nest_top _ _ _ _ _ _ _ _ (by simp)]; exact hrest
          | q :: parent :: prc, hrest, hrc =>
            rw [simples_nest]
            refine inV_someOf ?_ hrest
            intro y hy
            obtain ⟨c, hc, rfl⟩ := List.mem_map.mp hy
            have hrc' : RcV env V (parent :: prc) := fun k sel rest h => hrc (k + 1) sel rest (by simpa using h)
            have e1 := ihA (matchingSelectors env (parent :: prc) c) (parent :: prc) e dir 0 (matchingSelectors env (parent :: prc) c).length
              (can_matching h0 (hrc 1 parent prc rfl c hc)) hrc'
            exact inV_append e1 (inV_ite inV_none)
        | _ => simp [special] at hsp

mutual

/-- The complex selectors of the selector lists of all rules, at any depth (sec-style-sheet-abstract-syntax). -/
def allSel : List Item → List Cx
  | [] => []
  | .rule sel block :: is => sel ++ allSel block ++ allSel is
  | .at _ _ (some b) :: is => allSel b ++ allSel is
  | _ :: is => allSel is

end

/-- What PruneStyleSheet marks is among the relative selectors of the rules, up to the last one that Truncate keeps
    (sec-prunestylesheet, sec-matchingselectors). -/
theorem prune_in (h0 : V 0) (fuel : Nat) (els : List TRef) : ∀ (items : List Item) (rc : RCtx), RcV env V rc →
    (∀ c ∈ allSel items, ∀ i ∈ canR (truncate env c), V i) → InV V (pruneItemsP P env fuel els rc items)
  | [], rc, _, _ => by rw [pruneItemsP]; exact inV_none
  | .rule sel block :: is, rc, hrc, h => by
    simp only [allSel, List.mem_append] at h
    have here := fun c hc => h c (Or.inl (Or.inl hc))
    have hrc' : RcV env V (sel :: rc) := by
      intro k s rest hk c hc
      cases k with
      | zero => simp only [List.drop_zero, List.cons.injEq] at hk; obtain ⟨rfl, rfl⟩ := hk; exact here c hc
      | succ k => exact hrc k s rest (by simpa using hk) c hc
    rw [pruneItemsP]
    refine inV_append (inV_append ?_ ?_) (prune_in h0 fuel els is rc hrc fun c hc => h c (Or.inr hc))
    · refine inV_foldl _ sel ?_ _ inV_none
      intro acc hacc c hc
      refine inV_foldl _ els ?_ _ (inV_append hacc inV_none)
      intro acc hacc e he
      exact inV_append (inV_append hacc ((marks_in h0 fuel).1 _ (sel :: rc) e .bwd 0 _ (can_matching h0 (here c hc)) hrc')) (inV_ite inV_none)
    · split
      · exact inV_none
      · exact prune_in h0 fuel els block (sel :: rc) hrc' fun c hc => h c (Or.inl (Or.inr hc))
  | .at _ _ (some b) :: is, rc, hrc, h => by
    simp only [allSel, List.mem_append] at h
    rw [pruneItemsP]
    exact inV_append (prune_in h0 fuel els b rc hrc fun c hc => h c (Or.inl hc)) (prune_in h0 fuel els is rc hrc fun c hc => h c (Or.inr hc))
  | .at _ _ none :: is, rc, hrc, h => by
    simp only [pruneItemsP]; simp only [allSel] at h; exact prune_in h0 fuel els is rc hrc h
  | .decl _ _ :: is, rc, hrc, h => by
    simp only [pruneItemsP]; simp only [allSel] at h; exact prune_in h0 fuel els is rc hrc h

end

/-! ## Relative selectors that are never marked -/

theorem nodup_apart {a b : List Nat} (h : (a ++ b).Nodup) {i : Nat} (h1 : i ∈ a) (h2 : i ∈ b) : False :=
  (List.nodup_append.mp h).2.2 i h1 i h2 rfl

theorem ids_sub : ∀ (l : List Rel) (i : Nat), (i ∈ l.map (·.id) → i ∈ idsR l) ∧ (i ∈ l.flatMap (fun r => idsSs r.sels) → i ∈ idsR l)
  | [], i => by simp
  | ⟨_, _, _⟩ :: rs, i => by
    have ih := ids_sub rs i
    rw [idsR]
    simp only [List.map_cons, List.flatMap_cons, List.mem_append, List.mem_cons]
    exact ⟨fun h => h.elim (fun h => Or.inl (Or.inl h)) fun h => Or.inr (ih.1 h),
      fun h => h.elim (fun h => Or.inl (Or.inr h)) fun h => Or.inr (ih.2 h)⟩

theorem ids_apart (i : Nat) : ∀ l : List Rel, (idsR l).Nodup → i ∈ l.map (·.id) → i ∈ l.flatMap (fun r => idsSs r.sels) → False
  | [], _, h, _ => by simp at h
  | ⟨ri, k, sels⟩ :: rs, hd, hi, hsil => by
    rw [idsR] at hd
    simp only [List.map_cons, List.mem_cons] at hi
    rw [List.flatMap_cons, List.mem_append] at hsil
    rcases hi with hi | hi <;> rcases hsil with hsil | hsil
    · subst hi; exact (List.nodup_cons.mp (List.nodup_append.mp hd).1).1 hsil
    · exact nodup_apart hd (i := i) (by simp [hi]) ((ids_sub rs i).2 hsil)
    · exact nodup_apart hd (i := i) (List.mem_cons_of_mem _ hsil) ((ids_sub rs i).1 hi)
    · exact ids_apart i rs (List.nodup_append.mp hd).2.1 hi hsil

mutual

theorem can_ids_S : ∀ s : Simple, ∀ i ∈ canS s, i ∈ idsS s
  | .pc n (some a), i, h => by
    rw [canS] at h
    rw [idsS]
    split at h
    · exact can_ids_N a i h
    · exact can_ids_L a i h
  | .pc _ none, i, h | .pe _ _, i, h | .nest, i, h | .type .., i, h | .id _, i, h | .cls _, i, h | .attr .., i, h | .nth _, i, h
  | .pct _, i, h | .scope, i, h => by simp [canS] at h

theorem can_ids_N : ∀ (l : List Cx) (i : Nat), i ∈ canN l → i ∈ idsL l
  | [], i, h => by simp [canN] at h
  | ⟨j, rels⟩ :: cs, i, h => by
    rw [canN, List.mem_append] at h
    rw [idsL, List.mem_append]
    refine h.imp ?_ (can_ids_N cs i)
    intro h
    split at h
    · exact (ids_sub rels i).1 h
    · simp at h

theorem can_ids_L : ∀ (l : List Cx) (i : Nat), i ∈ canL l → i ∈ idsL l
  | [], i, h => by simp [canL] at h
  | ⟨j, rels⟩ :: cs, i, h => by
    rw [canL, List.mem_append] at h
    rw [idsL, List.mem_append]
    exact h.imp (can_ids_R rels i) (can_ids_L cs i)

theorem can_ids_R : ∀ (l : List Rel) (i : Nat), i ∈ canR l → i ∈ idsR l
  | [], i, h => by simp [canR] at h
  | ⟨j, k, sels⟩ :: rs, i, h => by
    rw [canR] at h
    rw [idsR]
    simp only [List.mem_append, List.mem_cons] at h ⊢
    exact h.imp (fun h => h.imp id (can_ids_Ss sels i)) (can_ids_R rs i)

theorem can_ids_Ss : ∀ (l : List Simple) (i : Nat), i ∈ canSs l → i ∈ idsSs l
  | [], i, h => by simp [canSs] at h
  | s :: ss, i, h => by
    rw [canSs, List.mem_append] at h
    rw [idsSs, List.mem_append]
    exact h.imp (can_ids_S s i) (can_ids_Ss ss i)

end

/-- With different numbers, a relative selector that can be marked is not one of `silentS`. -/
theorem can_not_silent : ∀ (n : Nat),
    (∀ s : Simple, sizeOf s < n → (idsS s).Nodup → ∀ i ∈ canS s, i ∉ silentS s) ∧
    (∀ l : List Cx, sizeOf l < n → (idsL l).Nodup → (∀ i ∈ canN l, i ∉ silentN l) ∧ ∀ i ∈ canL l, i ∉ silentL l) ∧
    (∀ l : List Rel, sizeOf l < n → (idsR l).Nodup → ∀ i ∈ canR l, i ∉ silentR l) ∧
    (∀ l : List Simple, sizeOf l < n → (idsSs l).Nodup → ∀ i ∈ canSs l, i ∉ silentSs l) := by
  intro n
  induction n with
  | zero => refine ⟨?_, ?_, ?_, ?_⟩ <;> intro x h <;> omega
  | succ n ih =>
    obtain ⟨ihS, ihL, ihR, ihSs⟩ := ih
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro s hn hd i hi hsil
      cases s with
      | pc x a =>
        cases a with
        | none => simp [canS] at hi
        | some a =>
          rw [canS] at hi
          rw [silentS] at hsil
          rw [idsS] at hd
          have := ihL a (by simp only [Simple.pc.sizeOf_spec, Option.some.sizeOf_spec] at hn; omega) hd
          split at hi
          · rename_i h; rw [ite_eq_left h] at hsil; exact this.1 i hi hsil
          · rename_i h; rw [ite_eq_right h] at hsil; exact this.2 i hi hsil
      | _ => simp [canS] at hi
    · intro l hn hd
      cases l with
      | nil => simp [canN, canL]
      | cons c cs =>
        obtain ⟨j, rels⟩ := c
        simp only [List.cons.sizeOf_spec, Cx.mk.sizeOf_spec] at hn
        rw [idsL] at hd
        have h1 := ihL cs (by omega) (List.nodup_append.mp hd).2.1
        have h2 := ihR rels (by omega) (List.nodup_append.mp hd).1
        have hsN : ∀ i, i ∈ (if (rels.length == 1) = true then idsR rels else rels.flatMap fun r => idsSs r.sels) → i ∈ idsR rels := by
          intro i h
          have := (silent_L [⟨j, rels⟩] i).2 (by rw [silentN, silentN, List.append_nil]; exact h)
          rwa [idsL, idsL, List.append_nil] at this
        constructor
        · intro i hi hsil
          rw [canN, List.mem_append] at hi
          rw [silentN, List.mem_append] at hsil
          have hcN : i ∈ (if rels.length > 1 then rels.map (·.id) else []) → i ∈ idsR rels := by
            intro h
            have := can_ids_N [⟨j, rels⟩] i (by rw [canN, canN, List.append_nil]; exact h)
            rwa [idsL, idsL, List.append_nil] at this
          rcases hi with hi | hi <;> rcases hsil with hsil | hsil
          · split at hi
            · rename_i hlen
              rw [ite_eq_right (by simp; omega)] at hsil
              exact ids_apart i rels (List.nodup_append.mp hd).1 hi hsil
            · simp at hi
          · exact nodup_apart hd (hcN hi) ((silent_L cs i).2 hsil)
          · exact nodup_apart hd (hsN i hsil) (can_ids_N cs i hi)
          · exact h1.1 i hi hsil
        · intro i hi hsil
          rw [canL, List.mem_append] at hi
          rw [silentL, List.mem_append] at hsil
          rcases hi with hi | hi <;> rcases hsil with hsil | hsil
          · exact h2 i hi hsil
          · exact nodup_apart hd (can_ids_R rels i hi) ((silent_L cs i).1 hsil).1
          · exact nodup_apart hd (silent_R rels i hsil).1 (can_ids_L cs i hi)
          · exact h1.2 i hi hsil
    · intro l hn hd i hi hsil
      cases l with
      | nil => simp [canR] at hi
      | cons r rs =>
        obtain ⟨j, k, sels⟩ := r
        simp only [List.cons.sizeOf_spec, Rel.mk.sizeOf_spec] at hn
        rw [idsR] at hd
        have hd1 := List.nodup_cons.mp (List.nodup_append.mp hd).1
        rw [canR] at hi
        rw [silentR] at hsil
        simp only [List.mem_append, List.mem_cons] at hi hsil
        rcases hi with (hi | hi) | hi <;> rcases hsil with hsil | hsil
        · subst hi; exact hd1.1 (silent_Ss sels i hsil)
        · exact nodup_apart hd (i := i) (by simp [hi]) (silent_R rs i hsil).1
        · exact ihSs sels (by omega) hd1.2 i hi hsil
        · exact nodup_apart hd (List.mem_cons_of_mem _ (can_ids_Ss sels i hi)) (silent_R rs i hsil).1
        · exact nodup_apart hd (List.mem_cons_of_mem _ (silent_Ss sels i hsil)) (can_ids_R rs i hi)
        · exact ihR rs (by omega) (List.nodup_append.mp hd).2.1 i hi hsil
    · intro l hn hd i hi hsil
      cases l with
      | nil => simp [canSs] at hi
      | cons s ss =>
        simp only [List.cons.sizeOf_spec] at hn
        rw [idsSs] at hd
        rw [canSs, List.mem_append] at hi
        rw [silentSs, List.mem_append] at hsil
        rcases hi with hi | hi <;> rcases hsil with hsil | hsil
        · exact ihS s (by omega) (List.nodup_append.mp hd).1 i hi hsil
        · exact nodup_apart hd (can_ids_S s i hi) (silent_Ss ss i hsil)
        · exact nodup_apart hd (silent_S s i hsil) (can_ids_Ss ss i hi)
        · exact ihSs ss (by omega) (List.nodup_append.mp hd).2.1 i hi hsil

/-- The relative selectors of a style sheet have different numbers other than 0 (their positions in the source text;
    sec-style-sheet-abstract-syntax). -/
def Unique (sheet : List Item) : Prop := (0 :: (allSel sheet).flatMap fun c => idsR c.rels).Nodup

instance (sheet : List Item) : Decidable (Unique sheet) := inferInstanceAs (Decidable (List.Nodup _))

theorem flatMap_inj {β : Type} (f : β → List Nat) : ∀ {l : List β}, (l.flatMap f).Nodup → ∀ {x y : β}, x ∈ l → y ∈ l →
    ∀ {i : Nat}, i ∈ f x → i ∈ f y → x = y
  | [], _, x, _, hx, _, _, _, _ => by simp at hx
  | z :: zs, h, x, y, hx, hy, i, h1, h2 => by
    rw [List.flatMap_cons] at h
    have hin : ∀ w ∈ zs, i ∈ f w → i ∈ zs.flatMap f := fun w hw hi => List.mem_flatMap.mpr ⟨w, hw, hi⟩
    rcases List.mem_cons.mp hx with e1 | e1 <;> rcases List.mem_cons.mp hy with e2 | e2
    · rw [e1, e2]
    · subst e1; exact (nodup_apart h h1 (hin y e2 h2)).elim
    · subst e2; exact (nodup_apart h h2 (hin x e1 h1)).elim
    · exact flatMap_inj f (List.nodup_append.mp h).2.1 e1 e2 h1 h2

theorem flatMap_nodup {β : Type} (f : β → List Nat) : ∀ {l : List β}, (l.flatMap f).Nodup → ∀ {x : β}, x ∈ l → (f x).Nodup
  | [], _, x, hx => by simp at hx
  | z :: zs, h, x, hx => by
    rw [List.flatMap_cons] at h
    rcases List.mem_cons.mp hx with e | e
    · subst e; exact (List.nodup_append.mp h).1
    · exact flatMap_nodup f (List.nodup_append.mp h).2.1 e

section
variable {P : AParams} {sheet : List Item} {t : List Node}

/-- A marked relative selector of a complex selector `c` of a rule is one that the analysis compares for `c`
    (sec-prunestylesheet). -/
theorem marked_can (hu : Unique sheet) {c : Cx} (hc : c ∈ allSel sheet) {i : Nat} (hi : i ∈ idsR c.rels)
    (hm : i ∈ (pruneU P sheet t).rels) : i ∈ canR (truncate (envOf sheet false) c) := by
  have hu := List.nodup_cons.mp hu
  have hV : i = 0 ∨ ∃ c' ∈ allSel sheet, i ∈ canR (truncate (envOf sheet false) c') := by
    refine prune_in (P := P) (env := envOf sheet false) (V := fun i => i = 0 ∨ ∃ c' ∈ allSel sheet, i ∈ canR (truncate (envOf sheet false) c'))
      (Or.inl rfl) (itemsCost [] sheet) (elements t) sheet [] (by intro k s r h; simp at h) (fun c hc i hi => Or.inr ⟨c, hc, hi⟩) i ?_
    rcases List.mem_append.mp (show i ∈ _ ++ _ from hm) with h | h
    · exact h
    · simp at h
  rcases hV with rfl | ⟨c', hc', hi'⟩
  · exact absurd (List.mem_flatMap.mpr ⟨c, hc, hi⟩) hu.1
  · have := flatMap_inj (fun c : Cx => idsR c.rels) hu.2 hc' hc (can_ids_R _ i (can_sub (fun r hr => truncate_sub hr) i hi')) hi
    rw [← this]; exact hi'

/-- **The arguments of `:not(...)` with one relative selector are never marked as scoped** (css.analysis.not,
    css.global.fn), nor is anything deeper in the arguments of `:not(...)`. -/
theorem silent_unmarked (hu : Unique sheet) {c : Cx} (hc : c ∈ allSel sheet) : ∀ i ∈ silentR c.rels, i ∉ (pruneU P sheet t).rels := by
  intro i hi hm
  have h1 := can_sub (fun r hr => truncate_sub hr) i (marked_can (P := P) (t := t) hu hc (silent_R _ i hi).1 hm)
  exact (can_not_silent (sizeOf c.rels + 1)).2.2.1 c.rels (by omega) (flatMap_nodup (fun c : Cx => idsR c.rels) (List.nodup_cons.mp hu).2 hc) i h1 hi

theorem after_mem {c : Cx} {i : Nat} (hi : i ∈ ((c.rels.dropWhile (!·.startsBlock)).drop 1).map (·.id)) :
    ∀ items : List Item, c ∈ allSel items → i ∈ afterBlockItems items
  | [], h => by simp [allSel] at h
  | .rule sel block :: is, h => by
    simp only [allSel, List.mem_append] at h
    simp only [afterBlockItems, List.mem_append]
    rcases h with (h | h) | h
    · exact Or.inl (Or.inl (List.mem_flatMap.mpr ⟨c, h, hi⟩))
    · exact Or.inl (Or.inr (after_mem hi block h))
    · exact Or.inr (after_mem hi is h)
  | .at _ _ (some b) :: is, h => by
    simp only [allSel, List.mem_append] at h
    simp only [afterBlockItems, List.mem_append]
    exact h.imp (after_mem hi b) (after_mem hi is)
  | .at _ _ none :: is, h => by simp only [allSel] at h; simp only [afterBlockItems]; exact after_mem hi is h
  | .decl _ _ :: is, h => by simp only [allSel] at h; simp only [afterBlockItems]; exact after_mem hi is h

theorem after_drop {g : Rel} {Y : List Rel} (hg : g.startsBlock = true) : ∀ (X : List Rel), ∀ y ∈ Y,
    y ∈ ((X ++ g :: Y).dropWhile (!·.startsBlock)).drop 1
  | [], y, hy => by simp [hg, hy]
  | x :: X, y, hy => by
    rw [List.cons_append, List.dropWhile_cons]
    split
    · exact after_drop hg X y hy
    · simp [hy]

/-- The relative selectors after a bare `:global` are global-like (sec-global-blocks). -/
theorem after_like {sx : Bool} {c : Cx} (hc : c ∈ allSel sheet) {X Y : List Rel} {g : Rel} (hr : c.rels = X ++ g :: Y) (hg : g.startsBlock = true) :
    ∀ y ∈ Y, (envOf sheet sx).globalLike y = true := by
  intro y hy
  have : y.id ∈ afterBlockItems sheet := after_mem (c := c) (List.mem_map.mpr ⟨y, by rw [hr]; exact after_drop hg X y hy, rfl⟩) sheet hc
  simp [Env.globalLike, envOf, this]

/-- **Nothing from a bare `:global` on is marked as scoped** (css.global.block-inline), whatever elements the
    component has: neither the relative selectors `g Y` themselves nor those in their arguments. -/
theorem after_unmarked (hu : Unique sheet) {c : Cx} (hc : c ∈ allSel sheet) {X Y : List Rel} {g : Rel} (hr : c.rels = X ++ g :: Y)
    (hg : g.startsBlock = true) : ∀ i ∈ idsR (g :: Y), i ∉ (pruneU P sheet t).rels := by
  have hids : ∀ a b : List Rel, idsR (a ++ b) = idsR a ++ idsR b := by
    intro a b
    induction a with
    | nil => rw [idsR]; rfl
    | cons r rs ih => obtain ⟨_, _, _⟩ := r; rw [List.cons_append, idsR, idsR, ih, List.append_assoc]
  intro i hi hm
  have hd := flatMap_nodup (fun c : Cx => idsR c.rels) (List.nodup_cons.mp hu).2 hc
  simp only [hr, hids] at hd
  have hcan := marked_can (P := P) (t := t) hu hc (by rw [hr, hids]; exact List.mem_append_right _ hi) hm
  refine nodup_apart hd (can_ids_R X i (can_sub ?_ i hcan)) hi
  intro r hrt
  unfold truncate at hrt
  simp only at hrt
  split at hrt
  · simp at hrt
  · rename_i m hm
    obtain ⟨⟨x, m'⟩, hlast, rfl⟩ := Option.map_eq_some_iff.mp hm
    have hmem := List.mem_filter.mp (List.mem_of_getLast? hlast)
    have hget := List.mem_zipIdx_iff_getElem?.mp hmem.1
    simp only [Bool.and_eq_true, Bool.not_eq_true'] at hmem
    have hlt : m' < X.length := by
      rcases Nat.lt_or_ge m' X.length with h | h
      · exact h
      · rw [hr, List.getElem?_append_right h] at hget
        rcases List.mem_cons.mp (List.mem_of_getElem? hget) with rfl | hy
        · rw [hg] at hmem; simp at hmem
        · rw [after_like hc hr hg x hy] at hmem; simp at hmem
    obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hrt
    simp only [hr] at hq
    rw [List.take_append_of_le_length (by omega)] at hq
    refine ⟨q, List.mem_of_mem_take hq, ?_⟩
    split
    · exact ⟨rfl, fun s hs => (List.mem_filter.mp hs).1⟩
    · exact ⟨rfl, fun s hs => hs⟩

end
end SvelteStyle.Pkg17Styling07
