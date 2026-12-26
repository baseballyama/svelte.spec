/-
  Annex D.6 (SvelteRender), work package 21-stdlib-motion-06: the items and the elements of the blocks in
  every state of the machine of Pkg21StdlibMotion06.lean. The keys of a block and the elements of the page are
  different, and the elements of the shown items are in the order of the collection.
-/
import SvelteRender.Pkg21StdlibMotion06

namespace SvelteRender
namespace Pkg21StdlibMotion06

/-! ### The order of the elements -/

theorem mem_insertAfter (p n x : Nat) : ∀ l, x ∈ insertAfter p n l ↔ x = n ∨ x ∈ l
  | [] => by simp [insertAfter]
  | y :: r => by
    unfold insertAfter
    split
    · simp only [List.mem_cons]; grind
    · simp only [List.mem_cons, mem_insertAfter p n x r]; grind

theorem mem_arrange (x : Nat) : ∀ (l dom : List Nat) (prev : Option Nat), x ∈ arrange prev l dom ↔ x ∈ dom ∨ x ∈ l
  | [], dom, prev => by simp [arrange]
  | n :: r, dom, prev => by
    unfold arrange
    simp only [mem_arrange x r]
    cases prev with
    | none => simp only [List.mem_cons, List.mem_filter, bne_iff_ne]; grind
    | some p => simp only [List.mem_cons, mem_insertAfter, List.mem_filter, bne_iff_ne]; grind

theorem filter_insertAfter (q : Nat → Bool) (p n : Nat) (hp : q p = true) (hn : q n = true) :
    ∀ (l a c : List Nat), p ∉ a → l.filter q = a ++ p :: c → (insertAfter p n l).filter q = a ++ p :: n :: c
  | [], a, c, _, h => by simp at h
  | y :: r, a, c, ha, h => by
    unfold insertAfter
    by_cases hy : y = p
    · subst hy
      rw [ite_eq_left rfl]
      rw [List.filter_cons_of_pos hp] at h
      cases a with
      | nil =>
        have h : r.filter q = c := (List.cons.inj h).2
        rw [List.filter_cons_of_pos hp, List.filter_cons_of_pos hn, h]; rfl
      | cons z a => exact absurd (by rw [(List.cons.inj h).1]; exact List.mem_cons_self) ha
    · rw [ite_eq_right hy]
      by_cases hq : q y = true
      · rw [List.filter_cons_of_pos hq] at h ⊢
        cases a with
        | nil => exact absurd (List.cons.inj h).1 hy
        | cons z a =>
          have h1 : y = z := (List.cons.inj h).1
          have h2 : r.filter q = a ++ p :: c := (List.cons.inj h).2
          rw [filter_insertAfter q p n hp hn r a c (fun m => ha (List.mem_cons_of_mem _ m)) h2, h1]; rfl
      · rw [List.filter_cons_of_neg hq] at h ⊢
        exact filter_insertAfter q p n hp hn r a c ha h

/-- The placed elements are in the order of the collection. (sec-createeachblock) -/
theorem filter_arrange : ∀ (l placed dom : List Nat) (prev : Option Nat), placed.getLast? = prev → (placed ++ l).Nodup →
    dom.filter placed.contains = placed → (arrange prev l dom).filter (placed ++ l).contains = placed ++ l
  | [], placed, dom, prev, _, _, h => by simpa [arrange] using h
  | n :: r, placed, dom, prev, hp, hd, h => by
    unfold arrange
    have hn : n ∉ placed := by
      rw [List.nodup_append] at hd
      exact fun m => hd.2.2 n m n List.mem_cons_self rfl
    have hrest : (dom.filter (· != n)).filter (placed ++ [n]).contains = placed := by
      rw [List.filter_filter]
      conv => rhs; rw [← h]
      apply List.filter_congr
      intro x _
      by_cases hx : x = n <;> simp [hx, hn]
    have key : ∀ d : List Nat, d.filter (placed ++ [n]).contains = placed ++ [n] →
        (arrange (some n) r d).filter (placed ++ n :: r).contains = placed ++ n :: r := fun d hd' => by
      have := filter_arrange r (placed ++ [n]) d (some n) (by simp) (by simpa using hd) hd'
      simpa using this
    apply key
    cases prev with
    | none =>
      have : placed = [] := by simpa using hp
      subst this
      show (n :: dom.filter (· != n)).filter [n].contains = [n]
      rw [List.filter_cons_of_pos (by simp), show (dom.filter (· != n)).filter [n].contains = [] from hrest]
    | some p =>
      obtain ⟨a, rfl⟩ : ∃ a, placed = a ++ [p] := by
        rcases List.eq_nil_or_concat placed with h0 | ⟨a, y, rfl⟩
        · rw [h0] at hp; cases hp
        · simp at hp
          exact ⟨a, by simp [hp]⟩
      have ha : p ∉ a := by
        rw [List.nodup_append, List.nodup_append] at hd
        exact fun m => hd.1.2.2 p m p (by simp) rfl
      have := filter_insertAfter (a ++ [p] ++ [n]).contains p n (by simp) (by simp) _ a [] ha hrest
      rw [this, List.append_assoc]; rfl

/-! ### The skeleton -/

/-- The key and the element of an item. (sec-createeachitem) -/
def Item.id (i : Item) : Nat × Nat := (i.key, i.node)

/-- The keys and the elements of the shown items of a block. (sec-createeachblock) -/
def St.shownIds (S : St) (b : Nat) : List (Nat × Nat) := (S.blocks b).shown.map Item.id
/-- Those of the items that are being removed. (sec-outros) -/
def St.outIds (S : St) (b : Nat) : List (Nat × Nat) := (S.blocks b).leaving.map Item.id
/-- Those of all items. (sec-createeachblock) -/
def St.ids (S : St) (b : Nat) : List (Nat × Nat) := S.shownIds b ++ S.outIds b

theorem mem_ids {S : St} {b : Nat} {p : Nat × Nat} : p ∈ S.ids b ↔ ∃ i ∈ (S.blocks b).items, i.id = p := by
  simp only [St.ids, St.shownIds, St.outIds, ← List.map_append]
  exact List.mem_map

/-- Two states have the same items and elements. (sec-createeachblock) -/
structure SameSkel (S S' : St) : Prop where
  next : S'.next = S.next
  shown : ∀ b, S'.shownIds b = S.shownIds b
  out : ∀ b, S'.outIds b = S.outIds b
  dom : ∀ b, (S'.blocks b).dom = (S.blocks b).dom

theorem SameSkel.ids {S S' : St} (h : SameSkel S S') (b : Nat) : S'.ids b = S.ids b := by
  rw [St.ids, St.ids, h.shown, h.out]

theorem SameSkel.refl (S : St) : SameSkel S S := ⟨rfl, fun _ => rfl, fun _ => rfl, fun _ => rfl⟩
theorem SameSkel.trans {A B D : St} (h : SameSkel A B) (g : SameSkel B D) : SameSkel A D :=
  ⟨g.next.trans h.next, fun b => (g.shown b).trans (h.shown b), fun b => (g.out b).trans (h.out b), fun b => (g.dom b).trans (h.dom b)⟩

/-- The invariant of the blocks: the keys of a block are different; the elements of the page are different, are
    in the document, and new ones have larger identities; the elements of the shown items are in the order of
    the collection. (each.key.duplicate, sec-each-block) -/
structure BI (S : St) : Prop where
  keys : ∀ b, ((S.ids b).map (·.1)).Nodup
  nodes : ∀ b b' p p', p ∈ S.ids b → p' ∈ S.ids b' → p.2 = p'.2 → b = b' ∧ p = p'
  fresh : ∀ b p, p ∈ S.ids b → p.2 < S.next
  dom : ∀ b p, p ∈ S.ids b → p.2 ∈ (S.blocks b).dom
  order : ∀ b, (S.blocks b).dom.filter ((S.shownIds b).map (·.2)).contains = (S.shownIds b).map (·.2)

theorem BI.same {S S' : St} (h : BI S) (e : SameSkel S S') : BI S' := by
  constructor
  · intro b; rw [e.ids]; exact h.keys b
  · intro b b'; rw [e.ids, e.ids]; exact h.nodes b b'
  · intro b; rw [e.ids, e.next]; exact h.fresh b
  · intro b; rw [e.ids, e.dom]; exact h.dom b
  · intro b; rw [e.shown, e.dom]; exact h.order b

theorem BI.item {S : St} (h : BI S) {b : Nat} {i i' : Item} (hi : i ∈ (S.blocks b).items) (hi' : i' ∈ (S.blocks b).items)
    (hk : i.key = i'.key) : i = i' := by
  have := h.keys b
  simp only [St.ids, St.shownIds, St.outIds, ← List.map_append, List.map_map] at this
  have inj : ∀ (l : List Item), (l.map ((fun p : Nat × Nat => p.1) ∘ Item.id)).Nodup → ∀ a ∈ l, ∀ c ∈ l, a.key = c.key → a = c := by
    intro l
    induction l with
    | nil => intro _ a ha; simp at ha
    | cons y r ih =>
      intro hn a ha c hc hac
      rw [List.map_cons, List.nodup_cons] at hn
      rcases List.mem_cons.1 ha with rfl | ha' <;> rcases List.mem_cons.1 hc with rfl | hc'
      · rfl
      · exact (hn.1 (List.mem_map.2 ⟨c, hc', hac.symm⟩)).elim
      · exact (hn.1 (List.mem_map.2 ⟨a, ha', hac⟩)).elim
      · exact ih hn.2 a ha' c hc' hac
  exact inj _ this i hi i' hi' hk

theorem mem_items {B : Blk} {i : Item} : i ∈ B.items ↔ i ∈ B.shown ∨ i ∈ B.leaving := List.mem_append

theorem find_some {B : Blk} {k : Nat} {i : Item} (h : B.find k = some i) : i ∈ B.shown ∧ i.key = k :=
  ⟨List.mem_of_find?_eq_some h, by simpa using List.find?_some h⟩
theorem findOut_some {B : Blk} {k : Nat} {i : Item} (h : B.findOut k = some i) : i ∈ B.leaving ∧ i.key = k :=
  ⟨List.mem_of_find?_eq_some h, by simpa using List.find?_some h⟩
theorem find_none {B : Blk} {k : Nat} (h : B.find k = none) : ∀ i ∈ B.shown, i.key ≠ k := by
  intro i hi; simpa using List.find?_eq_none.1 h i hi
theorem findOut_none {B : Blk} {k : Nat} (h : B.findOut k = none) : ∀ i ∈ B.leaving, i.key ≠ k := by
  intro i hi; simpa using List.find?_eq_none.1 h i hi

theorem BI.find {S : St} (h : BI S) {b : Nat} {i : Item} (hi : i ∈ (S.blocks b).shown) : (S.blocks b).find i.key = some i := by
  cases hf : (S.blocks b).find i.key with
  | none => exact absurd rfl (find_none hf i hi)
  | some j =>
    obtain ⟨a, c⟩ := find_some hf
    rw [h.item (mem_items.2 (.inl a)) (mem_items.2 (.inl hi)) c]

theorem BI.findOut {S : St} (h : BI S) {b : Nat} {i : Item} (hi : i ∈ (S.blocks b).leaving) : (S.blocks b).findOut i.key = some i := by
  cases hf : (S.blocks b).findOut i.key with
  | none => exact absurd rfl (findOut_none hf i hi)
  | some j =>
    obtain ⟨a, c⟩ := findOut_some hf
    rw [h.item (mem_items.2 (.inr a)) (mem_items.2 (.inr hi)) c]

/-- A shown item is not being removed. (sec-createeachblock) -/
theorem BI.disjoint {S : St} (h : BI S) {b : Nat} {i i' : Item} (hi : i ∈ (S.blocks b).shown) (hi' : i' ∈ (S.blocks b).leaving) :
    i.key ≠ i'.key := by
  have := h.keys b
  rw [St.ids, List.map_append, List.nodup_append] at this
  exact this.2.2 _ (List.mem_map.2 ⟨i.id, List.mem_map.2 ⟨i, hi, rfl⟩, rfl⟩) _ (List.mem_map.2 ⟨i'.id, List.mem_map.2 ⟨i', hi', rfl⟩, rfl⟩)

/-! ### The update of the DOM -/

variable (C : Ctx)

theorem itemFor_key (S : St) (b : Nat) (ks : List Nat) (k : Nat) : (itemFor C S b ks k).key = k := by
  unfold itemFor
  dsimp only
  split
  · next h => exact (find_some h).2
  · split
    · next h => exact (findOut_some h).2
    · rfl

/-- The three cases of `itemFor`. (sec-createeachblock) -/
theorem itemFor_cases (S : St) (b : Nat) (ks : List Nat) (k : Nat) :
    (∃ i, (S.blocks b).find k = some i ∧ itemFor C S b ks k = i) ∨
    (∃ i, (S.blocks b).find k = none ∧ (S.blocks b).findOut k = some i ∧ itemFor C S b ks k = i.back (C.dirs b) C.reuse) ∨
    ((S.blocks b).find k = none ∧ (S.blocks b).findOut k = none ∧ itemFor C S b ks k = Item.new k (S.next + ks.idxOf k)) := by
  unfold itemFor
  dsimp only
  cases (S.blocks b).find k with
  | some i => exact .inl ⟨i, rfl, rfl⟩
  | none => cases (S.blocks b).findOut k with
    | some i => exact .inr (.inl ⟨i, rfl, rfl, rfl⟩)
    | none => exact .inr (.inr ⟨rfl, rfl, rfl⟩)

theorem updDom_self (S : St) (b : Nat) (ks : List Nat) :
    (updDom C b ks S).blocks b = ⟨ks.map (itemFor C S b ks), (S.blocks b).leaving.filter (fun i => !ks.contains i.key) ++
      ((S.blocks b).shown.filter fun i => !ks.contains i.key).map (Item.leave (C.dirs b) S.groups),
      arrange none ((ks.map (itemFor C S b ks)).map (·.node)) (S.blocks b).dom⟩ := by
  simp [updDom]

theorem updDom_other (S : St) {b b' : Nat} (ks : List Nat) (h : b' ≠ b) : (updDom C b ks S).blocks b' = S.blocks b' := by
  simp [updDom, h]

/-- The items of the block after the update of the DOM. (sec-createeachblock) -/
theorem updDom_ids (S : St) (b : Nat) (ks : List Nat) (p : Nat × Nat) (hp : p ∈ (updDom C b ks S).ids b) :
    p ∈ S.ids b ∨ (p.1 ∈ ks ∧ p.2 = S.next + ks.idxOf p.1) := by
  obtain ⟨i, hi, rfl⟩ := mem_ids.1 hp
  rw [updDom_self] at hi
  rcases mem_items.1 hi with hi | hi
  · obtain ⟨k, hk, rfl⟩ := List.mem_map.1 hi
    have e := itemFor_key C S b ks k
    rcases itemFor_cases C S b ks k with ⟨i, h, h'⟩ | ⟨i, _, h, h'⟩ | ⟨_, _, h'⟩
    · exact .inl (mem_ids.2 ⟨i, mem_items.2 (.inl (find_some h).1), by rw [h']⟩)
    · exact .inl (mem_ids.2 ⟨i, mem_items.2 (.inr (findOut_some h).1), by rw [h']; rfl⟩)
    · exact .inr ⟨by simpa [Item.id, e] using hk, by rw [h']; rfl⟩
  · rcases List.mem_append.1 hi with hi | hi
    · exact .inl (mem_ids.2 ⟨i, mem_items.2 (.inr (List.mem_filter.1 hi).1), rfl⟩)
    · obtain ⟨j, hj, rfl⟩ := List.mem_map.1 hi
      exact .inl (mem_ids.2 ⟨j, mem_items.2 (.inl (List.mem_filter.1 hj).1), rfl⟩)

theorem nodup_map {α β : Type} (f : α → β) : ∀ l : List α, l.Nodup → (∀ a ∈ l, ∀ c ∈ l, f a = f c → a = c) → (l.map f).Nodup
  | [], _, _ => List.nodup_nil
  | y :: r, h, hf => by
    rw [List.nodup_cons] at h
    rw [List.map_cons, List.nodup_cons]
    refine ⟨fun m => ?_, nodup_map f r h.2 fun a ha c hc => hf a (List.mem_cons_of_mem _ ha) c (List.mem_cons_of_mem _ hc)⟩
    obtain ⟨c, hc, e⟩ := List.mem_map.1 m
    exact h.1 (hf c (List.mem_cons_of_mem _ hc) y List.mem_cons_self e ▸ hc)

theorem idxOf_inj {ks : List Nat} {a c : Nat} (ha : a ∈ ks) (h : ks.idxOf a = ks.idxOf c) : a = c := by
  have h1 := List.idxOf_lt_length_iff.2 ha
  have h2 : ks.idxOf c < ks.length := h ▸ h1
  have e1 := List.getElem_idxOf h1
  have e2 := List.getElem_idxOf h2
  simp only [h] at e1
  exact e1.symm.trans e2

theorem updDom_bi {S : St} (h : BI S) (b : Nat) (ks : List Nat) (hks : ks.Nodup) : BI (updDom C b ks S) := by
  have other : ∀ b', b' ≠ b → (updDom C b ks S).ids b' = S.ids b' ∧ (updDom C b ks S).shownIds b' = S.shownIds b' ∧
      ((updDom C b ks S).blocks b').dom = (S.blocks b').dom := fun b' hb => by
    simp only [St.ids, St.shownIds, St.outIds, updDom_other C S ks hb, and_self]
  have next : (updDom C b ks S).next = S.next + ks.length := rfl
  have fresh : ∀ b' p, p ∈ (updDom C b ks S).ids b' → p.2 < S.next + ks.length := fun b' p hp => by
    by_cases hb : b' = b
    · subst hb
      rcases updDom_ids C S b' ks p hp with hp | ⟨hk, hp⟩
      · exact Nat.lt_of_lt_of_le (h.fresh _ _ hp) (Nat.le_add_right _ _)
      · have := List.idxOf_lt_length_iff.2 hk; omega
    · rw [(other b' hb).1] at hp
      exact Nat.lt_of_lt_of_le (h.fresh _ _ hp) (Nat.le_add_right _ _)
  have keysb : (((updDom C b ks S).ids b).map (·.1)).Nodup := by
    simp only [St.ids, St.shownIds, St.outIds, updDom_self, List.map_append, List.map_map]
    rw [List.nodup_append]
    have e1 : ks.map ((fun p : Nat × Nat => p.1) ∘ Item.id ∘ itemFor C S b ks) = ks := by
      conv => rhs; rw [← List.map_id ks]
      exact List.map_congr_left fun k _ => itemFor_key C S b ks k
    have hk := h.keys b
    simp only [St.ids, St.shownIds, St.outIds, List.map_append, List.map_map] at hk
    rw [List.nodup_append] at hk
    refine ⟨by rw [e1]; exact hks, ?_, ?_⟩
    · rw [List.nodup_append]
      refine ⟨hk.2.1.sublist (List.filter_sublist.map _), hk.1.sublist (List.filter_sublist.map _), fun a ha c hc => ?_⟩
      obtain ⟨i, hi, rfl⟩ := List.mem_map.1 ha
      obtain ⟨j, hj, rfl⟩ := List.mem_map.1 hc
      exact fun e => hk.2.2 _ (List.mem_map.2 ⟨j, (List.mem_filter.1 hj).1, rfl⟩) _ (List.mem_map.2 ⟨i, (List.mem_filter.1 hi).1, rfl⟩) e.symm
    · rw [e1]
      intro a ha c hc e
      subst e
      rcases List.mem_append.1 hc with hc | hc <;> obtain ⟨j, hj, e⟩ := List.mem_map.1 hc <;>
        have := (List.mem_filter.1 hj).2 <;> have e : j.key = a := e <;> simp [e, ha] at this
  constructor
  · intro b'
    by_cases hb : b' = b
    · subst hb; exact keysb
    · rw [(other b' hb).1]; exact h.keys b'
  · have cross : ∀ b' p p', b' ≠ b → p ∈ (updDom C b ks S).ids b → p' ∈ S.ids b' → p.2 ≠ p'.2 := fun b' p p' hb hp hp' e => by
      rcases updDom_ids C S b ks p hp with hp | ⟨_, hp⟩
      · exact hb (h.nodes _ _ _ _ hp hp' e).1.symm
      · have := h.fresh _ _ hp'; omega
    intro b1 b2 p p' hp hp' e
    by_cases h1 : b1 = b <;> by_cases h2 : b2 = b
    · subst h1; subst h2
      refine ⟨rfl, ?_⟩
      rcases updDom_ids C S b2 ks p hp with q | ⟨q1, q⟩ <;> rcases updDom_ids C S b2 ks p' hp' with q' | ⟨q1', q'⟩
      · exact (h.nodes _ _ _ _ q q' e).2
      · have := h.fresh _ _ q; omega
      · have := h.fresh _ _ q'; omega
      · exact Prod.ext (idxOf_inj q1 (by omega)) e
    · subst h1; rw [(other b2 h2).1] at hp'
      exact absurd e (cross _ _ _ h2 hp hp')
    · subst h2; rw [(other b1 h1).1] at hp
      exact absurd e.symm (cross _ _ _ h1 hp' hp)
    · rw [(other b1 h1).1] at hp; rw [(other b2 h2).1] at hp'
      exact h.nodes _ _ _ _ hp hp' e
  · exact fun b' p hp => fresh b' p hp
  · intro b' p hp
    by_cases hb : b' = b
    · subst hb
      rw [updDom_self]
      refine (mem_arrange _ _ _ _).2 ?_
      obtain ⟨i, hi, rfl⟩ := mem_ids.1 hp
      rw [updDom_self] at hi
      rcases mem_items.1 hi with hi | hi
      · exact .inr (List.mem_map.2 ⟨i, hi, rfl⟩)
      · refine .inl ?_
        rcases List.mem_append.1 hi with hi | hi
        · exact h.dom b' i.id (mem_ids.2 ⟨i, mem_items.2 (.inr (List.mem_filter.1 hi).1), rfl⟩)
        · obtain ⟨j, hj, rfl⟩ := List.mem_map.1 hi
          exact h.dom b' j.id (mem_ids.2 ⟨j, mem_items.2 (.inl (List.mem_filter.1 hj).1), rfl⟩)
    · rw [(other b' hb).1] at hp; rw [(other b' hb).2.2]
      exact h.dom b' p hp
  · intro b'
    by_cases hb : b' = b
    · subst hb
      rw [St.shownIds, updDom_self]
      have e : (((ks.map (itemFor C S b' ks)).map Item.id).map (·.2)) = (ks.map (itemFor C S b' ks)).map (·.node) := by
        rw [List.map_map]; rfl
      simp only [e]
      have nd : ((ks.map (itemFor C S b' ks)).map (·.node)).Nodup := by
        rw [List.map_map]
        refine nodup_map _ ks hks fun a ha c hc hac => ?_
        have m : ∀ k ∈ ks, (itemFor C S b' ks k).id ∈ (updDom C b' ks S).ids b' := fun k hk =>
          mem_ids.2 ⟨_, by rw [updDom_self]; exact mem_items.2 (.inl (List.mem_map.2 ⟨k, hk, rfl⟩)), rfl⟩
        have ea := itemFor_key C S b' ks a
        have ec := itemFor_key C S b' ks c
        have ek : (itemFor C S b' ks a).key = (itemFor C S b' ks c).key := by
          have hac : (itemFor C S b' ks a).id.2 = (itemFor C S b' ks c).id.2 := hac
          rcases updDom_ids C S b' ks _ (m a ha) with q | ⟨q1, q⟩ <;> rcases updDom_ids C S b' ks _ (m c hc) with q' | ⟨q1', q'⟩
          · exact congrArg Prod.fst (h.nodes _ _ _ _ q q' hac).2
          · have := h.fresh _ _ q; omega
          · have := h.fresh _ _ q'; omega
          · refine idxOf_inj (a := (itemFor C S b' ks a).id.1) q1 ?_
            show _ = ks.idxOf (itemFor C S b' ks c).id.1
            omega
        rw [← ea, ← ec, ek]
      have := filter_arrange ((ks.map (itemFor C S b' ks)).map (·.node)) [] (S.blocks b').dom none rfl (by simpa using nd) (by simp)
      simpa using this
    · rw [(other b' hb).2.1, (other b' hb).2.2]; exact h.order b'

theorem updDom_shown (S : St) (b : Nat) (ks : List Nat) : ((updDom C b ks S).blocks b).shown.map (·.key) = ks := by
  rw [updDom_self, List.map_map]
  conv => rhs; rw [← List.map_id ks]
  exact List.map_congr_left fun k _ => itemFor_key C S b ks k

/-! ### Destroying items -/

/-- A destroyed element is that of an item that is being removed. (transition.outro.each-group) -/
theorem mem_dead {S : St} {n : Nat} (h : n ∈ dead C S) : ∃ b, ∃ i ∈ (S.blocks b).leaving, (S.blocks b).gone i = true ∧ i.node = n := by
  obtain ⟨b, _, h⟩ := List.mem_flatMap.1 h
  obtain ⟨i, hi, e⟩ := List.mem_map.1 h
  exact ⟨b, i, (List.mem_filter.1 hi).1, (List.mem_filter.1 hi).2, e⟩

theorem shown_alive {S : St} (h : BI S) {b : Nat} {i : Item} (hi : i ∈ (S.blocks b).shown) : i.node ∉ dead C S := fun hd => by
  obtain ⟨b', j, hj, _, e⟩ := mem_dead C hd
  obtain ⟨rfl, e⟩ := h.nodes b b' i.id j.id (mem_ids.2 ⟨i, mem_items.2 (.inl hi), rfl⟩) (mem_ids.2 ⟨j, mem_items.2 (.inr hj), rfl⟩) e.symm
  exact h.disjoint hi hj (congrArg Prod.fst e)

theorem sweep_shown (S : St) (b : Nat) : ((sweep C S).blocks b).shown = (S.blocks b).shown := rfl

theorem sweep_ids {S : St} {b : Nat} {p : Nat × Nat} (hp : p ∈ (sweep C S).ids b) : p ∈ S.ids b := by
  obtain ⟨i, hi, rfl⟩ := mem_ids.1 hp
  rcases mem_items.1 hi with hi | hi
  · exact mem_ids.2 ⟨i, mem_items.2 (.inl hi), rfl⟩
  · exact mem_ids.2 ⟨i, mem_items.2 (.inr (List.mem_filter.1 hi).1), rfl⟩

/-- The elements of the items that remain are not destroyed. (transition.outro.each-group) -/
theorem sweep_alive {S : St} (h : BI S) {b : Nat} {i : Item} (hi : i ∈ ((sweep C S).blocks b).items) : i.node ∉ dead C S := by
  rcases mem_items.1 hi with hi | hi
  · exact shown_alive C h hi
  · simpa using (List.mem_filter.1 hi).2

theorem sweep_bi {S : St} (h : BI S) : BI (sweep C S) := by
  constructor
  · intro b
    refine (h.keys b).sublist (List.Sublist.map _ ?_)
    exact List.Sublist.append (List.Sublist.refl _) (List.filter_sublist.map _)
  · exact fun b b' p p' hp hp' => h.nodes b b' p p' (sweep_ids C hp) (sweep_ids C hp')
  · exact fun b p hp => h.fresh b p (sweep_ids C hp)
  · intro b p hp
    refine List.mem_filter.2 ⟨h.dom b p (sweep_ids C hp), ?_⟩
    obtain ⟨i, hi, rfl⟩ := mem_ids.1 hp
    have := sweep_alive C h hi
    simpa [Item.id] using this
  · intro b
    show ((S.blocks b).dom.filter fun n => !(dead C S).contains n).filter ((S.shownIds b).map (·.2)).contains = (S.shownIds b).map (·.2)
    rw [List.filter_filter]
    conv => rhs; rw [← h.order b]
    apply List.filter_congr
    intro n _
    by_cases hn : n ∈ (S.shownIds b).map (·.2)
    · obtain ⟨p, hp, rfl⟩ := List.mem_map.1 hn
      obtain ⟨i, hi, rfl⟩ := List.mem_map.1 hp
      have := shown_alive C h hi
      simp [Item.id, this]
    · simp [hn]

end Pkg21StdlibMotion06
end SvelteRender
