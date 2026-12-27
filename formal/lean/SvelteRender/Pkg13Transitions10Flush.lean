/-
  Annex D.6 (SvelteRender), package 13-transitions-10: one update of the animated each block
  (sec-animateeachupdate): which items it moves, resumes and removes, the inline styles after it, and the
  document in which the animations start; the invariant of the states between the operations.
-/
import SvelteRender.Pkg13Transitions10Apply

set_option linter.unusedSectionVars false

namespace SvelteRender
namespace Pkg13Transitions10

open Lean.Grind
open Motion (Config Timing startTiming Rect)

variable {F : Type} [Field F] [LE F] [LT F] [Std.LawfulOrderLT F] [Std.IsLinearOrder F]
  [OrderedRing F] [DecidableEq F] [DecidableLT F]

variable {P : Prog F} {H : Host F}

/-- The invariant depends only on the clock, the runs, the managers, the records and the log. -/
theorem Inv.congr {S S' : St F} (i : Inv P S) (h1 : S'.now = S.now) (h2 : S'.runs = S.runs)
    (h3 : S'.latest = S.latest) (h4 : S'.anims = S.anims) (h5 : S'.log = S.log) : Inv P S' :=
  ⟨by rw [h1, h2]; exact i.run, by rw [h2]; exact i.cpT, by rw [h2, h3]; exact i.latT,
    by rw [h2, h4]; exact i.recd, by rw [h2, h4]; exact i.recT, by rw [h2, h5]; exact i.log⟩

/-! ## The items -/

/-- The items: each has its own element and key, and the items whose removal has not started are those of
    the collection. -/
structure Items (S : St F) : Prop where
  els : (S.items.map (·.el)).Nodup
  keys : (S.items.map (·.key)).Nodup
  lt : ∀ i ∈ S.items, i.el < S.next
  on : ∀ i ∈ S.items, i.out = none ↔ i.key ∈ S.order

theorem inj_of_nodup {α : Type} (f : α → Nat) : ∀ (l : List α), (l.map f).Nodup → ∀ a ∈ l, ∀ b ∈ l,
    f a = f b → a = b
  | [], _, a, ha, _, _, _ => by cases ha
  | x :: l, h, a, ha, b, hb, e => by
    rw [List.map_cons, List.nodup_cons] at h
    rcases List.mem_cons.1 ha with rfl | ha' <;> rcases List.mem_cons.1 hb with rfl | hb'
    · rfl
    · exact absurd (e ▸ List.mem_map_of_mem hb') h.1
    · exact absurd (e ▸ List.mem_map_of_mem ha') h.1
    · exact inj_of_nodup f l h.2 a ha' b hb' e

theorem nodup_map {α : Type} (f g : α → Nat) (l : List α) (h : (l.map f).Nodup)
    (k : ∀ a ∈ l, ∀ b ∈ l, g a = g b → f a = f b) : (l.map g).Nodup := by
  rw [List.Nodup, List.pairwise_map] at h ⊢
  exact h.imp_of_mem (fun ha hb n e => n (k _ ha _ hb e))

theorem find_key {S : St F} (t : Items S) {i : Item} (hi : i ∈ S.items) :
    S.items.find? (fun j => j.key == i.key) = some i := by
  cases h : S.items.find? (fun j => j.key == i.key) with
  | none => exact absurd (List.find?_eq_none.1 h i hi) (by simp)
  | some j =>
    have hk := List.find?_some h
    simp only [beq_iff_eq] at hk
    rw [inj_of_nodup _ _ t.keys j (List.mem_of_find?_eq_some h) i hi hk]

theorem mem_present {S : St F} (t : Items S) (ks : List Nat) (i : Item) :
    i ∈ present S ks ↔ i ∈ S.items ∧ i.key ∈ ks := by
  simp only [present, List.mem_filterMap]
  constructor
  · rintro ⟨k, hk, h⟩
    have h1 := List.find?_some h
    simp only [beq_iff_eq] at h1
    exact ⟨List.mem_of_find?_eq_some h, h1 ▸ hk⟩
  · rintro ⟨h, hk⟩; exact ⟨i.key, hk, find_key t h⟩

theorem present_keys (S : St F) : ∀ ks : List Nat, ((present S ks).map (·.key)).Sublist ks
  | [] => List.Sublist.refl _
  | k :: ks => by
    simp only [present, List.filterMap_cons]
    cases h : S.items.find? (fun i => i.key == k) with
    | none => exact (present_keys S ks).cons _
    | some i =>
      have h1 := List.find?_some h
      simp only [beq_iff_eq] at h1
      simp only [List.map_cons, h1]
      exact (present_keys S ks).cons_cons _

theorem moving_nodup {S : St F} (t : Items S) {ks : List Nat} (h : ks.Nodup) :
    ((moving H S ks).map (·.1)).Nodup := by
  simp only [moving, List.map_map]
  have hk : (((present S ks).filter (·.out.isNone)).map (·.key)).Nodup :=
    ((List.filter_sublist.map _).trans (present_keys S ks)).nodup h
  refine nodup_map _ _ _ hk ?_
  intro a ha b hb e
  have ha := ((mem_present t ks a).1 (List.mem_filter.1 ha).1).1
  have hb := ((mem_present t ks b).1 (List.mem_filter.1 hb).1).1
  rw [inj_of_nodup _ _ t.els a ha b hb e]

theorem mem_moving {S : St F} (t : Items S) (ks : List Nat) (m : Nat × Nat × Rect F) :
    m ∈ moving H S ks ↔ ∃ i ∈ S.items, i.key ∈ ks ∧ i.out = none ∧ m = (i.el, i.key, H.rect (dom S) i.el) := by
  simp only [moving, List.mem_map, List.mem_filter, mem_present t, Option.isNone_iff_eq_none]
  constructor
  · rintro ⟨i, ⟨⟨h1, h2⟩, h3⟩, rfl⟩; exact ⟨i, h1, h2, h3, rfl⟩
  · rintro ⟨i, h1, h2, h3, rfl⟩; exact ⟨i, ⟨⟨h1, h2⟩, h3⟩, rfl⟩

/-! ## Selecting items again (step 3) -/

/-- The elements that are unfixed. -/
def resumedEls (S : St F) (ks : List Nat) : List Nat := ((present S ks).filter (·.out.isSome)).map (·.el)

/-- The inline styles after the elements `els` have been unfixed. -/
def unfixed (S : St F) (els : List Nat) (e : Nat) : Inline :=
  if e ∈ els then (S.saved e).getD (S.inline e) else S.inline e

/-- What selecting the items again changes. -/
structure Resumed (P : Prog F) (S S' : St F) (els : List Nat) : Prop where
  inv : Inv P S'
  now : S'.now = S.now
  env : S'.env = S.env
  order : S'.order = S.order
  items : S'.items = S.items
  next : S'.next = S.next
  user : S'.user = S.user
  inline : S'.inline = unfixed S els
  saved : ∀ e, S'.saved e = if e ∈ els then none else S.saved e
  log : ∃ L, S'.log = S.log ++ L ∧ ∀ e ∈ L, e.2.isAnim = false
  same : Same S S'

theorem resume_fold : ∀ (l : List Item) (S : St F), Inv P S →
    Resumed P S (l.foldl (fun S i => intros P (unfix S i.el) i.el) S) (l.map (·.el))
  | [], S, i => ⟨i, rfl, rfl, rfl, rfl, rfl, rfl, by funext e; simp [unfixed], by simp, ⟨[], by simp, by simp⟩,
      Same.refl S⟩
  | a :: l, S, i => by
    have iu : Inv P (unfix S a.el) := i.congr rfl rfl rfl rfl rfl
    obtain ⟨i1, b, s⟩ := trans_intros iu a.el
    have h := resume_fold l _ i1
    rw [List.foldl_cons]
    obtain ⟨L, hL, nL⟩ := b.log
    obtain ⟨M, hM, nM⟩ := h.log
    refine ⟨h.inv, h.now.trans b.now, h.env.trans b.env, h.order.trans b.order, h.items.trans b.items,
      h.next.trans b.next, h.user.trans b.user, ?_, ?_, ⟨L ++ M, ?_, ?_⟩, ?_⟩
    · rw [h.inline]; funext e
      simp only [unfixed, b.inline, b.saved]
      simp only [unfix, List.map_cons, List.mem_cons]
      by_cases c : e = a.el <;> by_cases d : e ∈ l.map (·.el) <;> simp [c, d]
    · intro e
      rw [h.saved, b.saved]
      simp only [unfix, List.map_cons, List.mem_cons]
      by_cases c : e = a.el <;> by_cases d : e ∈ l.map (·.el) <;> simp [c, d]
    · rw [hM, hL, List.append_assoc]; rfl
    · intro e he
      rcases List.mem_append.1 he with he | he
      · exact nL e he
      · exact nM e he
    · exact Same.trans ⟨s.anims, s.runs⟩ h.same

theorem resumeAll_spec {S : St F} (i : Inv P S) (ks : List Nat) :
    Resumed P S (resumeAll P S ks) (resumedEls S ks) := resume_fold _ S i

theorem mem_resumedEls {S : St F} (t : Items S) (ks : List Nat) (e : Nat) :
    e ∈ resumedEls S ks ↔ ∃ i ∈ S.items, i.el = e ∧ i.key ∈ ks ∧ i.out ≠ none := by
  simp only [resumedEls, List.mem_map, List.mem_filter, mem_present t, Option.isSome_iff_ne_none]
  constructor
  · rintro ⟨i, ⟨⟨h1, h2⟩, h3⟩, rfl⟩; exact ⟨i, h1, rfl, h2, h3⟩
  · rintro ⟨i, h1, rfl, h2, h3⟩; exact ⟨i, ⟨⟨h1, h2⟩, h3⟩, rfl⟩

/-! ## The new items (step 4) -/

/-- The element of the item with the key `k` after the update: the one that the item had, or a new one. -/
def elAfter (S : St F) (ks : List Nat) (k : Nat) : Nat := (elOf S k).getD (S.next + (news S ks).idxOf k)

/-- The items after step 4 for the new keys. -/
def itemAfter (S : St F) (ks : List Nat) (k : Nat) : Item := ⟨elAfter S ks k, k, none⟩

theorem place_items (S : St F) (ks : List Nat) : (place P S ks).items =
    ks.map (itemAfter S ks) ++ S.items.filter (fun i => !ks.contains i.key) := by
  simp only [place]
  congr 1
  apply List.map_congr_left
  intro k _
  simp only [itemAfter, elAfter, elOf]
  cases h : S.items.find? (fun i => i.key == k) with
  | none => rfl
  | some i =>
    have h1 := List.find?_some h
    simp only [beq_iff_eq] at h1
    simp [h1]

theorem mem_news (S : St F) (ks : List Nat) (k : Nat) :
    k ∈ news S ks ↔ k ∈ ks ∧ ∀ i ∈ S.items, i.key ≠ k := by
  simp [news, List.mem_filter]

theorem elAfter_old {S : St F} (t : Items S) (ks : List Nat) {i : Item} (hi : i ∈ S.items) :
    elAfter S ks i.key = i.el := by
  simp only [elAfter, elOf, find_key t hi, Option.map_some, Option.getD_some]

theorem elAfter_new (S : St F) (ks : List Nat) {k : Nat} (h : ∀ i ∈ S.items, i.key ≠ k) :
    elAfter S ks k = S.next + (news S ks).idxOf k := by
  have : S.items.find? (fun i => i.key == k) = none := by
    rw [List.find?_eq_none]; intro i hi; simpa using h i hi
  simp only [elAfter, elOf, this, Option.map_none, Option.getD_none]

theorem idxOf_inj {l : List Nat} {a b : Nat} (ha : a ∈ l) (h : l.idxOf a = l.idxOf b) : a = b := by
  have h1 : l.idxOf a < l.length := List.idxOf_lt_length_iff.2 ha
  have h2 : l.idxOf b < l.length := h ▸ h1
  have e1 := List.getElem_idxOf h1
  have e2 := List.getElem_idxOf h2
  rw [← e1, ← e2]; congr 1

theorem elAfter_inj {S : St F} (t : Items S) {ks : List Nat} {a b : Nat} (ha : a ∈ ks)
    (h : elAfter S ks a = elAfter S ks b) : a = b := by
  by_cases ca : ∃ i ∈ S.items, i.key = a <;> by_cases cb : ∃ i ∈ S.items, i.key = b
  · obtain ⟨i, hi, rfl⟩ := ca
    obtain ⟨j, hj, rfl⟩ := cb
    rw [elAfter_old t ks hi, elAfter_old t ks hj] at h
    rw [inj_of_nodup _ _ t.els i hi j hj h]
  · obtain ⟨i, hi, rfl⟩ := ca
    rw [elAfter_old t ks hi, elAfter_new S ks (fun i hi e => cb ⟨i, hi, e⟩)] at h
    have := t.lt i hi; omega
  · obtain ⟨i, hi, rfl⟩ := cb
    rw [elAfter_old t ks hi, elAfter_new S ks (fun i hi e => ca ⟨i, hi, e⟩)] at h
    have := t.lt i hi; omega
  · have na := fun i hi e => ca ⟨i, hi, e⟩
    rw [elAfter_new S ks na, elAfter_new S ks (fun i hi e => cb ⟨i, hi, e⟩)] at h
    exact idxOf_inj ((mem_news S ks a).2 ⟨ha, na⟩) (by omega)

theorem place_ok {S : St F} (t : Items S) {ks : List Nat} (h : ks.Nodup) :
    (((place P S ks).items).map (·.el)).Nodup ∧ (((place P S ks).items).map (·.key)).Nodup ∧
      ∀ i ∈ (place P S ks).items, i.el < (place P S ks).next := by
  have keys : (((place P S ks).items).map (·.key)).Nodup := by
    rw [place_items, List.map_append, List.nodup_append]
    have e : (ks.map (itemAfter S ks)).map (·.key) = ks := by
      rw [List.map_map]; exact (List.map_congr_left (fun _ _ => rfl)).trans (List.map_id _)
    rw [e]
    refine ⟨h, (List.filter_sublist.map _).nodup t.keys, ?_⟩
    intro a ha b hb e
    obtain ⟨i, hi, rfl⟩ := List.mem_map.1 hb
    have := (List.mem_filter.1 hi).2
    simp only [Bool.not_eq_true', List.contains_eq_mem, decide_eq_false_iff_not] at this
    exact this (e ▸ ha)
  refine ⟨nodup_map _ _ _ keys ?_, keys, ?_⟩
  · intro a ha b hb e
    rw [place_items] at ha hb
    rcases List.mem_append.1 ha with ha | ha <;> rcases List.mem_append.1 hb with hb | hb
    · obtain ⟨k, hk, rfl⟩ := List.mem_map.1 ha
      obtain ⟨l, _, rfl⟩ := List.mem_map.1 hb
      exact elAfter_inj t hk e
    · obtain ⟨k, hk, rfl⟩ := List.mem_map.1 ha
      obtain ⟨hb, hn⟩ := List.mem_filter.1 hb
      have e : elAfter S ks k = elAfter S ks b.key := by rw [elAfter_old t ks hb]; exact e
      exact elAfter_inj t hk e
    · obtain ⟨k, hk, rfl⟩ := List.mem_map.1 hb
      obtain ⟨ha, hn⟩ := List.mem_filter.1 ha
      have e : elAfter S ks k = elAfter S ks a.key := by rw [elAfter_old t ks ha]; exact e.symm
      exact (elAfter_inj t hk e).symm
    · rw [inj_of_nodup _ _ t.els a (List.mem_filter.1 ha).1 b (List.mem_filter.1 hb).1 e]
  · intro i hi
    rw [place_items] at hi
    change i.el < S.next + (news S ks).length
    rcases List.mem_append.1 hi with hi | hi
    · obtain ⟨k, hk, rfl⟩ := List.mem_map.1 hi
      by_cases ca : ∃ i ∈ S.items, i.key = k
      · obtain ⟨j, hj, rfl⟩ := ca
        change elAfter S ks j.key < _
        rw [elAfter_old t ks hj]; have := t.lt j hj; omega
      · have na := fun i hi e => ca ⟨i, hi, e⟩
        change elAfter S ks k < _
        rw [elAfter_new S ks na]
        have := List.idxOf_lt_length_iff.2 ((mem_news S ks k).2 ⟨hk, na⟩); omega
    · have := t.lt i (List.mem_filter.1 hi).1; omega

/-! ## Removing items (steps 5 and 6) -/

theorem outros_fold : ∀ (l : List Item) (acc : St F × List (Nat × List Nat)), Inv P acc.1 →
    Trans P acc.1 (l.foldl (fun acc i =>
      let (S, w) := outros P acc.1 i.el
      (S, acc.2 ++ [(i.el, w)])) acc).1 ∧
    (l.foldl (fun acc i =>
      let (S, w) := outros P acc.1 i.el
      (S, acc.2 ++ [(i.el, w)])) acc).2.map (·.1) = acc.2.map (·.1) ++ l.map (·.el)
  | [], acc, i => ⟨Trans.refl i, by simp⟩
  | a :: l, acc, i => by
    have t := trans_outros i a.el
    obtain ⟨t2, e2⟩ := outros_fold l ((outros P acc.1 a.el).1, acc.2 ++ [(a.el, (outros P acc.1 a.el).2)]) t.1
    refine ⟨t.trans t2, ?_⟩
    rw [List.foldl_cons]
    exact e2.trans (by simp)

theorem lookup_none (ws : List (Nat × List Nat)) (e : Nat) : ws.lookup e = none ↔ e ∉ ws.map (·.1) := by
  induction ws with
  | nil => simp
  | cons a ws ih =>
    obtain ⟨b, w⟩ := a
    by_cases c : e = b
    · subst c; simp [List.lookup]
    · have : (e == b) = false := by simpa using c
      simp only [List.lookup, this, ih, List.map_cons, List.mem_cons, c, false_or]

/-- What PauseTransitions for the removed items changes: runs of transitions, and the items that are being
    removed now. -/
theorem pauseAll_spec {S : St F} (i : Inv P S) (rem : List Item) :
    Inv P (pauseAll P S rem) ∧ Same S (pauseAll P S rem) ∧ (pauseAll P S rem).now = S.now ∧
    (pauseAll P S rem).order = S.order ∧ (pauseAll P S rem).next = S.next ∧
    (pauseAll P S rem).inline = S.inline ∧ (pauseAll P S rem).saved = S.saved ∧
    (∃ L, (pauseAll P S rem).log = S.log ++ L ∧ ∀ e ∈ L, e.2.isAnim = false) ∧
    ∃ f : Item → Option (Nat × List Nat), (pauseAll P S rem).items = S.items.map (fun j => { j with out := f j }) ∧
      ∀ j ∈ S.items, (j.el ∈ rem.map (·.el) → f j ≠ none) ∧ (j.el ∉ rem.map (·.el) → f j = j.out) := by
  obtain ⟨⟨i1, b, s⟩, e⟩ := outros_fold rem (S, []) i
  simp only [pauseAll]
  generalize (rem.foldl (fun acc i =>
      let (S, w) := outros P acc.1 i.el
      (S, acc.2 ++ [(i.el, w)])) (S, ([] : List (Nat × List Nat)))) = r at i1 b s e ⊢
  simp only [List.map_nil, List.nil_append] at e
  refine ⟨i1.congr rfl rfl rfl rfl rfl, ⟨s.anims, s.runs⟩, b.now, b.order, b.next, b.inline, b.saved, b.log,
    fun j => match r.2.lookup j.el with | some w => some (r.1.ngroups, w) | none => j.out, ?_, ?_⟩
  · rw [b.items]
    apply List.map_congr_left
    intro j _
    dsimp only
    split <;> rename_i h <;> simp only [h]
  · intro j _
    constructor
    · intro h
      cases h1 : r.2.lookup j.el with
      | none => exact absurd (e ▸ h) ((lookup_none _ _).1 h1)
      | some w => simp only [h1]; exact fun h => by cases h
    · intro h
      rw [← e] at h
      simp only [(lookup_none _ _).2 h]

/-! ## The state in which the animations start -/

/-- The elements that an update removes. -/
def removedEls (S : St F) (ks : List Nat) : List Nat := (removedOf S ks).map (·.el)

theorem mem_removed_placed {S R : St F} (hR : R.items = S.items) (ks : List Nat) (e : Nat) :
    e ∈ removedEls (place P R ks) ks ↔ ∃ i ∈ S.items, i.el = e ∧ i.key ∉ ks ∧ i.out = none := by
  simp only [removedEls, removedOf, List.mem_map, List.mem_filter, place_items, List.mem_append, hR]
  constructor
  · rintro ⟨i, ⟨h1, h2⟩, rfl⟩
    simp only [Bool.and_eq_true, Option.isNone_iff_eq_none, Bool.not_eq_true', List.contains_eq_mem,
      decide_eq_false_iff_not] at h2
    rcases h1 with ⟨k, hk, rfl⟩ | h1
    · exact absurd hk h2.2
    · exact ⟨i, h1.1, rfl, h2.2, h2.1⟩
  · rintro ⟨i, h1, rfl, h2, h3⟩
    exact ⟨i, ⟨.inr ⟨h1, by simpa using h2⟩, by simp [h2, h3]⟩, rfl⟩

/-- What steps 1 to 6 of AnimateEachUpdate and the effects of the flush do: `U` is the state in which the
    animations start. `D` is the state after step 4, in which the removed items are measured. -/
structure Updated (P : Prog F) (H : Host F) (S : St F) (ks : List Nat) (late : Env) (U : St F) : Prop where
  inv : Inv P U
  now : U.now = S.now
  env : U.env = late
  order : U.order = ks
  next : U.next = S.next + (news S ks).length
  same : Same S U
  log : ∃ L, U.log = S.log ++ L ∧ ∀ e ∈ L, e.2.isAnim = false
  inline : U.inline = (fix H (placed P S ks) (removedEls (placed P S ks) ks)).inline
  saved : U.saved = (fix H (placed P S ks) (removedEls (placed P S ks) ks)).saved
  items : ∃ f : Item → Option (Nat × List Nat),
    U.items = ((ks.map (itemAfter S ks)) ++ S.items.filter (fun i => !ks.contains i.key)).map
      (fun j => { j with out := f j }) ∧
    (∀ k ∈ ks, f (itemAfter S ks k) = none) ∧ ∀ j ∈ S.items, j.key ∉ ks → f j ≠ none

theorem Same.congr {S S' T T' : St F} (h : Same S S') (h1 : S.anims = T.anims) (h2 : S.runs = T.runs)
    (h3 : S'.anims = T'.anims) (h4 : S'.runs = T'.runs) : Same T T' :=
  ⟨by rw [← h1, ← h3]; exact h.anims, by rw [← h2, ← h4]; exact h.runs⟩

theorem elAfter_congr {S R : St F} (h1 : R.items = S.items) (h2 : R.next = S.next) (ks : List Nat) :
    elAfter R ks = elAfter S ks := by
  funext k; simp only [elAfter, elOf, news, h1, h2]

theorem placed_spec {S : St F} (i : Inv P S) (ks : List Nat) :
    Inv P (placed P S ks) ∧ Same S (placed P S ks) ∧ (placed P S ks).now = S.now ∧
    (placed P S ks).order = ks ∧ (placed P S ks).next = S.next + (news S ks).length ∧
    (∃ L, (placed P S ks).log = S.log ++ L ∧ ∀ e ∈ L, e.2.isAnim = false) ∧
    (placed P S ks).items = ks.map (itemAfter S ks) ++ S.items.filter (fun i => !ks.contains i.key) ∧
    (∀ e, e < S.next → (placed P S ks).inline e = unfixed S (resumedEls S ks) e) ∧
    ∀ e, (placed P S ks).saved e = if e ∈ resumedEls S ks then none else S.saved e := by
  have r := resumeAll_spec i ks
  have hn : news (resumeAll P S ks) ks = news S ks := by simp only [news, r.items]
  refine ⟨r.inv.congr rfl rfl rfl rfl rfl, ⟨r.same.anims, r.same.runs⟩, r.now, rfl, ?_, r.log, ?_, ?_, r.saved⟩
  · change (resumeAll P S ks).next + (news (resumeAll P S ks) ks).length = _
    rw [r.next, hn]
  · have e : itemAfter (resumeAll P S ks) ks = itemAfter S ks := by
      funext k; simp only [itemAfter, elAfter_congr r.items r.next]
    rw [placed, place_items, r.items, e]
  · intro e he
    simp only [placed, place, r.next, he, ite_true, r.inline]

theorem updated_spec {S : St F} (i : Inv P S) (t : Items S) (ks : List Nat) (late : Env) :
    Updated P H S ks late (updated P H S ks late) := by
  obtain ⟨i1, s1, n1, o1, x1, ⟨L1, l1, c1⟩, m1, _, _⟩ := placed_spec i ks
  have hr := mem_removed_placed (P := P) (resumeAll_spec i ks).items ks
  simp only [updated]
  change ∀ e, e ∈ removedEls (placed P S ks) ks ↔ _ at hr
  generalize hD : placed P S ks = D at i1 s1 n1 o1 x1 l1 m1 hr ⊢
  have i2 : Inv P (fix H D ((removedOf D ks).map (·.el))) := i1.congr rfl rfl rfl rfl rfl
  obtain ⟨i3, s3, n3, o3, x3, e3, v3, ⟨L3, l3, c3⟩, f, hf, kf⟩ := pauseAll_spec i2 (removedOf D ks)
  obtain ⟨i4, b4, s4⟩ := trans_foldl (P := P) (intros P) (fun _ e i => trans_intros i e)
    ((news S ks).map (fun k => S.next + (news S ks).idxOf k)) _ i3
  obtain ⟨L4, l4, c4⟩ := b4.log
  refine ⟨i4.congr rfl rfl rfl rfl rfl, b4.now.trans (n3.trans n1), rfl, b4.order.trans (o3.trans o1),
    b4.next.trans (x3.trans x1), ?_, ⟨L1 ++ L3 ++ L4, ?_, ?_⟩, ?_, ?_, f, ?_, ?_, ?_⟩
  · exact s1.trans ((s3.congr rfl rfl rfl rfl : Same D _).trans (s4.congr rfl rfl rfl rfl))
  · refine l4.trans ?_
    rw [l3]
    change D.log ++ L3 ++ L4 = _
    rw [l1]; simp only [List.append_assoc]
  · intro e he
    simp only [List.mem_append] at he
    rcases he with (he | he) | he
    · exact c1 e he
    · exact c3 e he
    · exact c4 e he
  · rw [hD]; exact b4.inline.trans e3
  · rw [hD]; exact b4.saved.trans v3
  · refine b4.items.trans (hf.trans ?_)
    change D.items.map _ = _
    rw [m1]
  · intro k hk
    refine ((kf (itemAfter S ks k) ?_).2 ?_).trans rfl
    · change _ ∈ D.items; rw [m1]; exact List.mem_append_left _ (List.mem_map_of_mem hk)
    · intro h
      obtain ⟨j, hj, e, hn, _⟩ := (hr _).1 h
      have e : elAfter S ks k = elAfter S ks j.key := by rw [elAfter_old t ks hj]; exact e.symm
      exact hn (elAfter_inj t hk e ▸ hk)
  · intro j hj hn
    have hm : j ∈ D.items := by
      rw [m1]; exact List.mem_append_right _ (List.mem_filter.2 ⟨hj, by simpa using hn⟩)
    by_cases c : j.out = none
    · exact (kf j hm).1 ((hr _).2 ⟨j, hj, rfl, hn, c⟩)
    · by_cases d : j.el ∈ (removedOf D ks).map (·.el)
      · exact (kf j hm).1 d
      · rw [(kf j hm).2 d]; exact c

theorem Updated.shape {S U : St F} {ks : List Nat} {late : Env} (u : Updated P H S ks late U) (t : Items S)
    (h : ks.Nodup) : Items U ∧ (dom U).shown = ks.map (elAfter S ks) ∧
      (dom U).leaving = (S.items.filter (fun i => !ks.contains i.key)).map (·.el) := by
  obtain ⟨f, hf, h1, h2⟩ := u.items
  obtain ⟨a, b, c⟩ := place_ok (P := P) t h
  rw [place_items] at a b c
  have hx : (place P S ks).next = U.next := by rw [u.next]; rfl
  refine ⟨⟨?_, ?_, ?_, ?_⟩, ?_, ?_⟩
  · rw [hf, List.map_map]; exact a
  · rw [hf, List.map_map]; exact b
  · intro i hi
    rw [hf] at hi
    obtain ⟨j, hj, rfl⟩ := List.mem_map.1 hi
    rw [← hx]; exact c j hj
  · intro i hi
    rw [hf] at hi
    obtain ⟨j, hj, rfl⟩ := List.mem_map.1 hi
    rw [u.order]
    rcases List.mem_append.1 hj with hj | hj
    · obtain ⟨k, hk, rfl⟩ := List.mem_map.1 hj
      exact ⟨fun _ => hk, fun _ => h1 k hk⟩
    · obtain ⟨hj, hn⟩ := List.mem_filter.1 hj
      have hn : j.key ∉ ks := by simpa using hn
      exact ⟨fun e => absurd e (h2 j hj hn), fun e => absurd e hn⟩
  · simp only [dom, u.order, hf]
    rw [List.filter_map, List.map_map, List.filter_append, List.map_append]
    have e1 : (ks.map (itemAfter S ks)).filter ((fun i => ks.contains i.key) ∘
        (fun j : Item => { j with out := f j })) = ks.map (itemAfter S ks) := by
      rw [List.filter_eq_self]; intro i hi
      obtain ⟨k, hk, rfl⟩ := List.mem_map.1 hi
      simpa [itemAfter] using hk
    have e2 : (S.items.filter (fun i => !ks.contains i.key)).filter ((fun i => ks.contains i.key) ∘
        (fun j : Item => { j with out := f j })) = [] := by
      rw [List.filter_eq_nil_iff]; intro i hi
      have := (List.mem_filter.1 hi).2
      simpa using this
    rw [e1, e2, List.map_map]; simp only [List.map_nil, List.append_nil]; rfl
  · simp only [dom, u.order, hf]
    rw [List.filter_map, List.map_map, List.filter_append, List.map_append]
    have e1 : (ks.map (itemAfter S ks)).filter ((fun i => !ks.contains i.key) ∘
        (fun j : Item => { j with out := f j })) = [] := by
      rw [List.filter_eq_nil_iff]; intro i hi
      obtain ⟨k, hk, rfl⟩ := List.mem_map.1 hi
      simpa [itemAfter] using hk
    have e2 : (S.items.filter (fun i => !ks.contains i.key)).filter ((fun i => !ks.contains i.key) ∘
        (fun j : Item => { j with out := f j })) = S.items.filter (fun i => !ks.contains i.key) := by
      rw [List.filter_eq_self]; intro i hi
      exact (List.mem_filter.1 hi).2
    rw [e1, e2]; rfl

/-! ## A whole flush -/

/-- The state in which the animations of a flush start (sec-animateeachupdate step 7). -/
def startState (P : Prog F) (H : Host F) (S : St F) (ks : List Nat) (env late : Env) : St F :=
  updated P H { S with env := env } ks late

/-- What a flush does (sec-animateeachupdate): the calls of the animation function, the inline styles, the
    runs of animations that it aborts, and the state for the next operation. -/
structure Flushed (P : Prog F) (H : Host F) (S : St F) (ks : List Nat) (env late : Env) (S' : St F) : Prop where
  inv : Inv P S'
  now : S'.now = S.now
  items : Items S'
  tight : ∀ (r : Nat) (x : Run F), S'.runs[r]? = some x → x.dir = none → Tight S'.now x
  order : S'.order = ks
  next : S'.next = S.next + (news S ks).length
  old : ∀ i ∈ S'.items, i.key ∈ ks ∨ (i.out ≠ none ∧ ∃ j ∈ S.items, j.el = i.el ∧ j.key = i.key)
  calls : calls S'.log = calls S.log ++ expected P H (startState P H S ks env late) (moving H S ks)
  inline : S'.inline = (startState P H S ks env late).inline
  saved : S'.saved = (startState P H S ks env late).saved
  kept : ∀ (r : Nat) (x : Run F), S.runs[r]? = some x → x.dir = none → Tight S.now x →
    x.el ∉ (moving H S ks).map (·.1) → (∃ i ∈ S'.items, i.el = x.el) → S'.runs[r]? = some x
  begun : ∀ (T : F) (r el f : Nat) (p : Option Nat) (a b : Rect F), (T, .anim r el f p a b) ∈ S'.log →
    (T, .anim r el f p a b) ∉ S.log → (P.anim f a b p).tick = true → (P.anim f a b p).immediate = false →
    (S.now, .tick r el 0) ∈ S'.log
  aborted : ∀ m ∈ moving H S ks, ∀ (r : Nat) (x : Run F), S.runs[r]? = some x → x.dir = none → x.el = m.1 →
    ∃ y : Run F, S'.runs[r]? = some y ∧ y.aborted = true

theorem Items.env {S : St F} (t : Items S) (e : Env) : Items { S with env := e } := ⟨t.els, t.keys, t.lt, t.on⟩

theorem startState_spec {S : St F} (i : Inv P S) (t : Items S) (ks : List Nat) (env late : Env) :
    Updated P H { S with env := env } ks late (startState P H S ks env late) :=
  updated_spec (S := { S with env := env }) (i.congr rfl rfl rfl rfl rfl) (t.env env : Items { S with env := env }) ks late

theorem finished_filter {S S' : St F} {gone : List Nat} (f : Finished P S S' gone) :
    ∃ p : Item → Bool, S'.items = S.items.filter p := by
  obtain ⟨p, h, _⟩ := f.items
  exact ⟨_, h⟩

theorem finished_items {S S' : St F} {gone : List Nat} (f : Finished P S S' gone) (t : Items S) : Items S' := by
  obtain ⟨p, h⟩ := finished_filter f
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [h]; exact (List.filter_sublist.map _).nodup t.els
  · rw [h]; exact (List.filter_sublist.map _).nodup t.keys
  · rw [h, f.next]; exact fun i hi => t.lt i (List.mem_filter.1 hi).1
  · rw [h, f.order]; exact fun i hi => t.on i (List.mem_filter.1 hi).1

theorem finished_tight {S S' : St F} {gone : List Nat} (i : Inv P S) (f : Finished P S S' gone) (r : Nat)
    (x : Run F) (h : S'.runs[r]? = some x) (d : x.dir = none) : Tight S'.now x := by
  obtain ⟨z, hz, dz⟩ := f.back r x h d
  have := f.runs r z hz dz
  rw [h] at this; cases this
  rw [f.now]; exact tight_endX (i.run r z hz dz)

theorem endX_aborted {now : F} {gone : List Nat} {x : Run F} (h : x.aborted = true) :
    (endX now gone x).aborted = true := by
  simp only [endX]
  split
  · rfl
  · simp [beginX, advX, h]

/-- A run that is not due stays as it is, when its element stays. -/
theorem endX_tight {now : F} {gone : List Nat} {x : Run F} (t : Tight now x) (h : x.el ∉ gone) :
    endX now gone x = x := by
  have hc : gone.contains x.el = false := by simpa using h
  simp only [endX, hc, Bool.false_eq_true, ite_false]
  cases ha : x.aborted with
  | true => simp [beginX, advX, ha]
  | false =>
    have hb := t.begun ha
    simp only [beginX, hb, Bool.true_or, ite_true, advX, ha, Bool.false_eq_true, ite_false]
    cases hp : x.phase with
    | wait due => simp only [t.wait due ha hp, ite_true]
    | play tm => simp only [t.play tm ha hp, ite_true]
    | fin tm a => rfl

/-- The element of an item that is still there has not been destroyed. -/
theorem not_gone {S S' : St F} {gone : List Nat} (f : Finished P S S' gone) (t : Items S) {e : Nat}
    (h : ∃ i ∈ S'.items, i.el = e) : e ∉ gone := by
  obtain ⟨p, h1, rfl, _⟩ := f.items
  obtain ⟨i, hi, rfl⟩ := h
  rw [h1] at hi
  obtain ⟨hi, hp⟩ := List.mem_filter.1 hi
  intro hc
  obtain ⟨j, hj, he⟩ := List.mem_map.1 hc
  obtain ⟨hj, hq⟩ := List.mem_filter.1 hj
  rw [inj_of_nodup _ _ t.els j hj i hi he] at hq
  rw [hq] at hp; cases hp

theorem flush_spec (hP : P.Timed) {S : St F} (i : Inv P S) (t : Items S) {ks : List Nat} (h : ks.Nodup)
    (env late : Env) : Flushed P H S ks env late (flush P H S ks env late) := by
  have u := startState_spec (H := H) i t ks env late
  obtain ⟨iU, _, _⟩ := u.shape (t.env env) h
  simp only [flush]
  change Flushed P H S ks env late (finish ((moving H S ks).foldl (applyAnim P H) (startState P H S ks env late)))
  generalize hU : startState P H S ks env late = U at u iU ⊢
  obtain ⟨i1, r1, g1, c1, a1⟩ := fold_apply (H := H) hP (moving H S ks) U U [] u.inv u.inv
    ⟨Rest.refl U, ⟨[], by simp, by simp⟩, fun _ _ => rfl⟩ (moving_nodup t h) (by simp)
  have iV : Items ((moving H S ks).foldl (applyAnim P H) U) :=
    ⟨by rw [r1.items]; exact iU.els, by rw [r1.items]; exact iU.keys, by rw [r1.items, r1.next]; exact iU.lt,
      by rw [r1.items, r1.order]; exact iU.on⟩
  obtain ⟨gone, f⟩ := finish_spec i1
  obtain ⟨L, hL, nL⟩ := f.log
  obtain ⟨M, hM, nM⟩ := u.log
  refine ⟨f.inv, f.now.trans (r1.now.trans u.now), finished_items f iV, finished_tight i1 f,
    f.order.trans (r1.order.trans u.order), f.next.trans (r1.next.trans u.next), ?_, ?_,
    by rw [hU]; exact f.inline.trans r1.inline, by rw [hU]; exact f.saved.trans r1.saved, ?_, ?_, ?_⟩
  · intro j hj
    obtain ⟨p, hp⟩ := finished_filter f
    rw [hp, r1.items] at hj
    have hj := (List.mem_filter.1 hj).1
    obtain ⟨g, hg, _, h2⟩ := u.items
    rw [hg] at hj
    obtain ⟨k, hk, rfl⟩ := List.mem_map.1 hj
    rcases List.mem_append.1 hk with hk | hk
    · obtain ⟨l, hl, rfl⟩ := List.mem_map.1 hk
      exact .inl hl
    · obtain ⟨hk, hn⟩ := List.mem_filter.1 hk
      exact .inr ⟨h2 k hk (by simpa using hn), k, hk, rfl, rfl⟩
  · rw [calls_ext hL nL, c1, calls_ext hM nM, hU]
  · intro r x hx hd ht hn hi
    have e1 := fold_other (H := H) hP (moving H S ks) u.inv ((u.same.runs r x hd).2 hx) hn
    have e2 := f.runs r x e1 hd
    rw [e2, r1.now, u.now]
    exact congrArg some (endX_tight ht (not_gone f iV hi))
  · intro T r el g p a b h1 h2 ht him
    have h3 : (T, Log.anim r el g p a b) ∈ ((moving H S ks).foldl (applyAnim P H) U).log := by
      rw [hL] at h1
      rcases List.mem_append.1 h1 with h1 | h1
      · exact h1
      · exact absurd (nL _ h1) (by simp [Log.isAnim])
    rcases fold_new (H := H) hP (moving H S ks) u.inv (moving_nodup t h) T r el g p a b h3 with h4 | h4
    · rw [hM] at h4
      rcases List.mem_append.1 h4 with h4 | h4
      · exact absurd h4 h2
      · exact absurd (nM _ h4) (by simp [Log.isAnim])
    · obtain ⟨x, hx, hd, he, hc, hb⟩ := h4
      rw [← hc] at ht him
      have := f.tick0 r x hx hd ht (hb him).1 (hb him).2
      rw [r1.now, u.now, he] at this; exact this
  · intro m hm r x hx hd he
    obtain ⟨y, hy, hb⟩ := a1 m hm r x ((u.same.runs r x hd).2 hx) hd he
    obtain ⟨z, hz, l⟩ := g1 r x ((u.same.runs r x hd).2 hx)
    rw [hy] at hz; cases hz
    exact ⟨_, f.runs r y hy (l.dir.trans hd), endX_aborted hb⟩

/-! ## The states between the operations -/

/-- The invariant of the states between the operations. -/
structure Good (P : Prog F) (S : St F) : Prop where
  inv : Inv P S
  items : Items S
  tight : ∀ (r : Nat) (x : Run F), S.runs[r]? = some x → x.dir = none → Tight S.now x

theorem good_mount (ks : List Nat) (env : Env) (h : ks.Nodup) : Good P (mount P ks env : St F) := by
  have hk : (mount P ks env : St F).items.map (·.key) = ks := by
    simp only [mount, List.map_map]
    exact (List.map_congr_left (fun _ _ => rfl)).trans (List.zipIdx_map_fst 0 ks)
  have he : (mount P ks env : St F).items.map (·.el) = List.range ks.length := by
    simp only [mount, List.map_map]
    refine (List.map_congr_left (g := Prod.snd) (fun _ _ => rfl)).trans ?_
    rw [List.zipIdx_map_snd, List.range_eq_range']
  refine ⟨⟨?_, ?_, ?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_, ?_⟩, ?_⟩
  · intro r x e; simp [mount] at e
  · intro r x q e; simp [mount] at e
  · intro el d b q e; cases e
  · intro r x e; simp [mount] at e
  · intro el q e; cases e
  · intro T e h; cases h
  · rw [he]; exact List.nodup_range
  · rw [hk]; exact h
  · intro i hi
    have := List.mem_map_of_mem (f := (·.el)) hi
    rw [he] at this; exact List.mem_range.1 this
  · intro i hi
    have hm := List.mem_map_of_mem (f := (·.key)) hi
    rw [hk] at hm
    refine ⟨fun _ => hm, fun _ => ?_⟩
    obtain ⟨x, _, rfl⟩ := List.mem_map.1 hi
    rfl
  · intro r x e; simp [mount] at e

theorem runOK_later {now T : F} {x : Run F} (h : RunOK now x) (t : Tight now x) (hT : now ≤ T) : RunOK T x := by
  refine ⟨h.intro, h.cp, h.active, h.delay, h.dur, ?_, h.wait, ?_, ?_, h.ab, h.st, ?_⟩
  · have := h.req; grind
  · intro tm e; obtain ⟨s, h1, h2, h3⟩ := h.tm tm e; exact ⟨s, h1, h2, by grind⟩
  · intro tm a e; obtain ⟨h1, h2, h3⟩ := h.fin tm a e; exact ⟨h1, h2, by grind⟩
  · intro ha hb; rw [t.begun ha] at hb; cases hb

theorem inv_later {S : St F} (g : Good P S) {T : F} (hT : S.now ≤ T) : Inv P { S with now := T } :=
  ⟨fun r x e d => runOK_later (g.inv.run r x e d) (g.tight r x e d) hT, g.inv.cpT, g.inv.latT, g.inv.recd,
    g.inv.recT, g.inv.log⟩

/-- The `tick` calls of an animation frame for the run `r`. -/
def tickRun (S : St F) (r : Nat) : St F :=
  match S.runs[r]? with
  | some x => match x.phase with
    | .play tm => if !x.aborted && x.cfg.tick && decide (tm.start < S.now) then
        S.add (.tick r x.el (tm.progress S.now)) else S
    | _ => S
  | none => S

theorem frame_eq (S : St F) (T : F) : frame S T =
    (List.range (finish { S with now := T }).runs.length).foldl tickRun (finish { S with now := T }) := rfl

theorem tickRun_spec {S : St F} (i : Inv P S) (r : Nat) : Trans P S (tickRun S r) ∧ (tickRun S r).runs = S.runs := by
  simp only [tickRun]
  cases hx : S.runs[r]? with
  | none => exact ⟨Trans.refl i, rfl⟩
  | some x =>
    simp only
    cases hp : x.phase with
    | wait due => exact ⟨Trans.refl i, rfl⟩
    | fin tm a => exact ⟨Trans.refl i, rfl⟩
    | play tm =>
      simp only
      split
      · rename_i c
        simp only [Bool.and_eq_true, decide_eq_true_eq] at c
        refine ⟨trans_add i _ rfl ⟨x, hx, fun _ => ⟨rfl, .inr ⟨tm, by simp only [Run.tm, hp], rfl, ?_⟩⟩⟩, rfl⟩
        have := c.2; grind
      · exact ⟨Trans.refl i, rfl⟩

theorem ticks_spec : ∀ (l : List Nat) (S : St F), Inv P S →
    Trans P S (l.foldl tickRun S) ∧ (l.foldl tickRun S).runs = S.runs
  | [], _, i => ⟨Trans.refl i, rfl⟩
  | r :: l, S, i => by
    obtain ⟨t, e⟩ := tickRun_spec i r
    obtain ⟨t2, e2⟩ := ticks_spec l _ t.1
    exact ⟨t.trans t2, e2.trans e⟩

/-- What an animation frame does. -/
theorem frame_spec {S : St F} (g : Good P S) {T : F} (hT : S.now ≤ T) : Good P (frame S T) ∧
    ∃ gone, Finished P { S with now := T } (finish { S with now := T }) gone ∧
      Base (finish { S with now := T }) (frame S T) ∧ (frame S T).runs = (finish { S with now := T }).runs := by
  have i := inv_later g hT
  obtain ⟨gone, f⟩ := finish_spec i
  obtain ⟨t, e⟩ := ticks_spec (List.range (finish { S with now := T }).runs.length) _ f.inv
  rw [← frame_eq] at t e
  have b := t.2.1
  have h1 := finished_items f (⟨g.items.els, g.items.keys, g.items.lt, g.items.on⟩ : Items { S with now := T })
  refine ⟨⟨t.1, ?_, ?_⟩, gone, f, b, e⟩
  · exact ⟨by rw [b.items]; exact h1.els, by rw [b.items]; exact h1.keys, by rw [b.items, b.next]; exact h1.lt,
      by rw [b.items, b.order]; exact h1.on⟩
  · intro r x hx d
    rw [e] at hx; rw [b.now]
    exact finished_tight i f r x hx d

theorem good_step (hP : P.Timed) {S : St F} (g : Good P S) (o : Op F) (v : Valid S o) : Good P (step P H S o) := by
  cases o with
  | flush ks env late =>
    have f := flush_spec (H := H) hP g.inv g.items (ks := ks) v env late
    exact ⟨f.inv, f.items, f.tight⟩
  | frame T => exact (frame_spec g v).1
  | user k on =>
    simp only [step]
    split
    · exact ⟨g.inv.congr rfl rfl rfl rfl rfl, ⟨g.items.els, g.items.keys, g.items.lt, g.items.on⟩, g.tight⟩
    · exact g
  | style k inl =>
    simp only [step]
    split
    · exact ⟨g.inv.congr rfl rfl rfl rfl rfl, ⟨g.items.els, g.items.keys, g.items.lt, g.items.on⟩, g.tight⟩
    · exact g

/-- Every state between the operations satisfies the invariant. -/
theorem reach_good (hP : P.Timed) {S : St F} (h : Reach P H S) : Good P S := by
  induction h with
  | mount ks env h => exact good_mount ks env h
  | step S o _ v ih => exact good_step hP ih o v

end Pkg13Transitions10
end SvelteRender
