/-
  Annex D.6 (SvelteRender), work package 16-special-elements-06: the invariant of the states that operations produce
  (`WOk`, `reach_ok`): the page is what the mounted instances say, and the record of each title element is that of the last run of
  its effect. See spec/93-annex-d-formal/06-render.md.
-/
import SvelteRender.Pkg16SpecialElements06Flush

namespace SvelteRender.Pkg16SpecialElements06

/-! ## The other operations on the page -/

theorem look_congr {T T' : List Inst} (hn : (idsL T).Nodup) (hn' : (idsL T').Nodup) {s : Slot}
    (h1 : ∀ l, (s, l) ∈ boxesL T → (s, l) ∈ boxesL T') (h2 : ∀ l, (s, l) ∈ boxesL T' → ∃ l', (s, l') ∈ boxesL T) :
    look T' s = look T s := by
  by_cases hh : ∃ n, s = .host n
  · obtain ⟨n, rfl⟩ := hh; rfl
  · have hh' : ∀ n, s ≠ .host n := fun n e => hh ⟨n, e⟩
    by_cases he : ∃ l, (s, l) ∈ boxesL T
    · obtain ⟨l, hl⟩ := he; rw [look_mem hn hl hh', look_mem hn' (h1 l hl) hh']
    · rw [look_none (fun l hl => he ⟨l, hl⟩) hh', look_none (fun l hl => he (h2 l hl)) hh']

theorem flatMap_congr' {α β : Type} {f g : α → List β} : ∀ {l : List α}, (∀ x ∈ l, f x = g x) → l.flatMap f = l.flatMap g
  | [], _ => rfl
  | x :: l, h => by simp [h x (.head _), flatMap_congr' fun y hy => h y (.tail _ hy)]

/-- An insertion by another program, as the last child of `document.head`. -/
theorem inv_append {T : List Inst} {D : Dom} (i : Inv T D) (lab : Option String) : Inv T (D.append 0 .host lab) := by
  have hfresh : D.next ∉ idsL T := fun m => by have := (i.lt _ m).2; omega
  refine ⟨append_ok i.ok 0 .host lab, i.nd, fun x hx => ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, i.tops, i.keys⟩
  · have := i.lt x hx; simp only [Dom.append]; omega
  · intro n l hb
    have := (i.lt _ (boxesL_ids T _ hb).1).1
    simp only [Slot.num] at this
    simp only [Dom.append]; rw [ite_eq_right (by omega)]; exact i.els n l hb
  · intro q hq
    simp only [Dom.append]
    split
    · rw [i.hist q hq, List.flatMap_append]; simp [look]
    · exact i.hist q hq
  · intro s hs
    simp only [Dom.append, ite_true, List.mem_append, List.mem_singleton] at hs
    rcases hs with hs | rfl
    · exact i.head s hs
    · exact .inl ⟨_, rfl⟩
  · intro s hs
    simp only [Dom.append] at hs; exact i.tgt s hs
  · intro q hq s hs
    simp only [Dom.append] at hs ⊢
    have old : s ∈ D.hist q → s.num < D.next + 1 ∧ ∀ n, s = .host n → n ∉ idsL T := fun h =>
      ⟨Nat.lt_succ_of_lt (i.num q hq s h).1, (i.num q hq s h).2⟩
    split at hs
    · simp only [List.mem_append, List.mem_singleton] at hs
      rcases hs with hs | rfl
      · exact old hs
      · exact ⟨Nat.lt_succ_self _, fun n e => by cases e; exact hfresh⟩
    · exact old hs
  · intro q hq
    simp only [Dom.append]
    split
    · rw [List.map_append, List.nodup_append]
      refine ⟨i.once q hq, by simp, fun x hx y hy => ?_⟩
      obtain ⟨s, hs, rfl⟩ := List.mem_map.1 hx
      have := (i.num q hq s hs).1
      simp only [List.map_cons, List.map_nil, List.mem_singleton, Slot.num] at hy; omega
    · exact i.once q hq
  · have : [Slot.host D.next].filterMap Slot.segNum = [] := rfl
    simp only [Dom.append, ite_true, List.filterMap_append, this, List.append_nil]; exact i.sorted
  · intro n l hb; simp only [Dom.append, ite_true, List.mem_append]; exact .inl (i.segs n l hb)
  · intro n l hb; simp only [Dom.append]; exact i.roots n l hb

/-- An insertion by another program, as the first child of `document.head`. -/
theorem inv_prepend {T : List Inst} {D : Dom} (i : Inv T D) (lab : String) : Inv T (D.prepend lab) := by
  have hfresh : D.next ∉ idsL T := fun m => by have := (i.lt _ m).2; omega
  refine ⟨⟨fun q x hx => ?_, Nat.le_succ_of_le i.ok.two⟩, i.nd, fun x hx => ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, i.tops, i.keys⟩
  · simp only [Dom.prepend] at hx ⊢
    split at hx
    · simp only [List.mem_cons] at hx
      rcases hx with rfl | hx
      · omega
      · have := i.ok.kids q x hx; omega
    · have := i.ok.kids q x hx; omega
  · have := i.lt x hx; simp only [Dom.prepend]; omega
  · intro n l hb
    have := (i.lt _ (boxesL_ids T _ hb).1).1
    simp only [Slot.num] at this
    simp only [Dom.prepend]; rw [ite_eq_right (by omega)]; exact i.els n l hb
  · intro q hq
    simp only [Dom.prepend]
    split
    · rw [i.hist q hq, List.flatMap_cons]; simp [look]
    · exact i.hist q hq
  · intro s hs
    simp only [Dom.prepend, ite_true, List.mem_cons] at hs
    rcases hs with rfl | hs
    · exact .inl ⟨_, rfl⟩
    · exact i.head s hs
  · intro s hs
    simp only [Dom.prepend] at hs; exact i.tgt s hs
  · intro q hq s hs
    simp only [Dom.prepend] at hs ⊢
    have old : s ∈ D.hist q → s.num < D.next + 1 ∧ ∀ n, s = .host n → n ∉ idsL T := fun h =>
      ⟨Nat.lt_succ_of_lt (i.num q hq s h).1, (i.num q hq s h).2⟩
    split at hs
    · simp only [List.mem_cons] at hs
      rcases hs with rfl | hs
      · exact ⟨Nat.lt_succ_self _, fun n e => by cases e; exact hfresh⟩
      · exact old hs
    · exact old hs
  · intro q hq
    simp only [Dom.prepend]
    split
    · rw [List.map_cons, List.nodup_cons]
      refine ⟨fun hx => ?_, i.once q hq⟩
      obtain ⟨s, hs, e⟩ := List.mem_map.1 hx
      have := (i.num q hq s hs).1
      simp only [Slot.num] at *; omega
    · exact i.once q hq
  · exact i.sorted
  · intro n l hb; simp only [Dom.prepend, ite_true, List.mem_cons]; exact .inr (i.segs n l hb)
  · intro n l hb; simp only [Dom.prepend]; exact i.roots n l hb

/-- What a mount does to the page (sec-mount): the instances `is` of the template, with the anchor `D.next` in the target. -/
theorem inv_mount {E : Env} {T : List Inst} {D D' : Dom} {is : List Inst} {o : Out} (i : Inv T D)
    (m : Mk E D.next (D.append 1 .root none) is D' o) :
    Inv (T ++ [.mk (.root D.next) is]) D' ∧ D'.kids 0 = D.kids 0 ++ headNodes is ∧
      D'.kids 1 = D.kids 1 ++ (domsL is ++ [D.next]) := by
  have hself : ∀ q, D.next ∉ D.kids q := fun q h => by have := i.ok.kids q _ h; omega
  have hnew : ∀ x ∈ idsL is, D.next + 1 ≤ x ∧ x < D'.next := m.new
  have hnext : D.next + 1 ≤ D'.next := m.next
  have two := i.ok.two
  have hkids : ∀ q, q < D.next → q ≠ 1 → D'.kids q = D.kids q ++ if q = 0 then headNodes is else [] := by
    intro q hq h1
    rw [m.kids q (Nat.lt_succ_of_lt hq)]
    simp only [Dom.append, h1, ite_false, before_none _ (hself q)]
  have hk0 : D'.kids 0 = D.kids 0 ++ headNodes is := by rw [hkids 0 (by omega) (by decide)]; rfl
  have hk1 : D'.kids 1 = D.kids 1 ++ (domsL is ++ [D.next]) := by
    rw [m.kids 1 (by simp only [Dom.append]; omega)]
    simp only [Dom.append, ite_true, before_append, before_none _ (hself 1)]
    simp [before]
  have hid : idsL (T ++ [.mk (.root D.next) is]) = idsL T ++ (D.next :: idsL is) := by
    simp [idsL_append, idsL, ids, Kind.ids]
  have hbx : boxesL (T ++ [.mk (.root D.next) is]) = boxesL T ++ ((.root D.next, domsL is ++ [D.next]) :: boxesL is) := by
    simp [boxesL_append, boxesL, boxes, Kind.box]
  have hnd : (idsL (T ++ [.mk (.root D.next) is])).Nodup := by
    rw [hid, List.nodup_append, List.nodup_cons]
    refine ⟨i.nd, ⟨fun h => ?_, m.incr.imp fun h => Nat.ne_of_lt h⟩, fun x hx y hy => ?_⟩
    · have := (hnew _ h).1; omega
    · have := (i.lt x hx).2
      rcases List.mem_cons.1 hy with rfl | hy
      · omega
      · have := (hnew y hy).1; omega
  have hh0 : D'.hist 0 = D.hist 0 ++ segSlots is := by rw [m.hist]; simp [Dom.append]
  have hh1 : D'.hist 1 = D.hist 1 ++ [.root D.next] := by rw [m.hist]; simp [Dom.append]
  have hold : ∀ q, q < 2 → ∀ s ∈ D.hist q, look (T ++ [.mk (.root D.next) is]) s = look T s := by
    intro q hq s hs
    refine look_congr i.nd hnd (fun l hl => by rw [hbx]; exact List.mem_append.2 (.inl hl)) fun l hl => ?_
    rw [hbx, List.mem_append, List.mem_cons] at hl
    have hs := (i.num q hq s hs).1
    rcases hl with hl | hl | hl
    · exact ⟨l, hl⟩
    · cases hl; simp only [Slot.num] at hs; omega
    · have := (hnew _ (boxesL_ids is _ hl).1).1; simp only at this; omega
  have hsegs : ∀ s ∈ segSlots is, ∃ a l, s = .seg a ∧ (Slot.seg a, l) ∈ boxesL is ∧ D.next + 1 ≤ a ∧ a < D'.next := by
    intro s hs
    obtain ⟨a, l, rfl, hb⟩ := mem_segSlots.1 hs
    exact ⟨a, l, rfl, hb, hnew _ (boxesL_ids is _ hb).1⟩
  have q01 : ∀ q, q < 2 → q = 0 ∨ q = 1 := fun q h => by omega
  refine ⟨⟨m.ok, hnd, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, hk0, hk1⟩
  · intro x hx
    rw [hid, List.mem_append, List.mem_cons] at hx
    rcases hx with hx | rfl | hx
    · have := i.lt x hx; omega
    · omega
    · have := hnew x hx; omega
  · intro n l hb
    rw [hbx, List.mem_append, List.mem_cons] at hb
    rcases hb with hb | hb | hb
    · have := i.lt _ (boxesL_ids T _ hb).1
      simp only [Slot.num] at this
      rw [hkids n this.2 (by omega), i.els n l hb, ite_eq_right (by omega), List.append_nil]
    · cases hb
    · exact m.els n l hb
  · intro q hq
    rcases q01 q hq with rfl | rfl
    · rw [hk0, hh0, List.flatMap_append, i.hist 0 hq, flatMap_congr' (hold 0 hq)]
      congr 1
      exact (flat_look hnd fun b hb => by rw [hbx]; exact List.mem_append.2 (.inr (.tail _ hb))).symm
    · rw [hk1, hh1, List.flatMap_append, i.hist 1 hq, flatMap_congr' (hold 1 hq)]
      congr 1
      have : (Slot.root D.next, domsL is ++ [D.next]) ∈ boxesL (T ++ [.mk (.root D.next) is]) := by
        rw [hbx]; exact List.mem_append.2 (.inr (.head _))
      simp [look_mem hnd this (by simp)]
  · intro s hs
    rw [hh0, List.mem_append] at hs
    rcases hs with hs | hs
    · exact i.head s hs
    · obtain ⟨a, _, rfl, _⟩ := hsegs s hs; exact .inr ⟨a, rfl⟩
  · intro s hs
    rw [hh1, List.mem_append, List.mem_singleton] at hs
    rcases hs with hs | rfl
    · exact i.tgt s hs
    · exact ⟨_, rfl⟩
  · intro q hq s hs
    have old : s ∈ D.hist q → s.num < D'.next ∧ ∀ n, s = .host n → n ∉ idsL (T ++ [.mk (.root D.next) is]) := by
      intro hs
      have h1 := i.num q hq s hs
      refine ⟨by omega, ?_⟩
      rintro n rfl hn
      have h2 := h1.1
      simp only [Slot.num] at h2
      rw [hid, List.mem_append, List.mem_cons] at hn
      rcases hn with hn | rfl | hn
      · exact h1.2 n rfl hn
      · omega
      · have := (hnew n hn).1; omega
    rcases q01 q hq with rfl | rfl
    · rw [hh0, List.mem_append] at hs
      rcases hs with hs | hs
      · exact old hs
      · obtain ⟨a, _, rfl, _, ha⟩ := hsegs s hs; exact ⟨ha.2, fun n e => nomatch e⟩
    · rw [hh1, List.mem_append, List.mem_singleton] at hs
      rcases hs with hs | rfl
      · exact old hs
      · exact ⟨by simp only [Slot.num]; omega, fun n e => nomatch e⟩
  · intro q hq
    rcases q01 q hq with rfl | rfl
    · rw [hh0, List.map_append, List.nodup_append]
      refine ⟨i.once 0 hq, (m.incr.imp (fun h => Nat.ne_of_lt h) : (idsL is).Nodup).sublist
        ((segNums_sub (boxesL is)).2.trans (boxesL_num is)), fun x hx y hy => ?_⟩
      obtain ⟨s, hs, rfl⟩ := List.mem_map.1 hx
      obtain ⟨t, ht, rfl⟩ := List.mem_map.1 hy
      obtain ⟨a, _, rfl, _, ha⟩ := hsegs t ht
      have := (i.num 0 hq s hs).1
      simp only [Slot.num] at *; omega
    · rw [hh1, List.map_append, List.nodup_append]
      refine ⟨i.once 1 hq, by simp, fun x hx y hy => ?_⟩
      obtain ⟨s, hs, rfl⟩ := List.mem_map.1 hx
      have := (i.num 1 hq s hs).1
      simp only [List.map_cons, List.map_nil, List.mem_singleton, Slot.num] at hy; omega
  · rw [hh0, List.filterMap_append, List.pairwise_append]
    refine ⟨i.sorted, m.incr.sublist ((segNums_sub (boxesL is)).1.trans (boxesL_num is)), fun x hx y hy => ?_⟩
    obtain ⟨s, hs, hx⟩ := List.mem_filterMap.1 hx
    obtain ⟨t, ht, hy⟩ := List.mem_filterMap.1 hy
    obtain ⟨a, _, rfl, _, ha⟩ := hsegs t ht
    have := (i.num 0 (by decide) s hs).1
    cases s <;> simp only [Slot.segNum, Option.some.injEq, reduceCtorEq] at hx hy
    subst hx hy
    simp only [Slot.num] at this; omega
  · intro n l hb
    rw [hh0, List.mem_append]
    rw [hbx, List.mem_append, List.mem_cons] at hb
    rcases hb with hb | hb | hb
    · exact .inl (i.segs n l hb)
    · cases hb
    · exact .inr (mem_segSlots.2 ⟨n, l, rfl, hb⟩)
  · intro n l hb
    rw [hh1, List.mem_append]
    rw [hbx, List.mem_append, List.mem_cons] at hb
    rcases hb with hb | hb | hb
    · exact .inl (i.roots n l hb)
    · cases hb; exact .inr (.head _)
    · exact absurd hb (m.noroot n l)
  · intro x hx
    rcases List.mem_append.1 hx with hx | hx
    · exact i.tops x hx
    · rw [List.mem_singleton] at hx; subst hx; exact ⟨_, is, rfl, m.noroot⟩
  · intro ks hk
    have : bkeysL (T ++ [.mk (.root D.next) is]) = bkeysL T ++ bkeysL is := by simp [bkeysL_append, bkeysL, bkeys, Kind.keys]
    rw [this, List.mem_append] at hk
    exact hk.elim (i.keys ks) (m.keys ks)

/-- What the destruction of mounts does to the page (sec-unmount): it removes their nodes, wherever they are, and nothing else. -/
theorem inv_unmount {T : List Inst} {D : Dom} (i : Inv T D) (p : Inst → Bool) :
    Inv (T.filter fun x => !p x) (D.remove ((boxesL (T.filter p)).flatMap (·.2))) := by
  generalize hX : (boxesL (T.filter p)).flatMap (·.2) = X
  generalize hT' : (T.filter fun x => !p x) = T'
  have hsub : ∀ x ∈ T', x ∈ T ∧ p x = false := fun x hx => by subst hT'; simpa using hx
  have hXm : ∀ y, y ∈ X ↔ ∃ x ∈ T, p x = true ∧ ∃ b ∈ boxes x, y ∈ b.2 := by
    intro y; subst hX
    simp only [List.mem_flatMap, mem_boxesL, List.mem_filter]
    constructor
    · rintro ⟨b, ⟨x, ⟨h1, h2⟩, h3⟩, h4⟩; exact ⟨x, h1, h2, b, h3, h4⟩
    · rintro ⟨x, h1, h2, b, h3, h4⟩; exact ⟨b, ⟨x, ⟨h1, h2⟩, h3⟩, h4⟩
  have hidsub : (idsL T').Sublist (idsL T) := by
    subst hT'
    clear hsub hXm hX i
    induction T with
    | nil => exact .slnil
    | cons c T ih =>
      rw [List.filter_cons]; split
      · exact (List.Sublist.refl _).append ih
      · exact ih.trans (List.sublist_append_right _ _)
  have hnd := i.nd.sublist hidsub
  have hbsub : ∀ b ∈ boxesL T', b ∈ boxesL T := fun b hb => by
    obtain ⟨x, hx, hb⟩ := mem_boxesL.1 hb; exact mem_boxesL.2 ⟨x, (hsub x hx).1, hb⟩
  have hkeep : ∀ b ∈ boxesL T', without X b.2 = b.2 := by
    intro b hb
    obtain ⟨x, hx, hb⟩ := mem_boxesL.1 hb
    refine without_none fun y hy m => ?_
    obtain ⟨z, hz, hp, c, hc, hyc⟩ := (hXm y).1 m
    have := same_inst i.nd (hsub x hx).1 hz ((boxes_ids x b hb).2 y hy) ((boxes_ids z c hc).2 y hyc)
    subst this; rw [(hsub x hx).2] at hp; cases hp
  have hlook : ∀ q, q < 2 → ∀ s ∈ D.hist q, without X (look T s) = look T' s := by
    intro q hq s hs
    by_cases hh : ∃ n, s = .host n
    · obtain ⟨n, rfl⟩ := hh
      refine without_none fun y hy m => ?_
      simp only [look, List.mem_singleton] at hy
      obtain ⟨x, hx, _, b, hb, hyb⟩ := (hXm y).1 m
      exact (i.num q hq _ hs).2 n rfl (hy ▸ mem_idsL hx ((boxes_ids x b hb).2 y hyb))
    · have hh' : ∀ n, s ≠ .host n := fun n e => hh ⟨n, e⟩
      by_cases he : ∃ l, (s, l) ∈ boxesL T
      · obtain ⟨l, hl⟩ := he
        obtain ⟨x, hx, hbx⟩ := mem_boxesL.1 hl
        rw [look_mem i.nd hl hh']
        cases hp : p x with
        | false =>
          have : (s, l) ∈ boxesL T' := mem_boxesL.2 ⟨x, by subst hT'; simp [hx, hp], hbx⟩
          rw [look_mem hnd this hh', hkeep _ this]
        | true =>
          rw [without_all fun y hy => (hXm y).2 ⟨x, hx, hp, _, hbx, hy⟩, look_none (fun l' hl' => ?_) hh']
          obtain ⟨z, hz, hbz⟩ := mem_boxesL.1 hl'
          have := same_inst i.nd (hsub z hz).1 hx (boxes_ids z _ hbz).1 (boxes_ids x _ hbx).1
          subst this; rw [(hsub z hz).2] at hp; cases hp
      · rw [look_none (fun l hl => he ⟨l, hl⟩) hh', look_none (fun l hl => he ⟨l, hbsub _ hl⟩) hh']; rfl
  have hflat : ∀ L : List Slot, without X (L.flatMap (look T)) = L.flatMap fun s => without X (look T s) := by
    intro L
    induction L with
    | nil => rfl
    | cons s L ih => simp only [List.flatMap_cons, without_append, ih]
  refine ⟨⟨fun q x hx => i.ok.kids q x (mem_without.1 hx).1, i.ok.two⟩, hnd, fun x hx => i.lt x (hidsub.subset hx), ?_, ?_,
    i.head, i.tgt, fun q hq s hs => ⟨(i.num q hq s hs).1, fun n e m => (i.num q hq s hs).2 n e (hidsub.subset m)⟩, i.once, i.sorted,
    fun n l hb => i.segs n l (hbsub _ hb), fun n l hb => i.roots n l (hbsub _ hb), fun x hx => i.tops x (hsub x hx).1, ?_⟩
  · intro n l hb
    show without X (D.kids n) = l
    rw [i.els n l (hbsub _ hb)]; exact hkeep _ hb
  · intro q hq
    show without X (D.kids q) = (D.hist q).flatMap (look T')
    rw [i.hist q hq, hflat]; exact flatMap_congr' (hlook q hq)
  · intro ks hk
    obtain ⟨x, hx, hk⟩ := mem_bkeysL.1 hk
    exact i.keys ks (mem_bkeysL.2 ⟨x, (hsub x hx).1, hk⟩)

/-! ## Runs of the effects of title elements -/

/-- What `markN` does to a title element. -/
def markT (E : Env) (x : Nat × List Part × Option Rec) : Nat × List Part × Option Rec :=
  (x.1, x.2.1, if needsRun E x.2.1 x.2.2 then some (record E x.2.1) else x.2.2)

mutual
theorem mark_eq (E : Env) : ∀ i : Inst, doms (markN E i) = doms i ∧ ids (markN E i) = ids i ∧ boxes (markN E i) = boxes i ∧
    bkeys (markN E i) = bkeys i ∧ owned (markN E i) = owned i ∧ (markN E i).key = i.key ∧ titles (markN E i) = (titles i).map (markT E)
  | .mk k cs => by
    obtain ⟨h1, h2, h3, h4, h5, h6, h7⟩ := markL_eq E cs
    cases k <;> simp [markN, doms, ids, boxes, bkeys, owned, titles, Kind.ids, Kind.box, Kind.keys, Inst.key, markT, h1, h2, h3, h4, h5, h6, h7]
theorem markL_eq (E : Env) : ∀ is : List Inst, domsL (markL E is) = domsL is ∧ idsL (markL E is) = idsL is ∧ boxesL (markL E is) = boxesL is ∧
    bkeysL (markL E is) = bkeysL is ∧ ownedL (markL E is) = ownedL is ∧ (markL E is).map Inst.key = is.map Inst.key ∧
    titlesL (markL E is) = (titlesL is).map (markT E)
  | [] => by simp [markL, domsL, idsL, boxesL, bkeysL, ownedL, titlesL]
  | c :: cs => by
    obtain ⟨h1, h2, h3, h4, h5, h6, h7⟩ := mark_eq E c
    obtain ⟨g1, g2, g3, g4, g5, g6, g7⟩ := markL_eq E cs
    simp [markL, domsL, idsL, boxesL, bkeysL, ownedL, titlesL, h1, h2, h3, h4, h5, h6, h7, g1, g2, g3, g4, g5, g6, g7]
end

theorem mark_roots (E : Env) : ∀ {T : List Inst}, (∀ i ∈ T, IsRoot i) → ∀ i ∈ markL E T, IsRoot i
  | [], _, _, h => by simp [markL] at h
  | c :: T, hT, i, h => by
    simp only [markL, List.mem_cons] at h
    rcases h with rfl | h
    · obtain ⟨a, cs, rfl, hc⟩ := hT _ (.head _)
      exact ⟨a, markL E cs, rfl, by rw [(markL_eq E cs).2.2.1]; exact hc⟩
    · exact mark_roots E (fun i hi => hT i (.tail _ hi)) i h

theorem inv_mark {T : List Inst} {D : Dom} (i : Inv T D) (E : Env) : Inv (markL E T) D := by
  obtain ⟨_, h2, h3, h4, _, _, _⟩ := markL_eq E T
  have hl : look (markL E T) = look T := by funext s; cases s <;> simp only [look, h3]
  refine ⟨i.ok, by rw [h2]; exact i.nd, by rw [h2]; exact i.lt, by rw [h3]; exact i.els, by rw [hl]; exact i.hist, i.head, i.tgt,
    by rw [h2]; exact i.num, i.once, i.sorted, by rw [h3]; exact i.segs, by rw [h3]; exact i.roots, mark_roots E i.tops,
    by rw [h4]; exact i.keys⟩

/-- `document.title = s` keeps the invariant, also when it adds a `title` element to `document.head`. -/
theorem inv_setTitle {T : List Inst} {P : Doc} (i : Inv T P.dom) (s : String) : Inv T (P.setTitle s).dom := by
  simp only [Doc.setTitle]; split
  · exact i
  · exact inv_append i _

theorem setTitle_next (P : Doc) (s : String) : P.dom.next ≤ (P.setTitle s).dom.next := by
  simp only [Doc.setTitle]; split
  · exact Nat.le_refl _
  · exact Nat.le_succ _

/-- The assignments of a flush, one after another. -/
theorem assigns_spec {T : List Inst} : ∀ (rs : List (Nat × String)) (P : Doc), Inv T P.dom →
    let P' := rs.foldl (fun P x => P.assign x.1 x.2) P
    Inv T P'.dom ∧ P.dom.next ≤ P'.dom.next ∧ P'.log = P.log ++ rs ∧ P'.title = (rs.getLast?.map (·.2)).getD P.title ∧
      (∃ hs, P'.dom.hist 0 = P.dom.hist 0 ++ hs ∧ (∀ s ∈ hs, ∃ n, s = Slot.host n ∧ P.dom.next ≤ n) ∧
        P'.dom.kids 0 = P.dom.kids 0 ++ hs.map Slot.num) ∧ P'.dom.hist 1 = P.dom.hist 1
  | [], P, i => ⟨i, Nat.le_refl _, by simp, rfl, ⟨[], by simp, by simp, by simp⟩, rfl⟩
  | (id, s) :: rs, P, i => by
    have h1 : Inv T (P.assign id s).dom := inv_setTitle i s
    obtain ⟨g1, g2, g3, g4, ⟨hs, g5, g6, g7⟩, g8⟩ := assigns_spec rs (P.assign id s) h1
    have hn : P.dom.next ≤ (P.assign id s).dom.next := setTitle_next P s
    refine ⟨g1, Nat.le_trans hn g2, ?_, ?_, ?_, ?_⟩
    · show _ = P.log ++ ((id, s) :: rs)
      simp only [List.foldl_cons]
      rw [g3]; simp [Doc.assign]
    · simp only [List.foldl_cons]
      rw [g4]
      cases rs with
      | nil => rfl
      | cons r rs => simp [List.getLast?_cons]
    · simp only [List.foldl_cons, g5, g7]
      simp only [Doc.assign, Doc.setTitle]
      have g6 : ∀ s ∈ hs, ∃ n, s = Slot.host n ∧ P.dom.next ≤ n := fun s hs => by
        obtain ⟨n, e, h⟩ := g6 s hs; exact ⟨n, e, Nat.le_trans hn h⟩
      split
      · exact ⟨hs, rfl, g6, rfl⟩
      · refine ⟨.host P.dom.next :: hs, by simp [Dom.append], ?_, by simp [Dom.append, Slot.num]⟩
        intro t ht
        rcases List.mem_cons.1 ht with rfl | ht
        · exact ⟨_, rfl, Nat.le_refl _⟩
        · exact g6 t ht
    · refine g8.trans ?_
      simp only [Doc.assign, Doc.setTitle]
      split
      · rfl
      · simp [Dom.append]

/-! ## Variables -/

/-- `E'` is a later state of the variables: a variable whose version is the same has the same value. -/
def Later (E E' : Env) : Prop := ∀ x, E.vers x ≤ E'.vers x ∧ (E.vers x = E'.vers x → E.vals x = E'.vals x)

theorem Later.refl (E : Env) : Later E E := fun _ => ⟨Nat.le_refl _, fun _ => rfl⟩

theorem Later.trans {A B C : Env} (h : Later A B) (g : Later B C) : Later A C := fun x =>
  ⟨Nat.le_trans (h x).1 (g x).1, fun e => by
    have h1 := (h x).1; have h2 := (g x).1
    rw [(h x).2 (by omega), (g x).2 (by omega)]⟩

theorem later_set (E : Env) (x : Nat) (v : Val) : Later E (E.set x v) := by
  intro y
  unfold Env.set
  split
  · exact ⟨Nat.le_refl _, fun _ => rfl⟩
  · simp only
    split
    · exact ⟨Nat.le_succ _, fun h => by omega⟩
    · exact ⟨Nat.le_refl _, fun _ => rfl⟩

theorem eval_congr {α : Type} {f g : Nat → Val} : ∀ {e : Rd α}, (∀ x ∈ e.reads f, g x = f x) → e.eval g = e.eval f ∧ e.reads g = e.reads f
  | .ret _, _ => ⟨rfl, rfl⟩
  | .read x k, h => by
    have h1 : g x = f x := h x (.head _)
    have := eval_congr (e := k (f x)) fun y hy => h y (.tail _ hy)
    simp only [Rd.eval, Rd.reads, h1, this, and_self]

/-- Two states of the variables agree on what a title text reads. -/
theorem title_congr {f g : Nat → Val} : ∀ {t : List Part}, (∀ x ∈ titleReads f t, g x = f x) →
    titleText g t = titleText f t ∧ memosOf g t = memosOf f t ∧ directReads g t = directReads f t
  | [], _ => ⟨rfl, rfl, rfl⟩
  | p :: t, h => by
    have ih := title_congr (t := t) fun x hx => h x (by simp only [titleReads, List.flatMap_cons, List.mem_append] at hx ⊢; exact .inr hx)
    simp only [memosOf, directReads] at ih ⊢
    cases p with
    | txt s => simp only [titleText, Part.text, List.flatMap_cons, ih]; simp
    | tag m e =>
      have he := eval_congr (e := e) fun x hx => h x (by simp only [titleReads, List.flatMap_cons, List.mem_append]; exact .inl hx)
      cases m <;> simp only [titleText, Part.text, List.flatMap_cons, ih, he] <;> simp

theorem direct_sub {f : Nat → Val} {t : List Part} {x : Nat} (h : x ∈ directReads f t) : x ∈ titleReads f t := by
  simp only [directReads, titleReads, List.mem_flatMap] at h ⊢
  obtain ⟨p, hp, h⟩ := h
  refine ⟨p, hp, ?_⟩
  cases p with
  | txt => cases h
  | tag m e => cases m with
    | false => exact h
    | true => cases h

theorem dirty_false {E : Env} {F : Env} {xs : List Nat} (h : dirtyD E (stampR F xs) = false) : ∀ x ∈ xs, E.vers x = F.vers x := by
  intro x hx
  simp only [dirtyD, stampR, List.any_map, List.any_eq_false, Function.comp_apply, bne_iff_ne, ne_eq, Decidable.not_not] at h
  exact h x hx

theorem titleText_parts {f g : Nat → Val} : ∀ {t : List Part}, (∀ x ∈ directReads f t, g x = f x) → memosOf g t = memosOf f t →
    titleText g t = titleText f t
  | [], _, _ => rfl
  | p :: t, h, hm => by
    cases p with
    | txt s =>
      have : titleText g t = titleText f t := titleText_parts (t := t) (by simpa [directReads] using h) (by simpa [memosOf] using hm)
      simp only [titleText, this, Part.text]
    | tag m e => cases m with
      | false =>
        simp only [directReads, List.flatMap_cons, List.mem_append] at h
        have he := (eval_congr (e := e) fun x hx => h x (.inl hx)).1
        have : titleText g t = titleText f t := titleText_parts (t := t) (fun x hx => h x (.inr hx)) (by simpa [memosOf] using hm)
        simp only [titleText, this, Part.text, he]
      | true =>
        simp only [memosOf, List.flatMap_cons, List.singleton_append, List.cons.injEq] at hm
        have : titleText g t = titleText f t := titleText_parts (t := t) (by simpa [directReads] using h) (by simpa [memosOf] using hm.2)
        simp only [titleText, this, Part.text, hm.1]

/-- A title element that does not have to run has the text that its effect assigned last. -/
theorem clean_text {E F : Env} {t : List Part} (hl : Later F E) (h : needsRun E t (some (record F t)) = false) :
    titleText E.vals t = titleText F.vals t := by
  simp only [needsRun, record, Bool.or_eq_false_iff, bne_eq_false_iff_eq] at h
  refine titleText_parts (fun x hx => ?_) h.2.symm
  exact ((hl x).2 (dirty_false h.1 x hx).symm).symm

theorem needsRun_record (E : Env) (t : List Part) : needsRun E t (some (record E t)) = false := by
  simp [needsRun, record, stamp_clean]

/-! ## The invariant of the states -/

/-- The texts that the effect of the title element `id` assigned last. -/
def lastRun (log : List (Nat × String)) (id : Nat) : Option String := (log.filter fun l => l.1 = id).getLast?.map (·.2)

/-- The record of a title element is that of the last run of its effect. -/
def RecOk (E : Env) (log : List (Nat × String)) (x : Nat × List Part × Option Rec) : Prop :=
  match x.2.2 with
  | none => lastRun log x.1 = none
  | some r => ∃ F, Later F E ∧ r = record F x.2.1 ∧ lastRun log x.1 = some (titleText F.vals x.2.1)

/-- The invariant of a state. -/
structure WOk (W : World) : Prop where
  inv : Inv W.roots W.doc.dom
  recs : ∀ x ∈ titlesL W.roots, RecOk W.env W.doc.log x
  log : ∀ l ∈ W.doc.log, l.1 < W.doc.dom.next

theorem RecOk.later {E E' : Env} {log : List (Nat × String)} {x : Nat × List Part × Option Rec} (h : Later E E') (r : RecOk E log x) :
    RecOk E' log x := by
  unfold RecOk at *
  split at r
  · exact r
  · obtain ⟨F, h1, h2⟩ := r; exact ⟨F, h1.trans h, h2⟩

/-- The traversal of the flush of a state. -/
def World.trav (W : World) : List Inst × Dom × List Nat := loopB W.env (staleL W.env W.roots) W.roots W.doc.dom []

/-- The runs of the effects of title elements in the flush of a state, each with its number and the text that it assigns. -/
def World.runs (W : World) : List (Nat × String) := runsOf W.env W.trav.1 W.trav.2.2

theorem trav_ok {W : World} (i : Inv W.roots W.doc.dom) :
    Trav W.env W.roots W.doc.dom W.trav.1 W.trav.2.1 W.trav.2.2 ∧ staleL W.env W.trav.1 = 0 ∧
      ∀ id ∈ dueL W.env W.trav.1, id ∈ W.trav.2.2 :=
  loop_spec _ (Trav.start i) (Nat.le_refl _)

/-- The runs of a flush are those of the title elements in the page that have to run, each with its title text now. -/
theorem mem_runs {W : World} (i : Inv W.roots W.doc.dom) {l : Nat × String} :
    l ∈ W.runs ↔ ∃ x ∈ titlesL W.trav.1, needsRun W.env x.2.1 x.2.2 = true ∧ l = (x.1, titleText W.env.vals x.2.1) := by
  obtain ⟨t, _, hall⟩ := trav_ok i
  simp only [World.runs, runsOf, List.mem_filterMap, Option.map_eq_some_iff]
  constructor
  · rintro ⟨id, hid, x, hx, rfl⟩
    have h1 := List.find?_some hx
    simp only [decide_eq_true_eq] at h1
    have h2 := List.mem_of_find?_eq_some hx
    exact ⟨x, h2, (t.due id hid).2 x h2 h1, by rw [h1]⟩
  · rintro ⟨x, hx, hn, rfl⟩
    refine ⟨x.1, hall _ (mem_dueL.2 ⟨x, hx, rfl, hn⟩), x, ?_, rfl⟩
    cases hf : (titlesL W.trav.1).find? fun y => y.1 = x.1 with
    | none => have := List.find?_eq_none.1 hf x hx; simp at this
    | some y =>
      have h1 := List.find?_some hf
      simp only [decide_eq_true_eq] at h1
      rw [title_unique t.inv.nd (List.mem_of_find?_eq_some hf) hx h1]

/-- The numbers of the runs are among what the traversal collected, in the same order. -/
theorem runs_sub (E : Env) (is : List Inst) : ∀ q : List Nat, ((runsOf E is q).map (·.1)).Sublist q
  | [] => .slnil
  | id :: q => by
    have ih := runs_sub E is q
    simp only [runsOf, List.filterMap_cons] at ih ⊢
    split
    · exact ih.cons _
    · rename_i h
      simp only [Option.map_eq_some_iff] at h
      obtain ⟨_, _, rfl⟩ := h
      exact ih.cons_cons _

/-- What a flush does. -/
theorem flush_eq {W : World} (i : Inv W.roots W.doc.dom) :
    W.flush.env = W.env ∧ W.flush.roots = markL W.env W.trav.1 ∧ Inv W.flush.roots W.flush.doc.dom ∧
    W.trav.2.1.next ≤ W.flush.doc.dom.next ∧ W.flush.doc.log = W.doc.log ++ W.runs ∧
    W.flush.doc.title = (W.runs.getLast?.map (·.2)).getD W.doc.title ∧
    (∃ hs, W.flush.doc.dom.hist 0 = W.trav.2.1.hist 0 ++ hs ∧ (∀ s ∈ hs, ∃ n, s = Slot.host n ∧ W.trav.2.1.next ≤ n) ∧
      W.flush.doc.dom.kids 0 = W.trav.2.1.kids 0 ++ hs.map Slot.num) ∧ W.flush.doc.dom.hist 1 = W.trav.2.1.hist 1 := by
  obtain ⟨t, _, _⟩ := trav_ok i
  have h := assigns_spec W.runs { W.doc with dom := W.trav.2.1 } t.inv
  exact ⟨rfl, rfl, inv_mark h.1 W.env, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2.1, h.2.2.2.2.2⟩

theorem runs_nodup {W : World} (i : Inv W.roots W.doc.dom) : (W.runs.map (·.1)).Nodup :=
  (trav_ok i).1.nd.sublist (runs_sub _ _ _)

theorem lastRun_append (log rs : List (Nat × String)) (id : Nat) :
    lastRun (log ++ rs) id = (lastRun rs id).or (lastRun log id) := by
  simp only [lastRun, List.filter_append, List.getLast?_append]
  cases (rs.filter fun l => l.1 = id).getLast? <;> simp

theorem lastRun_none {rs : List (Nat × String)} {id : Nat} (h : ∀ l ∈ rs, l.1 ≠ id) : lastRun rs id = none := by
  have : rs.filter (fun l => l.1 = id) = [] := by rw [List.filter_eq_nil_iff]; intro l hl; simpa using h l hl
  simp [lastRun, this]

theorem lastRun_one {rs : List (Nat × String)} (hn : (rs.map (·.1)).Nodup) {l : Nat × String} (hl : l ∈ rs) : lastRun rs l.1 = some l.2 := by
  have h1 : ∀ m ∈ rs.filter (fun m => m.1 = l.1), m = l := fun m hm => by
    simp only [List.mem_filter, decide_eq_true_eq] at hm
    exact unique_of_nodup hn hm.1 hl hm.2
  have h2 : l ∈ rs.filter (fun m => m.1 = l.1) := by simp [hl]
  cases h : (rs.filter fun m => m.1 = l.1).getLast? with
  | none => rw [List.getLast?_eq_none_iff] at h; rw [h] at h2; cases h2
  | some m => simp only [lastRun, h, h1 m (List.mem_of_getLast? h), Option.map_some]

theorem flush_ok {W : World} (h : WOk W) : WOk W.flush := by
  obtain ⟨t, _, _⟩ := trav_ok h.inv
  obtain ⟨e1, e2, e3, e4, e5, _⟩ := flush_eq h.inv
  refine ⟨e3, ?_, ?_⟩
  · intro x hx
    rw [e2, (markL_eq W.env _).2.2.2.2.2.2, List.mem_map] at hx
    obtain ⟨y, hy, rfl⟩ := hx
    rw [e1, e5]
    unfold RecOk
    simp only [markT]
    cases hn : needsRun W.env y.2.1 y.2.2 with
    | true =>
      refine ⟨W.env, Later.refl _, rfl, ?_⟩
      have := lastRun_one (runs_nodup h.inv) ((mem_runs h.inv).2 ⟨y, hy, hn, rfl⟩)
      simp only at this
      rw [lastRun_append, this]; rfl
    | false =>
      have hno : lastRun W.runs y.1 = none := lastRun_none fun l hl e => by
        obtain ⟨z, hz, hnz, rfl⟩ := (mem_runs h.inv).1 hl
        rw [title_unique t.inv.nd hz hy e, hn] at hnz; cases hnz
      have hr : RecOk W.env W.doc.log y := by
        rcases t.tits y hy with hy | hy
        · exact h.recs y hy
        · rw [hy.1] at hn; cases hn
      rw [lastRun_append, hno, Option.none_or]
      exact hr
  · intro l hl
    rw [e5, List.mem_append] at hl
    have := t.next
    rcases hl with hl | hl
    · have := h.log l hl; omega
    · obtain ⟨x, hx, _, rfl⟩ := (mem_runs h.inv).1 hl
      have := (t.inv.lt _ (titlesL_ids _ x hx)).2; simp only; omega

/-- The instances that a mount creates. -/
def World.mounted (W : World) (body : List Node) : List Inst × Dom :=
  mkN W.env W.doc.dom.next (.comp body) (W.doc.dom.append 1 .root none)

theorem mounted_mk {W : World} (h : Inv W.roots W.doc.dom) (body : List Node) :
    Mk W.env W.doc.dom.next (W.doc.dom.append 1 .root none) (W.mounted body).1 (W.mounted body).2 (outN W.env (.comp body)) :=
  mkN_spec W.env (.comp body) (append_ok h.ok 1 .root none) (Nat.lt_succ_self _)

/-- What a mount does. -/
theorem mount_eq {W : World} (h : Inv W.roots W.doc.dom) (hyd : Bool) (body : List Node) :
    (W.mount hyd body).env = W.env ∧ (W.mount hyd body).roots = W.roots ++ [.mk (.root W.doc.dom.next) (W.mounted body).1] ∧
    Inv (W.mount hyd body).roots (W.mount hyd body).doc.dom ∧ (W.mounted body).2.next ≤ (W.mount hyd body).doc.dom.next ∧
    (W.mount hyd body).doc.log = W.doc.log ∧
    ∃ hs, (W.mount hyd body).doc.dom.hist 0 = (W.mounted body).2.hist 0 ++ hs ∧ (∀ s ∈ hs, ∃ n, s = Slot.host n) ∧
      (W.mount hyd body).doc.dom.kids 0 = (W.mounted body).2.kids 0 ++ hs.map Slot.num ∧ (hyd = false → hs = []) ∧
      (W.mount hyd body).doc.dom.kids 1 = (W.mounted body).2.kids 1 ∧
      (W.mount hyd body).doc.dom.hist 1 = (W.mounted body).2.hist 1 ∧
      (hyd = false → (W.mount hyd body).doc.title = W.doc.title) := by
  have i := (inv_mount h (mounted_mk h body)).1
  unfold World.mount
  simp only
  split
  · split
    · exact ⟨by trivial, by trivial, i, Nat.le_refl _, rfl, [], by simp [World.mounted], by simp, by simp [World.mounted], by simp, rfl, rfl, by simp⟩
    · rename_i s _ hT
      have hT' : W.doc.hasTitle = false := by simpa using hT
      refine ⟨by trivial, by trivial, inv_setTitle (P := { W.doc with dom := (W.mounted body).2 }) i s,
        setTitle_next { W.doc with dom := (W.mounted body).2 } s, rfl, [.host (W.mounted body).2.next], ?_, by simp, ?_, by simp, ?_, ?_, by simp⟩
      all_goals simp [Doc.setTitle, hT', Dom.append, World.mounted, Slot.num]
  · exact ⟨by trivial, by trivial, i, Nat.le_refl _, rfl, [], by simp [World.mounted], by simp, by simp [World.mounted], by simp, rfl, rfl, by simp⟩

/-- The mounts in another order. -/
theorem last_perm (W : World) (a : Nat) : (step W (.last a)).roots.Perm W.roots :=
  List.perm_append_comm.trans (List.filter_append_perm (·.isRoot a) W.roots)

theorem inv_perm {T T' : List Inst} {D : Dom} (i : Inv T D) (h : T'.Perm T) : Inv T' D := by
  have hi : (idsL T').Perm (idsL T) := by rw [idsL_eq, idsL_eq]; exact h.flatMap_right _
  have hb : ∀ b, b ∈ boxesL T' ↔ b ∈ boxesL T := fun b => by simp only [mem_boxesL, h.mem_iff]
  have hn : (idsL T').Nodup := hi.nodup_iff.2 i.nd
  have hl : look T' = look T := by
    funext s; exact look_congr i.nd hn (fun l hl => (hb _).2 hl) fun l hl => ⟨l, (hb _).1 hl⟩
  refine ⟨i.ok, hn, fun x hx => i.lt x (hi.mem_iff.1 hx), fun n l hx => i.els n l ((hb _).1 hx), by rw [hl]; exact i.hist, i.head, i.tgt,
    fun q hq s hs => ⟨(i.num q hq s hs).1, fun n e hx => (i.num q hq s hs).2 n e (hi.mem_iff.1 hx)⟩, i.once, i.sorted,
    fun n l hx => i.segs n l ((hb _).1 hx), fun n l hx => i.roots n l ((hb _).1 hx), fun x hx => i.tops x (h.mem_iff.1 hx), fun ks hk => ?_⟩
  obtain ⟨x, hx, hk⟩ := mem_bkeysL.1 hk
  exact i.keys ks (mem_bkeysL.2 ⟨x, h.mem_iff.1 hx, hk⟩)

theorem step_ok {W : World} (h : WOk W) (o : Op) : WOk (step W o) := by
  cases o with
  | last a =>
    refine ⟨inv_perm h.inv (last_perm W a), fun x hx => h.recs x ?_, h.log⟩
    obtain ⟨i, hi, hx⟩ := mem_titlesL.1 hx
    exact mem_titlesL.2 ⟨i, (last_perm W a).mem_iff.1 hi, hx⟩
  | set x v => exact ⟨h.inv, fun y hy => (h.recs y hy).later (later_set _ x v), h.log⟩
  | flush => exact flush_ok h
  | host first lab =>
    cases first with
    | true => exact ⟨inv_prepend h.inv lab, h.recs, fun l hl => Nat.lt_succ_of_lt (h.log l hl)⟩
    | false => exact ⟨inv_append h.inv _, h.recs, fun l hl => Nat.lt_succ_of_lt (h.log l hl)⟩
  | unmount a =>
    refine ⟨inv_unmount h.inv (·.isRoot a), fun x hx => h.recs x ?_, h.log⟩
    obtain ⟨i, hi, hx⟩ := mem_titlesL.1 hx
    exact mem_titlesL.2 ⟨i, (List.mem_filter.1 hi).1, hx⟩
  | mount hyd body =>
    obtain ⟨e1, e2, e3, e4, e5, _⟩ := mount_eq h.inv hyd body
    have m := mounted_mk h.inv body
    have hn : W.doc.dom.next + 1 ≤ (W.mounted body).2.next := m.next
    refine ⟨e3, ?_, ?_⟩
    · intro x hx
      show RecOk (W.mount hyd body).env (W.mount hyd body).doc.log x
      rw [e1, e5]
      have hx : x ∈ titlesL (W.mount hyd body).roots := hx
      rw [e2, titlesL_append, List.mem_append] at hx
      rcases hx with hx | hx
      · exact h.recs x hx
      · have hx : x ∈ titlesL (W.mounted body).1 := by simpa [titlesL, titles] using hx
        have hl : W.doc.dom.next + 1 ≤ x.1 := (m.new _ (titlesL_ids _ x hx)).1
        unfold RecOk
        rw [m.unrun x hx]
        exact lastRun_none fun l hl' e => by have := h.log l hl'; omega
    · intro l hl
      have hl : l ∈ (W.mount hyd body).doc.log := hl
      rw [e5] at hl
      have := h.log l hl
      show l.1 < (W.mount hyd body).doc.dom.next
      omega

/-- Every state that operations produce satisfies the invariant. -/
theorem reach_ok {W : World} (h : Reach W) : WOk W := by
  induction h with
  | init vals =>
    refine ⟨⟨⟨by simp [World.init], by simp [World.init]⟩, .nil, by simp [World.init, idsL], by simp [World.init, boxesL],
      by simp [World.init], by simp [World.init], by simp [World.init], by simp [World.init], by simp [World.init], by simp [World.init],
      by simp [World.init, boxesL], by simp [World.init, boxesL], by simp [World.init], by simp [World.init, bkeysL]⟩,
      by simp [World.init, titlesL], by simp [World.init]⟩
  | step _ o ih => exact step_ok ih o

end SvelteRender.Pkg16SpecialElements06
