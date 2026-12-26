/-
  Annex D.6 (SvelteRender), work package 16-special-elements-06: what a run of a block effect does to the page
  (`runBlock_spec`), and what follows for the instances around it (`Repl`). See spec/93-annex-d-formal/06-render.md.
-/
import SvelteRender.Pkg16SpecialElements06Make

namespace SvelteRender.Pkg16SpecialElements06

/-! ## Counting nodes -/

mutual
/-- A number is at most as often in the position of an instance and in the boxes in it as in the instance. -/
theorem placed_le (x : Nat) : ∀ i : Inst,
    (doms i).count x + ((boxes i).flatMap (·.2)).count x ≤ (ids i).count x
  | .mk k cs => by
    have ih := placedL_le x cs
    cases k <;> simp only [doms, boxes, Kind.box, ids, Kind.ids, List.flatMap_cons,
      List.count_append, List.count_nil, List.nil_append, List.cons_append, List.count_cons] at ih ⊢ <;> omega
theorem placedL_le (x : Nat) : ∀ is : List Inst,
    (domsL is).count x + ((boxesL is).flatMap (·.2)).count x ≤ (idsL is).count x
  | [] => by simp [domsL, boxesL, idsL]
  | c :: cs => by
    have h1 := placed_le x c
    have h2 := placedL_le x cs
    simp only [domsL, boxesL, idsL, List.flatMap_append, List.count_append] at h1 h2 ⊢
    omega
end

theorem count_le_one {l : List Nat} (h : l.Nodup) (x : Nat) : l.count x ≤ 1 := List.nodup_iff_count.1 h x

/-- A node at the position of instances is not in a box in them. -/
theorem doms_boxes {is : List Inst} (h : (idsL is).Nodup) {x : Nat} (hx : x ∈ domsL is) {b : Slot × List Nat}
    (hb : b ∈ boxesL is) : x ∉ b.2 := by
  intro m
  have h1 := placedL_le x is
  have h2 := count_le_one h x
  have h3 : 0 < (domsL is).count x := List.count_pos_iff.2 hx
  have h4 : 0 < ((boxesL is).flatMap (·.2)).count x := List.count_pos_iff.2 (List.mem_flatMap.2 ⟨b, hb, m⟩)
  omega

mutual
theorem boxes_num : ∀ i : Inst, ((boxes i).map (·.1.num)).Sublist (ids i)
  | .mk k cs => by
    have ih := boxesL_num cs
    cases k with
    | el n e => exact (ih.cons e).cons_cons n
    | title => exact ih.cons _
    | block => exact ih.cons _
    | branch => exact ih
    | comp => exact ih.cons _
    | seg => exact ih.cons_cons _
    | root => exact ih.cons_cons _
theorem boxesL_num : ∀ is : List Inst, ((boxesL is).map (·.1.num)).Sublist (idsL is)
  | [] => .slnil
  | c :: cs => by
    simp only [boxesL, idsL, List.map_append]
    exact (boxes_num c).append (boxesL_num cs)
end

theorem unique_of_nodup {α β : Type} {f : α → β} : ∀ {l : List α}, (l.map f).Nodup → ∀ {x y : α}, x ∈ l → y ∈ l → f x = f y → x = y
  | [], _, _, _, hx, _, _ => nomatch hx
  | z :: l, h, x, y, hx, hy, e => by
    rw [List.map_cons, List.nodup_cons] at h
    rcases List.mem_cons.1 hx with rfl | hx' <;> rcases List.mem_cons.1 hy with rfl | hy'
    · rfl
    · exact absurd (List.mem_map.2 ⟨y, hy', e.symm⟩) h.1
    · exact absurd (List.mem_map.2 ⟨x, hx', e⟩) h.1
    · exact unique_of_nodup h.2 hx' hy' e

/-- A slot has one box. -/
theorem box_unique {is : List Inst} (h : (idsL is).Nodup) {b c : Slot × List Nat} (hb : b ∈ boxesL is) (hc : c ∈ boxesL is)
    (e : b.1.num = c.1.num) : b = c :=
  unique_of_nodup (f := fun b : Slot × List Nat => b.1.num) (h.sublist (boxesL_num is)) hb hc e

/-- A title element is once in the tree. -/
theorem title_unique {is : List Inst} (h : (idsL is).Nodup) {x y : Nat × List Part × Option Rec} (hx : x ∈ titlesL is)
    (hy : y ∈ titlesL is) (e : x.1 = y.1) : x = y :=
  unique_of_nodup (f := fun x : Nat × List Part × Option Rec => x.1) (h.sublist (titlesL_sub is)) hx hy e

/-- The content of a slot in the tree. -/
def look (T : List Inst) : Slot → List Nat
  | .host n => [n]
  | s => ((boxesL T).lookup s).getD []

theorem lookup_none {β : Type} {s : Slot} : ∀ {l : List (Slot × β)}, (∀ v, (s, v) ∉ l) → l.lookup s = none
  | [], _ => rfl
  | (t, w) :: l, h => by
    have ht : s ≠ t := fun e => h w (e ▸ .head _)
    rw [List.lookup_cons, beq_false_of_ne ht]
    exact lookup_none fun v hv => h v (.tail _ hv)

theorem lookup_some {β : Type} {s : Slot} {v : β} : ∀ {l : List (Slot × β)}, (s, v) ∈ l → (∀ w, (s, w) ∈ l → w = v) → l.lookup s = some v
  | (t, w) :: l, h, hu => by
    rw [List.lookup_cons]
    by_cases e : s = t
    · subst e; rw [hu w (.head _)]; simp
    · rw [beq_false_of_ne e]
      rcases List.mem_cons.1 h with h | h
      · cases h; exact absurd rfl e
      · exact lookup_some h fun w hw => hu w (.tail _ hw)

theorem look_mem {T : List Inst} (h : (idsL T).Nodup) {s : Slot} {l : List Nat} (hb : (s, l) ∈ boxesL T) (hs : ∀ n, s ≠ .host n) :
    look T s = l := by
  have : (boxesL T).lookup s = some l := lookup_some hb fun w hw => by
    have := box_unique h hw hb rfl; cases this; rfl
  cases s <;> first | exact absurd rfl (hs _) | simp [look, this]

theorem look_none {T : List Inst} {s : Slot} (hb : ∀ l, (s, l) ∉ boxesL T) (hs : ∀ n, s ≠ .host n) : look T s = [] := by
  have : (boxesL T).lookup s = none := lookup_none hb
  cases s <;> first | exact absurd rfl (hs _) | simp [look, this]

mutual
/-- The boxes are not those of nodes that the program did not create. -/
theorem box_host : ∀ (i : Inst) (n : Nat) (l : List Nat), (Slot.host n, l) ∉ boxes i
  | .mk k cs, n, l, h => by
    simp only [boxes, List.mem_append] at h
    rcases h with h | h
    · cases k <;> simp [Kind.box] at h
    · exact boxL_host cs n l h
theorem boxL_host : ∀ (is : List Inst) (n : Nat) (l : List Nat), (Slot.host n, l) ∉ boxesL is
  | [], _, _, h => by simp [boxesL] at h
  | c :: cs, n, l, h => by
    simp only [boxesL, List.mem_append] at h
    exact h.elim (box_host c n l) (boxL_host cs n l)
end

/-! ## Branches that stay -/

/-- The branches with the keys `ks`, in the order of the keys. -/
def keep (cs : List Inst) (ks : List Nat) : List Inst := ks.filterMap fun k => cs.find? fun c => c.key = k

theorem mem_keep {cs : List Inst} {ks : List Nat} {c : Inst} (h : c ∈ keep cs ks) : c ∈ cs ∧ c.key ∈ ks := by
  simp only [keep, List.mem_filterMap] at h
  obtain ⟨k, hk, h⟩ := h
  have h1 := List.find?_some h
  simp only [decide_eq_true_eq] at h1
  exact ⟨List.mem_of_find?_eq_some h, h1 ▸ hk⟩

/-- They are the branches whose key is in `ks`. -/
theorem keep_perm {cs : List Inst} (h : (cs.map Inst.key).Nodup) : ∀ {ks : List Nat}, ks.Nodup →
    (keep cs ks).Perm (cs.filter fun c => decide (c.key ∈ ks)) := by
  intro ks hk
  have nc : cs.Nodup := List.Pairwise.of_map Inst.key (fun a b h e => h (e ▸ rfl)) h
  refine (List.perm_ext_iff_of_nodup ?_ (nc.filter _)).2 fun c => ?_
  · have key : ∀ (ks : List Nat), ks.Nodup → (keep cs ks).Nodup := by
      intro ks
      induction ks with
      | nil => intro _; simp [keep]
      | cons k ks ih =>
        intro hk
        rw [List.nodup_cons] at hk
        simp only [keep, List.filterMap_cons]
        split
        · exact ih hk.2
        · rename_i c hc
          rw [List.nodup_cons]
          refine ⟨fun m => ?_, ih hk.2⟩
          have h1 := List.find?_some hc
          simp only [decide_eq_true_eq] at h1
          exact hk.1 (h1 ▸ (mem_keep m).2)
    exact key ks hk
  · constructor
    · intro m; have := mem_keep m; simp [this.1, this.2]
    · intro m
      simp only [List.mem_filter, decide_eq_true_eq] at m
      simp only [keep, List.mem_filterMap]
      refine ⟨c.key, m.2, ?_⟩
      cases hf : cs.find? fun d => d.key = c.key with
      | none => have := List.find?_eq_none.1 hf c m.1; simp at this
      | some d =>
        have h1 := List.find?_some hf
        simp only [decide_eq_true_eq] at h1
        rw [unique_of_nodup h (List.mem_of_find?_eq_some hf) m.1 h1]

/-! ## A run of a block effect -/

/-- What `place` does: the branches are `is`, the new ones are `news`. -/
structure Pl (E : Env) (b : Nat) (D : Dom) (cs : List Inst) (ks : List Nat) (is news : List Inst) (D' : Dom) : Prop where
  next : D.next ≤ D'.next
  ok : DomOk D'
  kids : ∀ q, q < D.next → D'.kids q = before b (domsL is) (D.kids q) ++ if q = 0 then headNodes news else []
  hist : ∀ q, D'.hist q = D.hist q ++ if q = 0 then segSlots news else []
  perm : is.Perm (keep cs ks ++ news)
  key : is.map Inst.key = ks
  incr : (idsL news).Pairwise (· < ·)
  new : ∀ x ∈ idsL news, D.next ≤ x ∧ x < D'.next
  els : ∀ n l, (Slot.el n, l) ∈ boxesL news → D'.kids n = l
  noroot : ∀ n l, (Slot.root n, l) ∉ boxesL news
  unrun : ∀ x ∈ titlesL news, x.2.2 = none
  tits : (titlesL is).filter (fun x => D.next ≤ x.1) = titlesL news
  clean : staleL E news = 0
  keys : ∀ ks ∈ bkeysL news, ks.Nodup

theorem mem_idsL {cs : List Inst} {c : Inst} (hc : c ∈ cs) {x : Nat} (hx : x ∈ ids c) : x ∈ idsL cs := by
  induction cs with
  | nil => cases hc
  | cons d cs ih =>
    simp only [idsL, List.mem_append]
    rcases List.mem_cons.1 hc with rfl | hc
    · exact .inl hx
    · exact .inr (ih hc)

theorem place_spec (E : Env) (b : Nat) (body : Nat → List Node) (cs : List Inst) (hb : b ∉ idsL cs) :
    ∀ (ks : List Nat) {D : Dom}, DomOk D → b < D.next → (∀ x ∈ idsL cs, x < D.next) →
      ∃ news, Pl E b D cs ks (place E b body cs ks D).1 news (place E b body cs ks D).2
  | [], D, h, _, _ => ⟨[], Nat.le_refl _, h, fun q _ => by simp [place, domsL, headNodes, boxesL, before_empty],
      fun q => by simp [place, segSlots, boxesL], .refl _, rfl, .nil, by simp [idsL], by simp [boxesL], by simp [boxesL],
      by simp [titlesL], rfl, rfl, by simp [bkeysL]⟩
  | k :: ks, D, h, hbD, hcs => by
    unfold place
    split
    · rename_i c hc
      have hm : c ∈ cs := List.mem_of_find?_eq_some hc
      have hkey : c.key = k := by have := List.find?_some hc; simpa using this
      have hdc : ∀ x ∈ doms c, x ∈ idsL cs := fun x hx => mem_idsL hm (doms_ids c x hx)
      have h1 : DomOk (D.insert b (doms c)) := ⟨fun q x hx => by
        rcases mem_before hx with hx | hx
        · exact hcs x (hdc x hx)
        · exact h.kids q x hx, h.two⟩
      obtain ⟨news, p⟩ := place_spec E b body cs hb ks h1 hbD hcs
      refine ⟨news, p.next, p.ok, ?_, p.hist, ?_, by simp [p.key, hkey], p.incr, p.new, p.els, p.noroot, p.unrun, ?_, p.clean, p.keys⟩
      · intro q hq
        rw [p.kids q hq]
        simp only [Dom.insert, domsL]
        rw [before_before (fun m => hb (hdc b m))]
      · have : keep cs (k :: ks) = c :: keep cs ks := by simp [keep, hc]
        rw [this]; exact p.perm.cons c
      · have hn : (titles c).filter (fun x => D.next ≤ x.1) = [] := by
          rw [List.filter_eq_nil_iff]
          intro x hx
          have := hcs _ (mem_idsL hm (titles_ids c x hx))
          simp; omega
        simp only [titlesL, List.filter_append, hn, List.nil_append]
        exact p.tits
    · rename_i hc
      have m := (mkFrag_spec E (body k) h hbD).branch k
      obtain ⟨news, p⟩ := place_spec E b body cs hb ks m.ok (Nat.lt_of_lt_of_le hbD m.next)
        (fun x hx => Nat.lt_of_lt_of_le (hcs x hx) m.next)
      generalize hr : mkFrag E b (body k) D = r at m p
      generalize hi : Inst.mk (.branch k) r.1 = i at m
      have hkey : i.key = k := by rw [← hi]; rfl
      have hin : ∀ x ∈ ids i, D.next ≤ x ∧ x < r.2.next := fun x hx => m.new x (by simpa [idsL] using hx)
      have hdb : b ∉ doms i := fun hx => by have := (hin b (doms_ids i b hx)).1; omega
      have hhb : b ∉ headNodes [i] := fun hx => by have := (m.new b (headNodes_ids hx)).1; omega
      simp only
      rw [hi]
      refine ⟨i :: news, Nat.le_trans m.next p.next, p.ok, ?_, ?_, ?_, by simp [p.key, hkey], ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · intro q hq
        have hh : headNodes (i :: news) = headNodes [i] ++ headNodes news := headNodes_append [i] news
        have hd : domsL [i] = doms i := by simp [domsL]
        rw [p.kids q (Nat.lt_of_lt_of_le hq m.next), m.kids q hq, before_append, hd, before_before hdb, hh]
        simp only [domsL]
        split
        · rw [before_none _ hhb, List.append_assoc]
        · simp
      · intro q
        have hs : segSlots (i :: news) = segSlots [i] ++ segSlots news := segSlots_append [i] news
        rw [p.hist, m.hist, hs]; split <;> simp
      · have : keep cs (k :: ks) = keep cs ks := by simp [keep, hc]
        rw [this]
        exact (p.perm.cons i).trans List.perm_middle.symm
      · have he : idsL (i :: news) = idsL [i] ++ idsL news := idsL_append [i] news
        rw [he, List.pairwise_append]
        exact ⟨m.incr, p.incr, fun x hx y hy => Nat.lt_of_lt_of_le (m.new x hx).2 (p.new y hy).1⟩
      · intro x hx
        have he : idsL (i :: news) = idsL [i] ++ idsL news := idsL_append [i] news
        rw [he, List.mem_append] at hx
        rcases hx with hx | hx
        · exact ⟨(m.new x hx).1, Nat.lt_of_lt_of_le (m.new x hx).2 p.next⟩
        · exact ⟨Nat.le_trans m.next (p.new x hx).1, (p.new x hx).2⟩
      · intro n l hbx
        have he : boxesL (i :: news) = boxesL [i] ++ boxesL news := boxesL_append [i] news
        rw [he, List.mem_append] at hbx
        rcases hbx with hbx | hbx
        · have hn := boxesL_ids _ _ hbx
          have h1 := m.new _ hn.1
          have : b ∉ l := fun hx => by have := (m.new _ (hn.2 _ hx)).1; omega
          have h0 : n ≠ 0 := by have := h1.1; have := h.two; simp only [Slot.num] at *; omega
          rw [p.kids n h1.2, m.els n l hbx, before_none _ this, ite_eq_right h0, List.append_nil]
        · exact p.els n l hbx
      · intro n l hbx
        have he : boxesL (i :: news) = boxesL [i] ++ boxesL news := boxesL_append [i] news
        rw [he, List.mem_append] at hbx
        exact hbx.elim (m.noroot n l) (p.noroot n l)
      · intro x hx
        have he : titlesL (i :: news) = titlesL [i] ++ titlesL news := titlesL_append [i] news
        rw [he, List.mem_append] at hx
        exact hx.elim (m.unrun x) (p.unrun x)
      · have hn : (titles i).filter (fun x => D.next ≤ x.1) = titles i := by
          rw [List.filter_eq_self]
          intro x hx
          have := (hin _ (titles_ids i x hx)).1
          simpa using this
        have h2 : (titlesL (place E b body cs ks r.2).1).filter (fun x => D.next ≤ x.1) =
            (titlesL (place E b body cs ks r.2).1).filter (fun x => r.2.next ≤ x.1) := by
          refine List.filter_congr fun x hx => ?_
          have hx' := titlesL_ids _ x hx
          have : x.1 ∈ idsL cs ∨ x.1 ∈ idsL news := by
            obtain ⟨c, hc, hxc⟩ : ∃ c ∈ (place E b body cs ks r.2).1, x.1 ∈ ids c := by
              generalize (place E b body cs ks r.2).1 = is at hx'
              induction is with
              | nil => simp [idsL] at hx'
              | cons d is ih =>
                simp only [idsL, List.mem_append] at hx'
                rcases hx' with hx' | hx'
                · exact ⟨d, .head _, hx'⟩
                · obtain ⟨c, hc, h⟩ := ih hx'; exact ⟨c, .tail _ hc, h⟩
            rcases List.mem_append.1 (p.perm.mem_iff.1 hc) with hc | hc
            · exact .inl (mem_idsL (mem_keep hc).1 hxc)
            · exact .inr (mem_idsL hc hxc)
          rcases this with hx | hx
          · have h1 := hcs _ hx; have h2 := m.next; simp only [decide_eq_decide]; omega
          · have h1 := (p.new _ hx).1; have h2 := m.next; simp only [decide_eq_decide]; omega
        simp only [titlesL, List.filter_append, hn, h2, p.tits]
      · have he : staleL E (i :: news) = staleL E [i] + staleL E news := staleL_append E [i] news
        rw [he, m.clean, p.clean]
      · intro ks' hk'
        have he : bkeysL (i :: news) = bkeysL [i] ++ bkeysL news := bkeysL_append [i] news
        rw [he, List.mem_append] at hk'
        exact hk'.elim (m.keys ks') (p.keys ks')

end SvelteRender.Pkg16SpecialElements06
