/-
  Annex D.6 (SvelteRender), work package 16-special-elements-06: what the instantiation of a fragment does
  (sec-instantiatefragment, sec-instantiatehead), for every template, every state of the variables and every page
  (`mkN_spec`, `mkL_spec`, `mkHeads_spec`, `mkFrag_spec`). See spec/93-annex-d-formal/06-render.md.
-/
import SvelteRender.Pkg16SpecialElements06

namespace SvelteRender.Pkg16SpecialElements06

/-! ## Lists of nodes -/

@[simp] theorem before_nil (a : Nat) (ns : List Nat) : before a ns [] = [] := rfl

@[simp] theorem before_append (a : Nat) (ns l m : List Nat) : before a ns (l ++ m) = before a ns l ++ before a ns m := by
  simp [before]

@[simp] theorem without_append (X l m : List Nat) : without X (l ++ m) = without X l ++ without X m := by
  simp [without]

theorem before_cons (a : Nat) (ns : List Nat) (x : Nat) (l : List Nat) :
    before a ns (x :: l) = (if x = a then ns ++ [x] else [x]) ++ before a ns l := by simp [before]

theorem without_cons (X : List Nat) (x : Nat) (l : List Nat) :
    without X (x :: l) = (if x ∈ X then [] else [x]) ++ without X l := by simp [without]

/-- Without the anchor, nothing is inserted. -/
theorem before_none {a : Nat} (ns : List Nat) : ∀ {l : List Nat}, a ∉ l → before a ns l = l
  | [], _ => rfl
  | x :: l, h => by
    simp only [List.mem_cons, not_or] at h
    rw [before_cons, before_none ns h.2, ite_eq_right (fun e => h.1 e.symm)]; rfl

theorem before_empty (a : Nat) : ∀ l : List Nat, before a [] l = l
  | [] => rfl
  | x :: l => by rw [before_cons, before_empty a l]; simp

/-- Nodes that are not there cannot be removed. -/
theorem without_none {X : List Nat} : ∀ {l : List Nat}, (∀ x ∈ l, x ∉ X) → without X l = l
  | [], _ => rfl
  | x :: l, h => by
    rw [without_cons, without_none fun y hy => h y (.tail _ hy), ite_eq_right (h x (.head _))]; rfl

/-- What only has removed nodes becomes empty. -/
theorem without_all {X : List Nat} : ∀ {l : List Nat}, (∀ x ∈ l, x ∈ X) → without X l = []
  | [], _ => rfl
  | x :: l, h => by
    rw [without_cons, without_all fun y hy => h y (.tail _ hy), ite_eq_left (h x (.head _))]; rfl

theorem mem_without {X l : List Nat} {x : Nat} : x ∈ without X l ↔ x ∈ l ∧ x ∉ X := by
  induction l with
  | nil => simp [without]
  | cons y l ih =>
    rw [without_cons, List.mem_append, ih, List.mem_cons]
    by_cases hy : y ∈ X
    · simp only [hy, ite_true]
      constructor
      · rintro (h | h)
        · cases h
        · exact ⟨.inr h.1, h.2⟩
      · rintro ⟨rfl | h, h2⟩
        · exact absurd hy h2
        · exact .inr ⟨h, h2⟩
    · simp only [hy, ite_false, List.mem_singleton]
      constructor
      · rintro (rfl | h)
        · exact ⟨.inl rfl, hy⟩
        · exact ⟨.inr h.1, h.2⟩
      · rintro ⟨rfl | h, h2⟩
        · exact .inl rfl
        · exact .inr ⟨h, h2⟩

/-- A later insertion before the same anchor comes after the earlier one. -/
theorem before_before {a : Nat} {xs : List Nat} (h : a ∉ xs) (ys : List Nat) :
    ∀ l : List Nat, before a ys (before a xs l) = before a (xs ++ ys) l
  | [] => rfl
  | x :: l => by
    rw [before_cons, before_append, before_before h ys l, before_cons]
    by_cases e : x = a
    · simp only [e, ite_true, before_append, before_none ys h]
      simp [before]
    · simp only [e, ite_false]
      simp [before, e]

theorem mem_before {a : Nat} {ns l : List Nat} {x : Nat} (h : x ∈ before a ns l) : x ∈ ns ∨ x ∈ l := by
  simp only [before, List.mem_flatMap] at h
  obtain ⟨y, hy, h⟩ := h
  split at h
  · simp only [List.mem_append, List.mem_singleton] at h
    rcases h with h | rfl
    · exact .inl h
    · exact .inr hy
  · simp only [List.mem_singleton] at h; subst h; exact .inr hy

/-! ## Lists of instances -/

theorem domsL_append : ∀ xs ys : List Inst, domsL (xs ++ ys) = domsL xs ++ domsL ys
  | [], _ => rfl
  | x :: xs, ys => by simp [domsL, domsL_append xs ys]

theorem idsL_append : ∀ xs ys : List Inst, idsL (xs ++ ys) = idsL xs ++ idsL ys
  | [], _ => rfl
  | x :: xs, ys => by simp [idsL, idsL_append xs ys]

theorem boxesL_append : ∀ xs ys : List Inst, boxesL (xs ++ ys) = boxesL xs ++ boxesL ys
  | [], _ => rfl
  | x :: xs, ys => by simp [boxesL, boxesL_append xs ys]

theorem titlesL_append : ∀ xs ys : List Inst, titlesL (xs ++ ys) = titlesL xs ++ titlesL ys
  | [], _ => rfl
  | x :: xs, ys => by simp [titlesL, titlesL_append xs ys]

theorem staleL_append (E : Env) : ∀ xs ys : List Inst, staleL E (xs ++ ys) = staleL E xs + staleL E ys
  | [], _ => by simp [staleL]
  | x :: xs, ys => by simp [staleL, staleL_append E xs ys, Nat.add_assoc]

theorem headNodes_append (xs ys : List Inst) : headNodes (xs ++ ys) = headNodes xs ++ headNodes ys := by
  simp [headNodes, boxesL_append]

theorem segSlots_append (xs ys : List Inst) : segSlots (xs ++ ys) = segSlots xs ++ segSlots ys := by
  simp [segSlots, boxesL_append]

/-- The keys of the branches of a block. -/
def Kind.keys (cs : List Inst) : Kind → List (List Nat)
  | .block .. => [cs.map Inst.key]
  | _ => []

mutual
/-- The keys of the branches of each block in an instance. -/
def bkeys : Inst → List (List Nat)
  | .mk k cs => k.keys cs ++ bkeysL cs
/-- `bkeys` for a list. -/
def bkeysL : List Inst → List (List Nat)
  | [] => []
  | c :: cs => bkeys c ++ bkeysL cs
end

theorem bkeysL_append : ∀ xs ys : List Inst, bkeysL (xs ++ ys) = bkeysL xs ++ bkeysL ys
  | [], _ => rfl
  | x :: xs, ys => by simp [bkeysL, bkeysL_append xs ys]

mutual
/-- A node of an instance at its position is one of its numbers. -/
theorem doms_ids : ∀ (i : Inst) (x : Nat), x ∈ doms i → x ∈ ids i
  | .mk k cs, x, h => by
    have ih := domsL_ids cs x
    cases k <;> simp only [doms, ids, Kind.ids, List.mem_append, List.mem_cons,
      List.not_mem_nil] at h ⊢ <;> grind
theorem domsL_ids : ∀ (is : List Inst) (x : Nat), x ∈ domsL is → x ∈ idsL is
  | [], x, h => by simp [domsL] at h
  | c :: cs, x, h => by
    simp only [domsL, idsL, List.mem_append] at h ⊢
    exact h.imp (doms_ids c x) (domsL_ids cs x)
end

/-- The number of a slot. -/
def Slot.num : Slot → Nat
  | .host n | .el n | .seg n | .root n => n

mutual
/-- The number and the content of a box are numbers of the instance. -/
theorem boxes_ids : ∀ (i : Inst) (b : Slot × List Nat), b ∈ boxes i → b.1.num ∈ ids i ∧ ∀ x ∈ b.2, x ∈ ids i
  | .mk k cs, b, h => by
    have ih := boxesL_ids cs b
    have hd := domsL_ids cs
    simp only [boxes, List.mem_append] at h
    rcases h with h | h
    · cases k <;> simp only [Kind.box, List.mem_singleton, List.not_mem_nil] at h <;> subst h <;>
        simp only [ids, Kind.ids, Slot.num, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] <;>
        grind
    · have := ih h
      simp only [ids, List.mem_append]
      exact ⟨.inr this.1, fun x hx => .inr (this.2 x hx)⟩
theorem boxesL_ids : ∀ (is : List Inst) (b : Slot × List Nat), b ∈ boxesL is → b.1.num ∈ idsL is ∧ ∀ x ∈ b.2, x ∈ idsL is
  | [], b, h => by simp [boxesL] at h
  | c :: cs, b, h => by
    simp only [boxesL, idsL, List.mem_append] at h ⊢
    rcases h with h | h
    · have := boxes_ids c b h; exact ⟨.inl this.1, fun x hx => .inl (this.2 x hx)⟩
    · have := boxesL_ids cs b h; exact ⟨.inr this.1, fun x hx => .inr (this.2 x hx)⟩
end

theorem mem_headNodes {is : List Inst} {x : Nat} : x ∈ headNodes is ↔ ∃ a l, (Slot.seg a, l) ∈ boxesL is ∧ x ∈ l := by
  simp only [headNodes, List.mem_flatMap]
  constructor
  · rintro ⟨⟨s, l⟩, h, hx⟩
    cases s <;> simp only [segNodes, List.not_mem_nil] at hx
    exact ⟨_, l, h, hx⟩
  · rintro ⟨a, l, h, hx⟩; exact ⟨_, h, hx⟩

theorem mem_segSlots {is : List Inst} {s : Slot} : s ∈ segSlots is ↔ ∃ a l, s = .seg a ∧ (Slot.seg a, l) ∈ boxesL is := by
  simp only [segSlots, List.mem_filterMap]
  constructor
  · rintro ⟨⟨t, l⟩, h, hx⟩
    cases t <;> simp only [segSlot, Option.some.injEq, reduceCtorEq] at hx
    exact ⟨_, l, hx.symm, h⟩
  · rintro ⟨a, l, rfl, h⟩; exact ⟨_, h, rfl⟩

theorem headNodes_ids {is : List Inst} {x : Nat} (h : x ∈ headNodes is) : x ∈ idsL is := by
  obtain ⟨a, l, hb, hx⟩ := mem_headNodes.1 h
  exact (boxesL_ids is _ hb).2 x hx

mutual
theorem titles_ids : ∀ (i : Inst) (x : Nat × List Part × Option Rec), x ∈ titles i → x.1 ∈ ids i
  | .mk k cs, x, h => by
    have ih := titlesL_ids cs x
    cases k <;> simp only [titles, ids, Kind.ids, List.mem_append, List.mem_cons] at h ⊢ <;> grind
theorem titlesL_ids : ∀ (is : List Inst) (x : Nat × List Part × Option Rec), x ∈ titlesL is → x.1 ∈ idsL is
  | [], x, h => by simp [titlesL] at h
  | c :: cs, x, h => by
    simp only [titlesL, idsL, List.mem_append] at h ⊢
    exact h.imp (titles_ids c x) (titlesL_ids cs x)
end

mutual
/-- The numbers of the title elements are a part of all numbers, in their order. -/
theorem titles_sub : ∀ i : Inst, ((titles i).map (·.1)).Sublist (ids i)
  | .mk k cs => by
    have ih := titlesL_sub cs
    cases k <;> simp only [titles, ids, Kind.ids, List.map_cons, List.nil_append,
      List.cons_append] <;> grind [List.Sublist]
theorem titlesL_sub : ∀ is : List Inst, ((titlesL is).map (·.1)).Sublist (idsL is)
  | [] => .slnil
  | c :: cs => by
    simp only [titlesL, idsL, List.map_append]
    exact (titles_sub c).append (titlesL_sub cs)
end

/-! ## Labels and outputs -/

theorem labels_append (D : Dom) (l m : List Nat) : D.labels (l ++ m) = D.labels l ++ D.labels m := by
  simp [Dom.labels]

theorem labels_congr {D D' : Dom} {l : List Nat} (h : ∀ n ∈ l, D'.lab n = D.lab n) : D'.labels l = D.labels l := by
  simp only [Dom.labels]
  induction l with
  | nil => rfl
  | cons x l ih =>
    simp only [List.filterMap_cons, h x (.head _)]
    rw [ih fun n hn => h n (.tail _ hn)]

/-! ## The specification of an instantiation -/

/-- The page is well formed: its nodes have been created. -/
structure DomOk (D : Dom) : Prop where
  kids : ∀ q, ∀ x ∈ D.kids q, x < D.next
  two : 2 ≤ D.next

/-- What the instantiation of nodes with the output `o` before the node `a` does to the page `D`: it creates the
    instances `is`, and the page is `D'` after it. In every list of child nodes, their nodes come before `a`; the content of their
    `svelte:head` elements is appended to `document.head`, in the order of these elements
    (svelte-head.client.insert). -/
structure Mk (E : Env) (a : Nat) (D : Dom) (is : List Inst) (D' : Dom) (o : Out) : Prop where
  next : D.next ≤ D'.next
  ok : DomOk D'
  kids : ∀ q, q < D.next → D'.kids q = before a (domsL is) (D.kids q) ++ if q = 0 then headNodes is else []
  hist : ∀ q, D'.hist q = D.hist q ++ if q = 0 then segSlots is else []
  lab : ∀ n, n < D.next → D'.lab n = D.lab n
  incr : (idsL is).Pairwise (· < ·)
  new : ∀ x ∈ idsL is, D.next ≤ x ∧ x < D'.next
  els : ∀ n l, (Slot.el n, l) ∈ boxesL is → D'.kids n = l
  noroot : ∀ n l, (Slot.root n, l) ∉ boxesL is
  unrun : ∀ x ∈ titlesL is, x.2.2 = none
  here : D'.labels (domsL is) = o.here
  head : D'.labels (headNodes is) = o.head
  tits : (titlesL is).map (fun x => titleText E.vals x.2.1) = o.titles
  clean : staleL E is = 0
  keys : ∀ ks ∈ bkeysL is, ks.Nodup

theorem out_add_nil (o : Out) : o.add {} = o := by simp [Out.add]
theorem out_nil_add (o : Out) : ({} : Out).add o = o := by simp [Out.add]
theorem out_add_assoc (a b c : Out) : (a.add b).add c = a.add (b.add c) := by simp [Out.add]

theorem Mk.nil {E : Env} {a : Nat} {D : Dom} (h : DomOk D) : Mk E a D [] D {} where
  next := Nat.le_refl _
  ok := h
  kids q _ := by simp [domsL, headNodes, boxesL, before_empty]
  hist q := by simp [segSlots, boxesL]
  lab _ _ := rfl
  incr := .nil
  new := by simp [idsL]
  els := by simp [boxesL]
  noroot := by simp [boxesL]
  unrun := by simp [titlesL]
  here := rfl
  head := rfl
  tits := rfl
  clean := rfl
  keys := by simp [bkeysL]

/-- One instantiation after another. -/
theorem Mk.append {E : Env} {a : Nat} {D D1 D2 : Dom} {xs ys : List Inst} {o p : Out} (ha : a < D.next)
    (h : Mk E a D xs D1 o) (g : Mk E a D1 ys D2 p) : Mk E a D (xs ++ ys) D2 (o.add p) := by
  have hd : a ∉ domsL xs := fun m => by have := (h.new _ (domsL_ids _ _ m)).1; omega
  have hh : a ∉ headNodes xs := fun m => by have := (h.new _ (headNodes_ids m)).1; omega
  have lx : ∀ x ∈ idsL xs, D2.lab x = D1.lab x := fun x hx => g.lab x (h.new x hx).2
  refine ⟨Nat.le_trans h.next g.next, g.ok, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro q hq
    rw [g.kids q (Nat.lt_of_lt_of_le hq h.next), h.kids q hq, before_append, before_before hd, domsL_append, headNodes_append]
    split
    · rw [before_none _ hh, List.append_assoc]
    · simp
  · intro q
    rw [g.hist, h.hist, segSlots_append]; split <;> simp
  · intro n hn
    rw [g.lab n (Nat.lt_of_lt_of_le hn h.next), h.lab n hn]
  · rw [idsL_append, List.pairwise_append]
    exact ⟨h.incr, g.incr, fun x hx y hy => Nat.lt_of_lt_of_le (h.new x hx).2 (g.new y hy).1⟩
  · intro x hx
    rw [idsL_append, List.mem_append] at hx
    rcases hx with hx | hx
    · exact ⟨(h.new x hx).1, Nat.lt_of_lt_of_le (h.new x hx).2 g.next⟩
    · exact ⟨Nat.le_trans h.next (g.new x hx).1, (g.new x hx).2⟩
  · intro n l hb
    rw [boxesL_append, List.mem_append] at hb
    rcases hb with hb | hb
    · have hn := boxesL_ids _ _ hb
      have h1 := h.new _ hn.1
      have : a ∉ l := fun m => by have := (h.new _ (hn.2 _ m)).1; omega
      have h0 : n ≠ 0 := by have := h1.1; simp only [Slot.num] at this; omega
      rw [g.kids n h1.2, h.els n l hb, before_none _ this, ite_eq_right h0, List.append_nil]
    · exact g.els n l hb
  · intro n l hb
    rw [boxesL_append, List.mem_append] at hb
    exact hb.elim (h.noroot n l) (g.noroot n l)
  · intro x hx
    rw [titlesL_append, List.mem_append] at hx
    exact hx.elim (h.unrun x) (g.unrun x)
  · rw [domsL_append, labels_append, g.here, labels_congr fun n hn => lx n (domsL_ids _ _ hn), h.here]; rfl
  · rw [headNodes_append, labels_append, g.head, labels_congr fun n hn => lx n (headNodes_ids hn), h.head]; rfl
  · rw [titlesL_append, List.map_append, h.tits, g.tits]; rfl
  · rw [staleL_append, h.clean, g.clean]
  · intro ks hk
    rw [bkeysL_append, List.mem_append] at hk
    exact hk.elim (h.keys ks) (g.keys ks)

theorem stamp_clean (E : Env) (xs : List Nat) : dirtyD E (stampR E xs) = false := by
  simp [dirtyD, stampR]

/-- The title elements of a fragment (sec-instantiatetitleelement). -/
theorem mkTitles_spec (E : Env) (a : Nat) : ∀ (ns : List Node) {D : Dom}, DomOk D → a < D.next →
    Mk E a D (mkTitles ns D).1 (mkTitles ns D).2 { titles := ownTitles E.vals ns }
  | [], D, h, _ => Mk.nil h
  | n :: ns, D, h, ha => by
    have other : (∀ t, n ≠ .title t) → Mk E a D (mkTitles (n :: ns) D).1 (mkTitles (n :: ns) D).2
        { titles := ownTitles E.vals (n :: ns) } := by
      intro hn
      have e1 : mkTitles (n :: ns) D = mkTitles ns D := by cases n <;> first | rfl | exact absurd rfl (hn _)
      have e2 : ownTitles E.vals (n :: ns) = ownTitles E.vals ns := by
        cases n <;> first | rfl | exact absurd rfl (hn _)
      rw [e1, e2]; exact mkTitles_spec E a ns h ha
    cases n with
    | title t =>
      have one : Mk E a D [.mk (.title D.next t none) []] { D with next := D.next + 1 }
          { titles := [titleText E.vals t] } := {
        next := Nat.le_succ _
        ok := ⟨fun q x hx => Nat.lt_succ_of_lt (h.kids q x hx), Nat.le_succ_of_le h.two⟩
        kids := fun q _ => by simp [domsL, doms, headNodes, boxesL, boxes, Kind.box, before_empty]
        hist := fun q => by simp [segSlots, boxesL, boxes, Kind.box]
        lab := fun _ _ => rfl
        incr := by simp [idsL, ids, Kind.ids]
        new := by simp [idsL, ids, Kind.ids]
        els := by simp [boxesL, boxes, Kind.box]
        noroot := by simp [boxesL, boxes, Kind.box]
        unrun := by simp [titlesL, titles]
        here := rfl
        head := rfl
        tits := by simp [titlesL, titles]
        clean := rfl
        keys := by simp [bkeysL, bkeys, Kind.keys] }
      exact one.append ha (mkTitles_spec E a ns one.ok (Nat.lt_succ_of_lt ha))
    | _ => exact other (fun t => nofun)

/-- A fragment (sec-instantiatefragment): its title elements come after its other nodes. -/
theorem frag_spec {E : Env} {a : Nat} {f : Dom → List Inst × Dom} {ns : List Node} {D : Dom} {o : Out} (ha : a < D.next)
    (h : Mk E a D (f D).1 (f D).2 o) :
    Mk E a D (frag f ns D).1 (frag f ns D).2 (o.add { titles := ownTitles E.vals ns }) :=
  h.append ha (mkTitles_spec E a ns h.ok (Nat.lt_of_lt_of_le ha h.next))

/-- A branch. -/
theorem Mk.branch {E : Env} {a : Nat} {D D' : Dom} {is : List Inst} {o : Out} (k : Nat) (h : Mk E a D is D' o) :
    Mk E a D [.mk (.branch k) is] D' o := by
  have hb : boxesL [.mk (.branch k) is] = boxesL is := by simp [boxesL, boxes, Kind.box]
  have hd : domsL [.mk (.branch k) is] = domsL is := by simp [domsL, doms]
  have hi : idsL [.mk (.branch k) is] = idsL is := by simp [idsL, ids, Kind.ids]
  have ht : titlesL [.mk (.branch k) is] = titlesL is := by simp [titlesL, titles]
  refine ⟨h.next, h.ok, ?_, ?_, h.lab, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simpa only [headNodes, hb, hd] using h.kids
  · simpa only [segSlots, hb] using h.hist
  · rw [hi]; exact h.incr
  · rw [hi]; exact h.new
  · rw [hb]; exact h.els
  · rw [hb]; exact h.noroot
  · rw [ht]; exact h.unrun
  · rw [hd]; exact h.here
  · simpa only [headNodes, hb] using h.head
  · rw [ht]; exact h.tits
  · simpa [staleL, stale, Kind.stale] using h.clean
  · simpa [bkeysL, bkeys, Kind.keys] using h.keys

/-- A branch for each key. -/
theorem mkKeys_spec {E : Env} {a : Nat} {f : Nat → Dom → List Inst × Dom} {o : Nat → Out}
    (hf : ∀ k D, DomOk D → a < D.next → Mk E a D (f k D).1 (f k D).2 (o k)) :
    ∀ (ks : List Nat) {D : Dom}, DomOk D → a < D.next →
      Mk E a D (mkKeys f ks D).1 (mkKeys f ks D).2 (outKeys o ks) ∧ (mkKeys f ks D).1.map Inst.key = ks
  | [], D, h, _ => ⟨Mk.nil h, rfl⟩
  | k :: ks, D, h, ha => by
    have h1 := hf k D h ha
    have h2 := mkKeys_spec hf ks h1.ok (Nat.lt_of_lt_of_le ha h1.next)
    exact ⟨(h1.branch k).append ha h2.1, by simp [mkKeys, h2.2, Inst.key]⟩

theorem nodup_eraseDups : ∀ (n : Nat) (l : List Nat), l.length ≤ n → l.eraseDups.Nodup
  | _, [], _ => by simp
  | 0, x :: l, h => by simp at h
  | n + 1, x :: l, h => by
    rw [List.eraseDups_cons, List.nodup_cons]
    refine ⟨fun m => ?_, nodup_eraseDups n _ ?_⟩
    · rw [List.mem_eraseDups] at m; simp at m
    · have := List.length_filter_le (fun b => !b == x) l; simp at h; omega

/-- A key is once among the keys of a block. -/
theorem keysOf_nodup (E : Env) (sel : Rd (List Nat)) : (keysOf E sel).Nodup := nodup_eraseDups _ _ (Nat.le_refl _)

/-- A node before `a`, and nodes before that node. -/
theorem before_nest {a b : Nat} (hab : b ≠ a) (ds : List Nat) :
    ∀ {l : List Nat}, b ∉ l → before b ds (before a [b] l) = before a (ds ++ [b]) l
  | [], _ => rfl
  | x :: l, h => by
    simp only [List.mem_cons, not_or] at h
    rw [before_cons, before_append, before_nest hab ds h.2, before_cons]
    by_cases e : x = a
    · simp only [e, ite_true, before_append]
      simp [before, Ne.symm hab]
    · simp only [e, ite_false]
      simp [before, Ne.symm h.1]

theorem insertEl_ok {D : Dom} (h : DomOk D) (a : Nat) (lab : String) : DomOk (D.insertEl a lab) := by
  refine ⟨fun q x hx => ?_, Nat.le_trans h.two (Nat.le_add_right _ _)⟩
  simp only [Dom.insertEl] at hx ⊢
  split at hx
  · simp at hx; omega
  · rcases mem_before hx with hx | hx
    · simp at hx; omega
    · have := h.kids q x hx; omega

theorem insertNew_ok {D : Dom} (h : DomOk D) (a : Nat) (lab : Option String) : DomOk (D.insertNew a lab) := by
  refine ⟨fun q x hx => ?_, Nat.le_succ_of_le h.two⟩
  simp only [Dom.insertNew] at hx ⊢
  rcases mem_before hx with hx | hx
  · simp at hx; omega
  · have := h.kids q x hx; omega

theorem append_ok {D : Dom} (h : DomOk D) (p : Nat) (s : Nat → Slot) (lab : Option String) : DomOk (D.append p s lab) := by
  refine ⟨fun q x hx => ?_, Nat.le_succ_of_le h.two⟩
  simp only [Dom.append] at hx ⊢
  split at hx
  · simp only [List.mem_append, List.mem_singleton] at hx
    rcases hx with hx | rfl
    · have := h.kids q x hx; omega
    · omega
  · have := h.kids q x hx; omega

theorem labels_none {D : Dom} {n : Nat} (h : D.lab n = none) : D.labels [n] = [] := by simp [Dom.labels, h]

/-- An element with its content. -/
theorem Mk.el {E : Env} {a : Nat} {D D' : Dom} {is : List Inst} {o : Out} {lab : String} (hD : DomOk D)
    (h : Mk E (D.next + 1) (D.insertEl a lab) is D' o) :
    Mk E a D [.mk (.el D.next (D.next + 1)) is] D' { o with here := [lab] } := by
  have hb : boxesL [.mk (.el D.next (D.next + 1)) is] = (.el D.next, domsL is ++ [D.next + 1]) :: boxesL is := by
    simp [boxesL, boxes, Kind.box]
  have hh : headNodes [.mk (.el D.next (D.next + 1)) is] = headNodes is := by simp [headNodes, hb, segNodes]
  have hs : segSlots [.mk (.el D.next (D.next + 1)) is] = segSlots is := by
    simp only [segSlots, hb, List.filterMap_cons, segSlot]
  have hi : idsL [.mk (.el D.next (D.next + 1)) is] = D.next :: (D.next + 1) :: idsL is := by simp [idsL, ids, Kind.ids]
  have hd : domsL [.mk (.el D.next (D.next + 1)) is] = [D.next] := by simp [domsL, doms]
  have ht : titlesL [.mk (.el D.next (D.next + 1)) is] = titlesL is := by simp [titlesL, titles]
  have hn : D.next + 2 ≤ D'.next := h.next
  have hnew : ∀ x ∈ idsL is, D.next + 2 ≤ x ∧ x < D'.next := h.new
  refine ⟨Nat.le_trans (Nat.le_add_right _ 2) h.next, h.ok, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro q hq
    rw [h.kids q (Nat.lt_of_lt_of_le hq (Nat.le_add_right _ 2)), hh, hd]
    have e : (D.insertEl a lab).kids q = before a [D.next] (D.kids q) := by
      simp only [Dom.insertEl]; rw [ite_eq_right (by omega)]
    rw [e, before_none]
    intro m
    rcases mem_before m with m | m
    · simp at m
    · have := hD.kids q _ m; omega
  · intro q; rw [h.hist, hs]; rfl
  · intro n hn'
    rw [h.lab n (Nat.lt_of_lt_of_le hn' (Nat.le_add_right _ 2))]
    simp only [Dom.insertEl]; rw [ite_eq_right (by omega), ite_eq_right (by omega)]
  · rw [hi, List.pairwise_cons, List.pairwise_cons]
    refine ⟨fun x hx => ?_, fun x hx => ?_, h.incr⟩
    · simp only [List.mem_cons] at hx
      rcases hx with rfl | hx
      · omega
      · have := (hnew x hx).1; omega
    · have := (hnew x hx).1; omega
  · intro x hx
    rw [hi] at hx
    simp only [List.mem_cons] at hx
    rcases hx with rfl | rfl | hx
    · omega
    · omega
    · have := hnew x hx; omega
  · intro n l hb'
    rw [hb, List.mem_cons] at hb'
    rcases hb' with hb' | hb'
    · cases hb'
      have h0 : D.next ≠ 0 := by have := hD.two; omega
      rw [h.kids _ (Nat.lt_add_of_pos_right (by decide)), ite_eq_right h0, List.append_nil]
      simp [Dom.insertEl, before]
    · exact h.els n l hb'
  · intro n l hb'
    rw [hb, List.mem_cons] at hb'
    exact hb'.elim (fun e => nomatch e) (h.noroot n l)
  · rw [ht]; exact h.unrun
  · rw [hd]
    have : D'.lab D.next = some lab := by
      rw [h.lab _ (Nat.lt_add_of_pos_right (by decide))]; simp [Dom.insertEl]
    simp [Dom.labels, this]
  · rw [hh]; exact h.head
  · rw [ht]; exact h.tits
  · simpa [staleL, stale, Kind.stale] using h.clean
  · simpa [bkeysL, bkeys, Kind.keys] using h.keys

/-- A block with its branches. -/
theorem Mk.block {E : Env} {a : Nat} {D D' : Dom} {is : List Inst} {o : Out} (sel : Rd (List Nat)) (body : Nat → List Node)
    (hD : DomOk D) (ha : a < D.next) (h : Mk E D.next (D.insertNew a none) is D' o) (hk : (is.map Inst.key).Nodup) :
    Mk E a D [.mk (.block D.next sel body (selDeps E sel)) is] D' o := by
  have hb : boxesL [.mk (.block D.next sel body (selDeps E sel)) is] = boxesL is := by simp [boxesL, boxes, Kind.box]
  have hh : headNodes [.mk (.block D.next sel body (selDeps E sel)) is] = headNodes is := by simp [headNodes, hb]
  have hs : segSlots [.mk (.block D.next sel body (selDeps E sel)) is] = segSlots is := by simp [segSlots, hb]
  have hi : idsL [.mk (.block D.next sel body (selDeps E sel)) is] = D.next :: idsL is := by simp [idsL, ids, Kind.ids]
  have hd : domsL [.mk (.block D.next sel body (selDeps E sel)) is] = domsL is ++ [D.next] := by simp [domsL, doms]
  have ht : titlesL [.mk (.block D.next sel body (selDeps E sel)) is] = titlesL is := by simp [titlesL, titles]
  have hn : D.next + 1 ≤ D'.next := h.next
  have hnew : ∀ x ∈ idsL is, D.next + 1 ≤ x ∧ x < D'.next := h.new
  refine ⟨Nat.le_trans (Nat.le_succ _) h.next, h.ok, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro q hq
    rw [h.kids q (Nat.lt_succ_of_lt hq), hh, hd]
    show before D.next _ (before a [D.next] (D.kids q)) ++ _ = _
    rw [before_nest (by omega)]
    intro m; have := hD.kids q _ m; omega
  · intro q; rw [h.hist, hs]; rfl
  · intro n hn'
    rw [h.lab n (Nat.lt_succ_of_lt hn')]
    simp only [Dom.insertNew]; rw [ite_eq_right (by omega)]
  · rw [hi, List.pairwise_cons]
    exact ⟨fun x hx => (hnew x hx).1, h.incr⟩
  · intro x hx
    rw [hi, List.mem_cons] at hx
    rcases hx with rfl | hx
    · omega
    · have := hnew x hx; omega
  · rw [hb]; exact h.els
  · rw [hb]; exact h.noroot
  · rw [ht]; exact h.unrun
  · rw [hd, labels_append, h.here, labels_none, List.append_nil]
    rw [h.lab _ (Nat.lt_succ_self _)]; simp [Dom.insertNew]
  · rw [hh]; exact h.head
  · rw [ht]; exact h.tits
  · simpa [staleL, stale, Kind.stale, selDeps, stamp_clean] using h.clean
  · simp only [bkeysL, bkeys, Kind.keys, List.append_nil, List.singleton_append, List.mem_cons]
    rintro ks (rfl | hk')
    · exact hk
    · exact h.keys ks hk'

/-- A component instance with its `svelte:head` elements and its other nodes. -/
theorem Mk.comp {E : Env} {a : Nat} {D D' : Dom} {is : List Inst} {o : Out}
    (h : Mk E a { D with next := D.next + 1 } is D' o) : Mk E a D [.mk (.comp D.next) is] D' o := by
  have hb : boxesL [.mk (.comp D.next) is] = boxesL is := by simp [boxesL, boxes, Kind.box]
  have hd : domsL [.mk (.comp D.next) is] = domsL is := by simp [domsL, doms]
  have hi : idsL [.mk (.comp D.next) is] = D.next :: idsL is := by simp [idsL, ids, Kind.ids]
  have ht : titlesL [.mk (.comp D.next) is] = titlesL is := by simp [titlesL, titles]
  have hn : D.next + 1 ≤ D'.next := h.next
  have hnew : ∀ x ∈ idsL is, D.next + 1 ≤ x ∧ x < D'.next := h.new
  refine ⟨Nat.le_trans (Nat.le_succ _) h.next, h.ok, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro q hq
    simpa only [headNodes, hb, hd] using h.kids q (Nat.lt_succ_of_lt hq)
  · simpa only [segSlots, hb] using h.hist
  · exact fun n hn => h.lab n (Nat.lt_succ_of_lt hn)
  · rw [hi, List.pairwise_cons]
    exact ⟨fun x hx => (hnew x hx).1, h.incr⟩
  · intro x hx
    rw [hi, List.mem_cons] at hx
    rcases hx with rfl | hx
    · omega
    · have := hnew x hx; omega
  · rw [hb]; exact h.els
  · rw [hb]; exact h.noroot
  · rw [ht]; exact h.unrun
  · rw [hd]; exact h.here
  · simpa only [headNodes, hb] using h.head
  · rw [ht]; exact h.tits
  · simpa [staleL, stale, Kind.stale] using h.clean
  · simpa [bkeysL, bkeys, Kind.keys] using h.keys

/-- A `svelte:head` element with its content (sec-instantiatehead): the content comes after every node that `document.head` has, and
    nowhere else. -/
theorem Mk.seg {E : Env} {a : Nat} {D D' : Dom} {is : List Inst} {o : Out} (hD : DomOk D)
    (h : Mk E D.next (D.append 0 .seg none) is D' o) :
    Mk E a D [.mk (.seg D.next) is] D' { head := o.here ++ o.head, titles := o.titles } := by
  have hb : boxesL [.mk (.seg D.next) is] = (.seg D.next, domsL is ++ [D.next]) :: boxesL is := by
    simp [boxesL, boxes, Kind.box]
  have hh : headNodes [.mk (.seg D.next) is] = domsL is ++ [D.next] ++ headNodes is := by simp [headNodes, hb, segNodes]
  have hs : segSlots [.mk (.seg D.next) is] = .seg D.next :: segSlots is := by simp [segSlots, hb, segSlot]
  have hi : idsL [.mk (.seg D.next) is] = D.next :: idsL is := by simp [idsL, ids, Kind.ids]
  have hd : domsL [.mk (.seg D.next) is] = [] := by simp [domsL, doms]
  have ht : titlesL [.mk (.seg D.next) is] = titlesL is := by simp [titlesL, titles]
  have hn : D.next + 1 ≤ D'.next := h.next
  have hnew : ∀ x ∈ idsL is, D.next + 1 ≤ x ∧ x < D'.next := h.new
  have hself : ∀ q, D.next ∉ D.kids q := fun q m => by have := hD.kids q _ m; omega
  refine ⟨Nat.le_trans (Nat.le_succ _) h.next, h.ok, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro q hq
    rw [h.kids q (Nat.lt_succ_of_lt hq), hh, hd, before_empty]
    by_cases h0 : q = 0
    · simp only [Dom.append, h0, ite_true, before_append, before_none _ (hself 0)]
      simp [before]
    · simp only [Dom.append, h0, ite_false, before_none _ (hself q)]
  · intro q
    rw [h.hist, hs]
    by_cases h0 : q = 0 <;> simp [Dom.append, h0]
  · intro n hn'
    rw [h.lab n (Nat.lt_succ_of_lt hn')]
    simp only [Dom.append]; rw [ite_eq_right (by omega)]
  · rw [hi, List.pairwise_cons]
    exact ⟨fun x hx => (hnew x hx).1, h.incr⟩
  · intro x hx
    rw [hi, List.mem_cons] at hx
    rcases hx with rfl | hx
    · omega
    · have := hnew x hx; omega
  · intro n l hb'
    rw [hb, List.mem_cons] at hb'
    exact hb'.elim (fun e => nomatch e) (h.els n l)
  · intro n l hb'
    rw [hb, List.mem_cons] at hb'
    exact hb'.elim (fun e => nomatch e) (h.noroot n l)
  · rw [ht]; exact h.unrun
  · rw [hd]; rfl
  · have : D'.lab D.next = none := by rw [h.lab _ (Nat.lt_succ_self _)]; simp [Dom.append]
    rw [hh, labels_append, labels_append, h.here, h.head, labels_none this, List.append_nil]
  · rw [ht]; exact h.tits
  · simpa [staleL, stale, Kind.stale] using h.clean
  · simpa [bkeysL, bkeys, Kind.keys] using h.keys

theorem succ_ok {D : Dom} (h : DomOk D) : DomOk { D with next := D.next + 1 } :=
  ⟨fun q x hx => Nat.lt_succ_of_lt (h.kids q x hx), Nat.le_succ_of_le h.two⟩

mutual
/-- The instantiation of a node (sec-instantiatefragment step 2). -/
theorem mkN_spec (E : Env) : ∀ (n : Node) {a : Nat} {D : Dom}, DomOk D → a < D.next →
    Mk E a D (mkN E a n D).1 (mkN E a n D).2 (outN E n)
  | .el lab cs, a, _, h, _ => Mk.el h (mkL_spec E cs (insertEl_ok h a lab) (Nat.lt_succ_self _))
  | .title _, _, _, h, _ => Mk.nil h
  | .block sel body, a, D, h, ha => by
    have := mkKeys_spec (E := E) (a := D.next) (f := fun k => frag (mkL E D.next (body k)) (body k))
      (o := fun k => (outL E (body k)).add { titles := ownTitles E.vals (body k) })
      (fun k D' h' ha' => frag_spec ha' (mkL_spec E (body k) h' ha')) (keysOf E sel) (insertNew_ok h a none) (Nat.lt_succ_self _)
    exact Mk.block sel body h ha this.1 (by rw [this.2]; exact keysOf_nodup E sel)
  | .comp body, _, _, h, ha => by
    have h' := succ_ok h
    have h1 := mkHeads_spec E body h' (Nat.lt_succ_of_lt ha)
    exact Mk.comp (h1.append (Nat.lt_succ_of_lt ha) (mkL_spec E body h1.ok (Nat.lt_of_lt_of_le (Nat.lt_succ_of_lt ha) h1.next)))
  | .head _, _, _, h, _ => Mk.nil h
/-- The instantiation of nodes, in order. -/
theorem mkL_spec (E : Env) : ∀ (ns : List Node) {a : Nat} {D : Dom}, DomOk D → a < D.next →
    Mk E a D (mkL E a ns D).1 (mkL E a ns D).2 (outL E ns)
  | [], _, _, h, _ => Mk.nil h
  | n :: ns, _, _, h, ha =>
    have h1 := mkN_spec E n h ha
    h1.append ha (mkL_spec E ns h1.ok (Nat.lt_of_lt_of_le ha h1.next))
/-- InstantiateHead (sec-instantiatehead) for the `svelte:head` elements of a template. -/
theorem mkHeads_spec (E : Env) : ∀ (ns : List Node) {a : Nat} {D : Dom}, DomOk D → a < D.next →
    Mk E a D (mkHeads E ns D).1 (mkHeads E ns D).2 (outHeads E ns)
  | [], _, _, h, _ => Mk.nil h
  | .head content :: ns, a, _, h, ha =>
    have h1 := frag_spec (ns := content) (Nat.lt_succ_self _) (mkL_spec E content (append_ok h 0 .seg none) (Nat.lt_succ_self _))
    have h2 := Mk.seg (a := a) h h1
    h2.append ha (mkHeads_spec E ns h2.ok (Nat.lt_of_lt_of_le ha h2.next))
  | .el _ _ :: ns, _, _, h, ha => mkHeads_spec E ns h ha
  | .title _ :: ns, _, _, h, ha => mkHeads_spec E ns h ha
  | .block _ _ :: ns, _, _, h, ha => mkHeads_spec E ns h ha
  | .comp _ :: ns, _, _, h, ha => mkHeads_spec E ns h ha
end

/-- The instantiation of the content of a branch. -/
theorem mkFrag_spec (E : Env) (ns : List Node) {a : Nat} {D : Dom} (h : DomOk D) (ha : a < D.next) :
    Mk E a D (mkFrag E a ns D).1 (mkFrag E a ns D).2 ((outL E ns).add { titles := ownTitles E.vals ns }) :=
  frag_spec ha (mkL_spec E ns h ha)

end SvelteRender.Pkg16SpecialElements06
