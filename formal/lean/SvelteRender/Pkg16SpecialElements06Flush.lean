/-
  Annex D.6 (SvelteRender), work package 16-special-elements-06: the traversal of a flush (`loopB`), its effects on the page and what it
  collects, and the invariant of every state that operations produce (`reach_ok`). See spec/93-annex-d-formal/06-render.md.
-/
import SvelteRender.Pkg16SpecialElements06Inv

namespace SvelteRender.Pkg16SpecialElements06

/-! ## One block effect -/

theorem dueL_append (E : Env) (xs ys : List Inst) : dueL E (xs ++ ys) = dueL E xs ++ dueL E ys := by
  simp [dueL, titlesL_append]

theorem mem_dueL {E : Env} {is : List Inst} {id : Nat} :
    id ∈ dueL E is ↔ ∃ x ∈ titlesL is, x.1 = id ∧ needsRun E x.2.1 x.2.2 = true := by
  simp only [dueL, List.mem_map, List.mem_filter]
  constructor
  · rintro ⟨x, h, e⟩; exact ⟨x, h.1, e, h.2⟩
  · rintro ⟨x, h, e, n⟩; exact ⟨x, ⟨h, n⟩, e⟩

theorem dueL_ids {E : Env} {is : List Inst} {id : Nat} (h : id ∈ dueL E is) : id ∈ idsL is := by
  obtain ⟨x, hx, rfl, _⟩ := mem_dueL.1 h; exact titlesL_ids is x hx

theorem dueL_sub (E : Env) (is : List Inst) : (dueL E is).Sublist (idsL is) :=
  ((List.filter_sublist).map _).trans (titlesL_sub is)

/-- A step of the traversal is a run of one block effect that had to run. `q` is what it collects: a part of the
    title elements that have to run then, those that the run instantiated last. -/
structure Stp (E : Env) (T : List Inst) (D : Dom) (T' : List Inst) (D' : Dom) (q : List Nat) : Prop where
  run : ∃ b sel body deps cs, dirtyD E deps = true ∧
    Repl (.mk (.block b sel body deps) cs) (.mk (.block b sel body (selDeps E sel)) (runBlock E b sel body cs D).1) T T' ∧
    D' = (runBlock E b sel body cs D).2 ∧
    ∃ q0, q = q0 ++ (dueL E (runBlock E b sel body cs D).1).filter (fun id => D.next ≤ id) ∧ ∀ id ∈ q0, id ∈ dueL E T
  sub : q.Sublist (dueL E T')

mutual
theorem stepN_spec (E : Env) : ∀ (i : Inst) (D : Dom),
    (∀ r, stepN E i D = some r → Stp E [i] D [r.1] r.2.1 r.2.2) ∧ (stepN E i D = none → stale E i = 0)
  | .mk k cs, D => by
    have ih := stepL_spec E cs D
    have down : (∀ r, ((stepL E cs D).map fun r => (Inst.mk k r.1, r.2)) = some r → Stp E [.mk k cs] D [r.1] r.2.1 r.2.2) := by
      intro r hr
      simp only [Option.map_eq_some_iff] at hr
      obtain ⟨⟨T', D', q⟩, h, rfl⟩ := hr
      obtain ⟨⟨b, sel, body, deps, cs0, hd, hR, hD, q0, hq, hq0⟩, hs⟩ := ih.1 _ h
      have e : ∀ cs, (dueL E cs).Sublist (dueL E [.mk k cs]) := fun cs => by
        refine List.Sublist.map _ (List.Sublist.filter _ ?_)
        cases k <;> simp [titlesL, titles]
      exact ⟨⟨b, sel, body, deps, cs0, hd, .down k [] hR, hD, q0, hq, fun id hid => (e cs).subset (hq0 id hid)⟩, hs.trans (e T')⟩
    unfold stepN
    cases k with
    | block b sel body deps =>
      simp only
      split
      · rename_i hd
        refine ⟨fun r hr => ?_, fun h => nomatch h⟩
        cases hr
        refine ⟨⟨b, sel, body, deps, cs, hd, .here [], rfl, [], rfl, by simp⟩, ?_⟩
        have : dueL E [Inst.mk (.block b sel body (selDeps E sel)) (runBlock E b sel body cs D).1] =
          dueL E (runBlock E b sel body cs D).1 := by simp [dueL, titlesL, titles]
        rw [this]; exact List.filter_sublist
      · rename_i hd
        refine ⟨down, fun h => ?_⟩
        have := ih.2 (by simpa using h)
        simp [stale, Kind.stale, hd, this]
    | _ => exact ⟨down, fun h => by have := ih.2 (by simpa using h); simp [stale, Kind.stale, this]⟩
theorem stepL_spec (E : Env) : ∀ (is : List Inst) (D : Dom),
    (∀ r, stepL E is D = some r → Stp E is D r.1 r.2.1 r.2.2) ∧ (stepL E is D = none → staleL E is = 0)
  | [], D => ⟨fun r h => (nomatch h), fun _ => rfl⟩
  | c :: cs, D => by
    have ih := stepN_spec E c D
    have jh := stepL_spec E cs D
    unfold stepL
    cases h : stepN E c D with
    | some r =>
      refine ⟨fun r' hr => ?_, fun h => nomatch h⟩
      cases hr
      obtain ⟨⟨b, sel, body, deps, cs0, hd, hR, hD, q0, hq, hq0⟩, hs⟩ := ih.1 r h
      have hR'' : ∀ {x x' : Inst} {l l' : List Inst}, Repl x x' l l' → ∀ d d', l = [d] → l' = [d'] →
          Repl x x' (d :: cs) (d' :: cs) := by
        intro x x' l l' hR d d' e e'
        cases hR with
        | here => cases e; cases e'; exact .here cs
        | there _ h => cases e; cases h
        | down k _ h => cases e; cases e'; exact .down k cs h
      have hR' : ∀ {x x' : Inst}, Repl x x' [c] [r.1] → Repl x x' (c :: cs) (r.1 :: cs) := fun h => hR'' h _ _ rfl rfl
      refine ⟨⟨b, sel, body, deps, cs0, hd, hR' hR, hD, q0, hq, fun id hid => ?_⟩, ?_⟩
      · rw [show c :: cs = [c] ++ cs from rfl, dueL_append]; exact List.mem_append.2 (.inl (hq0 id hid))
      · rw [show r.1 :: cs = [r.1] ++ cs from rfl, dueL_append]; exact hs.trans (List.sublist_append_left _ _)
    | none =>
      refine ⟨fun r' hr => ?_, fun h' => ?_⟩
      · simp only [Option.map_eq_some_iff] at hr
        obtain ⟨⟨T', D', q⟩, h', rfl⟩ := hr
        obtain ⟨⟨b, sel, body, deps, cs0, hd, hR, hD, q0, hq, hq0⟩, hs⟩ := jh.1 _ h'
        refine ⟨⟨b, sel, body, deps, cs0, hd, .there c hR, hD, dueL E [c] ++ q0, by rw [hq, List.append_assoc], fun id hid => ?_⟩, ?_⟩
        · rw [show c :: cs = [c] ++ cs from rfl, dueL_append]
          exact List.mem_append.2 ((List.mem_append.1 hid).imp_right (hq0 id))
        · rw [show c :: T' = [c] ++ T' from rfl, dueL_append]; exact (List.Sublist.refl _).append hs
      · have h1 := ih.2 h
        have h2 := jh.2 (by simpa using h')
        simp [staleL, h1, h2]
end

mutual
/-- The numbers in the component instances of an instance: `(c, n)` says that `n` is in the component instance `c`, at any depth. -/
def owned : Inst → List (Nat × Nat)
  | .mk k cs => (match k with
    | .comp c => (idsL cs).map fun n => (c, n)
    | _ => []) ++ ownedL cs
/-- `owned` for a list. -/
def ownedL : List Inst → List (Nat × Nat)
  | [] => []
  | c :: cs => owned c ++ ownedL cs
end

mutual
theorem owned_ids : ∀ (i : Inst) (o : Nat × Nat), o ∈ owned i → o.1 ∈ ids i ∧ o.2 ∈ ids i
  | .mk k cs, o, h => by
    have ih := ownedL_ids cs o
    simp only [owned, List.mem_append] at h
    rcases h with h | h
    · cases k <;> simp only [List.mem_map, List.not_mem_nil] at h
      obtain ⟨n, hn, rfl⟩ := h
      simp [ids, Kind.ids, hn]
    · have := ih h; simp [ids, this]
theorem ownedL_ids : ∀ (is : List Inst) (o : Nat × Nat), o ∈ ownedL is → o.1 ∈ idsL is ∧ o.2 ∈ idsL is
  | [], o, h => by simp [ownedL] at h
  | c :: cs, o, h => by
    simp only [ownedL, idsL, List.mem_append] at h ⊢
    rcases h with h | h
    · have := owned_ids c o h; exact ⟨.inl this.1, .inl this.2⟩
    · have := ownedL_ids cs o h; exact ⟨.inr this.1, .inr this.2⟩
end

theorem mem_ownedL {is : List Inst} {o : Nat × Nat} : o ∈ ownedL is ↔ ∃ i ∈ is, o ∈ owned i := by
  induction is with
  | nil => simp [ownedL]
  | cons c cs ih => simp [ownedL, ih]

/-- A number that stays in the tree stays in its component instances. -/
theorem Repl.owned {x x' : Inst} {T T' : List Inst} (h : Repl x x' T T') (hn : (idsL T).Nodup) {o : Nat × Nat}
    (hx : o ∈ owned x → o.2 ∈ ids x' → o ∈ owned x') (ho : o ∈ ownedL T) (hi : o.2 ∈ idsL T') : o ∈ ownedL T' := by
  induction h with
  | here r =>
    simp only [idsL, List.nodup_append] at hn
    simp only [ownedL, idsL, List.mem_append] at ho hi ⊢
    rcases ho with ho | ho
    · exact .inl (hx ho (hi.resolve_right fun m => hn.2.2 _ (owned_ids x o ho).2 _ m rfl))
    · exact .inr ho
  | there y h ih =>
    simp only [idsL, List.nodup_append] at hn
    simp only [ownedL, idsL, List.mem_append] at ho hi ⊢
    rcases ho with ho | ho
    · exact .inl ho
    · exact .inr (ih hn.2.1 ho (hi.resolve_left fun m => hn.2.2 _ m _ (ownedL_ids _ o ho).2 rfl))
  | @down k cs cs' r h ih =>
    simp only [idsL, ids, List.nodup_append, List.mem_append] at hn
    simp only [ownedL, Pkg16SpecialElements06.owned, idsL, ids, List.mem_append] at ho hi ⊢
    have cut : o.2 ∈ idsL cs → o.2 ∈ idsL cs' := by
      intro m
      rcases hi with (hi | hi) | hi
      · exact absurd rfl (hn.1.2.2 _ hi _ m)
      · exact hi
      · exact absurd rfl (hn.2.2 _ (.inr m) _ hi)
    rcases ho with (ho | ho) | ho
    · refine .inl (.inl ?_)
      cases k <;> simp only [List.mem_map, List.not_mem_nil] at ho ⊢
      obtain ⟨n, hn, rfl⟩ := ho
      exact ⟨n, cut hn, rfl⟩
    · exact .inl (.inr (ih hn.1.2.1 ho (cut (ownedL_ids _ o ho).2)))
    · exact .inr ho

/-- What is known of a step in a page that satisfies the invariant. -/
structure Stq (E : Env) (T : List Inst) (D : Dom) (T' : List Inst) (D' : Dom) (q : List Nat) : Prop where
  inv : Inv T' D'
  next : D.next ≤ D'.next
  stale : staleL E T' < staleL E T
  tits : ∀ x ∈ titlesL T', x ∈ titlesL T ∨ (x.2.2 = none ∧ D.next ≤ x.1)
  nd : q.Nodup
  due : ∀ id ∈ q, id ∈ dueL E T'
  old : ∀ id ∈ q, id ∈ dueL E T ∨ D.next ≤ id
  new : (q.filter fun id => D.next ≤ id).Pairwise (· < ·)
  all : ∀ x ∈ titlesL T', D.next ≤ x.1 → x.1 ∈ q
  hist : (∃ new, D'.hist 0 = D.hist 0 ++ new ∧ ∀ s ∈ new, ∃ a, s = Slot.seg a) ∧ D'.hist 1 = D.hist 1
  ids : ∀ n ∈ idsL T', n ∈ idsL T ∨ D.next ≤ n
  own : ∀ o ∈ ownedL T, o.2 ∈ idsL T' → o ∈ ownedL T'

theorem stq {E : Env} {T T' : List Inst} {D D' : Dom} {q : List Nat} (i : Inv T D) (h : Stp E T D T' D' q) : Stq E T D T' D' q := by
  obtain ⟨⟨b, sel, body, deps, cs, hd, hR, rfl, q0, hq, hq0⟩, hs⟩ := h
  have i' := inv_block i hR
  have o := hR.old i
  obtain ⟨news, p⟩ := runBlock_spec E sel body i.ok o
  have tits : ∀ x ∈ titlesL T', (x ∈ titlesL T ∨ (x.2.2 = none ∧ D.next ≤ x.1)) ∧
      (D.next ≤ x.1 → x ∈ titlesL (runBlock E b sel body cs D).1) := by
    intro x hx
    obtain ⟨A, B, h1, h2⟩ := hR.titles_eq
    have old : x ∈ titlesL T → (x ∈ titlesL T ∨ (x.2.2 = none ∧ D.next ≤ x.1)) ∧
        (D.next ≤ x.1 → x ∈ titlesL (runBlock E b sel body cs D).1) := fun h =>
      ⟨.inl h, fun hl => by have := (i.lt _ (titlesL_ids T x h)).2; omega⟩
    rw [h2] at hx
    simp only [titles, List.mem_append] at hx
    rcases hx with hx | hx | hx
    · exact old (by rw [h1]; simp [hx])
    · refine ⟨?_, fun _ => hx⟩
      obtain ⟨c, hc, hx⟩ := mem_titlesL.1 hx
      rcases p.ids_mem hc with ⟨hc, _⟩ | hc
      · exact .inl (by rw [h1]; simp only [titles, List.mem_append]; exact .inr (.inl (mem_titlesL.2 ⟨c, hc, hx⟩)))
      · have hx' := mem_titlesL.2 ⟨c, hc, hx⟩
        exact .inr ⟨p.unrun x hx', (p.new _ (titlesL_ids _ _ hx')).1⟩
    · exact old (by rw [h1]; simp [hx])
  refine ⟨i', p.next, ?_, fun x hx => (tits x hx).1, ?_, fun id h => hs.subset h, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · have h1 := hR.stale_eq E
    have h2 : staleL E (runBlock E b sel body cs D).1 ≤ staleL E cs := by
      rw [staleL_perm E p.perm, staleL_append, p.clean, staleL_perm E (keep_perm o.keys (keysOf_nodup E sel))]
      exact staleL_filter E _ cs
    simp only [Pkg16SpecialElements06.stale, Kind.stale, selDeps, stamp_clean, hd, ite_true, Bool.false_eq_true, ite_false] at h1
    omega
  · exact (i'.nd.sublist (dueL_sub E T')).sublist hs
  · intro id hid
    rw [hq, List.mem_append] at hid
    rcases hid with hid | hid
    · exact .inl (hq0 id hid)
    · simp only [List.mem_filter, decide_eq_true_eq] at hid; exact .inr hid.2
  · have h0 : q0.filter (fun id => D.next ≤ id) = [] := by
      rw [List.filter_eq_nil_iff]
      intro id hid
      have := (i.lt id (dueL_ids (hq0 id hid))).2
      simp; omega
    have h1 : ((dueL E (runBlock E b sel body cs D).1).filter fun id => D.next ≤ id).Sublist (idsL news) := by
      have e : (dueL E (runBlock E b sel body cs D).1).filter (fun id => D.next ≤ id) =
          (((titlesL (runBlock E b sel body cs D).1).filter fun x => D.next ≤ x.1).filter fun x => needsRun E x.2.1 x.2.2).map (·.1) := by
        simp only [dueL, List.filter_map, List.filter_filter]
        congr 1
        exact List.filter_congr fun x _ => by simp [Bool.and_comm]
      have p5 : (titlesL (runBlock E b sel body cs D).1).filter (fun x => D.next ≤ x.1) = titlesL news := p.tits
      rw [e, p5]; exact (List.filter_sublist.map _).trans (titlesL_sub news)
    rw [hq, List.filter_append, h0, List.nil_append, List.filter_filter]
    exact p.incr.sublist (by simpa using h1)
  · intro x hx hl
    have ht := tits x hx
    have hr : x.2.2 = none := by
      rcases ht.1 with h | h
      · have := (i.lt _ (titlesL_ids T x h)).2; omega
      · exact h.1
    rw [hq]
    refine List.mem_append.2 (.inr (List.mem_filter.2 ⟨mem_dueL.2 ⟨x, ht.2 hl, rfl, by rw [hr]; rfl⟩, by simpa using hl⟩))
  · refine ⟨⟨segSlots news, by rw [p.hist, ite_eq_left rfl]; rfl,
      fun s hs => by obtain ⟨a, _, e, _⟩ := mem_segSlots.1 hs; exact ⟨a, e⟩⟩, ?_⟩
    rw [p.hist, ite_eq_right (by decide), List.append_nil]; rfl
  · intro n hn
    obtain ⟨A, B, h1, h2⟩ := hR.ids_eq
    rw [h2] at hn
    simp only [Pkg16SpecialElements06.ids, List.mem_append] at hn
    rcases hn with hn | (hn | hn) | hn
    · exact .inl (by rw [h1]; simp [hn])
    · exact .inl (hR.sub (by simp only [Pkg16SpecialElements06.ids, List.mem_append]; exact .inl hn))
    · obtain ⟨c, hc, hn⟩ := mem_idsL'.1 hn
      rcases p.ids_mem hc with ⟨hc, _⟩ | hc
      · exact .inl (hR.sub (by simp [Pkg16SpecialElements06.ids, mem_idsL hc hn]))
      · exact .inr (p.new n (mem_idsL hc hn)).1
    · exact .inl (by rw [h1]; simp [hn])
  · intro w hw hm
    refine hR.owned i.nd (fun h1 h2 => ?_) hw hm
    simp only [owned, List.nil_append] at h1 ⊢
    obtain ⟨c, hc, h1⟩ := mem_ownedL.1 h1
    have hwc := (owned_ids c w h1).2
    simp only [Pkg16SpecialElements06.ids, Kind.ids, List.singleton_append, List.mem_cons] at h2
    rcases h2 with h2 | h2
    · exact absurd (h2 ▸ mem_idsL hc hwc) o.out
    · obtain ⟨d, hd, h2⟩ := mem_idsL'.1 h2
      rcases p.ids_mem hd with ⟨hd', _⟩ | hd'
      · exact mem_ownedL.2 ⟨d, hd, same_inst o.nd hc hd' hwc h2 ▸ h1⟩
      · have h3 := (p.new _ (mem_idsL hd' h2)).1
        have h4 := o.lt _ (mem_idsL hc hwc)
        have : D.next ≤ w.2 := h3
        omega

/-! ## The traversal -/

theorem mem_collect {q xs : List Nat} {id : Nat} : id ∈ collect q xs ↔ id ∈ q ∨ id ∈ xs := by
  simp only [collect, List.mem_append, List.mem_filter, Bool.not_eq_true', decide_eq_false_iff_not]
  constructor
  · rintro (h | h)
    · exact .inl h
    · exact .inr h.1
  · intro h
    by_cases hq : id ∈ q
    · exact .inl hq
    · exact .inr ⟨h.resolve_left hq, hq⟩

theorem nodup_collect {q xs : List Nat} (hq : q.Nodup) (hx : xs.Nodup) : (collect q xs).Nodup := by
  rw [collect, List.nodup_append]
  refine ⟨hq, hx.filter _, fun x h y hy e => ?_⟩
  subst e; simp at hy; exact hy.2 h

theorem due_of {E : Env} {T : List Inst} (hn : (idsL T).Nodup) {id : Nat} (h : id ∈ dueL E T) :
    ∀ x ∈ titlesL T, x.1 = id → needsRun E x.2.1 x.2.2 = true := by
  intro x hx e
  obtain ⟨y, hy, e', hr⟩ := mem_dueL.1 h
  rw [title_unique hn hx hy (e.trans e'.symm)]; exact hr

/-- The state of a traversal that started with the page `(T0, D0)`. It has collected `q`: title elements that have to run if they
    are still there, once each; all those that it instantiated, and these in the order of their instantiation. -/
structure Trav (E : Env) (T0 : List Inst) (D0 : Dom) (T : List Inst) (D : Dom) (q : List Nat) : Prop where
  inv : Inv T D
  below : ∀ n ∈ idsL T0, n < D0.next
  next : D0.next ≤ D.next
  tits : ∀ x ∈ titlesL T, x ∈ titlesL T0 ∨ (x.2.2 = none ∧ D0.next ≤ x.1)
  nd : q.Nodup
  due : ∀ id ∈ q, id < D.next ∧ ∀ x ∈ titlesL T, x.1 = id → needsRun E x.2.1 x.2.2 = true
  got : ∀ x ∈ titlesL T, D0.next ≤ x.1 → x.1 ∈ q
  new : (q.filter fun id => D0.next ≤ id).Pairwise (· < ·)
  hist : (∃ new, D.hist 0 = D0.hist 0 ++ new ∧ ∀ s ∈ new, ∃ a, s = Slot.seg a) ∧ D.hist 1 = D0.hist 1
  ids : ∀ n ∈ idsL T, n ∈ idsL T0 ∨ D0.next ≤ n
  own : ∀ o ∈ ownedL T0, o.2 ∈ idsL T → o ∈ ownedL T

theorem Trav.start {E : Env} {T : List Inst} {D : Dom} (i : Inv T D) : Trav E T D T D [] where
  inv := i
  below n hn := (i.lt n hn).2
  next := Nat.le_refl _
  tits _ h := .inl h
  nd := .nil
  due := by simp
  got x hx h := by have := (i.lt _ (titlesL_ids T x hx)).2; omega
  new := .nil
  hist := ⟨⟨[], by simp, by simp⟩, rfl⟩
  ids _ h := .inl h
  own _ h _ := h

theorem Trav.step {E : Env} {T0 T T' : List Inst} {D0 D D' : Dom} {q r : List Nat} (t : Trav E T0 D0 T D q)
    (s : Stq E T D T' D' r) : Trav E T0 D0 T' D' (collect q r) := by
  have hy : ∀ y ∈ r, y ∉ q → D0.next ≤ y → D.next ≤ y := by
    intro y hy hq hl
    refine (s.old y hy).resolve_left fun h => hq ?_
    obtain ⟨x, hx, rfl, _⟩ := mem_dueL.1 h
    exact t.got x hx hl
  have hT : ∀ n ∈ idsL T, n < D.next := fun n hn => (t.inv.lt n hn).2
  refine ⟨s.inv, t.below, Nat.le_trans t.next s.next, ?_, nodup_collect t.nd s.nd, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro x hx
    rcases s.tits x hx with h | h
    · exact t.tits x h
    · exact .inr ⟨h.1, Nat.le_trans t.next h.2⟩
  · intro id hid
    rcases mem_collect.1 hid with h | h
    · have h1 := t.due id h
      refine ⟨Nat.lt_of_lt_of_le h1.1 s.next, fun x hx e => ?_⟩
      rcases s.tits x hx with h2 | h2
      · exact h1.2 x h2 e
      · have := h1.1; omega
    · exact ⟨(s.inv.lt id (dueL_ids (s.due id h))).2, due_of s.inv.nd (s.due id h)⟩
  · intro x hx hl
    rw [mem_collect]
    by_cases h : D.next ≤ x.1
    · exact .inr (s.all x hx h)
    · rcases s.tits x hx with h2 | h2
      · exact .inl (t.got x h2 hl)
      · exact absurd h2.2 h
  · rw [collect, List.filter_append, List.pairwise_append]
    refine ⟨t.new, ?_, ?_⟩
    · refine s.new.sublist ?_
      rw [List.filter_filter]
      have : r.filter (fun a => decide (D0.next ≤ a) && !decide (a ∈ q)) =
          (r.filter fun a => D.next ≤ a).filter fun a => decide (D0.next ≤ a) && !decide (a ∈ q) := by
        rw [List.filter_filter]
        refine List.filter_congr fun a ha => ?_
        by_cases h1 : a ∈ q <;> by_cases h2 : D0.next ≤ a <;> simp [h1, h2]
        exact hy a ha h1 h2
      rw [this]; exact List.filter_sublist
    · intro x hx y hy'
      simp only [List.mem_filter, decide_eq_true_eq, Bool.not_eq_true', decide_eq_false_iff_not] at hx hy'
      have := (t.due x hx.1).1
      have := hy y hy'.1.1 hy'.1.2 hy'.2
      omega
  · obtain ⟨⟨a, ha, ha'⟩, h1⟩ := t.hist
    obtain ⟨⟨b, hb, hb'⟩, h2⟩ := s.hist
    exact ⟨⟨a ++ b, by rw [hb, ha, List.append_assoc], fun s hs => (List.mem_append.1 hs).elim (ha' s) (hb' s)⟩, h2.trans h1⟩
  · intro n hn
    rcases s.ids n hn with h | h
    · exact t.ids n h
    · exact .inr (Nat.le_trans t.next h)
  · intro o ho hm
    refine s.own o (t.own o ho ?_) hm
    refine (s.ids _ hm).resolve_right fun h => ?_
    have := t.below _ (ownedL_ids _ o ho).2; have := t.next
    omega


/-- The end of a traversal, which collects what is left. -/
theorem Trav.finish {E : Env} {T0 T : List Inst} {D0 D : Dom} {q : List Nat} (t : Trav E T0 D0 T D q) :
    Trav E T0 D0 T D (collect q (dueL E T)) := by
  refine ⟨t.inv, t.below, t.next, t.tits, nodup_collect t.nd (t.inv.nd.sublist (dueL_sub E T)), ?_, ?_, ?_, t.hist, t.ids, t.own⟩
  · intro id hid
    rcases mem_collect.1 hid with h | h
    · exact t.due id h
    · exact ⟨(t.inv.lt id (dueL_ids h)).2, due_of t.inv.nd h⟩
  · exact fun x hx hl => mem_collect.2 (.inl (t.got x hx hl))
  · have : ((dueL E T).filter fun x => !decide (x ∈ q)).filter (fun id => D0.next ≤ id) = [] := by
      rw [List.filter_eq_nil_iff]
      intro id hid hl
      simp only [List.mem_filter, Bool.not_eq_true', decide_eq_false_iff_not, decide_eq_true_eq] at hid hl
      obtain ⟨x, hx, rfl, _⟩ := mem_dueL.1 hid.1
      exact hid.2 (t.got x hx hl)
    rw [collect, List.filter_append, this, List.append_nil]; exact t.new

/-- The traversal of a flush (sec-traverseeffecttree) ends when no block effect has to run, and it has then collected every title
    element that has to run. -/
theorem loop_spec {E : Env} {T0 : List Inst} {D0 : Dom} : ∀ (n : Nat) {T : List Inst} {D : Dom} {q : List Nat},
    Trav E T0 D0 T D q → staleL E T ≤ n →
      Trav E T0 D0 (loopB E n T D q).1 (loopB E n T D q).2.1 (loopB E n T D q).2.2 ∧
      staleL E (loopB E n T D q).1 = 0 ∧ ∀ id ∈ dueL E (loopB E n T D q).1, id ∈ (loopB E n T D q).2.2
  | 0, _, _, _, t, h => ⟨t.finish, Nat.le_zero.1 h, fun _ hid => mem_collect.2 (.inr hid)⟩
  | n + 1, T, D, q, t, h => by
    have hs := stepL_spec E T D
    unfold loopB
    cases hr : stepL E T D with
    | some r =>
      have s := stq t.inv (hs.1 r hr)
      exact loop_spec n (t.step s) (by have := s.stale; omega)
    | none => exact ⟨t.finish, hs.2 hr, fun _ hid => mem_collect.2 (.inr hid)⟩

theorem Repl.stale_le (E : Env) {x x' : Inst} {T T' : List Inst} (h : Repl x x' T T') : stale E x ≤ staleL E T := by
  induction h with
  | here r => simp only [staleL]; omega
  | there y _ ih => simp only [staleL]; omega
  | down k r _ ih => simp only [staleL, stale]; omega

theorem step_none {E : Env} {T : List Inst} (D : Dom) (h : staleL E T = 0) : stepL E T D = none := by
  cases hr : stepL E T D with
  | none => rfl
  | some r =>
    obtain ⟨⟨b, sel, body, deps, cs, hd, hR, _⟩, _⟩ := (stepL_spec E T D).1 r hr
    have := hR.stale_le E
    simp only [stale, Kind.stale, hd, ite_true] at this; omega

theorem step_append {E : Env} {X : List Inst} (hX : staleL E X = 0) (D : Dom) : ∀ A : List Inst,
    stepL E (A ++ X) D = (stepL E A D).map fun r => (r.1 ++ X, r.2)
  | [] => by simp [step_none D hX, stepL]
  | c :: A => by
    simp only [List.cons_append, stepL, step_append hX D A]
    cases stepN E c D with
    | some r => rfl
    | none => cases stepL E A D <;> rfl

/-- Instances at the end of the page with nothing to run in their blocks are as before after a traversal, which
    collects their title elements last. -/
theorem loop_append {E : Env} {X : List Inst} (hX : staleL E X = 0) : ∀ (n : Nat) (A : List Inst) (D : Dom) (q : List Nat),
    Inv (A ++ X) D → (∀ id ∈ q, id ∉ idsL X) → ∃ A1 D1 q1, loopB E n (A ++ X) D q = (A1 ++ X, D1, q1 ++ dueL E X) ∧
      ∀ id ∈ q1, id ∉ idsL X := by
  have fin : ∀ (A : List Inst) (D : Dom) (q : List Nat), Inv (A ++ X) D → (∀ id ∈ q, id ∉ idsL X) →
      ∃ q1, collect q (dueL E (A ++ X)) = q1 ++ dueL E X ∧ ∀ id ∈ q1, id ∉ idsL X := by
    intro A D q i hq
    have hn := i.nd
    rw [idsL_append, List.nodup_append] at hn
    refine ⟨collect q (dueL E A), ?_, fun id hid => ?_⟩
    · have : (dueL E X).filter (fun x => !decide (x ∈ q)) = dueL E X := by
        rw [List.filter_eq_self]; intro id hid; simp; exact fun h => hq id h (dueL_ids hid)
      simp only [collect, dueL_append, List.filter_append, this, List.append_assoc]
    · rcases mem_collect.1 hid with h | h
      · exact hq id h
      · exact fun m => hn.2.2 id (dueL_ids h) id m rfl
  intro n
  induction n with
  | zero =>
    intro A D q i hq
    obtain ⟨q1, h1, h2⟩ := fin A D q i hq
    exact ⟨A, D, q1, by simp [loopB, h1], h2⟩
  | succ n ih =>
    intro A D q i hq
    unfold loopB
    rw [step_append hX]
    cases hr : stepL E A D with
    | none =>
      obtain ⟨q1, h1, h2⟩ := fin A D q i hq
      exact ⟨A, D, q1, by simp [h1], h2⟩
    | some r =>
      have s := stq i ((stepL_spec E (A ++ X) D).1 (r.1 ++ X, r.2) (by rw [step_append hX, hr]; rfl))
      have hq' : ∀ id ∈ r.2.2, id ∉ idsL X := by
        have hsub := ((stepL_spec E A D).1 r hr).sub
        have hn := s.inv.nd
        rw [idsL_append, List.nodup_append] at hn
        exact fun id hid m => hn.2.2 id (dueL_ids (hsub.subset hid)) id m rfl
      exact ih r.1 r.2.1 (collect q r.2.2) s.inv fun id hid => (mem_collect.1 hid).elim (hq id) (hq' id)

end SvelteRender.Pkg16SpecialElements06
