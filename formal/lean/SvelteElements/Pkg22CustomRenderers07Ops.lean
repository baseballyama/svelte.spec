/-
  Annex D.12 (SvelteElements), package "22-custom-renderers-07": what the operations of the machine do to the
  stores: creation before an anchor, the two sides of a new crossing, moves of nodes, and the destruction of an
  instance (`kill_step`), with the state in which each crossing ends (`fin_ok`).
-/
import SvelteElements.Pkg22CustomRenderers07Step

namespace SvelteElements.Pkg22CustomRenderers07

open SvelteElements
open SvelteElements.Pkg22CustomRenderers06 (insBefore_at insBefore_none eraseN_at insert_at insert_end detach_at)

set_option autoImplicit false

variable {E : Type}

/-- The record with another parent. -/
def withParent (o : Option Nat) (x : Option (Rec Nat Unit)) : Option (Rec Nat Unit) := x.map fun y => { y with parent := o }

theorem on_at (w : World) (r : Rd) (f : S → S) (q : Rd) (n : Nat) :
    (w.on r f).st q n = if q = r then f (w.st r) n else w.st q n := by
  rw [on_st]; by_cases h : q = r <;> simp [h]

theorem parent_eq {w : World} {r : Rd} {a p : Nat} (h : ∃ K L, w.st r a = some ⟨K, L, some p⟩) : w.parent r a = p := by
  obtain ⟨K, L, e⟩ := h
  simp [World.parent, e]

/-! ## One node -/

theorem new_at (w : World) (r : Rd) (k : NewKind) (q : Rd) (n : Nat) :
    (w.new r k).st q n = if q = r ∧ n = w.next then some ⟨k.kind, [], none⟩ else w.st q n := by
  show (w.on r (·.alloc w.next k.kind)).st q n = _
  rw [on_at]
  by_cases h : q = r
  · subst h; by_cases h : n = w.next <;> simp [Store.alloc, h]
  · simp [h]

/-- `insert` of a node without parent before `a`. -/
theorem bef_at {w : World} {r : Rd} {p a c : Nat} {pre post : List Nat} {K Kc : Kind Unit} {Lc : List Nat} {o : Option Nat}
    (hc : w.st r c = some ⟨Kc, Lc, none⟩) (hp : w.st r p = some ⟨K, pre ++ a :: post, o⟩)
    (ha : ∃ K L, w.st r a = some ⟨K, L, some p⟩) (hcp : c ≠ p) (hpre : a ∉ pre) (q : Rd) (n : Nat) :
    (w.bef r a c).st q n = if q = r ∧ n = c then some ⟨Kc, Lc, some p⟩
      else if q = r ∧ n = p then some ⟨K, pre ++ c :: a :: post, o⟩ else w.st q n := by
  unfold World.bef
  rw [on_at, parent_eq ha]
  by_cases h : q = r
  · subst h; simp only [ite_true, true_and]; exact insert_at hc hp hcp hpre n
  · simp [h]

/-- `insert` of a node without parent at the end of `p`. -/
theorem app_at {w : World} {r : Rd} {p c : Nat} {L : List Nat} {K Kc : Kind Unit} {Lc : List Nat} {o : Option Nat}
    (hc : w.st r c = some ⟨Kc, Lc, none⟩) (hp : w.st r p = some ⟨K, L, o⟩) (hcp : c ≠ p) (q : Rd) (n : Nat) :
    (w.app r p c).st q n = if q = r ∧ n = c then some ⟨Kc, Lc, some p⟩
      else if q = r ∧ n = p then some ⟨K, L ++ [c], o⟩ else w.st q n := by
  unfold World.app
  rw [on_at]
  by_cases h : q = r
  · subst h; simp only [ite_true, true_and]; exact insert_end hc hp hcp n
  · simp [h]

/-- `remove` of a child of `p`. -/
theorem rem_at {w : World} {r : Rd} {p c : Nat} {A B : List Nat} {K Kc : Kind Unit} {Lc : List Nat} {o : Option Nat}
    (hc : w.st r c = some ⟨Kc, Lc, some p⟩) (hp : w.st r p = some ⟨K, A ++ c :: B, o⟩) (hcp : c ≠ p) (hA : c ∉ A)
    (q : Rd) (n : Nat) :
    (w.on r (·.remove c)).st q n = if q = r ∧ n = c then some ⟨Kc, Lc, none⟩
      else if q = r ∧ n = p then some ⟨K, A ++ B, o⟩ else w.st q n := by
  rw [on_at]
  by_cases h : q = r
  · subst h; simp only [ite_true, true_and]; exact detach_at hc hp hcp hA n
  · simp [h]

theorem detach_twice {st : S} {c : Nat} {K : Kind Unit} {L : List Nat} (h : st.detach c c = some ⟨K, L, none⟩) :
    (st.detach c).detach c = st.detach c := by
  generalize st.detach c = t at h
  unfold Store.detach
  rw [h]

/-- `insert` first removes the node from where it is. -/
theorem insert_detach {st : S} {p c : Nat} {a : Option Nat} {K : Kind Unit} {L : List Nat}
    (h : st.detach c c = some ⟨K, L, none⟩) : st.insert p c a = (st.detach c).insert p c a := by
  show ((st.detach c).upd p _).upd c _ = (((st.detach c).detach c).upd p _).upd c _
  rw [detach_twice h]

/-- `insert` of a child of `f` into another parent `p`, before `a` or at the end. -/
theorem move_at {st : S} {p f c : Nat} {a : Option Nat} {A B pre post : List Nat} {K Kc Kf : Kind Unit} {Lc : List Nat} {o of : Option Nat}
    (hc : st c = some ⟨Kc, Lc, some f⟩) (hf : st f = some ⟨Kf, A ++ c :: B, of⟩) (hp : st p = some ⟨K, pre ++ post, o⟩)
    (hcp : c ≠ p) (hcf : c ≠ f) (hfp : f ≠ p) (hA : c ∉ A)
    (ha : (a = none ∧ post = []) ∨ ∃ b post', a = some b ∧ post = b :: post' ∧ b ∉ pre) (n : Nat) :
    st.insert p c a n = if n = c then some ⟨Kc, Lc, some p⟩ else if n = p then some ⟨K, pre ++ c :: post, o⟩
      else if n = f then some ⟨Kf, A ++ B, of⟩ else st n := by
  have hd := detach_at hc hf hcf hA
  have h2 : (st.detach c) c = some ⟨Kc, Lc, none⟩ := by rw [hd]; simp
  have h3 : (st.detach c) p = some ⟨K, pre ++ post, o⟩ := by rw [hd]; simp [Ne.symm hcp, Ne.symm hfp, hp]
  rw [insert_detach h2]
  have e : (st.detach c).insert p c a n = if n = c then some ⟨Kc, Lc, some p⟩ else if n = p then some ⟨K, pre ++ c :: post, o⟩
      else st.detach c n := by
    rcases ha with ⟨rfl, rfl⟩ | ⟨b, post', rfl, rfl, hb⟩
    · rw [insert_end h2 h3 hcp]; simp
    · exact insert_at h2 h3 hcp hb n
  rw [e]
  by_cases e1 : n = c
  · simp [e1]
  · by_cases e2 : n = p
    · simp [e2]
    · by_cases e3 : n = f
      · subst e3; simp [e1, e2, hd]
      · simp [e1, e2, e3, hd]

/-- `insert` of a child of `p` before another child of `p` that comes later. -/
theorem shift_at {st : S} {p c a : Nat} {A B C : List Nat} {K Kc : Kind Unit} {Lc : List Nat} {o : Option Nat}
    (hc : st c = some ⟨Kc, Lc, some p⟩) (hp : st p = some ⟨K, A ++ c :: (B ++ a :: C), o⟩) (hcp : c ≠ p) (hA : c ∉ A)
    (ha : a ∉ A ++ B) (n : Nat) :
    st.insert p c (some a) n = if n = p then some ⟨K, A ++ (B ++ c :: a :: C), o⟩ else st n := by
  have hd := detach_at hc hp hcp hA
  have h2 : (st.detach c) c = some ⟨Kc, Lc, none⟩ := by rw [hd]; simp
  have h3 : (st.detach c) p = some ⟨K, (A ++ B) ++ a :: C, o⟩ := by rw [hd]; simp [Ne.symm hcp]
  rw [insert_detach h2, insert_at h2 h3 hcp ha]
  by_cases e1 : n = c
  · subst e1; simp [hcp, hc]
  · by_cases e2 : n = p
    · subst e2; simp [e1]
    · simp [e1, e2, hd]

/-! ## Several nodes -/

/-- `n` nodes of `X` are children of `p` in the store. -/
def Kids (st : S) (p : Nat) (X : List Nat) : Prop := ∀ x ∈ X, ∃ K L, st x = some ⟨K, L, some p⟩

theorem drop_ok (r : Rd) (p : Nat) (A B : List Nat) (K : Kind Unit) (o : Option Nat) : ∀ (X : List Nat) (w : World),
    w.st r p = some ⟨K, A ++ (X ++ B), o⟩ → Kids (w.st r) p X → p ∉ X → (∀ x ∈ X, x ∉ A) → X.Nodup →
    (w.drop r X).next = w.next ∧ (w.drop r X).log = w.log ∧ (w.drop r X).calls = w.calls ∧
      (w.drop r X).st r p = some ⟨K, A ++ B, o⟩ ∧ (∀ x ∈ X, (w.drop r X).st r x = withParent none (w.st r x)) ∧
      ∀ q n, ¬(q = r ∧ (n = p ∨ n ∈ X)) → (w.drop r X).st q n = w.st q n
  | [], w, hp, _, _, _, _ => ⟨rfl, rfl, rfl, by show w.st r p = _; simpa using hp, by simp, fun _ _ _ => rfl⟩
  | x :: X, w, hp, hk, hpX, hA, hn => by
    simp only [List.mem_cons, not_or] at hpX
    obtain ⟨hn1, hn2⟩ := List.nodup_cons.mp hn
    obtain ⟨Kx, Lx, hx⟩ := hk x (by simp)
    have h := rem_at (B := X ++ B) hx hp (Ne.symm hpX.1) (hA x (by simp))
    obtain ⟨i1, i2, i3, i4, i5, i6⟩ := drop_ok r p A B K o X (w.on r (·.remove x)) (by rw [h]; simp [hpX.1])
      (fun y hy => by
        obtain ⟨Ky, Ly, e⟩ := hk y (by simp [hy])
        have e1 : y ≠ x := fun e => hn1 (e ▸ hy)
        have e2 : y ≠ p := fun e => hpX.2 (e ▸ hy)
        exact ⟨Ky, Ly, by rw [h]; simp [e1, e2, e]⟩)
      hpX.2 (fun y hy => hA y (by simp [hy])) hn2
    refine ⟨i1, i2, i3, i4, fun y hy => ?_, fun q n hq => ?_⟩
    · rcases List.mem_cons.mp hy with rfl | hy
      · refine (i6 r y (by simp [hn1, Ne.symm hpX.1])).trans ?_
        rw [h]; simp [hx, withParent]
      · have e1 : y ≠ x := fun e => hn1 (e ▸ hy)
        have e2 : y ≠ p := fun e => hpX.2 (e ▸ hy)
        refine (i5 y hy).trans ?_
        rw [h]; simp [e1, e2]
    · refine (i6 q n fun e => hq ⟨e.1, e.2.imp_right (List.mem_cons_of_mem _)⟩).trans ?_
      rw [h]
      have e1 : ¬(q = r ∧ n = x) := fun e => hq ⟨e.1, by simp [e.2]⟩
      have e2 : ¬(q = r ∧ n = p) := fun e => hq ⟨e.1, by simp [e.2]⟩
      simp [e1, e2]

/-- Moving the children `X` of `p` before the child `m` of `p`, after `B`: only the children of `p` change. -/
theorem befs_same (r : Rd) (p m : Nat) (A C : List Nat) (K : Kind Unit) (o : Option Nat) : ∀ (X B : List Nat) (w : World),
    w.st r p = some ⟨K, A ++ (X ++ (B ++ m :: C)), o⟩ → Kids (w.st r) p X → (∃ K L, w.st r m = some ⟨K, L, some p⟩) → p ∉ X → p ≠ m →
    (∀ x ∈ X, x ∉ A) → m ∉ A ++ (X ++ B) →
    (w.befs r m X).next = w.next ∧ (w.befs r m X).log = w.log ∧ (w.befs r m X).calls = w.calls ∧
      (w.befs r m X).st r p = some ⟨K, A ++ (B ++ (X ++ m :: C)), o⟩ ∧
      ∀ q n, ¬(q = r ∧ n = p) → (w.befs r m X).st q n = w.st q n
  | [], B, w, hp, _, _, _, _, _, _ => ⟨rfl, rfl, rfl, by show w.st r p = _; simpa using hp, fun _ _ _ => rfl⟩
  | x :: X, B, w, hp, hk, hm, hpX, hpm, hA, hmA => by
    simp only [List.mem_cons, not_or] at hpX
    simp only [List.mem_append, List.mem_cons, not_or] at hmA
    obtain ⟨Kx, Lx, hx⟩ := hk x (by simp)
    have h : ∀ q n, (w.bef r m x).st q n = if q = r ∧ n = p then some ⟨K, A ++ (X ++ ((B ++ [x]) ++ m :: C)), o⟩ else w.st q n := by
      intro q n
      unfold World.bef
      rw [on_at, parent_eq hm]
      by_cases e : q = r
      · subst e
        simp only [ite_true, true_and]
        rw [shift_at (A := A) (B := X ++ B) (C := C) (K := K) (o := o) hx (by rw [hp]; simp) (Ne.symm hpX.1) (hA x (by simp))
          (by simp [hmA])]
        simp
      · simp [e]
    have hk' : ∀ y, y ≠ p → (w.bef r m x).st r y = w.st r y := fun y hy => by rw [h]; simp [hy]
    obtain ⟨i1, i2, i3, i4, i5⟩ := befs_same r p m A C K o X (B ++ [x]) (w.bef r m x) (by rw [h]; simp)
      (fun y hy => by rw [hk' y fun e => hpX.2 (e ▸ hy)]; exact hk y (by simp [hy]))
      (by rw [hk' m (Ne.symm hpm)]; exact hm) hpX.2 hpm (fun y hy => hA y (by simp [hy])) (by simp [hmA])
    refine ⟨i1, i2, i3, by refine i4.trans ?_; simp, fun q n hq => (i5 q n hq).trans ?_⟩
    rw [h]; simp [hq]

/-- Moving all children `X` of `p` between `A` and `B` to the end of `v`. -/
theorem apps_ok (r : Rd) (p v : Nat) (A B : List Nat) (K Kv : Kind Unit) (o ov : Option Nat) (hvp : p ≠ v) :
    ∀ (X Y : List Nat) (w : World), w.st r p = some ⟨K, A ++ (X ++ B), o⟩ → w.st r v = some ⟨Kv, Y, ov⟩ → Kids (w.st r) p X →
    p ∉ X → v ∉ X → (∀ x ∈ X, x ∉ A) → X.Nodup →
    (w.apps r v X).next = w.next ∧ (w.apps r v X).log = w.log ∧ (w.apps r v X).calls = w.calls ∧
      (w.apps r v X).st r p = some ⟨K, A ++ B, o⟩ ∧ (w.apps r v X).st r v = some ⟨Kv, Y ++ X, ov⟩ ∧
      (∀ x ∈ X, (w.apps r v X).st r x = withParent (some v) (w.st r x)) ∧
      ∀ q n, ¬(q = r ∧ (n = p ∨ n = v ∨ n ∈ X)) → (w.apps r v X).st q n = w.st q n
  | [], Y, w, hp, hv, _, _, _, _, _ => ⟨rfl, rfl, rfl, by show w.st r p = _; simpa using hp, by show w.st r v = _; simpa using hv, by simp, fun _ _ _ => rfl⟩
  | x :: X, Y, w, hp, hv, hk, hpX, hvX, hA, hn => by
    simp only [List.mem_cons, not_or] at hpX hvX
    obtain ⟨hn1, hn2⟩ := List.nodup_cons.mp hn
    obtain ⟨Kx, Lx, hx⟩ := hk x (by simp)
    have h : ∀ q n, (w.app r v x).st q n = if q = r ∧ n = x then some ⟨Kx, Lx, some v⟩ else if q = r ∧ n = v then
        some ⟨Kv, Y ++ [x], ov⟩ else if q = r ∧ n = p then some ⟨K, A ++ (X ++ B), o⟩ else w.st q n := by
      intro q n
      unfold World.app
      rw [on_at]
      by_cases e : q = r
      · subst e
        simp only [ite_true, true_and]
        exact move_at (pre := Y) (post := []) (a := none) hx hp (by rw [hv]; simp) (Ne.symm hvX.1) (Ne.symm hpX.1) hvp (hA x (by simp))
          (.inl ⟨rfl, rfl⟩) n
      · simp [e]
    have hk' : ∀ y, y ≠ x → y ≠ v → y ≠ p → (w.app r v x).st r y = w.st r y := fun y h1 h2 h3 => by rw [h]; simp [h1, h2, h3]
    have hy : ∀ y ∈ X, y ≠ x ∧ y ≠ v ∧ y ≠ p := fun y hy =>
      ⟨fun e => hn1 (e ▸ hy), fun e => hvX.2 (e ▸ hy), fun e => hpX.2 (e ▸ hy)⟩
    obtain ⟨i1, i2, i3, i4, i5, i6, i7⟩ := apps_ok r p v A B K Kv o ov hvp X (Y ++ [x]) (w.app r v x)
      (by rw [h]; simp [hpX.1, hvp]) (by rw [h]; simp [hvX.1])
      (fun y hy' => by rw [hk' y (hy y hy').1 (hy y hy').2.1 (hy y hy').2.2]; exact hk y (by simp [hy'])) hpX.2 hvX.2
      (fun y hy => hA y (by simp [hy])) hn2
    refine ⟨i1, i2, i3, i4, by refine i5.trans ?_; simp, fun y hy' => ?_, fun q n hq => ?_⟩
    · rcases List.mem_cons.mp hy' with rfl | hy'
      · refine (i7 r y (by simp [hn1, Ne.symm hpX.1, Ne.symm hvX.1])).trans ?_
        rw [h]; simp [hx, withParent]
      · refine (i6 y hy').trans ?_
        rw [hk' y (hy y hy').1 (hy y hy').2.1 (hy y hy').2.2]
    · refine (i7 q n fun e => hq ⟨e.1, e.2.imp_right fun e => e.imp_right (List.mem_cons_of_mem _)⟩).trans ?_
      rw [h]
      have e1 : ¬(q = r ∧ n = x) := fun e => hq ⟨e.1, by simp [e.2]⟩
      have e2 : ¬(q = r ∧ n = v) := fun e => hq ⟨e.1, by simp [e.2]⟩
      have e3 : ¬(q = r ∧ n = p) := fun e => hq ⟨e.1, by simp [e.2]⟩
      simp [e1, e2, e3]

/-- Moving all children `X` of `v` before the child `m` of `p`. -/
theorem befs_from (r : Rd) (p v m : Nat) (C : List Nat) (K Kv : Kind Unit) (o ov : Option Nat) (hvp : v ≠ p) :
    ∀ (X A : List Nat) (w : World), w.st r p = some ⟨K, A ++ m :: C, o⟩ → w.st r v = some ⟨Kv, X, ov⟩ → Kids (w.st r) v X →
    (∃ K L, w.st r m = some ⟨K, L, some p⟩) → p ∉ X → v ∉ X → m ∉ A ++ X → m ≠ p → m ≠ v → X.Nodup →
    (w.befs r m X).next = w.next ∧ (w.befs r m X).log = w.log ∧ (w.befs r m X).calls = w.calls ∧
      (w.befs r m X).st r p = some ⟨K, A ++ (X ++ m :: C), o⟩ ∧
      (∀ x ∈ X, (w.befs r m X).st r x = withParent (some p) (w.st r x)) ∧
      ∀ q n, ¬(q = r ∧ (n = p ∨ n = v ∨ n ∈ X)) → (w.befs r m X).st q n = w.st q n
  | [], A, w, hp, hv, _, _, _, _, _, _, _, _ => ⟨rfl, rfl, rfl, by show w.st r p = _; simpa using hp, by simp, fun _ _ _ => rfl⟩
  | x :: X, A, w, hp, hv, hk, hm, hpX, hvX, hmX, hmp, hmv, hn => by
    simp only [List.mem_cons, not_or] at hpX hvX
    simp only [List.mem_append, List.mem_cons, not_or] at hmX
    obtain ⟨hn1, hn2⟩ := List.nodup_cons.mp hn
    obtain ⟨Kx, Lx, hx⟩ := hk x (by simp)
    have h : ∀ q n, (w.bef r m x).st q n = if q = r ∧ n = x then some ⟨Kx, Lx, some p⟩ else if q = r ∧ n = p then
        some ⟨K, A ++ x :: m :: C, o⟩ else if q = r ∧ n = v then some ⟨Kv, X, ov⟩ else w.st q n := by
      intro q n
      unfold World.bef
      rw [on_at, parent_eq hm]
      by_cases e : q = r
      · subst e
        simp only [ite_true, true_and]
        exact move_at (A := []) (pre := A) (post := m :: C) (a := some m) hx (by simpa using hv) hp (Ne.symm hpX.1) (Ne.symm hvX.1) hvp
          (by simp) (.inr ⟨m, C, rfl, rfl, hmX.1⟩) n
      · simp [e]
    have hk' : ∀ y, y ≠ x → y ≠ p → y ≠ v → (w.bef r m x).st r y = w.st r y := fun y h1 h2 h3 => by rw [h]; simp [h1, h2, h3]
    have hy : ∀ y ∈ X, y ≠ x ∧ y ≠ p ∧ y ≠ v := fun y hy =>
      ⟨fun e => hn1 (e ▸ hy), fun e => hpX.2 (e ▸ hy), fun e => hvX.2 (e ▸ hy)⟩
    obtain ⟨i1, i2, i3, i4, i5, i6⟩ := befs_from r p v m C K Kv o ov hvp X (A ++ [x]) (w.bef r m x)
      (by rw [h]; simp [hpX.1]) (by rw [h]; simp [hvX.1, hvp])
      (fun y hy' => by rw [hk' y (hy y hy').1 (hy y hy').2.1 (hy y hy').2.2]; exact hk y (by simp [hy']))
      (by rw [hk' m hmX.2.1 hmp hmv]; exact hm) hpX.2 hvX.2 (by simp [hmX]) hmp hmv hn2
    refine ⟨i1, i2, i3, by refine i4.trans ?_; simp, fun y hy' => ?_, fun q n hq => ?_⟩
    · rcases List.mem_cons.mp hy' with rfl | hy'
      · refine (i6 r y (by simp [hn1, Ne.symm hpX.1, Ne.symm hvX.1])).trans ?_
        rw [h]; simp [hx, withParent]
      · refine (i5 y hy').trans ?_
        rw [hk' y (hy y hy').1 (hy y hy').2.1 (hy y hy').2.2]
    · refine (i6 q n fun e => hq ⟨e.1, e.2.imp_right fun e => e.imp_right (List.mem_cons_of_mem _)⟩).trans ?_
      rw [h]
      have e1 : ¬(q = r ∧ n = x) := fun e => hq ⟨e.1, by simp [e.2]⟩
      have e2 : ¬(q = r ∧ n = v) := fun e => hq ⟨e.1, by simp [e.2]⟩
      have e3 : ¬(q = r ∧ n = p) := fun e => hq ⟨e.1, by simp [e.2]⟩
      simp [e1, e2, e3]

/-! ## Teardown -/

/-- What `fin` guarantees: only nodes of the instance that are not at its top change; and the crossings of the
    instance, each once, are what ends, each when it is removed. -/
structure FinOk (cs : List Cr) (D : List Nat) (w : World) (i : Inst E) (w' : World) : Prop where
  frame : ∀ q n, n ∉ ids i ∨ n ∈ tops i → w'.st q n = w.st q n
  next : w'.next = w.next
  log : ∃ es, w'.log = w.log ++ es ∧ opened es = [] ∧ (∀ c, (closed es).count c = (crs i).count c) ∧
    ∀ c st, .gone c st ∈ es → Gone cs D c st

theorem not_both {A B : List Nat} {n : Nat} (h : A.count n + B.count n ≤ 1) (h1 : n ∈ A) : n ∉ B := by
  simp only [mem_iff] at *; omega

/-- The way up from the parent `o` of a removed instance. -/
def OffO (st : Rd → S) (cs : List Cr) (r : Rd) (o : Option Nat) (P : List Nat) : Prop :=
  match o with
  | none => P = []
  | some q => Off st cs r q P

theorem OffO.frame {st st' : Rd → S} {cs : List Cr} {r : Rd} {o : Option Nat} {P : List Nat} (h : OffO st cs r o P)
    (H : ∀ q x, x ∈ P → st' q x = st q x) : OffO st' cs r o P := by
  cases o with
  | none => exact h
  | some q => exact Off.frame h H

/-- A top node of a removed instance is in removed content. -/
theorem off_top {st : Rd → S} {cs : List Cr} {r : Rd} {o : Option Nat} {P : List Nat} {i : Inst E} (hO : OffO st cs r o P)
    (hG : Good st r o i) (hs : Sep i) (hcs : ∀ c ∈ cs, c.box ∈ ids i → c ∈ crs i) {n : Nat} (hn : n ∈ tops i) :
    Off st cs r n (n :: P) := by
  obtain ⟨K, L, e⟩ := hG.tops i r o n hn
  cases o with
  | none =>
    obtain rfl : P = [] := hO
    exact .top r n _ e rfl fun c hc e => box_not_top i c hs (hcs c hc (e.2 ▸ mem_ids hn)) (e.2 ▸ hn)
  | some q => exact .up r n q _ P e rfl hO

theorem finOk_seq {cs : List Cr} {D : List Nat} {w w1 w2 : World} {a b : Inst E}
    (hs : ∀ n, (ids a).count n + (ids b).count n ≤ 1) (ha : FinOk cs D w a w1) (hb : FinOk cs D w1 b w2) :
    (∀ q n, n ∉ ids a ++ ids b ∨ n ∈ tops a ++ tops b → w2.st q n = w.st q n) ∧ w2.next = w.next ∧
      ∃ es, w2.log = w.log ++ es ∧ opened es = [] ∧ (∀ c, (closed es).count c = (crs a ++ crs b).count c) ∧
        ∀ c st, .gone c st ∈ es → Gone cs D c st := by
  refine ⟨fun q n h => ?_, by rw [hb.next, ha.next], ?_⟩
  · have hn := hs n
    have h1 := tops_ids a n
    have h2 := tops_ids b n
    simp only [mem_iff, List.count_append] at h
    rw [hb.frame q n (by simp only [mem_iff]; omega), ha.frame q n (by simp only [mem_iff]; omega)]
  · obtain ⟨es, h1, h2, h3, h4⟩ := ha.log
    obtain ⟨es', h1', h2', h3', h4'⟩ := hb.log
    refine ⟨es ++ es', by rw [h1', h1, List.append_assoc], by simp [opened] at h2 h2' ⊢; exact ⟨h2, h2'⟩, fun c => ?_, fun c st hc => ?_⟩
    · have := h3 c; have := h3' c
      simp only [closed, List.filterMap_append, List.count_append] at *
      omega
    · exact (List.mem_append.mp hc).elim (h4 c st) (h4' c st)

/-- The teardown of an instance with more nodes around it that it does not touch. -/
theorem FinOk.wrap {cs : List Cr} {D : List Nat} {w w' : World} {i k : Inst E} (h : FinOk cs D w k w') (h1 : ∀ n, n ∈ ids k → n ∈ ids i)
    (h2 : ∀ n, n ∈ tops i → n ∉ ids k ∨ n ∈ tops k) (h3 : crs i = crs k) : FinOk cs D w i w' where
  frame q n hn := h.frame q n (hn.elim (fun hn => .inl fun h => hn (h1 n h)) (h2 n))
  next := h.next
  log := by rw [h3]; exact h.log

/-- **The teardown** of an instance whose nodes are removed: every crossing ends once, when its content is removed from
    its container and its node is in removed content (renderer.cross.teardown). -/
theorem fin_ok (cs : List Cr) (D : List Nat) : ∀ (i : Inst E) (r : Rd) (o : Option Nat) (w : World) (P : List Nat),
    Good w.st r o i → Sep i → (∀ c ∈ cs, c.box ∈ ids i → c ∈ crs i) → (∀ c ∈ crs i, c ∈ cs) → (∀ n ∈ ids i, n ∈ D) →
    OffO w.st cs r o P → (∀ y ∈ P, y ∈ D ∧ y ∉ ids i) → FinOk cs D w i (fin i r w)
  | .nil, _, _, w, _, _, _, _, _, _, _, _ => ⟨fun _ _ _ => rfl, rfl, [], by simp [fin], rfl, by simp [closed, crs], by simp⟩
  | .text _ _ _, _, _, w, _, _, _, _, _, _, _, _ => ⟨fun _ _ _ => rfl, rfl, [], by simp [fin], rfl, by simp [closed, crs], by simp⟩
  | .wait _ _ _ _, _, _, w, _, _, _, _, _, _, _, _ => ⟨fun _ _ _ => rfl, rfl, [], by simp [fin], rfl, by simp [closed, crs], by simp⟩
  | .seq a b, r, o, w, P, hG, hs, h1, h2, h3, h4, h5 => by
    have hc : ∀ n, (ids a).count n + (ids b).count n ≤ 1 := fun n => by have := hs n; simpa only [ids, List.count_append] using this
    simp only [ids, crs, List.mem_append] at h1 h2 h3 h5
    have ha := fin_ok cs D a r o w P hG.1 (fun n => by have := hc n; omega)
      (fun c hx hb => (h1 c hx (.inl hb)).elim id fun h => absurd (box_mem b c h).1 (not_both (hc _) hb))
      (fun c hx => h2 c (.inl hx)) (fun n hn => h3 n (.inl hn)) h4 (fun y hy => ⟨(h5 y hy).1, fun h => (h5 y hy).2 (.inl h)⟩)
    have hb := fin_ok cs D b r o _ P (hG.2.frame b r o fun q n hn => ha.frame q n (.inl fun h => not_both (hc n) h hn))
      (fun n => by have := hc n; omega)
      (fun c hx hb => (h1 c hx (.inr hb)).elim (fun h => absurd hb (not_both (hc _) (box_mem a c h).1)) id)
      (fun c hx => h2 c (.inr hx)) (fun n hn => h3 n (.inr hn))
      (h4.frame fun q x hx => ha.frame q x (.inl fun h => (h5 x hx).2 (.inl h))) (fun y hy => ⟨(h5 y hy).1, fun h => (h5 y hy).2 (.inr h)⟩)
    exact let ⟨x, y, z⟩ := finOk_seq hc ha hb; ⟨x, y, z⟩
  | .item _ a b, r, o, w, P, hG, hs, h1, h2, h3, h4, h5 => by
    have hc : ∀ n, (ids a).count n + (ids b).count n ≤ 1 := fun n => by have := hs n; simpa only [ids, List.count_append] using this
    simp only [ids, crs, List.mem_append] at h1 h2 h3 h5
    have ha := fin_ok cs D a r o w P hG.1 (fun n => by have := hc n; omega)
      (fun c hx hb => (h1 c hx (.inl hb)).elim id fun h => absurd (box_mem b c h).1 (not_both (hc _) hb))
      (fun c hx => h2 c (.inl hx)) (fun n hn => h3 n (.inl hn)) h4 (fun y hy => ⟨(h5 y hy).1, fun h => (h5 y hy).2 (.inl h)⟩)
    have hb := fin_ok cs D b r o _ P (hG.2.frame b r o fun q n hn => ha.frame q n (.inl fun h => not_both (hc n) h hn))
      (fun n => by have := hc n; omega)
      (fun c hx hb => (h1 c hx (.inr hb)).elim (fun h => absurd hb (not_both (hc _) (box_mem a c h).1)) id)
      (fun c hx => h2 c (.inr hx)) (fun n hn => h3 n (.inr hn))
      (h4.frame fun q x hx => ha.frame q x (.inl fun h => (h5 x hx).2 (.inl h))) (fun y hy => ⟨(h5 y hy).1, fun h => (h5 y hy).2 (.inr h)⟩)
    exact let ⟨x, y, z⟩ := finOk_seq hc ha hb; ⟨x, y, z⟩
  | .here props k, r, o, w, P, hG, hs, h1, h2, h3, h4, h5 =>
    (fin_ok cs D k r o w P hG hs h1 h2 h3 h4 h5).wrap (fun _ h => h) (fun _ h => .inr h) rfl
  | .elem n m name k, r, o, w, P, hG, hs, h1, h2, h3, h4, h5 => by
    have hO := off_top h4 hG hs h1 (n := n) (by simp [tops])
    have hn : n ∉ ids k := fun h => ne_of_count (hs n) (by simp [h]) rfl
    refine (fin_ok cs D k r (some n) w (n :: P) hG.2.2 (fun x => ?_) (fun c hc hb => h1 c hc (by simp [ids, hb])) h2
      (fun x hx => h3 x (by simp [ids, hx])) hO (fun y hy => ?_)).wrap (fun x h => by simp [ids, h]) (fun x h => ?_) rfl
    · have := hs x; simp only [ids, List.count_append] at this; omega
    · rcases List.mem_cons.mp hy with rfl | hy
      · exact ⟨h3 y (by simp [ids]), hn⟩
      · exact ⟨(h5 y hy).1, fun h => (h5 y hy).2 (by simp [ids, h])⟩
    · obtain rfl := List.mem_singleton.mp h; exact .inl hn
  | .cond m b c x y k, r, o, w, P, hG, hs, h1, h2, h3, h4, h5 => by
    refine (fin_ok cs D k r o w P hG.2 (fun x => ?_) (fun c hc hb => h1 c hc (by simp [ids, hb])) h2
      (fun x hx => h3 x (by simp [ids, hx])) h4 (fun y hy => ⟨(h5 y hy).1, fun h => (h5 y hy).2 (by simp [ids, h])⟩)).wrap
      (fun x h => by simp [ids, h]) (fun x h => ?_) rfl
    · have := hs x; simp only [ids, List.count_append] at this; omega
    · rcases List.mem_append.mp h with h | h
      · exact .inr h
      · obtain rfl := List.mem_singleton.mp h; exact .inl fun h => ne_of_count (hs x) h rfl
  | .each m l t k, r, o, w, P, hG, hs, h1, h2, h3, h4, h5 => by
    refine (fin_ok cs D k r o w P hG.2.2 (fun x => ?_) (fun c hc hb => h1 c hc (by simp [ids, hb])) h2
      (fun x hx => h3 x (by simp [ids, hx])) h4 (fun y hy => ⟨(h5 y hy).1, fun h => (h5 y hy).2 (by simp [ids, h])⟩)).wrap
      (fun x h => by simp [ids, h]) (fun x h => ?_) rfl
    · have := hs x; simp only [ids, List.count_append] at this; omega
    · rcases List.mem_append.mp h with h | h
      · exact .inr h
      · obtain rfl := List.mem_singleton.mp h; exact .inl fun h => ne_of_count (hs x) h rfl
  | .cross c props k, r, o, w, P, hG, hs, h1, h2, h3, h4, h5 => by
    have hO := off_top h4 hG hs h1 (n := c.node) (by simp [tops])
    simp only [Good] at hG
    obtain ⟨g1, g2, g3, g4, g5, g6, g7, g8⟩ := hG
    have hc : ∀ n, [c.node].count n + [c.box].count n + [c.start].count n + [c.stop].count n + c.old.count n + (ids k).count n ≤ 1 := fun n => by
      have := hs n; simp only [ids, List.count_append, List.count_cons, List.count_nil] at *; omega
    have hx : c ∈ cs := h2 c (by simp [crs])
    have hb := fin_ok cs D k c.guest (some c.box) w (c.box :: c.node :: P) g8 (fun n => by have := hc n; omega)
      (fun d hd hb => by
        rcases List.mem_append.mp (h1 d hd (by simp [ids, hb])) with h | h
        · obtain rfl := List.mem_singleton.mp h
          have := hc d.box; rw [mem_iff] at hb; simp at this; omega
        · exact h)
      (fun d hd => h2 d (by simp [crs, hd])) (fun n hn => h3 n (by simp [ids, hn]))
      (Off.over c _ _ hx g4 rfl (g1 ▸ hO)) (fun y hy => by
        have := hc y
        rcases List.mem_cons.mp hy with rfl | hy
        · exact ⟨h3 _ (by simp [ids]), fun h => by rw [mem_iff] at h; simp at this; omega⟩
        · rcases List.mem_cons.mp hy with rfl | hy
          · exact ⟨h3 _ (by simp [ids]), fun h => by rw [mem_iff] at h; simp at this; omega⟩
          · exact ⟨(h5 y hy).1, fun h => (h5 y hy).2 (by simp [ids, h])⟩)
    have hout : ∀ n, n ∈ [c.node] ∨ n ∈ [c.box] ∨ n ∈ [c.start] ∨ n ∈ [c.stop] ∨ n ∈ c.old → n ∉ ids k := fun n hn => by
      have := hc n; simp only [mem_iff] at *; omega
    generalize hw : fin k c.guest w = w1 at hb
    have k1 : w1.st c.guest c.box = some ⟨c.boxKind.kind, c.old ++ ((c.start :: (tops k ++ [c.stop])) ++ []), none⟩ := by
      rw [hb.frame _ _ (.inl (hout _ (by simp))), g4]; simp
    have hX : ∀ n, (c.start :: (tops k ++ [c.stop])).count n ≤ [c.start].count n + [c.stop].count n + (ids k).count n := fun n => by
      have := tops_ids k n; simp only [List.count_append, List.count_cons, List.count_nil]; omega
    obtain ⟨d1, d2, _, d4, d5, d6⟩ := drop_ok c.guest c.box c.old [] c.boxKind.kind none (c.start :: (tops k ++ [c.stop])) w1 k1
      (fun x hx => by
        rcases List.mem_cons.mp hx with rfl | hx
        · exact ⟨_, _, by rw [hb.frame _ _ (.inl (hout _ (by simp)))]; exact g6⟩
        · rcases List.mem_append.mp hx with hx | hx
          · obtain ⟨K, L, e⟩ := g8.tops k _ _ x hx
            exact ⟨K, L, by rw [hb.frame _ _ (.inr hx)]; exact e⟩
          · obtain rfl := List.mem_singleton.mp hx
            exact ⟨_, _, by rw [hb.frame _ _ (.inl (hout _ (by simp)))]; exact g7⟩)
      (fun h => by
        have := hc c.box; have := hX c.box
        have h0 : [c.box].count c.box = 1 := List.count_singleton_self
        rw [mem_iff] at h; omega)
      (fun x hx => fun h => by have := hc x; have := hX x; rw [mem_iff] at h hx; omega)
      (List.nodup_iff_count.mpr fun x => by have := hc x; have := hX x; omega)
    have hF : ∀ q n, n ∉ [c.box, c.start, c.stop] ++ ids k → (w1.drop c.guest (c.start :: (tops k ++ [c.stop]))).st q n = w.st q n := by
      intro q n hn
      simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false, not_or] at hn
      rw [d6 q n fun e => ?_, hb.frame q n (.inl hn.2)]
      rcases e.2 with h | h
      · exact hn.1.1 h
      · rcases List.mem_cons.mp h with h | h
        · exact hn.1.2.1 h
        · rcases List.mem_append.mp h with h | h
          · exact hn.2 (mem_ids h)
          · exact hn.1.2.2 (List.mem_singleton.mp h)
    show FinOk cs D w _ ((fin k c.guest w).drop c.guest _ |>.say _)
    rw [hw]
    refine ⟨fun q n hn => hF q n fun h => ?_, d1.trans hb.next, ?_⟩
    · rcases hn with hn | hn
      · exact hn (by simp only [ids, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at h ⊢; rcases h with (h | h | h) | h <;> simp [h])
      · obtain rfl := List.mem_singleton.mp hn
        have := hc c.node
        simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false, mem_iff] at h
        simp only [List.count_cons, List.count_nil] at this
        rcases h with (h | h | h) | h
        · rw [h] at this; simp at this; omega
        · rw [h] at this; simp at this; omega
        · rw [h] at this; simp at this; omega
        · simp at this; omega
    · obtain ⟨es, l1, l2, l3, l4⟩ := hb.log
      refine ⟨es ++ [.gone c _], by show _ ++ _ = _; rw [d2, l1, List.append_assoc], by simp [opened] at l2 ⊢; exact l2, fun d => ?_, fun d st hd => ?_⟩
      · have := l3 d
        simp only [closed, List.filterMap_append, List.count_append, crs] at *
        simp only [List.filterMap_cons, List.filterMap_nil]
        omega
      · rcases List.mem_append.mp hd with hd | hd
        · exact l4 d st hd
        · simp only [List.mem_singleton, Ev.gone.injEq] at hd
          obtain ⟨rfl, rfl⟩ := hd
          refine ⟨by rw [d4]; simp, fun x hx => ?_, d.node :: P, (g1 ▸ hO).frame fun q x hx => hF q x fun h => ?_, fun y hy => ?_⟩
          · rw [hF _ x fun h => ?_]
            · exact g5 x hx
            · have := hc x
              simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false, mem_iff] at h hx
              simp only [List.count_cons, List.count_nil] at this
              rcases h with (h | h | h) | h
              · rw [h] at this hx; simp at this; omega
              · rw [h] at this hx; simp at this; omega
              · rw [h] at this hx; simp at this; omega
              · omega
          · rcases List.mem_cons.mp hy with rfl | hy
            · exact h3 _ (by simp [ids])
            · exact (h5 y hy).1
          · rcases List.mem_cons.mp hx with rfl | hx
            · have := hc d.node
              simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false, mem_iff] at h
              simp only [List.count_cons, List.count_nil] at this
              rcases h with (h | h | h) | h
              · rw [h] at this; simp at this; omega
              · rw [h] at this; simp at this; omega
              · rw [h] at this; simp at this; omega
              · simp at this; omega
            · refine (h5 x hx).2 ?_
              simp only [ids, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at h ⊢
              rcases h with (h | h | h) | h <;> simp [h]
  | .bnd m p arg f t u s k q, r, o, w, P, hG, hs, h1, h2, h3, h4, h5 => by
    have hc : ∀ n, [m].count n + s.frag.count n + (ids k).count n + (ids q).count n ≤ 1 := fun n => by
      have := hs n; simp only [ids, List.count_append] at *; omega
    have hkq : ∀ n, (ids k).count n + (ids q).count n ≤ 1 := fun n => by have := hc n; omega
    have h1k : ∀ c ∈ cs, c.box ∈ ids k → c ∈ crs k := fun c hx hb =>
      (List.mem_append.mp (h1 c hx (by simp [ids, hb]))).elim id fun h => absurd (box_mem q c h).1 (not_both (hkq _) hb)
    have h1q : ∀ c ∈ cs, c.box ∈ ids q → c ∈ crs q := fun c hx hb =>
      (List.mem_append.mp (h1 c hx (by simp [ids, hb]))).elim (fun h => absurd hb (not_both (hkq _) (box_mem k c h).1)) id
    have h5k : ∀ y ∈ P, y ∈ D ∧ y ∉ ids k := fun y hy => ⟨(h5 y hy).1, fun h => (h5 y hy).2 (by simp [ids, h])⟩
    have hk : (∀ s', s = s' → (∀ v, s' ≠ .wait v) → Good w.st r o k ∧ q = .nil) ∧ ∀ v, s = .wait v → Good w.st r (some v) k ∧ Good w.st r o q ∧
        w.st r v = some ⟨.fragment, tops k, none⟩ := by
      cases s with
      | ok => exact ⟨fun _ _ _ => ⟨hG.2.1, hG.2.2⟩, nofun⟩
      | failed e => exact ⟨fun _ _ _ => ⟨hG.2.1, hG.2.2⟩, nofun⟩
      | wait v => exact ⟨fun _ h h' => absurd h.symm (h' v), fun _ e => by obtain rfl := Shown.wait.inj e; exact ⟨hG.2.2.1, hG.2.2.2, hG.2.1⟩⟩
    have hF1 : FinOk cs D w k (fin k r w) := by
      by_cases e : ∃ v, s = .wait v
      · obtain ⟨v, rfl⟩ := e
        obtain ⟨a1, a2, a3⟩ := hk.2 v rfl
        have hv := hc v
        simp only [Shown.frag, List.count_singleton_self] at hv
        refine fin_ok cs D k r (some v) w [v] a1 (fun n => by have := hc n; omega) h1k (fun c hx => h2 c (by simp [crs, hx]))
          (fun n hn => h3 n (by simp [ids, hn])) (Off.top r v _ a3 rfl fun c hx e => ?_) (fun y hy => ?_)
        · rcases List.mem_append.mp (h1 c hx (by rw [e.2]; simp [ids, Shown.frag])) with h | h
          · have := (box_mem k c h).1; rw [e.2, mem_iff] at this; omega
          · have := (box_mem q c h).1; rw [e.2, mem_iff] at this; omega
        · obtain rfl := List.mem_singleton.mp hy
          exact ⟨h3 _ (by simp [ids, Shown.frag]), fun h => by rw [mem_iff] at h; omega⟩
      · obtain ⟨a1, _⟩ := hk.1 s rfl fun v h => e ⟨v, h⟩
        exact fin_ok cs D k r o w P a1 (fun n => by have := hc n; omega) h1k (fun c hx => h2 c (by simp [crs, hx]))
          (fun n hn => h3 n (by simp [ids, hn])) h4 h5k
    have hGq : Good w.st r o q := by
      by_cases e : ∃ v, s = .wait v
      · obtain ⟨v, rfl⟩ := e; exact (hk.2 v rfl).2.1
      · rw [(hk.1 s rfl fun v h => e ⟨v, h⟩).2]; trivial
    have hF2 := fin_ok cs D q r o (fin k r w) P (hGq.frame q r o fun p n hn => hF1.frame p n (.inl fun h => not_both (hkq n) h hn))
      (fun n => by have := hc n; omega) h1q (fun c hx => h2 c (by simp [crs, hx])) (fun n hn => h3 n (by simp [ids, hn]))
      (h4.frame fun q x hx => hF1.frame q x (.inl (h5k x hx).2)) (fun y hy => ⟨(h5 y hy).1, fun h => (h5 y hy).2 (by simp [ids, h])⟩)
    obtain ⟨x, y, z⟩ := finOk_seq hkq hF1 hF2
    refine ⟨fun p n hn => x p n ?_, y, z⟩
    rcases hn with hn | hn
    · exact .inl fun h => hn (by simp only [ids, List.mem_append] at h ⊢; exact .inr (.inr h))
    · have hm : m ∉ ids k ++ ids q := fun h => by
        have := hc m; rw [mem_iff, List.count_append] at h; simp at this; omega
      cases s <;> simp only [tops, List.mem_append, List.mem_singleton] at hn ⊢ <;> rcases hn with hn | rfl <;>
        first | exact .inr (.inl hn) | exact .inr (.inr hn) | (left; simpa using hm)

/-- **The destruction of an instance** is a step to nothing. -/
theorem kill_step {w : World} {r : Rd} {p : Nat} {pre post : List Nat} {i : Inst E} (g : Reg w r p pre post i) :
    Step w r p pre post i (kill i r w) .nil := by
  obtain ⟨K, o, e⟩ := g.ex
  have hc := fun n => g.cnt n
  have ht := tops_ids i
  have hpi : p ∉ ids i := fun h => by have := hc p; rw [mem_iff] at h; simp at this; omega
  obtain ⟨d1, d2, _, d4, d5, d6⟩ := drop_ok r p pre post K o (tops i) w e (g.good.tops i r _) (fun h => hpi (mem_ids h))
    (fun x hx h => by have := hc x; have := ht x; rw [mem_iff] at hx h; omega)
    (List.nodup_iff_count.mpr fun x => by have := hc x; have := ht x; omega)
  have hs : Sep i := fun n => by have := hc n; omega
  have hG : Good (w.drop r (tops i)).st r none i := g.good.move i r _ hs d5 fun q n hn hq => d6 q n fun e =>
    e.2.elim (fun h => hpi (h ▸ hn)) fun h => hq ⟨e.1, h⟩
  have hF := fin_ok (crs i) (ids i) i r none _ [] hG hs (fun _ h _ => h) (fun _ h => h) (fun _ h => h) rfl (by simp)
  obtain ⟨es, l1, l2, l3, l4⟩ := hF.log
  have hm : ∀ c, c ∈ closed es ↔ c ∈ crs i := fun c => by rw [← List.count_pos_iff, ← List.count_pos_iff, l3]
  exact {
    frame := fun q n _ h2 h3 => (hF.frame q n (.inl h2)).trans (d6 q n fun e => e.2.elim (fun h => h3 ⟨e.1, h⟩) fun h => h2 (mem_ids h))
    par := by rw [show (kill i r w).st r p = _ from (hF.frame r p (.inl hpi)).trans d4, e]; simp [withKids, tops]
    good := trivial
    le := Nat.le_of_eq (hF.next.trans d1).symm
    led := ⟨ids i, es, by rw [show (kill i r w).log = _ from l1, d2], fun n => by
        rw [show (kill i r w).next = _ from hF.next.trans d1, fresh_self]; simp [ids],
      fun c => by rw [l3, l2]; simp [crs], fun d => by rw [l3]; exact box_count d i, fun c st h =>
        (l4 c st h).mono (fun c h => (hm c).mpr h) (fun c h => .inl ((hm c).mp h)) fun _ h => h⟩ }

end SvelteElements.Pkg22CustomRenderers07
