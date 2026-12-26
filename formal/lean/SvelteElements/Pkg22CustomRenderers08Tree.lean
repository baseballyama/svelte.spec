/-
  Annex D.12 (SvelteElements), package "22-custom-renderers-08": the nodes are a forest (`Tree`), what the operations do to
  children and parents, and tree order: `Precedes` is defined from the positions of siblings, without paths, and the
  comparison of paths that SyncSharedContainer performs is this order (`lt_of_precedes`, `precedes_of_lt`).
-/
import SvelteElements.Pkg22CustomRenderers08Order

namespace SvelteElements.Pkg22CustomRenderers08

open SvelteElements

set_option autoImplicit false

/-- The nodes below `k` exist, the parents and the children agree, no node is a child twice, and a parent is older than
    its children. -/
structure Tree (s : S) (k : Nat) : Prop where
  ex : ∀ n, (s n).isSome = true ↔ n < k
  mem : ∀ n p, parOf s n = some p ↔ n ∈ kidsOf s p
  nodup : ∀ p, (kidsOf s p).Nodup
  lt : ∀ n p, parOf s n = some p → p < n

section
variable {s : S} {k : Nat}

theorem Tree.none (h : Tree s k) {n : Nat} (hn : k ≤ n) : s n = none := by
  have := h.ex n
  cases e : s n with
  | none => rfl
  | some r => rw [e] at this; simp at this; omega

/-! ## The operations -/

theorem kids_upd (s : S) (n : Nat) (f : Rec Nat Unit → Rec Nat Unit) (q : Nat) :
    kidsOf (s.upd n f) q = if q = n then (((s n).map f).map (·.children)).getD [] else kidsOf s q := by
  unfold kidsOf Store.upd; split <;> rfl

theorem par_upd (s : S) (n : Nat) (f : Rec Nat Unit → Rec Nat Unit) (q : Nat) :
    parOf (s.upd n f) q = if q = n then ((s n).map f).bind (·.parent) else parOf s q := by
  unfold parOf Store.upd; split <;> rfl

theorem ex_upd (s : S) (n : Nat) (f : Rec Nat Unit → Rec Nat Unit) (q : Nat) : (s.upd n f q).isSome = (s q).isSome := by
  unfold Store.upd; split
  · rename_i h; rw [h]; simp
  · rfl

theorem filter_none {x : Nat} {K : List Nat} (h : x ∉ K) : (K.filter fun n => decide (n ≠ x)) = K :=
  List.filter_eq_self.mpr fun n hn => by simpa using fun e : n = x => h (e ▸ hn)

theorem detach_facts (h : Tree s k) (x : Nat) : (∀ n, (s.detach x n).isSome = (s n).isSome) ∧
    (∀ y, parOf (s.detach x) y = if y = x then none else parOf s y) ∧
      ∀ q, kidsOf (s.detach x) q = (kidsOf s q).filter fun n => decide (n ≠ x) := by
  cases e : parOf s x with
  | none =>
    have h1 : s.detach x = s := by
      unfold Store.detach
      unfold parOf at e
      cases e2 : s x with
      | none => rfl
      | some r => obtain ⟨K, L, o⟩ := r; rw [e2] at e; simp at e; subst e; rfl
    rw [h1]
    refine ⟨fun _ => rfl, fun y => ?_, fun q => (filter_none fun hx => ?_).symm⟩
    · split
      · rename_i h; rw [h, e]
      · rfl
    · rw [← h.mem, e] at hx; cases hx
  | some p =>
    have hp := h.lt x p e
    have e0 := e
    unfold parOf at e0
    cases e2 : s x with
    | none => rw [e2] at e0; cases e0
    | some r =>
      obtain ⟨K, L, o⟩ := r
      rw [e2] at e0
      have e0 : o = some p := e0
      subst e0
      have h1 : s.detach x = (s.upd p fun r => { r with children := eraseN x r.children }).upd x fun r => { r with parent := none } := by
        unfold Store.detach; rw [e2]
      rw [h1]
      refine ⟨fun n => by rw [ex_upd, ex_upd], fun y => ?_, fun q => ?_⟩
      · rw [par_upd]
        split
        · cases (s.upd p fun r => { r with children := eraseN x r.children }) x <;> rfl
        · rw [par_upd]
          split
          · rename_i h2; subst h2; unfold parOf; cases s y <;> rfl
          · rfl
      · have hk : ∀ q, kidsOf (s.upd p fun r => { r with children := eraseN x r.children }) q = (kidsOf s q).filter fun n => decide (n ≠ x) := by
          intro q
          rw [kids_upd]
          split
          · rename_i h2; subst h2
            rw [← erase_filter x _ (h.nodup q)]
            unfold kidsOf; cases s q <;> rfl
          · rename_i h2
            refine (filter_none fun hx => h2 ?_).symm
            rw [← h.mem, e] at hx; cases hx; rfl
        rw [kids_upd]
        split
        · rename_i h2; subst h2
          rw [← hk q]; unfold kidsOf
          cases (s.upd p fun r => { r with children := eraseN q r.children }) q <;> rfl
        · exact hk q

theorem insert_facts (h : Tree s k) {p x : Nat} (a : Option Nat) (hp : p < x) (hx : x < k) :
    (∀ n, (s.insert p x a n).isSome = (s n).isSome) ∧ (∀ y, parOf (s.insert p x a) y = if y = x then some p else parOf s y) ∧
      ∀ q, kidsOf (s.insert p x a) q = if q = p then insBefore x a ((kidsOf s q).filter fun n => decide (n ≠ x))
        else (kidsOf s q).filter fun n => decide (n ≠ x) := by
  obtain ⟨d1, d2, d3⟩ := detach_facts h x
  unfold Store.insert
  generalize s.detach x = t at d1 d2 d3 ⊢
  have ex : ∀ n, n < k → ∃ r, t n = some r := fun n hn => Option.isSome_iff_exists.mp (by rw [d1, h.ex]; exact hn)
  obtain ⟨rx, erx⟩ := ex x hx
  obtain ⟨rp, erp⟩ := ex p (by omega)
  refine ⟨fun n => by rw [ex_upd, ex_upd, d1], fun y => ?_, fun q => ?_⟩
  · rw [par_upd]
    split
    · have : (t.upd p fun r => { r with children := insBefore x a r.children }) x = some rx := by
        unfold Store.upd; rw [ite_eq_right (by omega)]; exact erx
      rw [this]; rfl
    · rename_i hy
      rw [par_upd]
      split
      · rename_i h2; subst h2; rw [erp]
        have := d2 y; rw [ite_eq_right hy] at this; rw [← this]; unfold parOf; rw [erp]; rfl
      · rw [d2, ite_eq_right hy]
  · have hk : ∀ q, kidsOf (t.upd p fun r => { r with children := insBefore x a r.children }) q = if q = p then insBefore x a ((kidsOf s q).filter fun n => decide (n ≠ x))
        else (kidsOf s q).filter fun n => decide (n ≠ x) := by
      intro q
      rw [kids_upd]
      split
      · rename_i h2; subst h2; rw [← d3]; unfold kidsOf; rw [erp]; rfl
      · exact d3 q
    rw [kids_upd]
    split
    · rename_i h2; subst h2; rw [← hk q]; unfold kidsOf
      cases (t.upd p fun r => { r with children := insBefore q a r.children }) q <;> rfl
    · exact hk q

theorem insBefore_perm (x : Nat) (a : Option Nat) : ∀ K : List Nat, (insBefore x a K).Perm (x :: K)
  | [] => .refl _
  | y :: ys => by
    unfold insBefore; split
    · exact .refl _
    · exact ((insBefore_perm x a ys).cons y).trans (.swap x y ys)

theorem insBefore_filter {x : Nat} (a : Option Nat) (q : Nat → Bool) (hx : q x = false) : ∀ K : List Nat,
    (insBefore x a K).filter q = K.filter q
  | [] => by simp [insBefore, hx]
  | y :: ys => by
    unfold insBefore; split
    · simp [hx]
    · simp [List.filter_cons, insBefore_filter a q hx ys]

theorem Tree.insert (h : Tree s k) {p x : Nat} (a : Option Nat) (hp : p < x) (hx : x < k) : Tree (s.insert p x a) k := by
  obtain ⟨i1, i2, i3⟩ := insert_facts h a hp hx
  refine ⟨fun n => by rw [i1, h.ex], fun n q => ?_, fun q => ?_, fun n q hn => ?_⟩
  · rw [i2, i3]
    by_cases e : n = x
    · subst e
      by_cases e2 : q = p
      · subst e2; simp [(insBefore_perm n a _).mem_iff]
      · simp [e2, Ne.symm e2]
    · by_cases e2 : q = p
      · subst e2; simp [(insBefore_perm x a _).mem_iff, e, h.mem]
      · simp [e2, e, h.mem]
  · rw [i3]; split
    · rw [(insBefore_perm x a _).nodup_iff, List.nodup_cons]
      exact ⟨by simp, (h.nodup q).sublist List.filter_sublist⟩
    · exact (h.nodup q).sublist List.filter_sublist
  · rw [i2] at hn; split at hn
    · rename_i e; cases hn; omega
    · exact h.lt n q hn

theorem Tree.remove (h : Tree s k) (x : Nat) : Tree (s.remove x) k := by
  obtain ⟨i1, i2, i3⟩ := detach_facts h x
  unfold Store.remove
  refine ⟨fun n => by rw [i1, h.ex], fun n q => ?_, fun q => ?_, fun n q hn => ?_⟩
  · rw [i2, i3]
    by_cases e : n = x
    · simp [e]
    · simp [e, h.mem]
  · rw [i3]; exact (h.nodup q).sublist List.filter_sublist
  · rw [i2] at hn; split at hn
    · cases hn
    · exact h.lt n q hn

theorem alloc_facts (h : Tree s k) (K : Kind Unit) : (∀ y, parOf (s.alloc k K) y = parOf s y) ∧ ∀ q, kidsOf (s.alloc k K) q = kidsOf s q := by
  have := h.none (Nat.le_refl k)
  constructor
  · intro y; unfold parOf Store.alloc; split
    · rename_i e; rw [e, this]; rfl
    · rfl
  · intro y; unfold kidsOf Store.alloc; split
    · rename_i e; rw [e, this]; rfl
    · rfl

theorem Tree.alloc (h : Tree s k) (K : Kind Unit) : Tree (s.alloc k K) (k + 1) := by
  obtain ⟨i1, i2⟩ := alloc_facts h K
  refine ⟨fun n => ?_, fun n q => by rw [i1, i2, h.mem], fun q => by rw [i2]; exact h.nodup q, fun n q hn => h.lt n q (by rw [← i1]; exact hn)⟩
  unfold Store.alloc; split
  · rename_i e; subst e; simp
  · rw [h.ex]; omega

theorem setText_facts (s : S) (n : Nat) (t : String) : (∀ y, parOf (s.setText n t) y = parOf s y) ∧
    (∀ q, kidsOf (s.setText n t) q = kidsOf s q) ∧ ∀ m, (s.setText n t m).isSome = (s m).isSome := by
  unfold Store.setText
  refine ⟨fun y => ?_, fun y => ?_, fun m => ex_upd _ _ _ _⟩
  · rw [par_upd]; split
    · rename_i e; subst e; unfold parOf; cases s y <;> rfl
    · rfl
  · rw [kids_upd]; split
    · rename_i e; subst e; unfold kidsOf; cases s y <;> rfl
    · rfl

theorem Tree.setText (h : Tree s k) (n : Nat) (t : String) : Tree (s.setText n t) k := by
  obtain ⟨i1, i2, i3⟩ := setText_facts s n t
  exact ⟨fun m => by rw [i3, h.ex], fun m q => by rw [i1, i2, h.mem], fun q => by rw [i2]; exact h.nodup q,
    fun m q hm => h.lt m q (by rw [← i1]; exact hm)⟩

theorem Tree.lt_next (h : Tree s k) {n p : Nat} (e : parOf s n = some p) : n < k := by
  rw [← h.ex]; unfold parOf at e
  cases e2 : s n with
  | none => rw [e2] at e; cases e
  | some r => rfl

/-! ## Paths -/

theorem path_fuel (h : Tree s k) : ∀ (n f g : Nat), n ≤ f → n ≤ g → path s f n = path s g n := by
  intro n
  induction n using Nat.strongRecOn with
  | ind n ih =>
    intro f g hf hg
    cases f with
    | zero =>
      obtain rfl : n = 0 := by omega
      cases g with
      | zero => rfl
      | succ g =>
        unfold path
        cases e : parOf s 0 with
        | none => rfl
        | some p => have := h.lt _ _ e; omega
    | succ f =>
      cases g with
      | zero =>
        obtain rfl : n = 0 := by omega
        unfold path
        cases e : parOf s 0 with
        | none => rfl
        | some p => have := h.lt _ _ e; omega
      | succ g =>
        unfold path
        cases e : parOf s n with
        | none => rfl
        | some p => have := h.lt _ _ e; dsimp only; rw [ih p this f g (by omega) (by omega)]

theorem path_none {n : Nat} (e : parOf s n = none) : ∀ f, path s f n = [n]
  | 0 => rfl
  | f + 1 => by rw [path, e]

theorem path_some (h : Tree s k) {n p : Nat} (e : parOf s n = some p) : path s k n = path s k p ++ [n] := by
  have h1 := h.lt _ _ e
  have h2 := h.lt_next e
  obtain ⟨f, rfl⟩ : ∃ f, k = f + 1 := ⟨k - 1, by omega⟩
  conv => lhs; rw [path, e]
  dsimp only
  rw [path_fuel h p f (f + 1) (by omega) (by omega)]

theorem path_last (f n : Nat) : (path s f n).getLast? = some n := by
  cases f with
  | zero => rfl
  | succ f => unfold path; split <;> simp

theorem path_ne (f n : Nat) : path s f n ≠ [] := fun h => by have := path_last (s := s) f n; rw [h] at this; cases this

/-- A path goes down from its root. -/
theorem path_down (h : Tree s k) : ∀ n, Down s [(path s k n).headD n] (path s k n) := by
  intro n
  induction n using Nat.strongRecOn with
  | ind n ih =>
    cases e : parOf s n with
    | none => rw [path_none e]; exact ⟨by simp, trivial⟩
    | some p =>
      rw [path_some h e]
      have h1 := ih p (h.lt _ _ e)
      have h2 : (path s k p ++ [n]).headD n = (path s k p).headD p := by
        cases e2 : path s k p with
        | nil => exact absurd e2 (path_ne _ _)
        | cons x xs => rfl
      rw [h2]
      exact down_append s _ _ n p h1 (path_last _ _) ((h.mem n p).mp e)

/-! ## Tree order -/

/-- `a` is `x` or below it. -/
inductive Below (s : S) (x : Nat) : Nat → Prop where
  | self : Below s x x
  | child (a p : Nat) : parOf s a = some p → Below s x p → Below s x a

theorem Below.par {s s' : S} {x a : Nat} (h : Below s x a) (hp : ∀ n, parOf s n = parOf s' n) : Below s' x a := by
  induction h with
  | self => exact .self
  | child a p e _ ih => exact .child a p (by rw [← hp]; exact e) ih

theorem Below.le (h : Tree s k) {x a : Nat} (hb : Below s x a) : x ≤ a := by
  induction hb with
  | self => exact Nat.le_refl _
  | child a p e _ ih => have := h.lt _ _ e; omega

theorem path_below (h : Tree s k) : ∀ (n x : Nat), x ∈ path s k n → Below s x n := by
  intro n
  induction n using Nat.strongRecOn with
  | ind n ih =>
    intro x hx
    cases e : parOf s n with
    | none => rw [path_none e] at hx; rw [List.mem_singleton.mp hx]; exact .self
    | some p =>
      rw [path_some h e] at hx
      rcases List.mem_append.mp hx with hx | hx
      · exact .child n p e (ih p (h.lt _ _ e) x hx)
      · rw [List.mem_singleton.mp hx]; exact .self

/-- **The node `a` is before the node `b` in tree order**, and neither contains the other: some node has two different children, one
    before the other, with `a` in the first and `b` in the second. -/
def Precedes (s : S) (a b : Nat) : Prop := ∃ p x y, (kidsOf s p).idxOf x < (kidsOf s p).idxOf y ∧ x ∈ kidsOf s p ∧ y ∈ kidsOf s p ∧
  Below s x a ∧ Below s y b

theorem below_path (h : Tree s k) {x a : Nat} (hb : Below s x a) : ∃ t, path s k a = path s k x ++ t := by
  induction hb with
  | self => exact ⟨[], by simp⟩
  | child a p e _ ih => obtain ⟨t, ht⟩ := ih; exact ⟨t ++ [a], by rw [path_some h e, ht]; simp⟩

/-- The comparison of the paths finds the order. -/
theorem lt_of_precedes (h : Tree s k) {a b : Nat} (hp : Precedes s a b) (K : List Nat) : ltPath s K (path s k a) (path s k b) = true ∧
    ∀ d e, (path s k a).headD d = (path s k b).headD e := by
  obtain ⟨p, x, y, hi, hx, hy, ha, hb⟩ := hp
  obtain ⟨t, ht⟩ := below_path h ha
  obtain ⟨u, hu⟩ := below_path h hb
  rw [path_some h ((h.mem _ _).mpr hx)] at ht
  rw [path_some h ((h.mem _ _).mpr hy)] at hu
  rw [ht, hu, List.append_assoc, List.append_assoc]
  constructor
  · rw [ltPath_append, path_last]
    have : x ≠ y := by rintro rfl; omega
    simp [ltPath, this, hi]
  · intro d e
    cases e2 : path s k p with
    | nil => exact absurd e2 (path_ne _ _)
    | cons x xs => rfl

theorem down_below (s : S) (h : Tree s k) : ∀ (l K : List Nat) (x n : Nat), Down s K (x :: l) → (x :: l).getLast? = some n → Below s x n
  | [], _, x, n, _, e => by simp at e; subst e; exact .self
  | y :: l, K, x, n, hd, e => by
    have h1 := down_below s h l _ y n hd.2 (by simpa using e)
    have h2 : parOf s y = some x := (h.mem _ _).mpr hd.2.1
    have : ∀ m, Below s y m → Below s x m := by
      intro m hm
      induction hm with
      | self => exact .child y x h2 .self
      | child a p e _ ih => exact .child a p e ih
    exact this n h1

/-- What the comparison finds is the order, for nodes of one tree. -/
theorem precedes_of_lt (h : Tree s k) : ∀ (a b K : List Nat) (n m : Nat), (∃ p, K = kidsOf s p) → Down s K a → Down s K b → a.getLast? = some n → b.getLast? = some m →
    ltPath s K a b = true → Precedes s n m
  | [], _, _, _, _, _, _, _, _, _, hl => by simp [ltPath] at hl
  | _ :: _, [], _, _, _, _, _, _, _, _, hl => by simp [ltPath] at hl
  | x :: xs, y :: ys, K, n, m, ⟨p, hp⟩, ha, hb, ea, eb, hl => by
    unfold ltPath at hl
    by_cases e : x = y
    · subst e
      simp only [ite_true] at hl
      cases xs with
      | nil => simp [ltPath] at hl
      | cons u us => cases ys with
        | nil => simp [ltPath] at hl
        | cons v vs => exact precedes_of_lt h (u :: us) (v :: vs) _ n m ⟨x, rfl⟩ ha.2 hb.2 (by simpa using ea) (by simpa using eb) hl
    · simp only [e, ite_false, decide_eq_true_eq] at hl
      subst hp
      exact ⟨p, x, y, hl, ha.1, hb.1, down_below s h _ _ x n ha ea, down_below s h _ _ y m hb eb⟩

end

end SvelteElements.Pkg22CustomRenderers08
