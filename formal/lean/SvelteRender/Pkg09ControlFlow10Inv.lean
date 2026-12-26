/-
  Annex D.6 (SvelteRender), package 09-control-flow-10: the invariants of the machine. The numbers of the nodes
  are unique and are not used again (`Post`); a block shows exactly the units of `Kind.wants`, every shown
  text has its current value, and a unit that is being removed waits for outros of TransitionsOf the unit or
  of its outro group (`Good`).
-/
import SvelteRender.Pkg09ControlFlow10

set_option linter.unusedSimpArgs false

namespace SvelteRender.Pkg09ControlFlow10

open MotionU (UDir schedulesIntro)
open Pkg09ControlFlow05 (JV toBool sameValueZero)
open Pkg09ControlFlow07 (canon svz_iff)

/-! ## Keys (SameValueZero is an equivalence) -/

theorem Key.beq_def (a b : Key) : (a == b) = a.eqv b := rfl

theorem Key.beq_refl (a : Key) : (a == a) = true := by
  cases a <;> simp [Key.beq_def, Key.eqv, svz_iff]

theorem Key.beq_symm {a b : Key} (h : (a == b) = true) : (b == a) = true := by
  cases a <;> cases b <;> simp_all [Key.beq_def, Key.eqv, svz_iff]

theorem Key.beq_trans {a b c : Key} (h : (a == b) = true) (h' : (b == c) = true) : (a == c) = true := by
  cases a <;> cases b <;> simp_all [Key.beq_def, Key.eqv, svz_iff] <;> cases c <;>
    simp_all [Key.beq_def, Key.eqv, svz_iff]

/-- The keys of a list are different from each other. -/
def Distinct {α : Type} (l : List (Key × α)) : Prop := l.Pairwise fun x y => (x.1 == y.1) = false

theorem beq_false_symm {a b : Key} (h : (a == b) = false) : (b == a) = false := by
  cases h' : b == a with
  | false => rfl
  | true => rw [Key.beq_symm h'] at h; exact h

theorem Distinct.eq {α : Type} {l : List (Key × α)} (h : Distinct l) {x y : Key × α} (hx : x ∈ l) (hy : y ∈ l)
    (e : (x.1 == y.1) = true) : x = y := by
  induction l with
  | nil => simp at hx
  | cons a l ih =>
    obtain ⟨h1, h2⟩ := List.pairwise_cons.1 h
    rcases List.mem_cons.1 hx with rfl | hx' <;> rcases List.mem_cons.1 hy with rfl | hy'
    · rfl
    · rw [h1 _ hy'] at e; simp at e
    · have := h1 _ hx'; rw [Key.beq_symm e] at this; simp at this
    · exact ih h2 hx' hy'

theorem dedup_sub (l : List (Key × Scope)) : ∀ x ∈ dedup l, x ∈ l := by
  induction l with
  | nil => simp [dedup]
  | cons a l ih =>
    intro x hx
    simp only [dedup, List.mem_cons, List.mem_filter] at hx ⊢
    exact hx.imp id (fun h => ih x h.1)

theorem dedup_distinct (l : List (Key × Scope)) : Distinct (dedup l) := by
  induction l with
  | nil => exact List.Pairwise.nil
  | cons a l ih =>
    refine List.pairwise_cons.2 ⟨fun y hy => ?_, List.Pairwise.filter _ ih⟩
    have := (List.mem_filter.1 hy).2
    exact beq_false_symm (by simpa using this)

theorem dedup_self {l : List (Key × Scope)} (h : Distinct l) : dedup l = l := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    obtain ⟨h1, h2⟩ := List.pairwise_cons.1 h
    rw [dedup, ih h2, List.filter_eq_self.2]
    intro y hy
    simp [beq_false_symm (h1 y hy)]

theorem wants_distinct (k : Kind) (sc : Scope) : Distinct (k.wants sc) := by
  unfold Kind.wants
  split
  · split
    · exact List.pairwise_singleton _ _
    · split
      · exact List.pairwise_singleton _ _
      · exact List.Pairwise.nil
  · exact List.pairwise_singleton _ _
  · split
    · split
      · exact List.pairwise_singleton _ _
      · exact List.Pairwise.nil
    · exact dedup_distinct _

theorem sel_mem {w : List (Key × Scope)} (h : Distinct w) {x : Key × Scope} (hx : x ∈ w) {key : Key}
    (e : (x.1 == key) = true) : sel w key = some x.2 := by
  unfold sel
  cases hf : w.find? (fun x => x.1 == key) with
  | none => exact absurd e (by simpa using List.find?_eq_none.1 hf x hx)
  | some y =>
    have h1 := List.find?_some hf
    have h2 := List.mem_of_find?_eq_some hf
    rw [h.eq hx h2 (Key.beq_trans e (Key.beq_symm (by simpa using h1)))]
    rfl

theorem sel_some {w : List (Key × Scope)} {key : Key} {sc : Scope} (h : sel w key = some sc) :
    ∃ x ∈ w, (x.1 == key) = true ∧ x.2 = sc := by
  unfold sel at h
  obtain ⟨y, hy, rfl⟩ := Option.map_eq_some_iff.1 h
  exact ⟨y, List.mem_of_find?_eq_some hy, by simpa using List.find?_some hy, rfl⟩

theorem sel_none {w : List (Key × Scope)} {key : Key} (h : sel w key = none) :
    ∀ x ∈ w, (x.1 == key) = false := by
  unfold sel at h
  have := List.find?_eq_none.1 (Option.map_eq_none_iff.1 h)
  intro x hx
  simpa using this x hx

/-! ## Units and order -/

@[simp] theorem units_ofUnits (l : List U) : units (ofUnits l) = l := by
  induction l with
  | nil => rfl
  | cons u l ih => simp [ofUnits, units, ih]

theorem ids_ofUnits (l : List U) : ids (ofUnits l) = l.flatMap (fun u => ids u.2.2) := by
  induction l with
  | nil => rfl
  | cons u l ih => simp [ofUnits, ids, ih]

theorem insertBy_perm (r : U → Nat) (x : U) (l : List U) : (insertBy r x l).Perm (x :: l) := by
  induction l with
  | nil => exact .refl _
  | cons y l ih =>
    unfold insertBy
    split
    · exact .refl _
    · exact (ih.cons y).trans (.swap x y l)

theorem sortBy_perm (r : U → Nat) (l : List U) : (sortBy r l).Perm l := by
  induction l with
  | nil => exact .refl _
  | cons y l ih => exact (insertBy_perm r y _).trans (ih.cons y)

theorem arrange_perm (k : Kind) (w : List (Key × Scope)) (l : List U) : (k.arrange w l).Perm l := by
  unfold Kind.arrange
  split
  · exact sortBy_perm _ _
  · exact .refl _

theorem insertBy_sorted (r : U → Nat) (x : U) (l : List U) (h : l.Pairwise (fun a b => r a ≤ r b)) :
    (insertBy r x l).Pairwise (fun a b => r a ≤ r b) := by
  induction l with
  | nil => exact List.pairwise_singleton _ _
  | cons y l ih =>
    obtain ⟨h1, h2⟩ := List.pairwise_cons.1 h
    unfold insertBy
    split
    · rename_i hxy
      refine List.pairwise_cons.2 ⟨fun z hz => ?_, h⟩
      rcases List.mem_cons.1 hz with rfl | hz
      · exact hxy
      · exact Nat.le_trans hxy (h1 z hz)
    · refine List.pairwise_cons.2 ⟨fun z hz => ?_, ih h2⟩
      rcases List.mem_cons.1 ((insertBy_perm r x l).mem_iff.1 hz) with rfl | hz
      · omega
      · exact h1 z hz

theorem sortBy_sorted (r : U → Nat) (l : List U) : (sortBy r l).Pairwise (fun a b => r a ≤ r b) := by
  induction l with
  | nil => exact List.Pairwise.nil
  | cons y l ih => exact insertBy_sorted r y _ ih

/-! ## Finished units -/

theorem finished_iff (l : List U) (st : USt) : finished l st = true ↔
    ∃ g todo, st = .leaving g todo ∧ ∀ v ∈ l, ∀ t, v.2.1 = .leaving g t → t = [] := by
  cases st with
  | on => simp [finished]
  | leaving g todo =>
    simp only [finished, List.all_eq_true, USt.leaving.injEq]
    constructor
    · intro h
      refine ⟨g, todo, ⟨rfl, rfl⟩, fun v hv t ht => ?_⟩
      have := h v hv
      rw [ht] at this
      simpa using this
    · rintro ⟨g', t', ⟨rfl, rfl⟩, h⟩ v hv
      cases hs : v.2.1 with
      | on => rfl
      | leaving g' t =>
        by_cases hg : g' = g
        · subst hg; simp [h v hv t hs]
        · simp [hg]

theorem finished_congr {l l' : List U} (h : ∀ v, v ∈ l ↔ v ∈ l') (st : USt) : finished l st = finished l' st := by
  rw [Bool.eq_iff_iff, finished_iff, finished_iff]
  simp only [h]

theorem mem_sweep {l : List U} {u : U} : u ∈ sweep l ↔ u ∈ l ∧ finished l u.2.1 = false := by
  simp [sweep, List.mem_filter]

/-- A unit that stays has an unfinished outro in its group among the units that stay. -/
theorem sweep_open (l : List U) : ∀ u ∈ sweep l, finished (sweep l) u.2.1 = false := by
  intro u hu
  obtain ⟨h1, h2⟩ := mem_sweep.1 hu
  cases hf : finished (sweep l) u.2.1 with
  | false => rfl
  | true =>
    obtain ⟨g, todo, hs, h⟩ := (finished_iff _ _).1 hf
    have : finished l u.2.1 = true := by
      refine (finished_iff _ _).2 ⟨g, todo, hs, fun v hv t ht => ?_⟩
      by_cases hv' : finished l v.2.1 = true
      · obtain ⟨g', t', e, h'⟩ := (finished_iff _ _).1 hv'
        rw [ht] at e
        obtain ⟨rfl, rfl⟩ := USt.leaving.inj e
        exact h' v hv t ht
      · exact h v (mem_sweep.2 ⟨hv, by simpa using hv'⟩) t ht
    rw [this] at h2; exact h2

theorem sweep_perm (l : List U) :
    (l.flatMap (fun u => ids u.2.2)).Perm ((sweep l).flatMap (fun u => ids u.2.2) ++ swept l) := by
  unfold sweep swept
  generalize finished l = f
  induction l with
  | nil => exact .refl _
  | cons u l ih =>
    cases h : f u.2.1
    · simp only [List.flatMap_cons, List.filter_cons, h, Bool.not_false, ite_true, Bool.false_eq_true, ite_false,
        List.append_assoc]
      exact ih.append_left _
    · simp only [List.flatMap_cons, List.filter_cons, h, Bool.not_true, ite_true, Bool.false_eq_true, ite_false]
      refine (ih.append_left _).trans ?_
      rw [← List.append_assoc, ← List.append_assoc]
      exact List.perm_append_comm.append_right _

/-! ## Numbers and events -/

/-- The node that an event is about. -/
def Ev.node : Ev → Nat
  | .create e | .intro e _ | .outro e _ | .abort e _ | .ended e _ | .gone e => e

/-- What an operation does to nodes: from the state `S` and content with the nodes `A` it gives `S'` and content
    with the nodes `B`. The numbers of new nodes are new; the events are about old or new nodes; an old node
    is still there or has been destroyed, not both; only new nodes are created. -/
structure Post (A : List Nat) (S S' : St) (B : List Nat) (evs : List Ev) : Prop where
  le : S.nid ≤ S'.nid
  nd : B.Nodup
  mem : ∀ n ∈ B, n ∈ A ∨ (S.nid ≤ n ∧ n < S'.nid)
  hist : S'.hist = S.hist ++ evs
  ev : ∀ x ∈ evs, x.node ∈ A ∨ (S.nid ≤ x.node ∧ x.node < S'.nid)
  gone : ∀ n, .gone n ∈ evs → n ∉ B
  kept : ∀ n ∈ A, n ∈ B ∨ .gone n ∈ evs
  create : ∀ n, .create n ∈ evs → S.nid ≤ n

theorem Post.nil (S : St) : Post [] S S [] [] := by
  constructor <;> simp

theorem Post.lt {A B : List Nat} {S S' : St} {evs : List Ev} (h : Post A S S' B evs)
    (hA : ∀ n ∈ A, n < S.nid) : ∀ n ∈ B, n < S'.nid := fun n hn => by
  have := h.le
  rcases h.mem n hn with h | h
  · have := hA n h; omega
  · exact h.2

theorem Post.seq {A A' B B' : List Nat} {S S1 S2 : St} {e e' : List Ev} (h : Post A S S1 B e)
    (h' : Post A' S1 S2 B' e') (hA : ∀ n ∈ A ++ A', n < S.nid) (hd : (A ++ A').Nodup) :
    Post (A ++ A') S S2 (B ++ B') (e ++ e') := by
  have l1 := h.le
  have l2 := h'.le
  have d : ∀ n ∈ A, n ∉ A' := fun n h1 h2 => (List.nodup_append.1 hd).2.2 n h1 n h2 rfl
  have hB : ∀ n ∈ B, n ∉ A' ∧ n < S1.nid := fun n hn => by
    rcases h.mem n hn with hn | hn
    · have := hA n (List.mem_append_left _ hn)
      exact ⟨d n hn, by omega⟩
    · exact ⟨fun h2 => by have := hA n (List.mem_append_right _ h2); omega, hn.2⟩
  have hB' : ∀ n ∈ B', n ∈ A' ∨ (S1.nid ≤ n ∧ n < S2.nid) := h'.mem
  have hBB : ∀ n ∈ B, n ∉ B' := fun n h1 h2 => by
    obtain ⟨g1, g2⟩ := hB n h1
    rcases hB' n h2 with h3 | h3
    · exact g1 h3
    · omega
  refine ⟨by omega, List.nodup_append.2 ⟨h.nd, h'.nd, fun a ha b hb e => hBB a ha (e ▸ hb)⟩, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro n hn
    rcases List.mem_append.1 hn with hn | hn
    · exact (h.mem n hn).imp (List.mem_append_left _) (fun h => ⟨h.1, by omega⟩)
    · exact (h'.mem n hn).imp (List.mem_append_right _) (fun h => ⟨by omega, h.2⟩)
  · rw [h'.hist, h.hist, List.append_assoc]
  · intro x hx
    rcases List.mem_append.1 hx with hn | hn
    · exact (h.ev x hn).imp (List.mem_append_left _) (fun h => ⟨h.1, by omega⟩)
    · exact (h'.ev x hn).imp (List.mem_append_right _) (fun h => ⟨by omega, h.2⟩)
  · intro n hn hn'
    rcases List.mem_append.1 hn with hn | hn <;> rcases List.mem_append.1 hn' with hn' | hn'
    · exact h.gone n hn hn'
    · rcases h.ev _ hn with h3 | h3 <;> rcases hB' n hn' with h4 | h4
      · exact d n h3 h4
      · have := hA n (List.mem_append_left _ h3); omega
      · have := hA n (List.mem_append_right _ h4); simp only [Ev.node] at h3; omega
      · simp only [Ev.node] at h3; omega
    · rcases h'.ev _ hn with h3 | h3
      · exact (hB n hn').1 h3
      · have := (hB n hn').2; simp only [Ev.node] at h3; omega
    · exact h'.gone n hn hn'
  · intro n hn
    rcases List.mem_append.1 hn with hn | hn
    · exact (h.kept n hn).imp (List.mem_append_left _) (List.mem_append_left _)
    · exact (h'.kept n hn).imp (List.mem_append_right _) (List.mem_append_right _)
  · intro n hn
    rcases List.mem_append.1 hn with hn | hn
    · exact h.create n hn
    · have := h'.create n hn; omega

/-- An old node that stays, before the content. -/
theorem Post.cons {A B : List Nat} {S S' : St} {evs : List Ev} (h : Post A S S' B evs) {m : Nat}
    (hm : m < S.nid) (hA : m ∉ A) : Post (m :: A) S S' (m :: B) evs := by
  have hB : m ∉ B := fun h' => by
    rcases h.mem m h' with h | h
    · exact hA h
    · omega
  refine ⟨h.le, List.nodup_cons.2 ⟨hB, h.nd⟩, ?_, h.hist, ?_, ?_, ?_, h.create⟩
  · intro n hn
    rcases List.mem_cons.1 hn with rfl | hn
    · exact .inl List.mem_cons_self
    · exact (h.mem n hn).imp (List.mem_cons_of_mem _) id
  · intro x hx
    exact (h.ev x hx).imp (List.mem_cons_of_mem _) id
  · intro n hn hn'
    rcases List.mem_cons.1 hn' with rfl | hn'
    · rcases h.ev _ hn with h | h
      · exact hA h
      · simp only [Ev.node] at h; omega
    · exact h.gone n hn hn'
  · intro n hn
    rcases List.mem_cons.1 hn with rfl | hn
    · exact .inl List.mem_cons_self
    · exact (h.kept n hn).imp (List.mem_cons_of_mem _) id

/-- A new node before new content. -/
theorem Post.new {B : List Nat} {S S' : St} {evs evs0 : List Ev} (h : Post [] (S.next.emit evs0) S' B evs)
    (h0 : ∀ x ∈ evs0, x.node = S.nid ∧ ∀ n, x ≠ .gone n) : Post [] S S' (S.nid :: B) (evs0 ++ evs) := by
  have l := h.le
  simp only [St.next, St.emit] at l
  have hB : ∀ n ∈ B, S.nid + 1 ≤ n ∧ n < S'.nid := fun n hn => by
    rcases h.mem n hn with h | h
    · simp at h
    · exact h
  refine ⟨by omega, List.nodup_cons.2 ⟨fun h' => by have := hB _ h'; omega, h.nd⟩, ?_, ?_, ?_, ?_, by simp, ?_⟩
  · intro n hn
    rcases List.mem_cons.1 hn with rfl | hn
    · exact .inr ⟨Nat.le_refl _, by omega⟩
    · exact .inr ⟨by have := hB n hn; omega, (hB n hn).2⟩
  · rw [h.hist]; simp [St.next, St.emit]
  · intro x hx
    rcases List.mem_append.1 hx with hx | hx
    · rw [(h0 x hx).1]; exact .inr ⟨Nat.le_refl _, by omega⟩
    · rcases h.ev x hx with h | h
      · simp at h
      · simp only [St.next, St.emit] at h; exact .inr ⟨by omega, h.2⟩
  · intro n hn hn'
    rcases List.mem_append.1 hn with hn | hn
    · exact (h0 _ hn).2 n rfl
    · rcases List.mem_cons.1 hn' with rfl | hn'
      · rcases h.ev _ hn with h | h
        · simp at h
        · simp only [St.next, St.emit, Ev.node] at h; omega
      · exact h.gone n hn hn'
  · intro n hn
    rcases List.mem_append.1 hn with hn | hn
    · have := (h0 _ hn).1; simp only [Ev.node] at this; omega
    · have := h.create n hn; simp only [St.next, St.emit] at this; omega

/-- Events before an operation, about its old nodes. -/
theorem Post.front {A B : List Nat} {S S' : St} {evs evs0 : List Ev} (h : Post A (S.emit evs0) S' B evs)
    (h0 : ∀ x ∈ evs0, x.node ∈ A ∧ (∀ n, x ≠ .gone n) ∧ ∀ n, x ≠ .create n) : Post A S S' B (evs0 ++ evs) := by
  refine ⟨h.le, h.nd, h.mem, by rw [h.hist]; simp [St.emit], ?_, ?_, ?_, ?_⟩
  · intro x hx
    rcases List.mem_append.1 hx with hx | hx
    · exact .inl (h0 x hx).1
    · exact h.ev x hx
  · intro n hn
    rcases List.mem_append.1 hn with hn | hn
    · exact absurd rfl ((h0 _ hn).2.1 n)
    · exact h.gone n hn
  · intro n hn
    exact (h.kept n hn).imp id (List.mem_append_right _)
  · intro n hn
    rcases List.mem_append.1 hn with hn | hn
    · exact absurd rfl ((h0 _ hn).2.2 n)
    · exact h.create n hn

/-- The outro group of the operation takes a number. -/
theorem Post.next {A B : List Nat} {S S' : St} {evs : List Ev} (h : Post A S.next S' B evs) : Post A S S' B evs := by
  have l := h.le
  simp only [St.next] at l
  exact ⟨by omega, h.nd, fun n hn => (h.mem n hn).imp id (fun h => by simp only [St.next] at h; omega), h.hist,
    fun x hx => (h.ev x hx).imp id (fun h => by simp only [St.next] at h; omega), h.gone, h.kept,
    fun n hn => by have := h.create n hn; simp only [St.next] at this; omega⟩

/-- Some of the nodes are destroyed at the end. -/
theorem Post.back {A B B' G : List Nat} {S S' : St} {evs : List Ev} (h : Post A S S' B evs)
    (hp : B.Perm (B' ++ G)) : Post A S (S'.emit (G.map .gone)) B' (evs ++ G.map .gone) := by
  have hn := (hp.nodup_iff).1 h.nd
  obtain ⟨n1, n2, n3⟩ := List.nodup_append.1 hn
  refine ⟨h.le, n1, fun n hn => h.mem n (hp.mem_iff.2 (List.mem_append_left _ hn)), ?_, ?_, ?_, ?_, ?_⟩
  · simp [St.emit, h.hist]
  · intro x hx
    rcases List.mem_append.1 hx with hx | hx
    · exact h.ev x hx
    · obtain ⟨n, hn, rfl⟩ := List.mem_map.1 hx
      exact h.mem n (hp.mem_iff.2 (List.mem_append_right _ hn))
  · intro n hn hn'
    rcases List.mem_append.1 hn with hn | hn
    · exact h.gone n hn (hp.mem_iff.2 (List.mem_append_left _ hn'))
    · obtain ⟨m, hm, e⟩ := List.mem_map.1 hn
      cases e
      exact n3 _ hn' _ hm rfl
  · intro n hn
    rcases h.kept n hn with h | h
    · rcases List.mem_append.1 (hp.mem_iff.1 h) with h | h
      · exact .inl h
      · exact .inr (List.mem_append_right _ (List.mem_map_of_mem h))
    · exact .inr (List.mem_append_left _ h)
  · intro n hn
    rcases List.mem_append.1 hn with hn | hn
    · exact h.create n hn
    · simp at hn

/-! ## TransitionsOf -/

/-- TransitionsOf gives elements of the content. -/
theorem tOf_ids (p : UDir → Bool) (n : N) : ∀ (d : Bool), ∀ x ∈ tOf p d n, x.1 ∈ ids n := by
  induction n with
  | nil => simp [tOf]
  | text m e v n ih => intro d x hx; exact List.mem_cons_of_mem _ (ih d x hx)
  | el e id dirs a n iha ihn =>
    intro d x hx
    simp only [tOf, List.mem_append, List.mem_map] at hx
    simp only [ids, List.mem_cons, List.mem_append]
    rcases hx with ⟨i, _, rfl⟩ | hx | hx
    · exact .inl rfl
    · exact .inr (.inl (iha d x hx))
    · exact .inr (.inr (ihn d x hx))
  | slot b k body sc us n ihu ihn =>
    intro d x hx
    simp only [tOf, List.mem_append] at hx
    simp only [ids, List.mem_cons, List.mem_append]
    exact .inr (hx.imp (ihu _ x) (ihn _ x))
  | unit key st a n iha ihn =>
    intro d x hx
    simp only [tOf, List.mem_append] at hx
    simp only [ids, List.mem_append]
    refine hx.imp (fun h => ?_) (ihn _ x)
    split at h
    · exact iha _ x h
    · simp at h

/-! ## Creation -/

theorem emit_nil (S : St) : S.emit [] = S := by simp [St.emit]

theorem instUnits_post {f : St → Key × Scope → St × N}
    (hf : ∀ S w, ∃ evs, Post [] S (f S w).1 (ids (f S w).2) evs) : ∀ (ws : List (Key × Scope)) (S : St),
    ∃ evs, Post [] S (instUnits f S ws).1 ((instUnits f S ws).2.flatMap (fun u => ids u.2.2)) evs := by
  intro ws
  induction ws with
  | nil => intro S; exact ⟨_, Post.nil S⟩
  | cons w ws ih =>
    intro S
    obtain ⟨e1, h1⟩ := hf S w
    obtain ⟨e2, h2⟩ := ih (f S w).1
    exact ⟨_, h1.seq h2 (by simp) (by simp)⟩

/-- Creation gives new nodes. -/
theorem inst_post (ie : Bool) (t : T) : ∀ (S : St) (sc : Scope) (inn : Option Bool),
    ∃ evs, Post [] S (inst ie S sc inn t).1 (ids (inst ie S sc inn t).2) evs := by
  induction t with
  | nil => intro S sc inn; exact ⟨_, Post.nil S⟩
  | text e next ih =>
    intro S sc inn
    obtain ⟨evs, h⟩ := ih S.next sc inn
    exact ⟨[] ++ evs, Post.new (evs0 := []) (by rw [emit_nil]; exact h) (by simp)⟩
  | el id dirs kids next ihk ihn =>
    intro S sc inn
    simp only [inst]
    generalize hE : Ev.create S.nid :: _ = evs0
    obtain ⟨e1, h1⟩ := ihk (S.next.emit evs0) sc inn
    obtain ⟨e2, h2⟩ := ihn (inst ie (S.next.emit evs0) sc inn kids).1 sc inn
    refine ⟨_, Post.new (h1.seq h2 (by simp) (by simp)) ?_⟩
    subst hE
    intro x hx
    rcases List.mem_cons.1 hx with rfl | hx
    · exact ⟨rfl, by simp⟩
    · obtain ⟨i, _, rfl⟩ := List.mem_map.1 hx
      exact ⟨rfl, by simp⟩
  | slot k body next ihb ihn =>
    intro S sc inn
    simp only [inst]
    obtain ⟨e1, h1⟩ := instUnits_post (f := fun S' w => inst ie S' w.2 (some false) (body w.1.body))
      (fun S' w => ihb _ S' _ _) (k.wants sc) S.next
    obtain ⟨e2, h2⟩ := ihn (instUnits (fun S' w => inst ie S' w.2 (some false) (body w.1.body)) S.next (k.wants sc)).1 sc inn
    refine ⟨[] ++ (e1 ++ e2), Post.new (evs0 := []) ?_ (by simp)⟩
    simp only [ids_ofUnits, emit_nil]
    exact h1.seq h2 (by simp) (by simp)

/-! ## Updates -/

theorem resumed_node (st : USt) (a : N) (h : ∀ g todo, st = .leaving g todo → ∀ x ∈ todo, x.1 ∈ ids a) :
    ∀ x ∈ resumed st a, x.node ∈ ids a ∧ (∀ n, x ≠ .gone n) ∧ ∀ n, x ≠ .create n := by
  intro x hx
  cases st with
  | on => simp [resumed] at hx
  | leaving g todo =>
    simp only [resumed, List.mem_append, List.mem_map] at hx
    rcases hx with ⟨y, hy, rfl⟩ | ⟨y, hy, rfl⟩
    · exact ⟨h g todo rfl y hy, by simp, by simp⟩
    · exact ⟨tOf_ids _ _ _ y hy, by simp, by simp⟩

/-- The outros that a unit waits for are those of elements of its content. -/
def Own : N → Prop
  | .nil => True
  | .text _ _ _ n => Own n
  | .el _ _ _ a n => Own a ∧ Own n
  | .slot _ _ _ _ us n => Own us ∧ Own n
  | .unit _ st a n => (∀ g todo, st = .leaving g todo → ∀ x ∈ todo, x.1 ∈ ids a) ∧ Own a ∧ Own n

/-- The nodes of units, as `ofUnits` gives them. -/
def idsU (l : List U) : List Nat := l.flatMap fun u => ids u.2.2

theorem ids_units (n : N) : ∀ x ∈ idsU (units n), x ∈ ids n := by
  induction n with
  | unit key st a n _ ih =>
    intro x hx
    simp only [idsU, units, List.flatMap_cons, List.mem_append] at hx
    simp only [ids, List.mem_append]
    exact hx.imp id (ih x)
  | _ => simp [units, idsU]

/-- Content whose units are only in blocks; `Chain` is for the units of a block. -/
def Shape : Bool → N → Prop
  | _, .nil => True
  | u, .text _ _ _ n => u = false ∧ Shape false n
  | u, .el _ _ _ a n => u = false ∧ Shape false a ∧ Shape false n
  | u, .slot _ _ _ _ us n => u = false ∧ Shape true us ∧ Shape false n
  | u, .unit _ _ a n => u = true ∧ Shape false a ∧ Shape true n

theorem updSlot_post {k : Kind} {body : Nat → T} {sc : Scope} {us : N} {S : St} {e : List Ev}
    (h : Post (ids us) S.next (updUnits S.next (k.wants sc) S.nid us).1 (idsU (updUnits S.next (k.wants sc) S.nid us).2) e)
    (hd : (ids us).Nodup) (hl : ∀ n ∈ ids us, n < S.nid) :
    ∃ evs, Post (ids us) S (slotUpd S k body sc us).1 (idsU (slotUpd S k body sc us).2) evs := by
  obtain ⟨e2, h2⟩ := instUnits_post (f := fun S' x => inst true S' x.2 (some true) (body x.1.body))
    (fun S' w => inst_post _ _ _ _ _) (missing (k.wants sc) us) (updUnits S.next (k.wants sc) S.nid us).1
  have h3 := h.seq h2 (by simpa [St.next] using fun n hn => Nat.lt_succ_of_lt (hl n hn)) (by simpa using hd)
  rw [List.append_nil] at h3
  refine ⟨_, (h3.back (B' := idsU (slotUpd S k body sc us).2) (G := swept (k.arrange (k.wants sc) _)) ?_).next⟩
  simp only [idsU, slotUpd]
  rw [← List.flatMap_append]
  refine .trans ?_ (sweep_perm _)
  exact ((arrange_perm k _ _).symm.flatMap_right _)

/-- An update keeps old nodes or destroys them, and gives new ones new numbers. -/
theorem upd_post (n : N) :
    (Shape false n → Own n → (ids n).Nodup → ∀ (S : St) (sc : Scope), (∀ m ∈ ids n, m < S.nid) →
      ∃ evs, Post (ids n) S (upd S sc n).1 (ids (upd S sc n).2) evs) ∧
    (Shape true n → Own n → (ids n).Nodup → ∀ (S : St) (w : List (Key × Scope)) (g : Nat), (∀ m ∈ ids n, m < S.nid) →
      ∃ evs, Post (ids n) S (updUnits S w g n).1 (idsU (updUnits S w g n).2) evs) := by
  induction n with
  | nil => exact ⟨fun _ _ _ S sc _ => ⟨_, Post.nil S⟩, fun _ _ _ S w g _ => ⟨_, Post.nil S⟩⟩
  | text m e v n ih =>
    refine ⟨fun hs ho hd S sc hl => ?_, fun hs => absurd hs.1 (by simp)⟩
    simp only [ids, List.nodup_cons, List.mem_cons, forall_eq_or_imp] at hd hl
    obtain ⟨evs, h⟩ := ih.1 hs.2 ho hd.2 S sc hl.2
    exact ⟨evs, h.cons hl.1 hd.1⟩
  | el e id dirs a n iha ihn =>
    refine ⟨fun hs ho hd S sc hl => ?_, fun hs => absurd hs.1 (by simp)⟩
    simp only [ids, List.nodup_cons, List.mem_cons, forall_eq_or_imp] at hd hl
    have hd' := List.nodup_append.1 hd.2
    obtain ⟨e1, h1⟩ := iha.1 hs.2.1 ho.1 hd'.1 S sc (fun m hm => hl.2 m (List.mem_append_left _ hm))
    obtain ⟨e2, h2⟩ := ihn.1 hs.2.2 ho.2 hd'.2.1 (upd S sc a).1 sc
      (fun m hm => Nat.lt_of_lt_of_le (hl.2 m (List.mem_append_right _ hm)) h1.le)
    exact ⟨_, (h1.seq h2 hl.2 hd.2).cons hl.1 hd.1⟩
  | slot b k body sc0 us n ihu ihn =>
    refine ⟨fun hs ho hd S sc hl => ?_, fun hs => absurd hs.1 (by simp)⟩
    simp only [ids, List.nodup_cons, List.mem_cons, forall_eq_or_imp] at hd hl
    have hd' := List.nodup_append.1 hd.2
    have hlu : ∀ m ∈ ids us, m < S.nid := fun m hm => hl.2 m (List.mem_append_left _ hm)
    obtain ⟨e0, h0⟩ := ihu.2 hs.2.1 ho.1 hd'.1 S.next (k.wants sc) S.nid (fun m hm => Nat.lt_succ_of_lt (hlu m hm))
    obtain ⟨e1, h1⟩ := updSlot_post (body := body) h0 hd'.1 hlu
    obtain ⟨e2, h2⟩ := ihn.1 hs.2.2 ho.2 hd'.2.1 (slotUpd S k body sc us).1 sc
      (fun m hm => Nat.lt_of_lt_of_le (hl.2 m (List.mem_append_right _ hm)) h1.le)
    rw [upd_slot]
    simp only [ids, ids_ofUnits]
    exact ⟨_, (h1.seq h2 hl.2 hd.2).cons hl.1 hd.1⟩
  | unit key st a n iha ihn =>
    refine ⟨fun hs => absurd hs.1 (by simp), fun hs ho hd S w g hl => ?_⟩
    simp only [ids] at hd hl
    have hd' := List.nodup_append.1 hd
    have hla : ∀ m ∈ ids a, m < S.nid := fun m hm => hl m (List.mem_append_left _ hm)
    have hln : ∀ m ∈ ids n, m < S.nid := fun m hm => hl m (List.mem_append_right _ hm)
    have keep : ∀ evs0, (∀ x ∈ evs0, x.node ∈ ids a ∧ (∀ n, x ≠ .gone n) ∧ ∀ n, x ≠ .create n) →
        Post (ids a) S (S.emit evs0) (ids a) (evs0 ++ []) := fun evs0 h0 =>
      Post.front ⟨Nat.le_refl _, hd'.1, fun n hn => .inl hn, by simp, by simp, by simp, fun n hn => .inl hn, by simp⟩ h0
    simp only [updUnits]
    split
    · rename_i sc hsel
      obtain ⟨e1, h1⟩ := iha.1 hs.2.1 ho.2.1 hd'.1 (S.emit (resumed st a)) sc hla
      have h1' := h1.front (resumed_node st a ho.1)
      obtain ⟨e2, h2⟩ := ihn.2 hs.2.2 ho.2.2 hd'.2.1 (upd (S.emit (resumed st a)) sc a).1 w g
        (fun m hm => Nat.lt_of_lt_of_le (hln m hm) h1'.le)
      exact ⟨_, h1'.seq h2 hl hd⟩
    · split
      · have h1 := keep ((outs a).map (fun x => .outro x.1 x.2)) (by
          intro x hx
          obtain ⟨y, hy, rfl⟩ := List.mem_map.1 hx
          exact ⟨tOf_ids _ _ _ y hy, by simp, by simp⟩)
        obtain ⟨e2, h2⟩ := ihn.2 hs.2.2 ho.2.2 hd'.2.1 (S.emit ((outs a).map (fun x => .outro x.1 x.2))) w g hln
        exact ⟨_, h1.seq h2 hl hd⟩
      · have h1 := keep [] (by simp)
        obtain ⟨e2, h2⟩ := ihn.2 hs.2.2 ho.2.2 hd'.2.1 (S.emit []) w g hln
        rw [emit_nil] at h1 h2
        exact ⟨_, h1.seq h2 hl hd⟩

end SvelteRender.Pkg09ControlFlow10
