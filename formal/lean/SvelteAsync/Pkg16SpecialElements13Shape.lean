/-
  Annex D.9 (SvelteAsync), work package 16-special-elements-13: what creation gives.

  * `F.bare` is an instance without the numbers of its nodes, boundaries and runs. `mk_bare`: two creations of a template in the same state
    give the same instance up to these numbers, and throw the same exception: this is "as when the boundary was first created".
  * `mk_ids`: the nodes that a creation makes are new.
  * `From t0 i`: every boundary of the instance `i` has the properties, snippets and content of a boundary of the template `t0`;
    creation and every walk keep this (`walk_from`).
-/
import SvelteAsync.Pkg16SpecialElements13

namespace SvelteAsync.Pkg16SpecialElements13

open Pkg16SpecialElements12 hiding Task mount Reach

variable {σ V X : Type}

/-! ## The shape of an instance -/

/-- See the header. -/
def _root_.SvelteAsync.Pkg16SpecialElements12.F.bare : F σ V X → F σ V X
  | .nil => .nil
  | .lit _ s nx => .lit 0 s nx.bare
  | .err _ a nx => .err 0 a nx.bare
  | .text _ f d v nx => .text 0 f d v nx.bare
  | .eff q f l nx => .eff q f (l.map fun e => (e.1, 0, e.2.2)) nx.bare
  | .elem _ t k nx => .elem 0 t k.bare nx.bare
  | .ife c t ev on k nx => .ife c t ev on k.bare nx.bare
  | .bnd _ p sn t ev m k nx => .bnd 0 p sn t ev m k.bare nx.bare

/-- Two creations of a template in the same state, with the same parameters, give the same instance up to numbers, and the same exception. -/
theorem mk_bare (env : σ) (ev : Option (Args X)) : ∀ (t : T σ V X) (S1 S2 : List Nat) (s1 s2 : St V X),
    (mk env t S1 ev s1).2.1.bare = (mk env t S2 ev s2).2.1.bare ∧ (mk env t S1 ev s1).2.2 = (mk env t S2 ev s2).2.2 := by
  intro t
  induction t with
  | nil => intro S1 S2 s1 s2; exact ⟨rfl, rfl⟩
  | lit _ nx ih =>
    intro S1 S2 s1 s2
    obtain ⟨h1, h2⟩ := ih S1 S2 s1.next s2.next
    exact ⟨by simp only [mk, F.bare, h1], h2⟩
  | err nx ih =>
    intro S1 S2 s1 s2
    cases ev with
    | none => exact ih S1 S2 s1 s2
    | some a =>
      obtain ⟨h1, h2⟩ := ih S1 S2 s1.next s2.next
      exact ⟨by simp only [mk, F.bare, h1], h2⟩
  | text f nx ih =>
    intro S1 S2 s1 s2
    simp only [mk]
    split
    · exact ⟨rfl, rfl⟩
    · obtain ⟨h1, h2⟩ := ih S1 S2 s1.next s2.next
      exact ⟨by simp only [F.bare, h1], h2⟩
  | eff pre f nx ih =>
    intro S1 S2 s1 s2
    simp only [mk]
    split
    · obtain ⟨h1, h2⟩ := ih S1 S2 s1 s2
      exact ⟨by simp only [F.bare, h1], h2⟩
    · split
      · exact ⟨rfl, rfl⟩
      · next v _ =>
        obtain ⟨h1, h2⟩ := ih S1 S2 (s1.run v S1) (s2.run v S2)
        exact ⟨by simp only [F.bare, h1, Option.map_some], h2⟩
  | elem tag k nx ihk ih =>
    intro S1 S2 s1 s2
    have hk := ihk S1 S2 s1.next s2.next
    simp only [mk]
    generalize mk env k S1 ev s1.next = r1 at hk ⊢
    generalize mk env k S2 ev s2.next = r2 at hk ⊢
    obtain ⟨a1, b1, c1⟩ := r1
    obtain ⟨a2, b2, c2⟩ := r2
    obtain ⟨h1, h2⟩ := hk
    simp only at h1 h2
    subst h2
    cases c1 with
    | some y => exact ⟨by simp only [F.bare, h1], rfl⟩
    | none =>
      obtain ⟨h3, h4⟩ := ih S1 S2 a1 a2
      exact ⟨by simp only [F.bare, h1, h3], h4⟩
  | ife c k nx ihk ih =>
    intro S1 S2 s1 s2
    simp only [mk]
    split
    · exact ⟨rfl, rfl⟩
    · obtain ⟨h1, h2⟩ := ih S1 S2 s1 s2
      exact ⟨by simp only [F.bare, h1], h2⟩
    · have hk := ihk S1 S2 s1 s2
      generalize mk env k S1 ev s1 = r1 at hk ⊢
      generalize mk env k S2 ev s2 = r2 at hk ⊢
      obtain ⟨a1, b1, c1⟩ := r1
      obtain ⟨a2, b2, c2⟩ := r2
      obtain ⟨h1, h2⟩ := hk
      simp only at h1 h2
      subst h2
      cases c1 with
      | some y => exact ⟨rfl, rfl⟩
      | none =>
        obtain ⟨h3, h4⟩ := ih S1 S2 a1 a2
        exact ⟨by simp only [F.bare, h1, h3], h4⟩
  | bnd p sn k nx _ ihk ih =>
    intro S1 S2 s1 s2
    simp only [mk]
    have hk := ihk (s1.n :: S1) (s2.n :: S2) s1.next s2.next
    generalize mk env k (s1.n :: S1) ev s1.next = r1 at hk ⊢
    generalize mk env k (s2.n :: S2) ev s2.next = r2 at hk ⊢
    obtain ⟨a1, b1, c1⟩ := r1
    obtain ⟨a2, b2, c2⟩ := r2
    obtain ⟨h1, h2⟩ := hk
    simp only at h1 h2
    subst h2
    cases c1 with
    | none =>
      obtain ⟨h3, h4⟩ := ih S1 S2 a1 a2
      exact ⟨by simp only [F.bare, h1, h3], h4⟩
    | some y =>
      by_cases ha : p.able env = true
      · simp only [ha, ite_true]
        obtain ⟨h3, h4⟩ := ih S1 S2 ((a1.kill b1).take s1.n y (p.failed env)) ((a2.kill b2).take s2.n y (p.failed env))
        exact ⟨by simp only [F.bare, h3], h4⟩
      · simp only [ha]
        exact ⟨rfl, rfl⟩

/-! ## New nodes -/

theorem mk_le (env : σ) (t : T σ V X) (S : List Nat) (ev : Option (Args X)) (s : St V X) : s.n ≤ (mk env t S ev s).1.n := by
  obtain ⟨_, h⟩ := mk_adds env t S ev s
  exact h.le

/-- The nodes of a new instance are new. -/
theorem mk_ids (env : σ) (ev : Option (Args X)) : ∀ (t : T σ V X) (S : List Nat) (s : St V X), ∀ m ∈ DN.ids.go (mk env t S ev s).2.1.dom, s.n ≤ m := by
  intro t
  induction t with
  | nil => intro S s m h; simp [mk, F.dom, DN.ids.go] at h
  | lit _ nx ih =>
    intro S s m h
    simp only [mk, F.dom, DN.ids.go, DN.ids, List.cons_append, List.nil_append, List.mem_cons] at h
    rcases h with rfl | h
    · exact Nat.le_refl _
    · exact Nat.le_of_succ_le (ih S _ m h)
  | err nx ih =>
    intro S s m h
    cases ev with
    | none => exact ih S _ m h
    | some a =>
      simp only [mk, F.dom, DN.ids.go, DN.ids, List.cons_append, List.nil_append, List.mem_cons] at h
      rcases h with rfl | h
      · exact Nat.le_refl _
      · exact Nat.le_of_succ_le (ih S _ m h)
  | text f nx ih =>
    intro S s m h
    simp only [mk] at h
    split at h
    · simp [F.dom, DN.ids.go] at h
    · simp only [F.dom, DN.ids.go, DN.ids, List.cons_append, List.nil_append, List.mem_cons] at h
      rcases h with rfl | h
      · exact Nat.le_refl _
      · exact Nat.le_of_succ_le (ih S _ m h)
  | eff pre f nx ih =>
    intro S s m h
    simp only [mk] at h
    split at h
    · exact ih S _ m h
    · split at h
      · simp [F.dom, DN.ids.go] at h
      · exact Nat.le_of_succ_le (ih S _ m h)
  | elem tag k nx ihk ih =>
    intro S s m h
    have h1 := ihk S s.next m
    have h2 := mk_le env k S ev s.next
    have h3 : s.next.n = s.n + 1 := rfl
    simp only [mk] at h
    split at h <;> rename_i he <;> rw [he] at h1 h2 <;>
      simp only [F.dom, DN.ids.go, DN.ids, List.cons_append, List.mem_cons, List.mem_append, List.append_nil] at h h1 h2
    · rcases h with rfl | h
      · exact Nat.le_refl _
      · have := h1 h; omega
    · rcases h with rfl | h | h
      · exact Nat.le_refl _
      · have := h1 h; omega
      · have := ih S _ m h; omega
  | ife c k nx ihk ih =>
    intro S s m h
    simp only [mk] at h
    split at h
    · simp [F.dom, DN.ids.go] at h
    · exact ih S _ m (by simpa [F.dom] using h)
    · have h1 := ihk S s m
      have h2 := mk_le env k S ev s
      split at h <;> rename_i he <;> rw [he] at h1 h2
      · simp [F.dom, DN.ids.go] at h
      · simp only [F.dom, ids_append, List.mem_append] at h h1 h2
        rcases h with h | h
        · exact h1 h
        · exact Nat.le_trans h2 (ih S _ m h)
  | bnd p sn k nx _ ihk ih =>
    intro S s m h
    have h1 := ihk (s.n :: S) s.next m
    have h2 := mk_le env k (s.n :: S) ev s.next
    have h3 : s.next.n = s.n + 1 := rfl
    simp only [mk] at h
    split at h <;> rename_i he <;> rw [he] at h1 h2 <;> simp only at h1 h2
    · simp only [F.dom, ids_append, List.mem_append] at h
      rcases h with h | h
      · have := h1 h; omega
      · have := ih S _ m h; omega
    · split at h
      · have := ih S _ m (by simpa [F.dom] using h)
        simp only [St.take, St.kill] at this
        omega
      · simp [F.dom, DN.ids.go] at h

/-- A node of a document in which boundary `b` shows the nodes `D` is one of `D`, or a node outside the boundary. -/
theorem ids_fill {b : Nat} {D : List (DN V X)} {m : Nat} : ∀ {i : F σ V X} {S : List Nat}, i.bids.Nodup → b ∉ S → m ∈ DN.ids.go (fill b D i) →
    m ∈ DN.ids.go D ∨ ∃ T, At i S false m T ∧ b ∉ T
  | .nil, _, _, _, h => by simp [fill, DN.ids.go] at h
  | .lit _ _ nx, S, hn, hS, h | .err _ _ nx, S, hn, hS, h | .text _ _ _ _ nx, S, hn, hS, h => by
    simp only [fill, DN.ids.go, DN.ids, List.cons_append, List.nil_append, List.mem_cons] at h
    rcases h with rfl | h
    · exact .inr ⟨S, .inl ⟨rfl, rfl, rfl⟩, hS⟩
    · exact (ids_fill (i := nx) hn hS h).imp id fun ⟨T, h1, h2⟩ => ⟨T, .inr h1, h2⟩
  | .eff _ _ none nx, _, hn, hS, h => ids_fill (i := nx) hn hS h
  | .eff _ _ (some _) nx, _, hn, hS, h => (ids_fill (i := nx) hn hS h).imp id fun ⟨T, h1, h2⟩ => ⟨T, .inr h1, h2⟩
  | .elem _ _ k nx, S, hn, hS, h => by
    obtain ⟨n1, n2, _⟩ := List.nodup_append.1 hn
    simp only [fill, DN.ids.go, DN.ids, List.cons_append, List.mem_cons, List.mem_append] at h
    rcases h with rfl | h | h
    · exact .inr ⟨S, .inl ⟨rfl, rfl, rfl⟩, hS⟩
    · exact (ids_fill n1 hS h).imp id fun ⟨T, h1, h2⟩ => ⟨T, .inr (.inl h1), h2⟩
    · exact (ids_fill n2 hS h).imp id fun ⟨T, h1, h2⟩ => ⟨T, .inr (.inr h1), h2⟩
  | .ife _ _ _ _ k nx, S, hn, hS, h => by
    obtain ⟨n1, n2, _⟩ := List.nodup_append.1 hn
    simp only [fill, ids_append, List.mem_append] at h
    rcases h with h | h
    · exact (ids_fill n1 hS h).imp id fun ⟨T, h1, h2⟩ => ⟨T, .inl h1, h2⟩
    · exact (ids_fill n2 hS h).imp id fun ⟨T, h1, h2⟩ => ⟨T, .inr h1, h2⟩
  | .bnd c _ _ _ _ _ k nx, S, hn, hS, h => by
    obtain ⟨n0, n2, _⟩ := List.nodup_append.1 (show (c :: k.bids ++ nx.bids).Nodup from hn)
    simp only [fill, ids_append, List.mem_append] at h
    rcases h with h | h
    · split at h
      · exact .inl h
      · next hc =>
        exact (ids_fill (List.nodup_cons.1 n0).2 (S := c :: S) (by simp only [List.mem_cons, not_or]; exact ⟨fun e => hc e.symm, hS⟩) h).imp id fun ⟨T, h1, h2⟩ => ⟨T, .inl h1, h2⟩
    · exact (ids_fill n2 hS h).imp id fun ⟨T, h1, h2⟩ => ⟨T, .inr h1, h2⟩

/-- A boundary after `put`. -/
theorem look_put {b : Nat} {m : Mode X} {k' : F σ V X} : ∀ {i : F σ V X} {S : List Nat} {d : Nd σ V X}, i.bids.Nodup → look b i S = some d →
    look b (put b m k' i) S = some { d with m := m, k := k' }
  | .nil, _, _, _, h => by simp [look] at h
  | .lit _ _ nx, _, _, hn, h | .err _ _ nx, _, _, hn, h | .text _ _ _ _ nx, _, _, hn, h | .eff _ _ _ nx, _, _, hn, h => look_put (i := nx) hn h
  | .elem _ _ k nx, S, d, hn, h | .ife _ _ _ _ k nx, S, d, hn, h => by
    obtain ⟨n1, n2, _⟩ := List.nodup_append.1 hn
    simp only [look, Option.or_eq_some_iff] at h
    simp only [put, look]
    rcases h with h | ⟨h0, h⟩
    · rw [look_put n1 h, Option.some_or]
    · rw [put_absent (look_none.1 h0), h0, look_put n2 h, Option.none_or]
  | .bnd c p sn t ev m0 k nx, S, d, hn, h => by
    obtain ⟨n0, n2, _⟩ := List.nodup_append.1 (show (c :: k.bids ++ nx.bids).Nodup from hn)
    simp only [look] at h
    simp only [put]
    split at h
    · next hc => cases h; simp only [ite_eq_left hc, look]
    · next hc =>
      simp only [ite_eq_right hc, look]
      simp only [Option.or_eq_some_iff, Option.map_eq_some_iff, Option.map_eq_none_iff] at h
      rcases h with ⟨d', h, rfl⟩ | ⟨h0, h⟩
      · rw [look_put (List.nodup_cons.1 n0).2 h, Option.map_some, Option.some_or]
      · rw [put_absent (look_none.1 h0), h0, look_put n2 h, Option.map_none, Option.none_or]

/-! ## The template of an instance -/

/-- `t.has q`: the template has a boundary with these properties, snippets and content, also in snippets and in other boundaries. -/
def _root_.SvelteAsync.Pkg16SpecialElements12.T.has : T σ V X → Props σ X × (Nat → T σ V X) × T σ V X → Prop
  | .nil, _ => False
  | .lit _ nx, q | .err nx, q | .text _ nx, q | .eff _ _ nx, q => nx.has q
  | .elem _ k nx, q | .ife _ k nx, q => k.has q ∨ nx.has q
  | .bnd p sn k nx, q => q = (p, sn, k) ∨ (∃ j, (sn j).has q) ∨ k.has q ∨ nx.has q

/-- A part of the template `t0`. -/
def Part (t0 t : T σ V X) : Prop := ∀ q, t.has q → t0.has q

/-- See the header. -/
def From (t0 : T σ V X) : F σ V X → Prop
  | .nil => True
  | .lit _ _ nx | .err _ _ nx | .text _ _ _ _ nx | .eff _ _ _ nx => From t0 nx
  | .elem _ _ k nx => From t0 k ∧ From t0 nx
  | .ife _ t _ _ k nx => Part t0 t ∧ From t0 k ∧ From t0 nx
  | .bnd _ p sn t _ _ k nx => (t0.has (p, sn, t) ∧ Part t0 t ∧ ∀ j, Part t0 (sn j)) ∧ From t0 k ∧ From t0 nx

theorem from_look {t0 : T σ V X} {b : Nat} : ∀ {i : F σ V X} {S : List Nat} {d : Nd σ V X}, From t0 i → look b i S = some d →
    t0.has (d.p, d.sn, d.t)
  | .nil, _, _, _, h => by simp [look] at h
  | .lit _ _ nx, _, _, hf, h | .err _ _ nx, _, _, hf, h | .text _ _ _ _ nx, _, _, hf, h | .eff _ _ _ nx, _, _, hf, h => from_look (i := nx) hf h
  | .elem _ _ k nx, S, d, hf, h => by
    simp only [look, Option.or_eq_some_iff] at h
    exact h.elim (from_look hf.1) fun h => from_look hf.2 h.2
  | .ife _ _ _ _ k nx, S, d, hf, h => by
    simp only [look, Option.or_eq_some_iff] at h
    exact h.elim (from_look hf.2.1) fun h => from_look hf.2.2 h.2
  | .bnd c p sn t ev m0 k nx, S, d, hf, h => by
    simp only [look] at h
    split at h
    · cases h; exact hf.1.1
    · simp only [Option.or_eq_some_iff, Option.map_eq_some_iff] at h
      rcases h with ⟨d', h, rfl⟩ | ⟨_, h⟩
      · have := from_look hf.2.1 h; exact this
      · exact from_look hf.2.2 h

theorem from_app {t0 : T σ V X} : ∀ {i j : F σ V X}, From t0 i → From t0 j → From t0 (i.app j)
  | .nil, _, _, h => h
  | .lit _ _ nx, _, h, hj | .err _ _ nx, _, h, hj | .text _ _ _ _ nx, _, h, hj | .eff _ _ _ nx, _, h, hj => from_app (i := nx) h hj
  | .elem _ _ _ _, _, h, hj => ⟨h.1, from_app h.2 hj⟩
  | .ife _ _ _ _ _ _, _, h, hj | .bnd _ _ _ _ _ _ _ _, _, h, hj => ⟨h.1, h.2.1, from_app h.2.2 hj⟩

theorem mk_from (env : σ) {t0 : T σ V X} (ev : Option (Args X)) : ∀ (t : T σ V X) (S : List Nat) (s : St V X), Part t0 t → From t0 (mk env t S ev s).2.1 := by
  intro t
  induction t with
  | nil => intro S s _; trivial
  | lit _ nx ih => intro S s h; exact ih S _ h
  | err nx ih =>
    intro S s h
    cases ev with
    | none => exact ih S _ h
    | some a => exact ih S _ h
  | text f nx ih =>
    intro S s h
    simp only [mk]
    split
    · trivial
    · exact ih S _ h
  | eff pre f nx ih =>
    intro S s h
    simp only [mk]
    split
    · exact ih S _ h
    · split
      · trivial
      · exact ih S _ h
  | elem tag k nx ihk ih =>
    intro S s h
    have h1 := ihk S s.next fun q hq => h q (.inl hq)
    simp only [mk]
    split <;> rename_i he <;> rw [he] at h1
    · exact ⟨h1, trivial⟩
    · exact ⟨h1, ih S _ fun q hq => h q (.inr hq)⟩
  | ife c k nx ihk ih =>
    intro S s h
    have hk : Part t0 k := fun q hq => h q (.inl hq)
    have h1 := ihk S s hk
    simp only [mk]
    split
    · trivial
    · exact ⟨hk, trivial, ih S _ fun q hq => h q (.inr hq)⟩
    · split <;> rename_i he <;> rw [he] at h1
      · trivial
      · exact ⟨hk, h1, ih S _ fun q hq => h q (.inr hq)⟩
  | bnd p sn k nx _ ihk ih =>
    intro S s h
    have hb : t0.has (p, sn, k) ∧ Part t0 k ∧ ∀ j, Part t0 (sn j) :=
      ⟨h _ (.inl rfl), fun q hq => h q (.inr (.inr (.inl hq))), fun j q hq => h q (.inr (.inl ⟨j, hq⟩))⟩
    have hn : Part t0 nx := fun q hq => h q (.inr (.inr (.inr hq)))
    have h1 := ihk (s.n :: S) s.next hb.2.1
    simp only [mk]
    split <;> rename_i he <;> rw [he] at h1
    · exact ⟨hb, h1, ih S _ hn⟩
    · split
      · exact ⟨hb, trivial, ih S _ hn⟩
      · trivial

theorem hy_from (srv : Nat → Option X) (env : σ) {t0 : T σ V X} : ∀ (t : T σ V X) (S : List Nat) (ev : Option (Args X)) (s : St V X), Part t0 t →
    From t0 (hy srv env t S ev s).2.1 := by
  intro t
  induction t with
  | nil => intro S ev s _; trivial
  | lit _ nx ih => intro S ev s h; exact ih S ev _ h
  | err nx ih =>
    intro S ev s h
    cases ev with
    | none => exact ih S _ _ h
    | some a => exact ih S _ _ h
  | text f nx ih =>
    intro S ev s h
    simp only [hy]
    split
    · trivial
    · exact ih S ev _ h
  | eff pre f nx ih =>
    intro S ev s h
    simp only [hy]
    split
    · exact ih S ev _ h
    · split
      · trivial
      · exact ih S ev _ h
  | elem tag k nx ihk ih =>
    intro S ev s h
    have h1 := ihk S ev s.next fun q hq => h q (.inl hq)
    simp only [hy]
    split <;> rename_i he <;> rw [he] at h1
    · exact ⟨h1, trivial⟩
    · exact ⟨h1, ih S ev _ fun q hq => h q (.inr hq)⟩
  | ife c k nx ihk ih =>
    intro S ev s h
    have hk : Part t0 k := fun q hq => h q (.inl hq)
    have h1 := ihk S ev s hk
    simp only [hy]
    split
    · trivial
    · exact ⟨hk, trivial, ih S ev _ fun q hq => h q (.inr hq)⟩
    · split <;> rename_i he <;> rw [he] at h1
      · trivial
      · exact ⟨hk, h1, ih S ev _ fun q hq => h q (.inr hq)⟩
  | bnd p sn k nx ihs ihk ih =>
    intro S ev s h
    have hb : t0.has (p, sn, k) ∧ Part t0 k ∧ ∀ j, Part t0 (sn j) :=
      ⟨h _ (.inl rfl), fun q hq => h q (.inr (.inr (.inl hq))), fun j q hq => h q (.inr (.inl ⟨j, hq⟩))⟩
    have hn : Part t0 nx := fun q hq => h q (.inr (.inr (.inr hq)))
    simp only [hy]
    split
    · next v _ =>
      split
      · trivial
      · next s' k' he =>
        refine ⟨hb, ?_, ih S ev _ hn⟩
        split at he
        · next j _ =>
          have := ihs j (s.n :: S) (some (v, s.n + 1)) s.next.next (hb.2.2 j)
          rw [he] at this
          exact this
        · cases he; trivial
    · have h1 := ihk (s.n :: S) ev s.next hb.2.1
      split <;> rename_i he <;> rw [he] at h1
      · exact ⟨hb, h1, ih S ev _ hn⟩
      · split
        · exact ⟨hb, trivial, ih S ev _ hn⟩
        · trivial

variable [DecidableEq V]

omit [DecidableEq V] in
theorem act_from (env : σ) {t0 : T σ V X} (b : Nat) (p : Props σ X) (sn : Nat → T σ V X) (t : T σ V X) (ev : Option (Args X)) (S : List Nat) (m : Mode X)
    {k : F σ V X} (s : St V X) (a : Act X) (hk : From t0 k) (ht : Part t0 t) (hs : ∀ j, Part t0 (sn j)) :
    From t0 (doAct env b p sn t ev S m k s a).2.2.1 := by
  cases a with
  | raise y => exact hk
  | take y => trivial
  | «show» n a j =>
    have h1 := mk_from env (some a) (sn j) (b :: S) s (hs j)
    simp only [doAct]
    split <;> rename_i he <;> rw [he] at h1
    · exact from_app hk h1
    · exact hk
  | reset =>
    have h1 := mk_from env ev t (b :: S) (s.kill k) ht
    simp only [doAct]
    split <;> rename_i he <;> rw [he] at h1
    · exact h1
    · split <;> trivial

/-- Every walk keeps the template of the instance. -/
theorem walk_from (env : σ) (ph : Phase X) {t0 : T σ V X} : ∀ (i : F σ V X) (S : List Nat) (s : St V X), From t0 i → From t0 (walk env ph i S s).2.1 := by
  intro i
  induction i with
  | nil => intro S s _; trivial
  | lit _ _ nx ih | err _ _ nx ih => intro S s h; exact ih S s h
  | text j f d v nx ih =>
    intro S s h
    simp only [walk]
    split
    · split
      · exact h
      · exact ih S _ h
    · exact ih S _ h
  | eff pre f l nx ih =>
    intro S s h
    simp only [walk]
    split
    · split
      · exact h
      · exact ih S _ h
    · exact ih S _ h
  | elem j tag k nx ihk ih =>
    intro S s h
    have h1 := ihk S s h.1
    simp only [walk]
    split <;> rename_i he <;> rw [he] at h1
    · exact ⟨h1, h.2⟩
    · exact ⟨h1, ih S _ h.2⟩
  | ife c t ev on k nx ihk ih =>
    intro S s h
    have key : ∀ r : St V X × Bool × F σ V X × Option X, From t0 r.2.2.1 → From t0 (match r with
        | (s', on', k', some y) => (s', F.ife c t ev on' k' nx, some y)
        | (s', on', k', none) =>
          let r := walk env ph nx S s'
          ((r.1, F.ife c t ev on' k' r.2.1, r.2.2) : Res σ V X)).2.1 := by
      rintro ⟨s', on', k', e⟩ hr
      cases e with
      | some y => exact ⟨h.1, hr, h.2.2⟩
      | none => exact ⟨h.1, hr, ih S _ h.2.2⟩
    simp only [walk]
    refine key _ ?_
    split
    · exact h.2.1
    · cases on with
      | true => exact ihk S s h.2.1
      | false =>
        have h1 := mk_from env ev t S (s.kill k) h.1
        simp only
        split <;> rename_i hm <;> rw [hm] at h1
        · exact h1
        · trivial
    · cases on with
      | true => trivial
      | false => exact ihk S s h.2.1
  | bnd b p sn t ev m k nx ihk ih =>
    intro S s h
    have key : ∀ r : BRes σ V X, From t0 r.2.2.1 → From t0 (match r with
        | (s', m', k', some y) => (s', F.bnd b p sn t ev m' k' nx, some y)
        | (s', m', k', none) =>
          let r := walk env ph nx S s'
          ((r.1, F.bnd b p sn t ev m' k' r.2.1, r.2.2) : Res σ V X)).2.1 := by
      rintro ⟨s', m', k', e⟩ hr
      cases e with
      | some y => exact ⟨h.1, hr, h.2.2⟩
      | none => exact ⟨h.1, hr, ih S _ h.2.2⟩
    simp only [walk]
    cases ph.act b with
    | some a => exact key _ (act_from env b p sn t ev S m s a h.2.1 h.1.2.1 h.1.2.2)
    | none =>
      refine key _ ?_
      have h1 := ihk (b :: S) s h.2.1
      generalize walk env ph k (b :: S) s = r at h1 ⊢
      obtain ⟨s', k', e⟩ := r
      cases e with
      | none => exact h1
      | some y =>
        simp only [Pkg16SpecialElements12.guard]
        split
        · trivial
        · exact h1

end SvelteAsync.Pkg16SpecialElements13
