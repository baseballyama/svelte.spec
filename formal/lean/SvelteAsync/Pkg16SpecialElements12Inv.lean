/-
  Annex D.9 (SvelteAsync), work package 16-special-elements-12: what every operation of
  Pkg16SpecialElements12.lean does to the effects, the nodes and the boundaries of an instance.

  `Inv Old s A` relates the log of `s` to the nodes and the live runs of effects `A` of the page: a run whose teardown function
  has not run is one of a live effect (`led`); when a boundary took an exception, no effect in it was live (`clean`); and
  what is in the boundary now was created later (`fresh`). A node is in one place only (`uniq`), and it is one of `Old` (`org`): with the
  nodes of an earlier page and all later numbers as `Old`, nodes do not move from one boundary to another.
-/
import SvelteAsync.Pkg16SpecialElements12

namespace SvelteAsync.Pkg16SpecialElements12

variable {σ V X : Type} {Old : Nat → List Nat → Prop}

/-- What an instance consists of: `At i S q m T`: the instance `i`, inside the boundaries `S`, has the node (`q = false`) or
    the live run of an effect (`q = true`) with number `m`, inside the boundaries `T`. -/
def At : F σ V X → List Nat → Bool → Nat → List Nat → Prop
  | .nil, _, _, _, _ => False
  | .lit i _ nx, S, q, m, T | .err i _ nx, S, q, m, T | .text i _ _ _ nx, S, q, m, T =>
    (q = false ∧ m = i ∧ T = S) ∨ At nx S q m T
  | .eff _ _ none nx, S, q, m, T => At nx S q m T
  | .eff _ _ (some (_, r, _)) nx, S, q, m, T => (q = true ∧ m = r ∧ T = S) ∨ At nx S q m T
  | .elem i _ k nx, S, q, m, T => (q = false ∧ m = i ∧ T = S) ∨ At k S q m T ∨ At nx S q m T
  | .ife _ _ _ _ k nx, S, q, m, T => At k S q m T ∨ At nx S q m T
  | .bnd b _ _ _ _ _ k nx, S, q, m, T => At k (b :: S) q m T ∨ At nx S q m T

/-- The nodes and live runs of a page or a part of it. -/
abbrev Atoms := Bool → Nat → List Nat → Prop

/-- See the header. -/
structure Inv (Old : Nat → List Nat → Prop) (s : St V X) (A : Atoms) : Prop where
  led : ∀ r v S, .ran r v S ∈ s.log → (∃ w, .td r w ∈ s.log) ∨ A true r S
  clean : ∀ l1 t l2, s.log = l1 ++ .took t :: l2 → ∀ r v S, .ran r v S ∈ l1 → t.b ∈ S → ∃ w, .td r w ∈ l1
  fresh : ∀ t, .took t ∈ s.log → ∀ q m T, A q m T → t.b ∈ T → t.n ≤ m
  lt : ∀ q m T, A q m T → m < s.n ∧ ∀ b ∈ T, b < s.n
  tlt : ∀ t, .took t ∈ s.log → t.n < s.n ∧ t.b < s.n
  uniq : ∀ m T T', A false m T → A false m T' → T = T'
  org : ∀ m T, A false m T → Old m T
  new : ∀ m T, s.n ≤ m → Old m T

/-- No condition on the nodes. -/
abbrev AnyOld : Nat → List Nat → Prop := fun _ _ => True

theorem Inv.sub {s : St V X} {A B : Atoms} (h : Inv Old s A) (h1 : ∀ q m T, B q m T → A q m T)
    (h2 : ∀ m T, A true m T → B true m T) : Inv Old s B :=
  ⟨fun r v S hr => (h.led r v S hr).imp id (h2 _ _), h.clean, fun t ht q m T hb => h.fresh t ht q m T (h1 _ _ _ hb),
    fun q m T hb => h.lt q m T (h1 _ _ _ hb), h.tlt,
    fun m T T' ha hb => h.uniq m T T' (h1 _ _ _ ha) (h1 _ _ _ hb), fun m T ha => h.org m T (h1 _ _ _ ha), h.new⟩

theorem Inv.congr {s : St V X} {A B : Atoms} (h : Inv Old s A) (h1 : ∀ q m T, A q m T ↔ B q m T) : Inv Old s B :=
  h.sub (fun q m T => (h1 q m T).2) (fun m T => (h1 _ m T).1)

theorem Inv.next {s : St V X} {A : Atoms} (h : Inv Old s A) : Inv Old s.next A :=
  ⟨h.led, h.clean, h.fresh,
    fun q m T ha => ⟨Nat.lt_succ_of_lt (h.lt q m T ha).1, fun b hb => Nat.lt_succ_of_lt ((h.lt q m T ha).2 b hb)⟩,
    fun t ht => ⟨Nat.lt_succ_of_lt (h.tlt t ht).1, Nat.lt_succ_of_lt (h.tlt t ht).2⟩,
    h.uniq, h.org, fun m T hm => h.new m T (Nat.le_of_succ_le hm)⟩

/-- Events other than runs and exceptions taken. -/
def Ev.calm : Ev V X → Bool
  | .ran _ _ _ | .took _ => false
  | _ => true

theorem split_took {l l' : List (Ev V X)} (hc : ∀ e ∈ l', Ev.calm e = true) {l1 l2 : List (Ev V X)} {t : Task X}
    (h : l ++ l' = l1 ++ .took t :: l2) : ∃ l2', l = l1 ++ .took t :: l2' := by
  rcases List.append_eq_append_iff.1 h with ⟨a, h1, h2⟩ | ⟨a, h1, h2⟩
  · have : Ev.took t ∈ l' := by rw [h2]; simp
    exact absurd (hc _ this) (by simp [Ev.calm])
  · cases a with
    | nil =>
      have : Ev.took t ∈ l' := by simp at h2; rw [← h2]; simp
      exact absurd (hc _ this) (by simp [Ev.calm])
    | cons e a =>
      simp only [List.cons_append, List.cons.injEq] at h2
      exact ⟨a, by rw [h1, h2.1]⟩

theorem Inv.append {s : St V X} {A : Atoms} (h : Inv Old s A) {l : List (Ev V X)} (hc : ∀ e ∈ l, Ev.calm e = true) :
    Inv Old { s with log := s.log ++ l } A := by
  refine ⟨fun r v S hr => ?_, fun l1 t l2 he => ?_, fun t ht => ?_, h.lt, fun t ht => ?_, h.uniq, h.org, h.new⟩
  · rcases List.mem_append.1 hr with hr | hr
    · exact (h.led r v S hr).imp (fun ⟨w, hw⟩ => ⟨w, List.mem_append_left _ hw⟩) id
    · exact absurd (hc _ hr) (by simp [Ev.calm])
  · obtain ⟨l2', h'⟩ := split_took hc he
    exact h.clean l1 t l2' h'
  · rcases List.mem_append.1 ht with ht | ht
    · exact h.fresh t ht
    · exact absurd (hc _ ht) (by simp [Ev.calm])
  · rcases List.mem_append.1 ht with ht | ht
    · exact h.tlt t ht
    · exact absurd (hc _ ht) (by simp [Ev.calm])

theorem Inv.emit {s : St V X} {A : Atoms} (h : Inv Old s A) {e : Ev V X} (hc : e.calm = true) : Inv Old (s.emit e) A :=
  h.append (l := [e]) (by simpa using hc)

/-- A new node. -/
theorem Inv.node {s : St V X} {A : Atoms} (h : Inv Old s A) {S : List Nat} (hS : ∀ b ∈ S, b < s.n) :
    Inv Old s.next (fun q m T => (q = false ∧ m = s.n ∧ T = S) ∨ A q m T) := by
  have h' := h.next
  refine ⟨fun r v S hr => (h'.led r v S hr).imp id .inr, h'.clean, fun t ht q m T ha hb => ?_, fun q m T ha => ?_, h'.tlt,
    fun m T T' ha hb => ?_, fun m T ha => ?_, h'.new⟩
  · rcases ha with ⟨_, rfl, _⟩ | ha
    · exact Nat.le_of_lt (h.tlt t ht).1
    · exact h.fresh t ht q m T ha hb
  · rcases ha with ⟨_, rfl, rfl⟩ | ha
    · exact ⟨Nat.lt_succ_self _, fun b hb => Nat.lt_succ_of_lt (hS b hb)⟩
    · exact h'.lt q m T ha
  · rcases ha with ⟨_, rfl, rfl⟩ | ha <;> rcases hb with ⟨_, h1, rfl⟩ | hb
    · rfl
    · exact absurd (h.lt _ _ _ hb).1 (Nat.lt_irrefl _)
    · subst h1; exact absurd (h.lt _ _ _ ha).1 (Nat.lt_irrefl _)
    · exact h.uniq m T T' ha hb
  · rcases ha with ⟨_, rfl, _⟩ | ha
    · exact h.new _ _ (Nat.le_refl _)
    · exact h.org m T ha

/-- A run of an effect. -/
theorem Inv.run {s : St V X} {A : Atoms} (h : Inv Old s A) {S : List Nat} (hS : ∀ b ∈ S, b < s.n) (v : V) :
    Inv Old (s.run v S) (fun q m T => (q = true ∧ m = s.n ∧ T = S) ∨ A q m T) := by
  have hl : (s.run v S).log = s.log ++ [.ran s.n v S] := rfl
  refine ⟨fun r w S' hr => ?_, fun l1 t l2 he r w S' hr hb => ?_, fun t ht q m T ha hb => ?_, fun q m T ha => ?_, fun t ht => ?_,
    fun m T T' ha hb => h.uniq m T T' (ha.resolve_left (by simp)) (hb.resolve_left (by simp)), fun m T ha => h.org m T (ha.resolve_left (by simp)), h.next.new⟩
  · rw [hl] at hr ⊢
    rcases List.mem_append.1 hr with hr | hr
    · exact (h.led r w S' hr).imp (fun ⟨w, hw⟩ => ⟨w, List.mem_append_left _ hw⟩) .inr
    · simp only [List.mem_singleton, Ev.ran.injEq] at hr
      exact .inr (.inl ⟨rfl, hr.1, hr.2.2⟩)
  · rw [hl] at he
    rcases List.append_eq_append_iff.1 he with ⟨a, h1, h2⟩ | ⟨a, h1, h2⟩
    · cases a with
      | nil => simp at h2
      | cons e a => simp at h2
    · cases a with
      | nil => simp at h2
      | cons e a =>
        simp only [List.cons_append, List.cons.injEq] at h2
        exact h.clean l1 t a (by rw [h1, h2.1]) r w S' hr hb
  · have ht : .took t ∈ s.log := by rw [hl] at ht; simpa using ht
    rcases ha with ⟨_, rfl, _⟩ | ha
    · exact Nat.le_of_lt (h.tlt t ht).1
    · exact h.fresh t ht q m T ha hb
  · rcases ha with ⟨_, rfl, rfl⟩ | ha
    · exact ⟨Nat.lt_succ_self _, fun b hb => Nat.lt_succ_of_lt (hS b hb)⟩
    · exact h.next.lt q m T ha
  · exact h.next.tlt t (by rw [hl] at ht; simpa [St.next] using ht)

theorem live_of_at : ∀ {i : F σ V X} {S : List Nat} {m : Nat} {T : List Nat}, At i S true m T → ∃ v, (m, v) ∈ i.live
  | .nil, _, _, _, h => h.elim
  | .lit _ _ nx, _, _, _, h | .err _ _ nx, _, _, _, h | .text _ _ _ _ nx, _, _, _, h => by
    simp only [At, Bool.true_eq_false, false_and, false_or] at h
    simpa [F.live] using live_of_at h
  | .eff _ _ none nx, _, _, _, h => by simpa [F.live] using live_of_at (i := nx) h
  | .eff _ _ (some (_, r, v)) nx, _, _, _, h => by
    rcases h with ⟨_, rfl, _⟩ | h
    · exact ⟨v, by simp [F.live]⟩
    · obtain ⟨w, hw⟩ := live_of_at h
      exact ⟨w, by simp [F.live, hw]⟩
  | .elem _ _ k nx, _, _, _, h => by
    simp only [At, Bool.true_eq_false, false_and, false_or] at h
    rcases h with h | h <;> obtain ⟨w, hw⟩ := live_of_at h <;> exact ⟨w, by simp [F.live, hw]⟩
  | .ife _ _ _ _ k nx, _, _, _, h | .bnd _ _ _ _ _ _ k nx, _, _, _, h => by
    rcases h with h | h <;> obtain ⟨w, hw⟩ := live_of_at h <;> exact ⟨w, by simp [F.live, hw]⟩

/-- The destruction of a part of the page. -/
theorem Inv.kill {s : St V X} {A : Atoms} {i : F σ V X} {S : List Nat} (h : Inv Old s (fun q m T => At i S q m T ∨ A q m T)) :
    Inv Old (s.kill i) A := by
  have h' := h.append (l := i.live.map fun q => .td q.1 q.2) (by intro e he; obtain ⟨q, _, rfl⟩ := List.mem_map.1 he; rfl)
  refine ⟨fun r v T hr => ?_, h'.clean, fun t ht q m T ha => h'.fresh t ht q m T (.inr ha), fun q m T ha => h'.lt q m T (.inr ha), h'.tlt,
    fun m T T' ha hb => h'.uniq m T T' (.inr ha) (.inr hb), fun m T ha => h'.org m T (.inr ha), h'.new⟩
  rcases h'.led r v T hr with h1 | h1 | h1
  · exact .inl h1
  · obtain ⟨w, hw⟩ := live_of_at h1
    exact .inl ⟨w, List.mem_append_right _ (List.mem_map.2 ⟨_, hw, rfl⟩)⟩
  · exact .inr h1

/-- A boundary with nothing in it takes an exception. -/
theorem Inv.take {s : St V X} {A : Atoms} (h : Inv Old s A) {b : Nat} (hb : b < s.n) (hA : ∀ q m T, A q m T → b ∉ T) (x : X) (f : PV) :
    Inv Old (s.take b x f) A := by
  have hl : (s.take b x f).log = s.log ++ [.took ⟨s.n, b, x, f⟩] := rfl
  refine ⟨fun r w S' hr => ?_, fun l1 t l2 he r w S' hr hb' => ?_, fun t ht q m T ha hb' => ?_, h.next.lt, fun t ht => ?_,
    h.uniq, h.org, h.next.new⟩
  · rw [hl] at hr ⊢
    have hr : .ran r w S' ∈ s.log := by simpa using hr
    exact (h.led r w S' hr).imp (fun ⟨w, hw⟩ => ⟨w, List.mem_append_left _ hw⟩) id
  · rw [hl] at he
    have key : ∀ a, s.log = l1 ++ .took t :: a → ∃ w, .td r w ∈ l1 := fun a ha => h.clean l1 t a ha r w S' hr hb'
    have last : l1 = s.log → t = ⟨s.n, b, x, f⟩ → ∃ w, .td r w ∈ l1 := by
      rintro rfl rfl
      exact (h.led r w S' hr).elim id fun ha => absurd hb' (hA _ _ _ ha)
    rcases List.append_eq_append_iff.1 he with ⟨a, h1, h2⟩ | ⟨a, h1, h2⟩
    · cases a with
      | nil =>
        simp only [List.nil_append, List.cons.injEq, Ev.took.injEq] at h2
        exact last (by simpa using h1) h2.1.symm
      | cons e a => simp at h2
    · cases a with
      | nil =>
        simp only [List.nil_append, List.cons.injEq, Ev.took.injEq] at h2
        exact last (by simpa using h1.symm) h2.1
      | cons e a =>
        simp only [List.cons_append, List.cons.injEq] at h2
        exact key a (by rw [h1, h2.1])
  · rw [hl] at ht
    rcases List.mem_append.1 ht with ht | ht
    · exact h.fresh t ht q m T ha hb'
    · simp only [List.mem_singleton, Ev.took.injEq] at ht
      subst ht
      exact absurd hb' (hA _ _ _ ha)
  · rw [hl] at ht
    rcases List.mem_append.1 ht with ht | ht
    · exact h.next.tlt t ht
    · simp only [List.mem_singleton, Ev.took.injEq] at ht
      subst ht
      exact ⟨Nat.lt_succ_self _, Nat.lt_succ_of_lt hb⟩

/-- The teardown function of the last run of an effect. -/
theorem Inv.undo {s : St V X} {A : Atoms} {l : Option (V × Nat × V)} {S : List Nat} {pre : Bool} {f : Fn σ V X}
    (h : Inv Old s (fun q m T => At (.eff pre f l .nil) S q m T ∨ A q m T)) : Inv Old (s.undo l) A := by
  have := h.kill
  match l with
  | none => simpa [St.kill, F.live, St.undo] using this
  | some (_, r, v) => simpa [St.kill, F.live, St.undo, St.emit] using this

/-! ## Boundaries -/

/-- The boundaries `L'` of an instance after an operation on one with the boundaries `L`: old ones, and new ones with
    numbers from `n` to `n'`. -/
structure Grow (n n' : Nat) (L L' : List Nat) : Prop where
  le : n ≤ n'
  nodup : L'.Nodup
  mem : ∀ b ∈ L', b ∈ L ∨ (n ≤ b ∧ b < n')

theorem Grow.refl {n : Nat} {L : List Nat} (h : L.Nodup) : Grow n n L L := ⟨Nat.le_refl _, h, fun _ hb => .inl hb⟩

theorem Grow.nil {n n' : Nat} {L : List Nat} (h : n ≤ n') : Grow n n' L [] := ⟨h, List.nodup_nil, by simp⟩

theorem Grow.trans {n1 n2 n3 : Nat} {L1 L2 L3 : List Nat} (h1 : Grow n1 n2 L1 L2) (h2 : Grow n2 n3 L2 L3) : Grow n1 n3 L1 L3 :=
  ⟨Nat.le_trans h1.le h2.le, h2.nodup, fun b hb => by
    rcases h2.mem b hb with h | ⟨h3, h4⟩
    · rcases h1.mem b h with h | ⟨h3, h4⟩
      · exact .inl h
      · exact .inr ⟨h3, Nat.lt_of_lt_of_le h4 h2.le⟩
    · exact .inr ⟨Nat.le_trans h1.le h3, h4⟩⟩

theorem Grow.app {n1 n2 n3 : Nat} {K N K' N' : List Nat} (h1 : Grow n1 n2 K K') (h2 : Grow n2 n3 N N') (hn : (K ++ N).Nodup)
    (hl : ∀ b ∈ K ++ N, b < n1) : Grow n1 n3 (K ++ N) (K' ++ N') := by
  obtain ⟨-, -, hd⟩ := List.nodup_append.1 hn
  refine ⟨Nat.le_trans h1.le h2.le, List.nodup_append.2 ⟨h1.nodup, h2.nodup, fun a ha b hb e => ?_⟩, fun b hb => ?_⟩
  · subst e
    have hK := h1.mem a ha
    have hN := h2.mem a hb
    have l1 := h1.le
    rcases hK with hK | hK <;> rcases hN with hN | hN
    · exact hd a hK a hN rfl
    · have := hl a (List.mem_append_left _ hK); omega
    · have := hl a (List.mem_append_right _ hN); omega
    · omega
  · have l1 := h1.le
    have l2 := h2.le
    rcases List.mem_append.1 hb with hb | hb
    · rcases h1.mem b hb with h | h
      · exact .inl (List.mem_append_left _ h)
      · exact .inr (by omega)
    · rcases h2.mem b hb with h | h
      · exact .inl (List.mem_append_right _ h)
      · exact .inr (by omega)

theorem Grow.cons {n n' b : Nat} {K K' : List Nat} (h : Grow n n' K K') (hb : b ∉ K) (hl : b < n) : Grow n n' (b :: K) (b :: K') :=
  ⟨h.le, List.nodup_cons.2 ⟨fun hc => by rcases h.mem b hc with h | h; exact hb h; omega, h.nodup⟩, fun c hc => by
    rcases List.mem_cons.1 hc with rfl | hc
    · exact .inl (List.mem_cons_self ..)
    · exact (h.mem c hc).imp (List.mem_cons_of_mem _) id⟩

theorem at_stack : ∀ {i : F σ V X} {S : List Nat} {q : Bool} {m : Nat} {T : List Nat}, At i S q m T → ∀ b ∈ T, b ∈ S ∨ b ∈ i.bids
  | .nil, _, _, _, _, h => h.elim
  | .lit _ _ nx, _, _, _, _, h | .err _ _ nx, _, _, _, _, h | .text _ _ _ _ nx, _, _, _, _, h | .eff _ _ (some (_, _, _)) nx, _, _, _, _, h => by
    rcases h with ⟨_, _, rfl⟩ | h
    · exact fun b hb => .inl hb
    · exact at_stack (i := nx) h
  | .eff _ _ none nx, _, _, _, _, h => at_stack (i := nx) h
  | .elem _ _ k nx, _, _, _, _, h => by
    rcases h with ⟨_, _, rfl⟩ | h | h
    · exact fun b hb => .inl hb
    · exact fun b hb => (at_stack h b hb).imp id fun h => List.mem_append_left _ h
    · exact fun b hb => (at_stack h b hb).imp id fun h => List.mem_append_right _ h
  | .ife _ _ _ _ k nx, _, _, _, _, h => by
    rcases h with h | h
    · exact fun b hb => (at_stack h b hb).imp id fun h => List.mem_append_left _ h
    · exact fun b hb => (at_stack h b hb).imp id fun h => List.mem_append_right _ h
  | .bnd c _ _ _ _ _ k nx, _, _, _, _, h => by
    rcases h with h | h
    · intro b hb
      rcases at_stack h b hb with h | h
      · rcases List.mem_cons.1 h with rfl | h
        · exact .inr (by simp [F.bids])
        · exact .inl h
      · exact .inr (by simp [F.bids, h])
    · exact fun b hb => (at_stack h b hb).imp id fun h => by simp [F.bids, h]

/-- Two descriptions of the same atoms. -/
local macro "atoms" : tactic => `(tactic| (intro q m T; simp only [mk, At]; grind))

/-! ## Creation -/

/-- What creation does. -/
theorem mk_inv (env : σ) : ∀ (t : T σ V X) (S : List Nat) (ev : Option (Args X)) (s : St V X) (A : Atoms), Inv Old s A → (∀ b ∈ S, b < s.n) →
    Inv Old (mk env t S ev s).1 (fun q m T => At (mk env t S ev s).2.1 S q m T ∨ A q m T) ∧
      Grow s.n (mk env t S ev s).1.n [] (mk env t S ev s).2.1.bids := by
  have ne : ∀ (s : St V X) (A : Atoms) (S : List Nat), Inv Old s A →
      Inv Old s (fun q m T => At (.nil : F σ V X) S q m T ∨ A q m T) ∧ Grow s.n s.n [] (F.nil : F σ V X).bids :=
    fun s A S h => ⟨h.congr (by simp [At]), .refl List.nodup_nil⟩
  have up : ∀ {s : St V X} {S : List Nat}, (∀ b ∈ S, b < s.n) → ∀ b ∈ S, b < s.next.n := fun h b hb => Nat.lt_succ_of_lt (h b hb)
  have bmp : ∀ {n n' : Nat} {L : List Nat}, Grow (n + 1) n' [] L → Grow n n' [] L := fun h =>
    ⟨by have := h.le; omega, h.nodup, fun b hb => by rcases h.mem b hb with h | h; simp at h; exact .inr (by omega)⟩
  have two : ∀ {n1 n2 n3 : Nat} {K N : List Nat}, Grow n1 n2 [] K → Grow n2 n3 [] N → Grow n1 n3 [] (K ++ N) := fun h1 h2 => by
    simpa using h1.app h2 (by simp) (by simp)
  intro t
  induction t with
  | nil => intro S ev s A h _; exact ne s A S h
  | lit t nx ih =>
    intro S ev s A h hS
    obtain ⟨h1, h2⟩ := ih S ev s.next _ (h.node hS) (up hS)
    exact ⟨h1.congr (by atoms), bmp h2⟩
  | err nx ih =>
    intro S ev s A h hS
    cases ev with
    | none => exact ih S none s A h hS
    | some a =>
      obtain ⟨h1, h2⟩ := ih S (some a) s.next _ (h.node hS) (up hS)
      exact ⟨h1.congr (by atoms), bmp h2⟩
  | text f nx ih =>
    intro S ev s A h hS
    simp only [mk]
    split
    · exact ne s A S h
    · obtain ⟨h1, h2⟩ := ih S ev s.next _ (h.node hS) (up hS)
      exact ⟨h1.congr (by atoms), bmp h2⟩
  | eff pre f nx ih =>
    intro S ev s A h hS
    simp only [mk]
    split
    · exact ih S ev s A h hS
    · split
      · exact ne s A S h
      · next v _ =>
        obtain ⟨h1, h2⟩ := ih S ev (s.run v S) _ (h.run hS v) (up hS)
        exact ⟨h1.congr (by atoms), bmp h2⟩
  | elem tag k nx ihk ih =>
    intro S ev s A h hS
    obtain ⟨h1, h2⟩ := ihk S ev s.next _ (h.node hS) (up hS)
    simp only [mk]
    split
    · next s' k' y he =>
      rw [he] at h1 h2
      exact ⟨h1.congr (by atoms), by simpa [F.bids] using bmp h2⟩
    · next s' k' he =>
      rw [he] at h1 h2
      obtain ⟨h3, h4⟩ := ih S ev s' _ h1 (fun b hb => Nat.lt_of_lt_of_le (up hS b hb) h2.le)
      exact ⟨h3.congr (by atoms), two (bmp h2) h4⟩
  | ife c k nx ihk ih =>
    intro S ev s A h hS
    simp only [mk]
    split
    · exact ne s A S h
    · obtain ⟨h1, h2⟩ := ih S ev s A h hS
      exact ⟨h1.congr (by intro q m T; simp [At]), by simpa [F.bids] using h2⟩
    · obtain ⟨h1, h2⟩ := ihk S ev s A h hS
      split
      · next s' k' y he =>
        rw [he] at h1 h2
        exact ⟨(ne _ A S h1.kill).1, .nil h2.le⟩
      · next s' k' he =>
        rw [he] at h1 h2
        obtain ⟨h3, h4⟩ := ih S ev s' _ h1 (fun b hb => Nat.lt_of_lt_of_le (hS b hb) h2.le)
        exact ⟨h3.congr (by atoms), two h2 h4⟩
  | bnd p sn k nx _ ihk ih =>
    intro S ev s A h hS
    have hS' : ∀ b ∈ s.n :: S, b < s.next.n := by
      intro b hb
      rcases List.mem_cons.1 hb with rfl | hb
      · exact Nat.lt_succ_self _
      · exact up hS b hb
    obtain ⟨h1, h2⟩ := ihk (s.n :: S) ev s.next A h.next hS'
    have g1 : ∀ {n : Nat} {L : List Nat}, Grow s.next.n n [] L → Grow s.n n [] (s.n :: L) := fun g => by
      have := g.le
      refine ⟨Nat.le_trans (Nat.le_succ _) this, List.nodup_cons.2 ⟨fun hc => ?_, g.nodup⟩, fun b hb => .inr ?_⟩
      · rcases g.mem _ hc with h | h
        · simp at h
        · exact absurd h.1 (Nat.not_succ_le_self _)
      · rcases List.mem_cons.1 hb with rfl | hb
        · exact ⟨Nat.le_refl _, this⟩
        · rcases g.mem _ hb with h | h
          · simp at h
          · exact ⟨Nat.le_trans (Nat.le_succ _) h.1, h.2⟩
    simp only [mk]
    split
    · next s' k' he =>
      rw [he] at h1 h2
      obtain ⟨h3, h4⟩ := ih S ev s' _ h1 (fun b hb => Nat.lt_of_lt_of_le (up hS b hb) h2.le)
      exact ⟨h3.congr (by atoms),
        by simpa [F.bids] using two (g1 h2) h4⟩
    · next s' k' y he =>
      rw [he] at h1 h2
      split
      · have hb : s.n < (s'.kill k').n := Nat.lt_of_lt_of_le (Nat.lt_succ_self _) h2.le
        have h3 := h1.kill.take hb (fun q m T ha hc => absurd ((h.lt q m T ha).2 _ hc) (Nat.lt_irrefl _)) y (p.failed env)
        obtain ⟨h4, h5⟩ := ih S ev _ _ h3 (fun b hb => Nat.lt_succ_of_lt (Nat.lt_of_lt_of_le (up hS b hb) h2.le))
        refine ⟨h4.congr (by intro q m T; simp [At]), ?_⟩
        have g2 : Grow s.n ((s'.kill k').take s.n y (p.failed env)).n [] (s.n :: []) := g1 (.nil (Nat.le_succ_of_le h2.le))
        simpa [F.bids] using two g2 h5
      · exact ⟨(ne _ A S h1.kill).1, .nil (Nat.le_trans (Nat.le_succ _) h2.le)⟩

end SvelteAsync.Pkg16SpecialElements12
