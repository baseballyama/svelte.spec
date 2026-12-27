/-
  Annex D.9 (SvelteAsync), work package 16-special-elements-12: while a task of a boundary is queued, or waits for a thenable, the
  boundary shows nothing (`safe_hold`).

  This holds for the runs in which no reset function of a boundary is called, and no fork that keeps an exception for it is
  committed, while a task of the boundary is in progress (`Safe`): the specification lets these two create content, or a
  second task, next to the task in progress.
-/
import SvelteAsync.Pkg16SpecialElements12Tasks

namespace SvelteAsync.Pkg16SpecialElements12

variable {σ V X : Type}

/-- Boundary `c` of an instance does not show nothing. -/
def Full : F σ V X → Nat → Prop
  | .nil, _ => False
  | .lit _ _ nx, c | .err _ _ nx, c | .text _ _ _ _ nx, c | .eff _ _ _ nx, c => Full nx c
  | .elem _ _ k nx, c | .ife _ _ _ _ k nx, c => Full k c ∨ Full nx c
  | .bnd b _ _ _ _ m k nx, c => (c = b ∧ ¬(m = .hold ∧ k = .nil)) ∨ Full k c ∨ Full nx c

/-- The boundaries of the queued tasks and those of `W`, whose tasks wait, are different, and are not in `A`. -/
structure Hd (s : St V X) (W : List Nat) (A : Nat → Prop) : Prop where
  nodup : (s.queue.map (·.b) ++ W).Nodup
  no : ∀ b ∈ s.queue.map (·.b) ++ W, ¬A b
  lt : ∀ b, A b → b < s.n
  plt : ∀ b ∈ s.queue.map (·.b) ++ W, b < s.n

theorem Hd.mono {s s' : St V X} {W : List Nat} {A B : Nat → Prop} (h : Hd s W A) (h1 : s'.queue = s.queue) (h2 : s.n ≤ s'.n) (h3 : ∀ b, B b → A b) :
    Hd s' W B :=
  ⟨by rw [h1]; exact h.nodup, fun b hb hc => h.no b (by rw [← h1]; exact hb) (h3 b hc), fun b hb => Nat.lt_of_lt_of_le (h.lt b (h3 b hb)) h2,
    fun b hb => Nat.lt_of_lt_of_le (h.plt b (by rw [← h1]; exact hb)) h2⟩

theorem Hd.kill {s : St V X} {W : List Nat} {A B : Nat → Prop} (h : Hd s W A) (i : F σ V X) (h3 : ∀ b, B b → A b) : Hd (s.kill i) W B :=
  h.mono rfl (Nat.le_refl _) h3

theorem Hd.new {s : St V X} {W : List Nat} {A : Nat → Prop} (h : Hd s W A) : Hd s.next W (fun c => c = s.n ∨ A c) :=
  ⟨h.nodup, fun b hb hc => by
    rcases hc with rfl | hc
    · exact Nat.lt_irrefl _ (h.plt _ hb)
    · exact h.no b hb hc, fun b hb => by
    rcases hb with rfl | hb
    · exact Nat.lt_succ_self _
    · exact Nat.lt_succ_of_lt (h.lt b hb), fun b hb => Nat.lt_succ_of_lt (h.plt b hb)⟩

theorem Hd.take {s : St V X} {W : List Nat} {A B : Nat → Prop} {b : Nat} (h : Hd s W A) (hb : A b) (h1 : ∀ c, B c → A c ∧ c ≠ b) (x : X) (f : PV) :
    Hd (s.take b x f) W B := by
  have hq : ∀ c, c ∈ (s.take b x f).queue.map (·.b) ++ W → c = b ∨ c ∈ s.queue.map (·.b) ++ W := fun c hc => by
    simp only [St.take, List.map_append, List.map_cons, List.map_nil, List.mem_append, List.mem_singleton] at hc ⊢
    grind
  refine ⟨?_, fun c hc hB => ?_, fun c hc => Nat.lt_succ_of_lt (h.lt c (h1 c hc).1), fun c hc => ?_⟩
  · have n1 := h.nodup
    have n2 := fun hc => h.no b hc hb
    simp only [St.take, List.map_append, List.map_cons, List.map_nil, List.append_assoc, List.nodup_append, List.mem_append, List.nodup_cons] at n1 n2 ⊢
    refine ⟨n1.1, ⟨by simp, n1.2.1, fun a ha c hc e => ?_⟩, fun a ha c hc e => ?_⟩
    · rw [List.mem_singleton.1 ha] at e; exact n2 (.inr (e ▸ hc))
    · rcases hc with hc | hc
      · rw [List.mem_singleton.1 hc] at e; exact n2 (.inl (e ▸ ha))
      · exact n1.2.2 a ha c hc e
  · rcases hq c hc with rfl | hc
    · exact (h1 _ hB).2 rfl
    · exact h.no c hc (h1 c hB).1
  · rcases hq c hc with rfl | hc
    · exact Nat.lt_succ_of_lt (h.lt _ hb)
    · exact Nat.lt_succ_of_lt (h.plt c hc)

theorem full_bids : ∀ {i : F σ V X} {c : Nat}, Full i c → c ∈ i.bids
  | .nil, _, h => h.elim
  | .lit _ _ nx, _, h | .err _ _ nx, _, h | .text _ _ _ _ nx, _, h | .eff _ _ _ nx, _, h => full_bids (i := nx) h
  | .elem _ _ k nx, _, h | .ife _ _ _ _ k nx, _, h => by
    rcases h with h | h
    · exact List.mem_append_left _ (full_bids h)
    · exact List.mem_append_right _ (full_bids h)
  | .bnd b _ _ _ _ _ k nx, _, h => by
    rcases h with ⟨rfl, _⟩ | h | h
    · simp [F.bids]
    · simp [F.bids, full_bids h]
    · simp [F.bids, full_bids h]

theorem full_app : ∀ {i j : F σ V X} {c : Nat}, Full (i.app j) c ↔ Full i c ∨ Full j c
  | .nil, _, _ => by simp [F.app, Full]
  | .lit _ _ nx, _, _ | .err _ _ nx, _, _ | .text _ _ _ _ nx, _, _ | .eff _ _ _ nx, _, _ => by simp only [F.app, Full, full_app (i := nx)]
  | .elem _ _ _ nx, _, _ | .ife _ _ _ _ _ nx, _, _ | .bnd _ _ _ _ _ _ _ nx, _, _ => by simp only [F.app, Full, full_app (i := nx), or_assoc]

/-- Creation. -/
theorem mk_hold (env : σ) : ∀ (t : T σ V X) (S : List Nat) (ev : Option (Args X)) (s : St V X) (W : List Nat) (A : Nat → Prop), Hd s W A →
    Hd (mk env t S ev s).1 W (fun c => Full (mk env t S ev s).2.1 c ∨ A c) := by
  have ne : ∀ {s : St V X} {W : List Nat} {A : Nat → Prop}, Hd s W A → Hd s W (fun c => Full (.nil : F σ V X) c ∨ A c) := fun h =>
    h.mono rfl (Nat.le_refl _) (by simp [Full])
  intro t
  induction t with
  | nil => intro S ev s W A h; exact ne h
  | lit t nx ih => intro S ev s W A h; exact ih S ev _ W A (h.mono rfl (Nat.le_succ _) (fun _ h => h))
  | err nx ih =>
    intro S ev s W A h
    cases ev with
    | none => exact ih S none s W A h
    | some a => exact ih S _ _ W A (h.mono rfl (Nat.le_succ _) (fun _ h => h))
  | text f nx ih =>
    intro S ev s W A h
    simp only [mk]
    split
    · exact ne h
    · exact ih S _ _ W A (h.mono rfl (Nat.le_succ _) (fun _ h => h))
  | eff pre f nx ih =>
    intro S ev s W A h
    simp only [mk]
    split
    · exact ih S ev s W A h
    · split
      · exact ne h
      · exact ih S _ _ W A (h.mono rfl (Nat.le_succ _) (fun _ h => h))
  | elem tag k nx ihk ih =>
    intro S ev s W A h
    have h1 := ihk S ev s.next W A (h.mono rfl (Nat.le_succ _) (fun _ h => h))
    simp only [mk]
    split <;> rename_i he <;> rw [he] at h1
    · exact h1.mono rfl (Nat.le_refl _) (by simp [Full])
    · exact (ih S ev _ W _ h1).mono rfl (Nat.le_refl _) (by simp only [Full]; grind)
  | ife c k nx ihk ih =>
    intro S ev s W A h
    simp only [mk]
    split
    · exact ne h
    · exact (ih S ev s W A h).mono rfl (Nat.le_refl _) (by simp [Full])
    · have h1 := ihk S ev s W A h
      split <;> rename_i he <;> rw [he] at h1
      · exact ne (h1.mono rfl (Nat.le_refl _) (fun _ h => .inr h))
      · exact (ih S ev _ W _ h1).mono rfl (Nat.le_refl _) (by simp only [Full]; grind)
  | bnd p sn k nx _ ihk ih =>
    intro S ev s W A h
    have h1 := ihk (s.n :: S) ev s.next W _ h.new
    simp only [mk]
    split <;> rename_i he <;> rw [he] at h1
    · exact (ih S ev _ W _ h1).mono rfl (Nat.le_refl _) (by simp only [Full]; grind)
    · split
      · next k' _ _ =>
        exact (ih S ev _ W _ ((h1.kill k' (fun _ h => h)).take (B := A) (.inr (.inl rfl)) (fun c hc => ⟨.inr (.inr hc), fun e => Nat.lt_irrefl _ (e ▸ h.lt c hc)⟩) _ (p.failed env))).mono rfl (Nat.le_refl _) (by simp [Full])
      · exact ne (h1.mono rfl (Nat.le_refl _) (fun _ h => .inr (.inr h)))

theorem Sep.left0 {N S : List Nat} {A C : Atoms} {n : Nat} (h : Sep N S A n) (hC : ∀ q m T, C q m T → T = S) :
    Sep N S (fun q m T => C q m T ∨ A q m T) n :=
  h.next (K := []) (K' := []) ⟨Nat.le_refl _, List.nodup_nil, by simp⟩ (by simp) (fun q m T hc b hb => .inl (hC q m T hc ▸ hb))

theorem Sep.up {N S : List Nat} {A : Atoms} {n n' : Nat} (h : Sep N S A n) (hn : n ≤ n') : Sep N S A n' :=
  ⟨h.nodup, fun b hb => Nat.lt_of_lt_of_le (h.lt b hb) hn, h.nS, h.out, fun b hb => Nat.lt_of_lt_of_le (h.hS b hb) hn⟩

variable [DecidableEq V]

/-- The traversal of a flush and its user effects. -/
theorem walk_hold (env : σ) (ph : Phase X) (hp : ∀ b, ph.act b = none) : ∀ (i : F σ V X) (S : List Nat) (s : St V X) (W : List Nat) (A : Atoms) (O : Nat → Prop),
    Hd s W (fun c => Full i c ∨ O c) → Inv AnyOld s (fun q m T => At i S q m T ∨ A q m T) → Sep i.bids S A s.n → (∀ c ∈ i.bids, ¬O c) →
    Hd (walk env ph i S s).1 W (fun c => Full (walk env ph i S s).2.1 c ∨ O c) := by
  have same : ∀ {i : F σ V X} {s s' : St V X} {W : List Nat} {O : Nat → Prop}, Hd s W (fun c => Full i c ∨ O c) → s'.queue = s.queue → s.n ≤ s'.n →
      Hd s' W (fun c => Full i c ∨ O c) := fun h h1 h2 => h.mono h1 h2 (fun _ h => h)
  intro i
  induction i with
  | nil => intro S s W A O h _ _ _; exact h
  | lit j t nx ih | err j t nx ih =>
    intro S s W A O h hi hs ho
    exact ih S s W (fun q m T => (q = false ∧ m = j ∧ T = S) ∨ A q m T) O h (hi.congr (by intro q m T; simp only [At]; grind)) (hs.left0 (by grind)) ho
  | text j f d v nx ih =>
    intro S s W A O h hi hs ho
    have := ih S s W (fun q m T => (q = false ∧ m = j ∧ T = S) ∨ A q m T) O h (hi.congr (by intro q m T; simp only [At]; grind)) (hs.left0 (by grind)) ho
    simp only [walk]
    (repeat' split) <;> first | exact h | exact this
  | eff pre f l nx ih =>
    intro S s W A O h hi hs ho
    have hq : (s.undo l).queue = s.queue := by rcases l with _ | ⟨_, r, v⟩ <;> rfl
    have hn : (s.undo l).n = s.n := by rcases l with _ | ⟨_, r, v⟩ <;> rfl
    have hu : Inv AnyOld (s.undo l) (fun q m T => At nx S q m T ∨ A q m T) := by
      refine Inv.undo (S := S) (pre := pre) (f := f) (hi.congr ?_)
      intro q m T
      rcases l with _ | ⟨_, r, v⟩ <;> simp only [At] <;> grind
    simp only [walk]
    split
    · split
      · exact h.mono hq (Nat.le_of_eq hn.symm) (fun _ h => h)
      · next w _ =>
        have hn' : ((s.undo l).run w S).n = s.n + 1 := by simp only [St.run, St.next, St.emit, hn]
        have hr := hu.run (S := S) (by rw [hn]; exact hs.hS) w
        exact ih S _ W (fun q m T => (q = true ∧ m = (s.undo l).n ∧ T = S) ∨ A q m T) O (h.mono hq (by omega) (fun _ h => h))
          (hr.congr (by grind)) ((hs.left0 (by grind)).up (by omega)) ho
    · exact ih S s W (fun q m T => At (.eff pre f l (.nil : F σ V X)) S q m T ∨ A q m T) O h
        (hi.congr (by intro q m T; rcases l with _ | ⟨_, r, v⟩ <;> simp only [At] <;> grind))
        (hs.left0 (by intro q m T h; rcases l with _ | ⟨_, r, v⟩ <;> simp [At] at h; exact h.2.2)) ho
  | elem j t k nx ihk ih =>
    intro S s W A O h hi hs ho
    have hs1 : Sep (k.bids ++ nx.bids) S (fun q m T => (q = false ∧ m = j ∧ T = S) ∨ A q m T) s.n := hs.left0 (by grind)
    have hi1 : Inv AnyOld s (fun q m T => At k S q m T ∨ At nx S q m T ∨ (q = false ∧ m = j ∧ T = S) ∨ A q m T) := hi.congr (by intro q m T; simp only [At]; grind)
    have hs2 := hs1.left (B := fun q m T => At nx S q m T) (fun q m T ha => at_stack ha)
    obtain ⟨_, _, hd⟩ := List.nodup_append.1 hs.nodup
    have h1 := ihk S s W _ (fun c => Full nx c ∨ O c) (h.mono rfl (Nat.le_refl _) (by simp only [Full]; grind)) hi1 hs2
      (fun c hc h => h.elim (fun h => hd c hc c (full_bids h) rfl) (ho c (List.mem_append_left _ hc)))
    obtain ⟨g1, g2⟩ := walk_inv env ph k S s _ hi1 hs2
    simp only [walk]
    split <;> rename_i he <;> rw [he] at h1 g1 g2
    · exact h1.mono rfl (Nat.le_refl _) (by simp only [Full]; grind)
    · next s' k' =>
      have h2 := ih S s' W (fun q m T => At k' S q m T ∨ (q = false ∧ m = j ∧ T = S) ∨ A q m T) (fun c => Full k' c ∨ O c)
        (h1.mono rfl (Nat.le_refl _) (by grind)) (g1.congr (by grind)) (hs1.right.1.next g2 hs1.right.2 (fun q m T ha => at_stack ha))
        (fun c hc h => h.elim (fun h => by
          rcases g2.mem c (full_bids h) with h | h
          · exact hd c h c hc rfl
          · exact Nat.lt_irrefl _ (Nat.lt_of_lt_of_le (hs.lt c (List.mem_append_right _ hc)) h.1)) (ho c (List.mem_append_right _ hc)))
      exact h2.mono rfl (Nat.le_refl _) (by simp only [Full]; grind)
  | ife c t ev on k nx ihk ih =>
    intro S s W A O h hi hs ho
    have hi1 : Inv AnyOld s (fun q m T => At k S q m T ∨ At nx S q m T ∨ A q m T) := hi.congr (by intro q m T; simp only [At]; grind)
    have hs2 := hs.left (B := fun q m T => At nx S q m T) (fun q m T ha => at_stack ha)
    obtain ⟨nk, _, hd⟩ := List.nodup_append.1 hs.nodup
    have h0 : Hd s W (fun c => Full k c ∨ Full nx c ∨ O c) := h.mono rfl (Nat.le_refl _) (by simp only [Full]; grind)
    have h1 := ihk S s W _ (fun c => Full nx c ∨ O c) h0 hi1 hs2
      (fun c hc h => h.elim (fun h => hd c hc c (full_bids h) rfl) (ho c (List.mem_append_left _ hc)))
    obtain ⟨g1, g2⟩ := walk_inv env ph k S s _ hi1 hs2
    have key : ∀ (q : St V X × Bool × F σ V X × Option X), Hd q.1 W (fun c => Full q.2.2.1 c ∨ Full nx c ∨ O c) →
        Inv AnyOld q.1 (fun u m T => At q.2.2.1 S u m T ∨ At nx S u m T ∨ A u m T) → Grow s.n q.1.n k.bids q.2.2.1.bids → ∀ r : Res σ V X,
        (match q with
          | (s', on', k', some y) => (s', .ife c t ev on' k' nx, some y)
          | (s', on', k', none) => ((walk env ph nx S s').1, .ife c t ev on' k' (walk env ph nx S s').2.1, (walk env ph nx S s').2.2)) = r →
        Hd r.1 W (fun c => Full r.2.1 c ∨ O c) := by
      rintro ⟨s', on', k', _ | y⟩ h1 g1 g2 r rfl
      · have h2 := ih S s' W (fun q m T => At k' S q m T ∨ A q m T) (fun c => Full k' c ∨ O c)
          (h1.mono rfl (Nat.le_refl _) (by grind)) (g1.congr (by grind)) (hs.right.1.next g2 hs.right.2 (fun q m T ha => at_stack ha))
          (fun c hc h => h.elim (fun h => by
            rcases g2.mem c (full_bids h) with h | h
            · exact hd c h c hc rfl
            · exact Nat.lt_irrefl _ (Nat.lt_of_lt_of_le (hs.lt c (List.mem_append_right _ hc)) h.1)) (ho c (List.mem_append_right _ hc)))
        exact h2.mono rfl (Nat.le_refl _) (by simp only [Full]; grind)
      · exact h1.mono rfl (Nat.le_refl _) (by simp only [Full]; grind)
    simp only [walk]
    refine key _ ?_ ?_ ?_ _ rfl
    all_goals split
    any_goals (first | exact h0 | exact hi1 | exact Grow.refl nk)
    all_goals split
    any_goals (first | exact h1 | exact g1 | exact g2 | exact h0.kill k (by simp only [Full]; grind) | exact hi1.kill.congr (by simp [At]) | exact Grow.nil (Nat.le_refl _))
    all_goals
      have hm := mk_inv env t S ev _ _ hi1.kill hs.hS
      have hh := mk_hold env t S ev _ W _ (h0.kill (B := fun c => Full nx c ∨ O c) k (by grind))
      split
    all_goals next he =>
      rw [he] at hm hh
      first
        | exact hh
        | exact hh.kill _ (by simp only [Full]; grind)
        | exact hm.1
        | exact hm.1.kill.congr (by simp [At])
        | exact Grow.nil hm.2.le
        | exact ⟨hm.2.le, hm.2.nodup, fun c hc => by rcases hm.2.mem c hc with h | h; simp at h; exact .inr h⟩
  | bnd b p sn t ev m k nx ihk ih =>
    intro S s W A O h hi hs ho
    have hs' : Sep (b :: k.bids ++ nx.bids) S A s.n := hs
    obtain ⟨nk, _, hd⟩ := List.nodup_append.1 hs'.nodup
    obtain ⟨nb, _⟩ := List.nodup_cons.1 nk
    have hi1 : Inv AnyOld s (fun q m T => At k (b :: S) q m T ∨ At nx S q m T ∨ A q m T) := hi.congr (by intro q m T; simp only [At]; grind)
    have hs1 : Sep (b :: k.bids) S (fun q m T => At nx S q m T ∨ A q m T) s.n := hs'.left (fun q m T ha => at_stack ha)
    obtain ⟨g1, g2⟩ := walk_inv env ph k (b :: S) s _ hi1 hs1.inside
    have hbo := guard_inv (env := env) (p := p) (m := m) (r := walk env ph k (b :: S) s) (hs1.lt b (List.mem_cons_self ..)) (hs1.out b (List.mem_cons_self ..)) g1 g2
    have ob : ¬O b := ho b (by simp [F.bids])
    have nxb : ¬Full nx b := fun h => hd b (List.mem_cons_self ..) b (full_bids h) rfl
    have key : ∀ (q : BRes σ V X), Hd q.1 W (fun c => Full (.bnd b p sn t ev q.2.1 q.2.2.1 .nil) c ∨ Full nx c ∨ O c) →
        BOk AnyOld s b S (fun q m T => At nx S q m T ∨ A q m T) k q → ∀ r : Res σ V X,
        (match q with
          | (s', m', k', some y) => (s', .bnd b p sn t ev m' k' nx, some y)
          | (s', m', k', none) => ((walk env ph nx S s').1, .bnd b p sn t ev m' k' (walk env ph nx S s').2.1, (walk env ph nx S s').2.2)) = r →
        Hd r.1 W (fun c => Full r.2.1 c ∨ O c) := by
      rintro ⟨s', m', k', _ | y⟩ h1 ⟨g1, g2⟩ r rfl
      · have hb := g2.cons nb (hs'.lt b (by simp))
        have h2 := ih S s' W (fun q m T => At k' (b :: S) q m T ∨ A q m T) (fun c => Full (.bnd b p sn t ev m' k' .nil) c ∨ O c)
          (h1.mono rfl (Nat.le_refl _) (by grind)) (g1.congr (by grind))
          (hs'.right.1.next hb hs'.right.2 (fun q m T ha c hc => by
            rcases at_stack ha c hc with h | h
            · rcases List.mem_cons.1 h with rfl | h
              · exact .inr (List.mem_cons_self ..)
              · exact .inl h
            · exact .inr (List.mem_cons_of_mem _ h)))
          (fun c hc h => h.elim (fun h => by
            have := full_bids h
            simp only [F.bids, List.append_nil] at this
            rcases hb.mem c this with h | h
            · exact hd c h c hc rfl
            · exact Nat.lt_irrefl _ (Nat.lt_of_lt_of_le (hs'.lt c (List.mem_append_right _ hc)) h.1)) (ho c (by simp [F.bids, hc])))
        exact h2.mono rfl (Nat.le_refl _) (by simp only [Full]; grind)
      · exact h1.mono rfl (Nat.le_refl _) (by simp only [Full]; grind)
    simp only [walk, hp b]
    refine key _ ?_ hbo _ rfl
    by_cases hm : m = .hold ∧ k = .nil
    · obtain ⟨rfl, rfl⟩ := hm
      exact h.mono rfl (Nat.le_refl _) (by simp only [Full, walk, guard]; grind)
    · have h1 := ihk (b :: S) s W _ (fun c => c = b ∨ Full nx c ∨ O c) (h.mono rfl (Nat.le_refl _) (by simp only [Full]; grind)) hi1 hs1.inside
        (fun c hc h => by
          rcases h with rfl | h | h
          · exact nb hc
          · exact hd c (List.mem_cons_of_mem _ hc) c (full_bids h) rfl
          · exact ho c (by simp [F.bids, hc]) h)
      generalize walk env ph k (b :: S) s = r at h1 ⊢
      obtain ⟨s', k', _ | y⟩ := r
      · exact h1.mono rfl (Nat.le_refl _) (by simp only [Full, guard]; grind)
      · simp only [guard]
        split
        · exact (h1.kill k' (fun _ h => h)).take (.inr (.inl rfl)) (by simp only [Full]; grind) y _
        · exact h1.mono rfl (Nat.le_refl _) (by simp only [Full]; grind)

/-! ## Pages -/

/-- See `Hd`: the boundaries of the tasks in progress are different, and show nothing. -/
def Page.Hold (p : Page σ V X) : Prop := Hd p.st (p.waiting.map (·.b)) (Full p.root)

/-- Also, boundary `b` has no task in progress. -/
def Page.HoldE (p : Page σ V X) (b : Nat) : Prop := Hd p.st (p.waiting.map (·.b)) (fun c => Full p.root c ∨ c = b)

theorem inj_of_nodup {α β : Type} {f : α → β} : ∀ {l : List α}, (l.map f).Nodup → ∀ {a b : α}, a ∈ l → b ∈ l → f a = f b → a = b
  | [], _, _, _, h, _, _ => by simp at h
  | c :: l, hn, a, b, ha, hb, he => by
    obtain ⟨h1, h2⟩ := List.nodup_cons.1 hn
    rcases List.mem_cons.1 ha with rfl | ha' <;> rcases List.mem_cons.1 hb with rfl | hb'
    · rfl
    · exact absurd (List.mem_map.2 ⟨b, hb', he.symm⟩) h1
    · exact (h1 (by rw [← he]; exact List.mem_map_of_mem ha')).elim
    · exact inj_of_nodup h2 ha' hb' he

omit [DecidableEq V] in
theorem full_put {b c : Nat} {m : Mode X} {k' : F σ V X} : ∀ {i : F σ V X}, Full (put b m k' i) c → (c = b ∧ ¬(m = .hold ∧ k' = .nil)) ∨ (Full i c ∧ c ≠ b) ∨ Full k' c
  | .nil, h => h.elim
  | .lit _ _ nx, h | .err _ _ nx, h | .text _ _ _ _ nx, h | .eff _ _ _ nx, h => full_put (i := nx) h
  | .elem _ _ k nx, h | .ife _ _ _ _ k nx, h => by
    rcases h with h | h
    · have := full_put h; simp only [Full]; grind
    · have := full_put h; simp only [Full]; grind
  | .bnd e _ _ _ _ m0 k nx, h => by
    simp only [put] at h
    split at h
    · next he =>
      subst he
      rcases h with h | h | h
      · exact .inl h
      · exact .inr (.inr h)
      · have := full_put h; simp only [Full]; grind
    · next he =>
      rcases h with ⟨rfl, h⟩ | h | h
      · by_cases hk : k = .nil
        · subst hk
          exact .inr (.inl ⟨.inl ⟨rfl, by simpa [put] using h⟩, he⟩)
        · exact .inr (.inl ⟨.inl ⟨rfl, fun h => hk h.2⟩, he⟩)
      · have := full_put h; simp only [Full]; grind
      · have := full_put h; simp only [Full]; grind

omit [DecidableEq V] in
/-- A boundary around another one shows something. -/
theorem full_E {b : Nat} : ∀ {i : F σ V X} {S : List Nat} {d : Nd σ V X}, look b i S = some d → ∀ q ∈ d.E, Full i q.1
  | .nil, _, _, h => by simp [look] at h
  | .lit _ _ nx, _, _, h | .err _ _ nx, _, _, h | .text _ _ _ _ nx, _, _, h | .eff _ _ _ nx, _, _, h => full_E (i := nx) h
  | .elem _ _ k nx, S, d, h | .ife _ _ _ _ k nx, S, d, h => by
    simp only [look, Option.or_eq_some_iff] at h
    intro q hq
    rcases h with h | ⟨_, h⟩
    · exact .inl (full_E h q hq)
    · exact .inr (full_E h q hq)
  | .bnd c p _ _ _ _ k nx, S, d, h => by
    simp only [look] at h
    intro q hq
    split at h
    · cases h; simp at hq
    · simp only [Option.or_eq_some_iff, Option.map_eq_some_iff] at h
      rcases h with ⟨d', h, rfl⟩ | ⟨_, h⟩
      · rcases List.mem_append.1 hq with hq | hq
        · exact .inr (.inl (full_E h q hq))
        · rw [List.mem_singleton.1 hq]
          refine .inl ⟨rfl, fun hk => ?_⟩
          rw [hk.2] at h
          simp [look] at h
      · exact .inr (.inr (full_E h q hq))

omit [DecidableEq V] in
/-- A boundary that shows nothing. -/
theorem look_hold {b : Nat} : ∀ {i : F σ V X} {S : List Nat} {d : Nd σ V X}, look b i S = some d → ¬Full i b → d.m = .hold ∧ d.k = .nil
  | .nil, _, _, h, _ => by simp [look] at h
  | .lit _ _ nx, _, _, h, hf | .err _ _ nx, _, _, h, hf | .text _ _ _ _ nx, _, _, h, hf | .eff _ _ _ nx, _, _, h, hf => look_hold (i := nx) h hf
  | .elem _ _ k nx, S, d, h, hf | .ife _ _ _ _ k nx, S, d, h, hf => by
    simp only [look, Option.or_eq_some_iff] at h
    rcases h with h | ⟨_, h⟩
    · exact look_hold h fun h => hf (.inl h)
    · exact look_hold h fun h => hf (.inr h)
  | .bnd c p _ _ _ _ k nx, S, d, h, hf => by
    simp only [look] at h
    split at h
    · next hc =>
      cases h
      exact Classical.byContradiction fun h => hf (.inl ⟨hc.symm, h⟩)
    · simp only [Option.or_eq_some_iff, Option.map_eq_some_iff] at h
      rcases h with ⟨d', h, rfl⟩ | ⟨_, h⟩
      · exact look_hold (d := d') h fun h => hf (.inr (.inl h))
      · exact look_hold h fun h => hf (.inr (.inr h))

omit [DecidableEq V] in
/-- What a boundary shows is a part of the page. -/
theorem full_look {b c : Nat} : ∀ {i : F σ V X} {S : List Nat} {d : Nd σ V X}, look b i S = some d → Full d.k c → Full i c
  | .nil, _, _, h, _ => by simp [look] at h
  | .lit _ _ nx, _, _, h, hf | .err _ _ nx, _, _, h, hf | .text _ _ _ _ nx, _, _, h, hf | .eff _ _ _ nx, _, _, h, hf => full_look (i := nx) h hf
  | .elem _ _ k nx, S, d, h, hf | .ife _ _ _ _ k nx, S, d, h, hf => by
    simp only [look, Option.or_eq_some_iff] at h
    rcases h with h | ⟨_, h⟩
    · exact .inl (full_look h hf)
    · exact .inr (full_look h hf)
  | .bnd e p _ _ _ _ k nx, S, d, h, hf => by
    simp only [look] at h
    split at h
    · cases h; exact .inr (.inl hf)
    · simp only [Option.or_eq_some_iff, Option.map_eq_some_iff] at h
      rcases h with ⟨d', h, rfl⟩ | ⟨_, h⟩
      · exact .inr (.inl (full_look (d := d') h hf))
      · exact .inr (.inr (full_look h hf))

omit [DecidableEq V] in
/-- A boundary with what it shows already. -/
theorem put_look {b : Nat} : ∀ {i : F σ V X} {S : List Nat} {d : Nd σ V X}, i.bids.Nodup → look b i S = some d → put b d.m d.k i = i
  | .nil, _, _, _, h => by simp [look] at h
  | .lit _ _ nx, _, _, hn, h | .err _ _ nx, _, _, hn, h | .text _ _ _ _ nx, _, _, hn, h | .eff _ _ _ nx, _, _, hn, h => by
    simp only [put]; rw [put_look (i := nx) hn h]
  | .elem _ _ k nx, S, d, hn, h | .ife _ _ _ _ k nx, S, d, hn, h => by
    obtain ⟨n1, n2, hd⟩ := List.nodup_append.1 hn
    simp only [look, Option.or_eq_some_iff] at h
    simp only [put]
    rcases h with h | ⟨h0, h⟩
    · rw [put_look n1 h, put_absent fun hc => hd _ (look_mem h) _ hc rfl]
    · rw [put_look n2 h, put_absent (look_none.1 h0)]
  | .bnd e p _ _ _ _ k nx, S, d, hn, h => by
    have hn' : (e :: k.bids ++ nx.bids).Nodup := hn
    obtain ⟨n1, n2, hd⟩ := List.nodup_append.1 hn'
    obtain ⟨_, n1⟩ := List.nodup_cons.1 n1
    simp only [look] at h
    simp only [put]
    split at h
    · next he =>
      subst he
      cases h
      rw [ite_eq_left rfl]
      rw [put_absent fun hc => hd _ (List.mem_cons_self ..) _ hc rfl]
    · next he =>
      rw [ite_eq_right he]
      simp only [Option.or_eq_some_iff, Option.map_eq_some_iff, Option.map_eq_none_iff] at h
      rcases h with ⟨d', h, rfl⟩ | ⟨h0, h⟩
      · rw [put_look n1 h, put_absent fun hc => hd _ (List.mem_cons_of_mem _ (look_mem h)) _ hc rfl]
      · rw [put_look n2 h, put_absent (look_none.1 h0)]

omit [DecidableEq V] in
/-- An action, and what becomes of its exception. -/
theorem atRes_hold {env : σ} {b : Nat} {i : F σ V X} {d : Nd σ V X} {r : BRes σ V X} {W : List Nat} (hd : look b i [] = some d)
    (h0 : r.2.2.2 = none → Hd r.1 W (Full (put b r.2.1 r.2.2.1 i)))
    (h1 : r.2.2.2 ≠ none → Hd r.1 W (Full i) ∧ put b r.2.1 r.2.2.1 i = i) :
    Hd (atRes env b i d.E r).1 W (Full (atRes env b i d.E r).2.1) := by
  simp only [atRes]
  split
  · next h => exact h0 h
  · next y hy =>
    obtain ⟨h1, h2⟩ := h1 (by simp [hy])
    split
    · rw [h2]; exact h1
    · next q hq =>
      refine (h1.kill _ (fun _ h => h)).take (full_E hd q (List.mem_of_find?_eq_some hq)) (fun c hc => ?_) _ _
      rcases full_put hc with h | h | h
      · simp at h
      · exact h
      · exact h.elim

omit [DecidableEq V] in
theorem after_hold {p : Page σ V X} {r : Res σ V X} (h : Hd r.1 (p.waiting.map (·.b)) (Full r.2.1)) : (p.after r).Hold := by
  obtain ⟨s, i, _ | y⟩ := r
  · exact h
  · exact h.mono rfl (Nat.le_refl _) (fun _ h => h)

theorem at_raise_hold {p : Page σ V X} (h : p.WF) (hh : p.Hold) (b : Nat) (y : X) : (p.at b (.raise y)).Hold := by
  by_cases hm : b ∈ p.root.bids
  · obtain ⟨d, hd⟩ := look_some [] hm
    rw [at_some h _ hd]
    exact after_hold (atRes_hold hd (by simp [doAct]) fun _ => ⟨hh, put_look h.nodup hd⟩)
  · rw [at_none p _ hm]; exact hh

/-- An action at boundary `b`, which has no task in progress. -/
theorem at_hold {p : Page σ V X} (h : p.WF) {b : Nat} (hh : p.HoldE b) (a : Act X) : (p.at b a).Hold := by
  have hr : p.Hold := hh.mono rfl (Nat.le_refl _) (fun _ h => .inl h)
  by_cases hm : b ∈ p.root.bids
  · obtain ⟨d, hd⟩ := look_some [] hm
    have kk : ∀ c, Full d.k c → Full p.root c := fun c => full_look hd
    have hh' : Hd p.st (p.waiting.map (·.b)) (fun c => Full p.root c ∨ c = b) := hh
    have off : ∀ c, Full (put b .hold .nil p.root) c → (Full p.root c ∨ c = b) ∧ c ≠ b := fun c hc => by
      rcases full_put hc with h | h | h
      · simp at h
      · exact ⟨.inl h.1, h.2⟩
      · exact h.elim
    cases a with
    | raise y => exact at_raise_hold h hr b y
    | take y =>
      rw [at_some h _ hd]
      exact after_hold (atRes_hold hd (fun _ => (hh'.kill d.k (fun _ h => h)).take (.inr rfl) off y _) (by simp [doAct]))
    | «show» n x j =>
      rw [at_some h _ hd]
      have h1 := mk_hold p.env (d.sn j) (b :: d.S) (some x) _ _ _ hh'
      refine after_hold (atRes_hold hd ?_ ?_) <;> simp only [doAct] <;> split <;> rename_i he <;> rw [he] at h1
      · refine fun _ => h1.mono rfl (Nat.le_refl _) fun c hc => ?_
        rcases full_put hc with h | h | h
        · exact .inr (.inr h.1)
        · exact .inr (.inl h.1)
        · rcases full_app.1 h with h | h
          · exact .inr (.inl (kk c h))
          · exact .inl h
      · simp
      · simp
      · exact fun _ => ⟨h1.mono rfl (Nat.le_refl _) (fun c hc => .inr (.inl hc)), put_look h.nodup hd⟩
    | reset =>
      rw [at_some h _ hd]
      have h1 := mk_hold p.env d.t (b :: d.S) d.ev _ _ _ (hh'.kill d.k (fun _ h => h))
      refine after_hold (atRes_hold hd ?_ ?_) <;> simp only [doAct] <;> split <;> rename_i he <;> rw [he] at h1
      · refine fun _ => h1.mono rfl (Nat.le_refl _) fun c hc => ?_
        rcases full_put hc with h | h | h
        · exact .inr (.inr h.1)
        · exact .inr (.inl h.1)
        · exact .inl h
      · split
        · exact fun _ => (h1.kill _ (fun _ h => h)).take (.inr (.inr rfl)) (fun c hc => ⟨.inr (off c hc).1, (off c hc).2⟩) _ _
        · exact fun _ => h1.mono rfl (Nat.le_refl _) (fun c hc => .inr (off c hc).1)
      · simp
      · split <;> simp
  · rw [at_none p a hm]; exact hr

theorem pass_hold {p : Page σ V X} (h : p.WF) (hh : p.Hold) : p.pass.Hold := by
  have w0 : Inv AnyOld p.st (fun q m T => At p.root [] q m T ∨ False) := h.inv.congr (by simp)
  have s0 : Sep p.root.bids [] (fun _ _ _ => False) p.st.n := ⟨h.nodup, h.lt, by simp, by simp, by simp⟩
  have h1 := walk_hold p.env (.render : Phase X) (fun _ => rfl) p.root [] p.st _ _ (fun _ => False) (hh.mono rfl (Nat.le_refl _) (by simp)) w0 s0 (by simp)
  obtain ⟨g1, g2⟩ := walk_ok h p.env .render
  simp only [Page.pass]
  split
  · exact after_hold (h1.mono rfl (Nat.le_refl _) (fun _ h => .inl h))
  · have hl : ∀ b ∈ (walk p.env .render p.root [] p.st).2.1.bids, b < (walk p.env .render p.root [] p.st).1.n := fun b hb => by
      rcases g2.mem b hb with h1 | h1
      · exact Nat.lt_of_lt_of_le (h.lt b h1) g2.le
      · exact h1.2
    have h2 := walk_hold p.env (.effects : Phase X) (fun _ => rfl) _ [] _ _ (fun _ _ _ => False) (fun _ => False) h1 (g1.congr (by simp)) ⟨g2.nodup, hl, by simp, by simp, by simp⟩ (by simp)
    exact after_hold (h2.mono rfl (Nat.le_refl _) (fun _ h => .inl h))

omit [DecidableEq V] in
theorem HoldE.hold {p : Page σ V X} {b : Nat} (h : p.HoldE b) : p.Hold := h.mono rfl (Nat.le_refl _) (fun _ h => .inl h)

theorem show_hold (cfg : Cfg σ X) {p : Page σ V X} (h : p.WF) {t : Task X} (hh : p.HoldE t.b) (a : Args X) : (p.show cfg t a).Hold := by
  have hr := HoldE.hold hh
  simp only [Page.show]
  split
  · exact hr.mono rfl (Nat.le_refl _) (fun _ h => h)
  · split
    · exact hr.mono rfl (Nat.le_refl _) (fun _ h => h)
    · exact at_raise_hold (p := p.emit _) (emit_ok h rfl).wf (hr.mono rfl (Nat.le_refl _) (fun _ h => h)) _ _
    · exact at_hold h hh _

omit [DecidableEq V] in
theorem called_hold {p : Page σ V X} {b : Nat} (hh : p.HoldE b) (q : σ × Bool) : (p.called q).HoldE b := by
  simp only [Page.called]
  split
  · exact hh.mono rfl (Nat.le_refl _) (fun _ h => .inr (h.elim (fun h => h.elim) id))
  · exact hh

theorem fail_hold (cfg : Cfg σ X) {p : Page σ V X} (h : p.WF) {t : Task X} (hh : p.HoldE t.b) (v : X) : (p.fail cfg t v).Hold := by
  have hn : (p.newReset t.b).HoldE t.b := hh.mono rfl (Nat.le_succ _) (fun _ h => h)
  have wn := (newReset_ok h t.b).wf
  have rs : ∀ {q : Page σ V X}, q.WF → q.HoldE t.b → ∀ y, (q.raise t y).Hold := fun w hq y =>
    at_raise_hold (emit_ok w rfl).wf ((HoldE.hold hq).mono rfl (Nat.le_refl _) (fun _ h => h)) _ _
  simp only [Page.fail]
  split
  · exact (HoldE.hold hh).mono rfl (Nat.le_refl _) (fun _ h => h)
  · split
    · exact show_hold cfg wn hn _
    · exact rs wn hn _
    · exact rs wn hn _
    · next hn' g _ =>
      have h1 : ((p.newReset t.b).emit (.onerror t.n t.b hn' v p.st.n (p.newReset t.b).root.dom)).HoldE t.b := hn.mono rfl (Nat.le_refl _) (fun _ h => h)
      have w1 := (emit_ok wn (e := .onerror t.n t.b hn' v p.st.n (p.newReset t.b).root.dom) rfl).wf
      split
      · exact rs (called_ok w1 _).wf (called_hold h1 _) _
      · exact show_hold cfg (called_ok w1 _).wf (called_hold h1 _) _

theorem task_hold (cfg : Cfg σ X) {p : Page σ V X} (h : p.WF) (hh : p.Hold) : (p.task cfg).Hold := by
  simp only [Page.task]
  split
  · exact hh
  · next t q hq =>
    have hh' : Hd p.st (p.waiting.map (·.b)) (Full p.root) := hh
    have n1 := hh'.nodup
    have n2 := hh'.no
    have n3 := hh'.plt
    rw [hq] at n1 n2 n3
    simp only [List.map_cons, List.cons_append, List.nodup_cons, List.mem_cons, forall_eq_or_imp] at n1 n2 n3
    have h0 : ({ p with st := { p.st with queue := q } } : Page σ V X).HoldE t.b :=
      ⟨n1.2, fun b hb hc => hc.elim (n2.2 b hb) (fun e => n1.1 (e ▸ hb)), fun b hb => hb.elim (hh'.lt b) (fun e => e ▸ n3.1), n3.2⟩
    have w0 := pop_wf h q
    simp only [Page.start]
    split
    · exact (HoldE.hold h0).mono rfl (Nat.le_refl _) (fun _ h => h)
    · have w1 : Page.WF { ({ p with st := { p.st with queue := q } } : Page σ V X).emit (.trans t.n t.x) with env := (cfg.tf t.x p.env).1 } :=
        (emit_ok w0 (e := .trans t.n t.x) rfl).wf.same rfl rfl
      have h1 : Page.HoldE { ({ p with st := { p.st with queue := q } } : Page σ V X).emit (.trans t.n t.x) with env := (cfg.tf t.x p.env).1 } t.b :=
        h0.mono rfl (Nat.le_refl _) (fun _ h => h)
      split
      · exact fail_hold cfg w1 h1 _
      · exact at_raise_hold (emit_ok w1 rfl).wf ((HoldE.hold h1).mono rfl (Nat.le_refl _) (fun _ h => h)) _ _
      · refine ⟨?_, fun b hb hc => ?_, hh'.lt, fun b hb => ?_⟩
        · simp only [Page.emit, St.emit, List.map_append, List.map_cons, List.map_nil]
          rw [← List.append_assoc]
          exact List.nodup_append.2 ⟨n1.2, by simp, fun a ha c hc e => n1.1 (by rw [← List.mem_singleton.1 hc, ← e]; exact ha)⟩
        · simp only [Page.emit, St.emit, List.map_append, List.map_cons, List.map_nil, ← List.append_assoc, List.mem_append (t := [t.b]), List.mem_singleton] at hb
          exact hb.elim (fun h => n2.2 b h hc) (fun e => n2.1 (e ▸ hc))
        · simp only [Page.emit, St.emit, List.map_append, List.map_cons, List.map_nil, ← List.append_assoc, List.mem_append (t := [t.b]), List.mem_singleton] at hb
          exact hb.elim (n3.2 b) (fun e => e ▸ n3.1)

theorem settle_hold (cfg : Cfg σ X) {p : Page σ V X} (h : p.WF) (hh : p.Hold) (n : Nat) (r : Except X X) : (p.settle cfg n r).Hold := by
  simp only [Page.settle]
  split
  · exact hh
  · next t ht =>
    have hh' : Hd p.st (p.waiting.map (·.b)) (Full p.root) := hh
    have htm := List.mem_of_find?_eq_some ht
    have htn : t.n = n := by simpa using List.find?_some ht
    have htb : t.b ∈ p.st.queue.map (·.b) ++ p.waiting.map (·.b) := List.mem_append_right _ (List.mem_map.2 ⟨t, htm, rfl⟩)
    have sb : (p.st.queue.map (·.b) ++ (p.waiting.filter (·.n != n)).map (·.b)).Sublist (p.st.queue.map (·.b) ++ p.waiting.map (·.b)) :=
      (List.Sublist.refl _).append (List.filter_sublist.map _)
    have nb : t.b ∉ p.st.queue.map (·.b) ++ (p.waiting.filter (·.n != n)).map (·.b) := by
      intro hm
      have hnd := hh'.nodup
      rw [List.nodup_append] at hnd
      rcases List.mem_append.1 hm with hm | hm
      · exact hnd.2.2 _ hm _ (List.mem_map.2 ⟨t, htm, rfl⟩) rfl
      · obtain ⟨t', h1, h2⟩ := List.mem_map.1 hm
        obtain ⟨h1, h3⟩ := List.mem_filter.1 h1
        have : t' = t := inj_of_nodup hnd.2.1 h1 htm h2
        simp [this, htn] at h3
    have h1 : Page.HoldE { p.emit (.settled t.n r) with waiting := p.waiting.filter (·.n != n) } t.b :=
      ⟨sb.nodup hh'.nodup, fun b hb hc => hc.elim (hh'.no b (sb.subset hb)) (fun e => nb (e ▸ hb)), fun b hb => hb.elim (hh'.lt b) (fun e => e ▸ hh'.plt _ htb),
        fun b hb => hh'.plt b (sb.subset hb)⟩
    have w1 : Page.WF { p.emit (.settled t.n r) with waiting := p.waiting.filter (·.n != n) } := (emit_ok h (e := .settled t.n r) rfl).wf.same rfl rfl
    split
    · exact fail_hold cfg w1 h1 _
    · exact at_raise_hold (emit_ok w1 rfl).wf ((HoldE.hold h1).mono rfl (Nat.le_refl _) (fun _ h => h)) _ _

/-! ## Forks -/

omit [DecidableEq V] in
/-- A fork keeps at most one exception for a boundary, which exists. -/
theorem scan_nodup {env : σ} : ∀ {i : F σ V X}, i.bids.Nodup → ((scan env i).1.map (·.1)).Nodup ∧ ∀ q ∈ (scan env i).1, q.1 ∈ i.bids
  | .nil, _ => by simp [scan]
  | .lit _ _ nx, h | .err _ _ nx, h | .text _ _ _ _ nx, h | .eff _ _ _ nx, h => scan_nodup (i := nx) h
  | .elem _ _ k nx, h => by
    obtain ⟨n1, n2, hd⟩ := List.nodup_append.1 h
    exact seq (scan_nodup n1) (scan_nodup n2) hd
  | .ife c t ev on k nx, h => by
    obtain ⟨n1, n2, hd⟩ := List.nodup_append.1 h
    refine seq (q := match c env with
      | .error y => ([], some y)
      | .ok true => if on then scan env k else ([], (mk env t [] ev (⟨0, [], []⟩ : St V X)).2.2)
      | .ok false => if on then ([], none) else scan env k) ?_ (scan_nodup n2) hd
    split
    · simp
    · split
      · exact scan_nodup n1
      · simp
    · split
      · simp
      · exact scan_nodup n1
  | .bnd b p _ _ _ _ k nx, h => by
    have h' : (b :: k.bids ++ nx.bids).Nodup := h
    obtain ⟨n1, n2, hd⟩ := List.nodup_append.1 h'
    obtain ⟨n0, n1⟩ := List.nodup_cons.1 n1
    have h1 := scan_nodup (env := env) n1
    refine seq (q := match scan env k with
      | (d, some y) => if p.able env then (d ++ [(b, y)], none) else (d, some y)
      | (d, none) => (d, none)) ?_ (scan_nodup n2) hd
    split <;> rename_i he <;> rw [he] at h1
    · split
      · simp only [List.map_append, List.nodup_append, List.map_cons, List.map_nil, List.mem_append, List.mem_singleton] at h1 ⊢
        refine ⟨⟨h1.1, by simp, ?_⟩, ?_⟩
        · rintro a ha c rfl e
          obtain ⟨q, hq, rfl⟩ := List.mem_map.1 ha
          exact n0 (e ▸ h1.2 q hq)
        · rintro q (hq | rfl)
          · exact List.mem_cons_of_mem _ (h1.2 q hq)
          · exact List.mem_cons_self ..
      · exact ⟨h1.1, fun q hq => List.mem_cons_of_mem _ (h1.2 q hq)⟩
    · exact ⟨h1.1, fun q hq => List.mem_cons_of_mem _ (h1.2 q hq)⟩
where
  seq {q r : List (Nat × X) × Option X} {K N : List Nat} (h1 : (q.1.map (·.1)).Nodup ∧ ∀ a ∈ q.1, a.1 ∈ K)
      (h2 : (r.1.map (·.1)).Nodup ∧ ∀ a ∈ r.1, a.1 ∈ N) (hd : ∀ a ∈ K, ∀ b ∈ N, a ≠ b) :
      ((match q with | (d, some y) => (d, some y) | (d, none) => (d ++ r.1, r.2) : List (Nat × X) × Option X).1.map (·.1)).Nodup ∧
        ∀ a ∈ (match q with | (d, some y) => (d, some y) | (d, none) => (d ++ r.1, r.2) : List (Nat × X) × Option X).1, a.1 ∈ K ++ N := by
    obtain ⟨d, _ | y⟩ := q
    · simp only [List.map_append, List.nodup_append, List.mem_append]
      refine ⟨⟨h1.1, h2.1, ?_⟩, fun a ha => ha.elim (fun h => .inl (h1.2 a h)) (fun h => .inr (h2.2 a h))⟩
      intro a ha b hb
      obtain ⟨a', ha', rfl⟩ := List.mem_map.1 ha
      obtain ⟨b', hb', rfl⟩ := List.mem_map.1 hb
      exact hd _ (h1.2 _ ha') _ (h2.2 _ hb')
    · exact ⟨h1.1, fun a ha => List.mem_append_left _ (h1.2 a ha)⟩

theorem show_forks (cfg : Cfg σ X) (p : Page σ V X) (t : Task X) (a : Args X) : (p.show cfg t a).forks = p.forks := by
  simp only [Page.show]
  (repeat' split) <;> rfl

theorem fail_forks (cfg : Cfg σ X) (p : Page σ V X) (t : Task X) (v : X) : (p.fail cfg t v).forks = p.forks := by
  have hc : ∀ (q : Page σ V X) c, (q.called c).forks = q.forks := fun q c => by simp only [Page.called]; split <;> rfl
  simp only [Page.fail]
  split
  · rfl
  · split
    · rw [show_forks]; rfl
    · rfl
    · rfl
    · split
      · exact hc _ _
      · rw [show_forks]; exact hc _ _

theorem task_forks (cfg : Cfg σ X) (p : Page σ V X) : (p.task cfg).forks = p.forks := by
  simp only [Page.task, Page.start]
  split
  · rfl
  · split
    · rfl
    · split
      · rw [fail_forks]; rfl
      · rfl
      · rfl

theorem settle_forks (cfg : Cfg σ X) (p : Page σ V X) (n : Nat) (r : Except X X) : (p.settle cfg n r).forks = p.forks := by
  simp only [Page.settle]
  split
  · rfl
  · split
    · rw [fail_forks]; rfl
    · rfl

theorem pass_forks (p : Page σ V X) : p.pass.forks = p.forks := by
  simp only [Page.pass]; split <;> rfl

theorem reset_forks (p : Page σ V X) (r : Nat) : (p.reset r).forks = p.forks := by
  simp only [Page.reset]
  split
  · rfl
  · split <;> rfl

theorem takes_forks : ∀ (l : List (Nat × X)) (p : Page σ V X), (l.foldl Page.takeAt p).forks = p.forks
  | [], _ => rfl
  | q :: l, p => takes_forks l (p.takeAt q)

theorem commit_forks (p : Page σ V X) (i : Nat) : (p.commit i).forks = p.forks.set i none := by
  simp only [Page.commit]
  split
  · rw [pass_forks, takes_forks]
  · next h =>
    refine List.ext_getElem? fun j => ?_
    rw [List.getElem?_set]
    split
    · next hj =>
      subst hj
      split
      · next hl =>
        cases hv : p.forks[i] with
        | none => simp [List.getElem?_eq_getElem hl, hv]
        | some f => exact absurd (by rw [List.getElem?_eq_getElem hl, hv]) (h f)
      · next hl => rw [List.getElem?_eq_none (by omega)]
    · rfl

/-- What the forks of a page keep. -/
def Page.ForksOk (p : Page σ V X) : Prop := ∀ f, some f ∈ p.forks → (f.errs.map (·.1)).Nodup

theorem step_forksOk (cfg : Cfg σ X) {p : Page σ V X} (h : p.WF) (hf : p.ForksOk) (s : Step σ X) : (p.step cfg s).ForksOk := by
  have hs : ∀ i, ∀ f, some f ∈ p.forks.set i none → (f.errs.map (·.1)).Nodup := fun i f hm => by
    rcases List.mem_or_eq_of_mem_set hm with h | h
    · exact hf f h
    · cases h
  cases s with
  | write u => exact hf
  | task => exact fun f hm => hf f (by rw [← task_forks cfg p]; exact hm)
  | pass => exact fun f hm => hf f (by rw [← pass_forks p]; exact hm)
  | settle n r => exact fun f hm => hf f (by rw [← settle_forks cfg p n r]; exact hm)
  | reset r => exact fun f hm => hf f (by rw [← reset_forks p r]; exact hm)
  | fork u =>
    intro f hm
    rcases List.mem_append.1 hm with hm | hm
    · exact hf f hm
    · simp only [List.mem_singleton, Option.some.injEq] at hm
      subst hm
      exact (scan_nodup h.nodup).1
  | commit i => exact fun f hm => hs i f (by rw [← commit_forks p i]; exact hm)
  | discard i => exact hs i
  | unmount => exact hf

/-! ## Runs -/

/-- The boundaries with a task in progress. -/
def Page.busy (p : Page σ V X) : List Nat := p.st.queue.map (·.b) ++ p.waiting.map (·.b)

/-- A step that does not call a reset function of a boundary with a task in progress, and does not commit a fork that keeps an exception
    for such a boundary. -/
def Page.safe (p : Page σ V X) : Step σ X → Prop
  | .reset r => ∀ b, p.resets.lookup r = some b → b ∉ p.busy
  | .commit i => ∀ f, p.forks[i]? = some (some f) → ∀ q ∈ f.errs, q.1 ∉ p.busy
  | _ => True

/-- The pages that a program reaches by such steps. -/
inductive Safe (cfg : Cfg σ X) : Page σ V X → Prop
  | mount (env : σ) (t : T σ V X) : Safe cfg (mount env t)
  | step {p : Page σ V X} (s : Step σ X) : Safe cfg p → p.safe s → Safe cfg (p.step cfg s)

theorem Safe.reach {cfg : Cfg σ X} {p : Page σ V X} (h : Safe cfg p) : Reach cfg p := by
  induction h with
  | mount env t => exact ⟨env, t, [], rfl⟩
  | step s _ _ ih =>
    obtain ⟨env, t, l, rfl⟩ := ih
    exact ⟨env, t, l ++ [s], by simp [Page.run]⟩

omit [DecidableEq V] in
theorem free_hold {p : Page σ V X} {b : Nat} (h : p.Hold) (hb : b < p.st.n) (hf : b ∉ p.busy) : p.HoldE b :=
  ⟨h.nodup, fun c hc h1 => h1.elim (h.no c hc) (fun e => hf (e ▸ hc)), fun c hc => hc.elim (h.lt c) (fun e => e ▸ hb), h.plt⟩

theorem takes_hold : ∀ (l : List (Nat × X)) {p : Page σ V X}, p.WF → p.Hold → (l.map (·.1)).Nodup → (∀ q ∈ l, q.1 ∉ p.busy) → (l.foldl Page.takeAt p).Hold
  | [], _, _, hh, _, _ => hh
  | q :: l, p, h, hh, hn, hf => by
    obtain ⟨n1, n2⟩ := List.nodup_cons.1 hn
    have w1 := (at_ok h q.1 (.take q.2)).wf
    by_cases hb : q.1 ∈ p.root.bids
    · refine takes_hold l w1 (at_hold h (free_hold hh (h.lt _ hb) (hf q (List.mem_cons_self ..))) _) n2 fun q' hq' hm => ?_
      obtain ⟨d, hd⟩ := look_some [] hb
      have hb' : (p.at q.1 (.take q.2)).busy = p.st.queue.map (·.b) ++ [q.1] ++ p.waiting.map (·.b) := by
        rw [at_some h _ hd]
        simp [atRes, doAct, Page.busy, Page.after, St.take, St.kill]
      have hm' : q'.1 ∈ (p.at q.1 (.take q.2)).busy := hm
      rw [hb'] at hm'
      simp only [List.mem_append, List.mem_singleton] at hm'
      rcases hm' with (h1 | h1) | h1
      · exact hf q' (List.mem_cons_of_mem _ hq') (List.mem_append_left _ h1)
      · exact n1 (List.mem_map.2 ⟨q', hq', h1⟩)
      · exact hf q' (List.mem_cons_of_mem _ hq') (List.mem_append_right _ h1)
    · have h1 : p.takeAt q = p := at_none p _ hb
      rw [List.foldl_cons, h1]
      exact takes_hold l h hh n2 fun q' hq' => hf q' (List.mem_cons_of_mem _ hq')

theorem step_hold (cfg : Cfg σ X) {p : Page σ V X} (h : p.WF) (hh : p.Hold) (hf : p.ForksOk) (s : Step σ X) (hs : p.safe s) : (p.step cfg s).Hold := by
  cases s with
  | write u => exact hh
  | task => exact task_hold cfg h hh
  | pass => exact pass_hold h hh
  | settle n r => exact settle_hold cfg h hh n r
  | reset r =>
    simp only [Page.step, Page.reset]
    split
    · exact hh
    · next b hb =>
      split
      · exact hh
      · next hn =>
        have hb' : b ∈ p.root.bids := Decidable.byContradiction fun h => hn (.inr h)
        exact at_hold (p := { p with used := r :: p.used }) (h.same rfl rfl) (free_hold (p := p) hh (h.lt b hb') (hs b hb)) _
  | fork u => exact hh
  | commit i =>
    simp only [Page.step, Page.commit]
    split
    · next f hi =>
      have w1 : Page.WF { p with env := f.upd p.env, forks := p.forks.set i none } := h.same rfl rfl
      exact pass_hold (takes_ok f.errs w1).wf (takes_hold f.errs w1 hh (hf f (List.mem_of_getElem? hi)) (hs f hi))
    · exact hh
  | discard i => exact hh
  | unmount => exact hh.mono rfl (Nat.le_refl _) (fun _ h => h.elim)

omit [DecidableEq V] in
theorem mount_hold (env : σ) (t : T σ V X) : (mount env t).Hold := by
  have h0 : Hd (⟨0, [], []⟩ : St V X) [] (fun _ => False) := ⟨by simp, by simp, by simp, by simp⟩
  have h1 := mk_hold env t [] none _ _ _ h0
  simp only [mount]
  split <;> rename_i he <;> rw [he] at h1
  · exact h1.mono rfl (Nat.le_refl _) (fun _ h => .inl h)
  · exact h1.mono rfl (Nat.le_refl _) (fun _ h => h.elim)

/-- While a task of a boundary is in progress, the boundary shows nothing, and has no other task. -/
theorem safe_hold {cfg : Cfg σ X} {p : Page σ V X} (h : Safe cfg p) : p.Hold ∧ p.ForksOk := by
  induction h with
  | mount env t =>
    refine ⟨mount_hold env t, fun f hf => ?_⟩
    simp only [mount] at hf
    split at hf <;> simp at hf
  | step s h hs ih =>
    have w := reach_wf h.reach
    exact ⟨step_hold cfg w ih.1 ih.2 s hs, step_forksOk cfg w ih.2 s⟩

end SvelteAsync.Pkg16SpecialElements12
