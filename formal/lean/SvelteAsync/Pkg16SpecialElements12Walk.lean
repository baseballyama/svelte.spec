/-
  Annex D.9 (SvelteAsync), work package 16-special-elements-12: what a walk does to the effects, the nodes and the
  boundaries of an instance (`walk_inv`).
-/
import SvelteAsync.Pkg16SpecialElements12Inv

namespace SvelteAsync.Pkg16SpecialElements12

variable {σ V X : Type} {Old : Nat → List Nat → Prop}

/-- Two descriptions of the same atoms. -/
local macro "atoms" : tactic => `(tactic| (intro q m T; first | grind | (simp only [At, doAct]; done) | (simp only [At, doAct]; grind)))

/-- The boundaries `N` of a part of a page that is inside the boundaries `S`, next to the atoms `A`: they occur once. -/
structure Sep (N S : List Nat) (A : Atoms) (n : Nat) : Prop where
  nodup : N.Nodup
  lt : ∀ b ∈ N, b < n
  nS : ∀ b ∈ N, b ∉ S
  out : ∀ b ∈ N, ∀ q m T, A q m T → b ∉ T
  hS : ∀ b ∈ S, b < n

theorem Sep.next {N S K K' : List Nat} {A B : Atoms} {n n' : Nat} (h : Sep N S A n) (g : Grow n n' K K') (hd : ∀ c ∈ N, c ∉ K)
    (hT : ∀ q m T, B q m T → ∀ b ∈ T, b ∈ S ∨ b ∈ K') : Sep N S (fun q m T => B q m T ∨ A q m T) n' := by
  refine ⟨h.nodup, fun b hb => Nat.lt_of_lt_of_le (h.lt b hb) g.le, h.nS, fun b hb q m T ha hc => ?_,
    fun b hb => Nat.lt_of_lt_of_le (h.hS b hb) g.le⟩
  rcases ha with ha | ha
  · rcases hT q m T ha b hc with h1 | h1
    · exact h.nS b hb h1
    · rcases g.mem b h1 with h2 | h2
      · exact hd b hb h2
      · exact Nat.lt_irrefl _ (Nat.lt_of_lt_of_le (h.lt b hb) h2.1)
  · exact h.out b hb q m T ha hc

theorem Sep.left {K N S : List Nat} {A : Atoms} {n : Nat} (h : Sep (K ++ N) S A n) {B : Atoms} (hB : ∀ q m T, B q m T → ∀ b ∈ T, b ∈ S ∨ b ∈ N) :
    Sep K S (fun q m T => B q m T ∨ A q m T) n := by
  obtain ⟨n1, n2, hd⟩ := List.nodup_append.1 h.nodup
  refine ⟨n1, fun b hb => h.lt b (List.mem_append_left _ hb), fun b hb => h.nS b (List.mem_append_left _ hb), fun b hb q m T ha hc => ?_, h.hS⟩
  rcases ha with ha | ha
  · rcases hB q m T ha b hc with h1 | h1
    · exact h.nS b (List.mem_append_left _ hb) h1
    · exact hd b hb b h1 rfl
  · exact h.out b (List.mem_append_left _ hb) q m T ha hc

theorem Sep.right {K N S : List Nat} {A : Atoms} {n : Nat} (h : Sep (K ++ N) S A n) : Sep N S A n ∧ ∀ c ∈ N, c ∉ K := by
  obtain ⟨_, n2, hd⟩ := List.nodup_append.1 h.nodup
  exact ⟨⟨n2, fun b hb => h.lt b (List.mem_append_right _ hb), fun b hb => h.nS b (List.mem_append_right _ hb),
    fun b hb => h.out b (List.mem_append_right _ hb), h.hS⟩, fun c hc hk => hd c hk c hc rfl⟩

/-- The content of a boundary. -/
theorem Sep.inside {b : Nat} {K S : List Nat} {A : Atoms} {n : Nat} (h : Sep (b :: K) S A n) : Sep K (b :: S) A n := by
  obtain ⟨n1, n2⟩ := List.nodup_cons.1 h.nodup
  refine ⟨n2, fun c hc => h.lt c (List.mem_cons_of_mem _ hc), fun c hc hs => ?_, fun c hc => h.out c (List.mem_cons_of_mem _ hc), fun c hc => ?_⟩
  · rcases List.mem_cons.1 hs with rfl | hs
    · exact n1 hc
    · exact h.nS c (List.mem_cons_of_mem _ hc) hs
  · rcases List.mem_cons.1 hc with rfl | hc
    · exact h.lt c (List.mem_cons_self ..)
    · exact h.hS c hc

theorem at_app : ∀ {i j : F σ V X} {S : List Nat} {q : Bool} {m : Nat} {T : List Nat}, At (i.app j) S q m T ↔ At i S q m T ∨ At j S q m T
  | .nil, _, _, _, _, _ => by simp [F.app, At]
  | .lit _ _ nx, _, _, _, _, _ | .err _ _ nx, _, _, _, _, _ | .text _ _ _ _ nx, _, _, _, _, _ | .eff _ _ (some (_, _, _)) nx, _, _, _, _, _
  | .eff _ _ none nx, _, _, _, _, _ | .elem _ _ _ nx, _, _, _, _, _ | .ife _ _ _ _ _ nx, _, _, _, _, _ | .bnd _ _ _ _ _ _ _ nx, _, _, _, _, _ => by
    simp only [F.app, At, at_app (i := nx)]
    try grind

theorem bids_app : ∀ (i j : F σ V X), (i.app j).bids = i.bids ++ j.bids
  | .nil, _ => rfl
  | .lit _ _ nx, _ | .err _ _ nx, _ | .text _ _ _ _ nx, _ | .eff _ _ _ nx, _ => by simp only [F.app, F.bids, bids_app nx]
  | .elem _ _ _ nx, _ | .ife _ _ _ _ _ nx, _ | .bnd _ _ _ _ _ _ _ nx, _ => by simp [F.app, F.bids, bids_app nx]

/-- What an operation on a boundary does to what it shows. -/
def BOk (Old : Nat → List Nat → Prop) (s : St V X) (b : Nat) (S : List Nat) (A : Atoms) (k : F σ V X) (r : BRes σ V X) : Prop :=
  Inv Old r.1 (fun q m T => At r.2.2.1 (b :: S) q m T ∨ A q m T) ∧ Grow s.n r.1.n k.bids r.2.2.1.bids

theorem guard_inv {env : σ} {p : Props σ X} {b : Nat} {S : List Nat} {A : Atoms} {m : Mode X} {s : St V X} {k : F σ V X} {r : Res σ V X}
    (hb : b < s.n) (hA : ∀ q m T, A q m T → b ∉ T) (h : Inv Old r.1 (fun q m T => At r.2.1 (b :: S) q m T ∨ A q m T))
    (g : Grow s.n r.1.n k.bids r.2.1.bids) : BOk Old s b S A k (guard env p b m r) := by
  obtain ⟨s', k', e⟩ := r
  cases e with
  | none => exact ⟨h, g⟩
  | some y =>
    simp only [guard]
    split
    · exact ⟨(h.kill.take (Nat.lt_of_lt_of_le hb g.le) hA y _).congr (by atoms), .nil (Nat.le_succ_of_le g.le)⟩
    · exact ⟨h, g⟩

theorem act_inv {env : σ} {p : Props σ X} {sn : Nat → T σ V X} {t : T σ V X} {ev : Option (Args X)} {b : Nat} {S : List Nat} {A : Atoms} {m : Mode X}
    {s : St V X} {k : F σ V X} (a : Act X) (hs : Sep k.bids (b :: S) A s.n) (hA : ∀ q m T, A q m T → b ∉ T)
    (h : Inv Old s (fun q m T => At k (b :: S) q m T ∨ A q m T)) : BOk Old s b S A k (doAct env b p sn t ev S m k s a) := by
  have hb : b < s.n := hs.hS b (List.mem_cons_self ..)
  cases a with
  | raise y => exact ⟨h, .refl hs.nodup⟩
  | take y => exact ⟨(h.kill.take hb hA y _).congr (by atoms), .nil (Nat.le_succ _)⟩
  | «show» n a j =>
    obtain ⟨h1, h2⟩ := mk_inv env (sn j) (b :: S) (some a) s _ h hs.hS
    simp only [doAct]
    split
    · next s' k' he =>
      rw [he] at h1 h2
      refine ⟨(h1.emit rfl).congr (by intro q m T; grind [at_app]), ?_⟩
      rw [bids_app]
      simpa [St.emit] using (Grow.refl hs.nodup).app h2 (by simpa using hs.nodup) (by simpa using hs.lt)
    · next s' k' y he =>
      rw [he] at h1 h2
      exact ⟨h1.kill.emit rfl, h2.le, hs.nodup, fun b hb => .inl hb⟩
  | reset =>
    have hS : ∀ c ∈ b :: S, c < (s.kill k).n := hs.hS
    obtain ⟨h1, h2⟩ := mk_inv env t (b :: S) ev (s.kill k) _ h.kill hS
    simp only [doAct]
    split
    · next s' k' he =>
      rw [he] at h1 h2
      exact ⟨h1, h2.le, h2.nodup, fun c hc => by rcases h2.mem c hc with h | h; simp at h; exact .inr h⟩
    · next s' k' y he =>
      rw [he] at h1 h2
      split
      · exact ⟨(h1.kill.take (Nat.lt_of_lt_of_le hb h2.le) hA y _).congr (by atoms), .nil (Nat.le_succ_of_le h2.le)⟩
      · exact ⟨(h1.kill.emit (e := .escaped y) rfl).congr (by atoms), .nil h2.le⟩

variable [DecidableEq V]

/-- What a walk does. -/
theorem walk_inv (env : σ) (ph : Phase X) : ∀ (i : F σ V X) (S : List Nat) (s : St V X) (A : Atoms),
    Inv Old s (fun q m T => At i S q m T ∨ A q m T) → Sep i.bids S A s.n →
    Inv Old (walk env ph i S s).1 (fun q m T => At (walk env ph i S s).2.1 S q m T ∨ A q m T) ∧
      Grow s.n (walk env ph i S s).1.n i.bids (walk env ph i S s).2.1.bids := by
  intro i
  -- a node without boundaries before the rest
  have one : ∀ {nx : F σ V X} {S : List Nat} {s : St V X} {A C : Atoms} {n : Nat}, Sep nx.bids S A s.n → s.n ≤ n → (∀ q m T, C q m T → T = S) →
      Sep nx.bids S (fun q m T => C q m T ∨ A q m T) n := fun {nx S s A C n} h hl hC =>
    h.next (K := []) (K' := []) ⟨hl, List.nodup_nil, by simp⟩ (by simp) (fun q m T hc b hb => .inl (hC q m T hc ▸ hb))
  induction i with
  | nil => intro S s A h hs; exact ⟨h, .refl List.nodup_nil⟩
  | lit j t nx ih | err j t nx ih =>
    intro S s A h hs
    obtain ⟨h1, h2⟩ := ih S s (fun q m T => (q = false ∧ m = j ∧ T = S) ∨ A q m T) (h.congr (by atoms)) (one hs (Nat.le_refl _) (fun _ _ _ h => h.2.2))
    exact ⟨h1.congr (by intro q m T; simp only [walk, At]; grind), h2⟩
  | text j f d v nx ih =>
    intro S s A h hs
    obtain ⟨h1, h2⟩ := ih S s (fun q m T => (q = false ∧ m = j ∧ T = S) ∨ A q m T) (h.congr (by atoms)) (one hs (Nat.le_refl _) (fun _ _ _ h => h.2.2))
    simp only [walk]
    split
    · split
      · exact ⟨h, .refl hs.nodup⟩
      · exact ⟨h1.congr (by atoms), h2⟩
    · exact ⟨h1.congr (by atoms), h2⟩
  | eff pre f l nx ih =>
    intro S s A h hs
    have hu : Inv Old (s.undo l) (fun q m T => At nx S q m T ∨ A q m T) := by
      refine Inv.undo (S := S) (pre := pre) (f := f) (h.congr ?_)
      intro q m T
      rcases l with _ | ⟨_, r, v⟩ <;> simp only [At] <;> grind
    have hun : (s.undo l).n = s.n := by rcases l with _ | ⟨_, r, v⟩ <;> rfl
    simp only [walk]
    split
    · split
      · exact ⟨hu.congr (by atoms), by rw [hun]; exact .refl hs.nodup⟩
      · next w _ =>
        have hr := hu.run (S := S) (by rw [hun]; exact hs.hS) w
        obtain ⟨h1, h2⟩ := ih S _ (fun q m T => (q = true ∧ m = (s.undo l).n ∧ T = S) ∨ A q m T) (hr.congr (by atoms))
          (one hs (show s.n ≤ (s.undo l).n + 1 by omega) (fun _ _ _ h => h.2.2))
        refine ⟨h1.congr (by rw [hun]; atoms), ?_⟩
        show Grow s.n (walk env ph nx S ((s.undo l).run w S)).1.n nx.bids (walk env ph nx S ((s.undo l).run w S)).2.1.bids
        have hn : ((s.undo l).run w S).n = s.n + 1 := by simp only [St.run, St.next, St.emit, hun]
        rw [hn] at h2
        have := h2.le
        exact ⟨by omega, h2.nodup, fun b hb => (h2.mem b hb).imp id (fun h => ⟨by omega, h.2⟩)⟩
    · obtain ⟨h1, h2⟩ := ih S s (fun q m T => At (.eff pre f l (.nil : F σ V X)) S q m T ∨ A q m T)
        (h.congr (by intro q m T; rcases l with _ | ⟨_, r, v⟩ <;> simp only [At] <;> grind))
        (one hs (Nat.le_refl _) (fun q m T h => by rcases l with _ | ⟨_, r, v⟩ <;> simp [At] at h; exact h.2.2))
      exact ⟨h1.congr (by intro q m T; rcases l with _ | ⟨_, r, v⟩ <;> simp only [At] <;> grind), h2⟩
  | elem j t k nx ihk ih =>
    intro S s A h hs
    have hs1 : Sep (k.bids ++ nx.bids) S (fun q m T => (q = false ∧ m = j ∧ T = S) ∨ A q m T) s.n :=
      hs.next (K := []) (K' := []) ⟨Nat.le_refl _, List.nodup_nil, by simp⟩ (by simp) (fun q m T hc b hb => .inl (hc.2.2 ▸ hb))
    obtain ⟨h1, h2⟩ := ihk S s _ (h.congr (B := fun q m T => At k S q m T ∨ At nx S q m T ∨ (q = false ∧ m = j ∧ T = S) ∨ A q m T) (by atoms))
      (hs1.left (fun q m T ha => at_stack ha))
    simp only [walk]
    split
    · next s' k' y he =>
      rw [he] at h1 h2
      refine ⟨h1.congr (by atoms), ?_⟩
      exact h2.app ⟨Nat.le_refl _, hs1.right.1.nodup, fun b hb => .inl hb⟩ hs.nodup hs.lt
    · next s' k' he =>
      rw [he] at h1 h2
      obtain ⟨h3, h4⟩ := ih S s' (fun q m T => At k' S q m T ∨ (q = false ∧ m = j ∧ T = S) ∨ A q m T) (h1.congr (by atoms))
        (hs1.right.1.next h2 hs1.right.2 (fun q m T ha => at_stack ha))
      exact ⟨h3.congr (by atoms), h2.app h4 hs.nodup hs.lt⟩
  | ife c t ev on k nx ihk ih =>
    intro S s A h hs
    have key : ∀ (q : St V X × Bool × F σ V X × Option X), Inv Old q.1 (fun u m T => At q.2.2.1 S u m T ∨ At nx S u m T ∨ A u m T) →
        Grow s.n q.1.n k.bids q.2.2.1.bids → ∀ r : Res σ V X,
        (match q with
          | (s', on', k', some y) => (s', .ife c t ev on' k' nx, some y)
          | (s', on', k', none) => ((walk env ph nx S s').1, .ife c t ev on' k' (walk env ph nx S s').2.1, (walk env ph nx S s').2.2)) = r →
        Inv Old r.1 (fun u m T => At r.2.1 S u m T ∨ A u m T) ∧ Grow s.n r.1.n (k.bids ++ nx.bids) r.2.1.bids := by
      rintro ⟨s', on', k', e⟩ h1 h2 r rfl
      cases e with
      | some y => exact ⟨h1.congr (by atoms), h2.app ⟨Nat.le_refl _, hs.right.1.nodup, fun b hb => .inl hb⟩ hs.nodup hs.lt⟩
      | none =>
        obtain ⟨h3, h4⟩ := ih S s' (fun q m T => At k' S q m T ∨ A q m T) (h1.congr (by atoms))
          (hs.right.1.next h2 hs.right.2 (fun q m T ha => at_stack ha))
        exact ⟨h3.congr (by atoms), h2.app h4 hs.nodup hs.lt⟩
    have h0 : Inv Old s (fun q m T => At k S q m T ∨ At nx S q m T ∨ A q m T) := h.congr (by atoms)
    have nk : k.bids.Nodup := (List.nodup_append.1 hs.nodup).1
    have hk := ihk S s _ h0 (hs.left (fun q m T ha => at_stack ha))
    simp only [walk]
    refine key _ ?_ ?_ _ rfl
    all_goals split
    any_goals (first | exact h0 | exact Grow.refl nk)
    all_goals split
    any_goals (first | exact hk.1 | exact hk.2 | exact h0.kill.congr (by atoms) | exact Grow.nil (Nat.le_refl _))
    all_goals
      have hm := mk_inv env t S ev _ _ h0.kill hs.hS
      split
    all_goals next he =>
      rw [he] at hm
      first
        | exact hm.1
        | exact hm.1.kill.congr (by atoms)
        | exact Grow.nil hm.2.le
        | exact ⟨hm.2.le, hm.2.nodup, fun c hc => by rcases hm.2.mem c hc with h | h; simp at h; exact .inr h⟩
  | bnd b p sn t ev m k nx ihk ih =>
    intro S s A h hs
    have hs' : Sep (b :: k.bids ++ nx.bids) S A s.n := hs
    have key : ∀ (q : BRes σ V X), BOk Old s b S (fun u m T => At nx S u m T ∨ A u m T) k q → ∀ r : Res σ V X,
        (match q with
          | (s', m', k', some y) => (s', .bnd b p sn t ev m' k' nx, some y)
          | (s', m', k', none) => ((walk env ph nx S s').1, .bnd b p sn t ev m' k' (walk env ph nx S s').2.1, (walk env ph nx S s').2.2)) = r →
        Inv Old r.1 (fun u m T => At r.2.1 S u m T ∨ A u m T) ∧ Grow s.n r.1.n (b :: k.bids ++ nx.bids) r.2.1.bids := by
      rintro ⟨s', m', k', e⟩ ⟨h1, h2⟩ r rfl
      have hb := h2.cons (List.nodup_cons.1 (List.nodup_append.1 hs'.nodup).1).1 (hs'.lt b (by simp))
      cases e with
      | some y => exact ⟨h1.congr (by atoms), hb.app ⟨Nat.le_refl _, hs'.right.1.nodup, fun b hb => .inl hb⟩ hs'.nodup hs'.lt⟩
      | none =>
        obtain ⟨h3, h4⟩ := ih S s' (fun q m T => At k' (b :: S) q m T ∨ A q m T) (h1.congr (by atoms))
          (hs'.right.1.next hb hs'.right.2 (fun q m T ha c hc => by
            rcases at_stack ha c hc with h | h
            · rcases List.mem_cons.1 h with rfl | h
              · exact .inr (List.mem_cons_self ..)
              · exact .inl h
            · exact .inr (List.mem_cons_of_mem _ h)))
        exact ⟨h3.congr (by atoms), hb.app h4 hs'.nodup hs'.lt⟩
    have h0 : Inv Old s (fun q m T => At k (b :: S) q m T ∨ At nx S q m T ∨ A q m T) := h.congr (by atoms)
    have hs1 : Sep (b :: k.bids) S (fun q m T => At nx S q m T ∨ A q m T) s.n := hs'.left (fun q m T ha => at_stack ha)
    have hb : b < s.n := hs1.lt b (List.mem_cons_self ..)
    have hA := hs1.out b (List.mem_cons_self ..)
    simp only [walk]
    refine key _ ?_ _ rfl
    split
    · exact act_inv _ hs1.inside hA h0
    · obtain ⟨h1, h2⟩ := ihk (b :: S) s _ h0 hs1.inside
      exact guard_inv hb hA h1 h2

end SvelteAsync.Pkg16SpecialElements12
