/-
  Annex D.6 (SvelteRender), work package 11-bindings-08: what the operations of a flush do to the BindThis effects of the page
  (sec-bindthis, sec-updatebranchslot, sec-instantiatefragment).

  `Upd` relates the BindThis effects and component instances before and after an update to the operations: each effect that
  is gone has a teardown, each one whose parts changed has a run, each new one has a first run, and nothing else happens.
  `create_upd` and `update_upd` prove it for `create` and `update`, for all templates and all content.
-/
import SvelteRender.Pkg11Bindings08

namespace SvelteRender.Pkg11Bindings08

/-! ## The parts of the content that have a number -/

/-- A BindThis effect or a component instance. -/
inductive Un where
  | b (x : BI)
  | c (i : Nat)

/-- Its number. -/
def Un.id : Un → Nat
  | .b x => x.tgt.id
  | .c i => i

/-- The BindThis effects and component instances of content, in order. -/
def units : Live → List Un
  | .nil => []
  | .bind b r => .b b :: units r
  | .comp i _ k r => .c i :: (units k ++ units r)
  | .block _ _ k r => units k ++ units r
  | .node _ _ _ k r => units k ++ units r

/-- The numbers are different and used up. -/
def Fresh (B : List Un) (n : Nat) : Prop := (B.map Un.id).Nodup ∧ ∀ u ∈ B, u.id < n

/-- An operation that does not touch a bound place. -/
def Op.passive : Op → Prop
  | .say _ _ _ | .shown | .own _ => True
  | _ => False

/-- The BindThis `x` with other values of its parts. -/
def BI.at (x : BI) (ps : List Nat) : BI := { x with parts := ps }

@[simp] theorem BI.at_id (x : BI) (ps : List Nat) : (x.at ps).tgt = x.tgt := rfl
@[simp] theorem BI.at_parts (x : BI) (ps : List Nat) : (x.at ps).parts = ps := rfl
@[simp] theorem BI.at_at (x : BI) (ps qs : List Nat) : (x.at ps).at qs = x.at qs := rfl
@[simp] theorem BI.at_self (x : BI) : x.at x.parts = x := rfl

/-- Where a unit of the new content comes from: it is new, or it was there (with other values of its parts). -/
def Origin (B : List Un) (n m : Nat) (u : Un) : Prop :=
  (n ≤ u.id ∧ u.id < m) ∨ match u with
    | .b x => ∃ old, .b (x.at old) ∈ B
    | .c i => .c i ∈ B

/-- The number of the BindThis whose teardown an operation is. -/
def Op.dropId : Op → Option Nat
  | .drop b => some b.tgt.id
  | _ => none

theorem Op.dropId_eq {o : Op} {i : Nat} : o.dropId = some i ↔ ∃ b, o = .drop b ∧ b.tgt.id = i := by
  cases o <;> simp [Op.dropId]

/-- What an update that turns `B` into `A` performs (sec-bindthis). -/
structure Upd (B A : List Un) (now mid later : List Op) (n m : Nat) : Prop where
  le : n ≤ m
  nod : (A.map Un.id).Nodup
  org : ∀ u ∈ A, Origin B n m u
  now_ : ∀ o ∈ now, o.passive ∨ ∃ x, .b x ∈ B ∧ o = .drop x ∧ ∀ u ∈ A, u.id ≠ x.tgt.id
  once : (now.filterMap Op.dropId).Nodup
  keep : ∀ x, .b x ∈ B → .drop x ∈ now ∨
    ∃ ps, .b (x.at ps) ∈ A ∧ (ps = x.parts ∨ .rerun (x.at ps) x.parts ∈ mid)
  mid_ : ∀ o ∈ mid, ∃ x ps, .b x ∈ B ∧ .b (x.at ps) ∈ A ∧ o = .rerun (x.at ps) x.parts
  later_ : ∀ o ∈ later, (∃ c l, o = .say .effect c l ∧ n ≤ c ∧ c < m) ∨ ∃ x, .b x ∈ A ∧ n ≤ x.tgt.id ∧ o = .init x
  new : ∀ x, .b x ∈ A → n ≤ x.tgt.id → .init x ∈ later

theorem Origin.lt {B : List Un} {n m : Nat} {u : Un} (h : Origin B n m u) (hB : ∀ u ∈ B, u.id < n) (hm : n ≤ m) :
    u.id < m := by
  rcases h with h | h
  · exact h.2
  · cases u with
    | b x => obtain ⟨old, h⟩ := h; have := hB _ h; simp only [Un.id, BI.at_id] at this ⊢; omega
    | c i => have := hB _ h; omega

/-- A unit that was there has the number of one that was there. -/
theorem Origin.old {B : List Un} {n m : Nat} {u : Un} (h : Origin B n m u) : (n ≤ u.id ∧ u.id < m) ∨ ∃ v ∈ B, v.id = u.id := by
  rcases h with h | h
  · exact .inl h
  · cases u with
    | b x => obtain ⟨old, h⟩ := h; exact .inr ⟨_, h, rfl⟩
    | c i => exact .inr ⟨_, h, rfl⟩

theorem Origin.mono {B B' : List Un} {n m n' m' : Nat} {u : Un} (h : Origin B n m u) (hB : ∀ u ∈ B, u ∈ B') (hn : n' ≤ n)
    (hm : m ≤ m') : Origin B' n' m' u := by
  rcases h with h | h
  · exact .inl ⟨by omega, by omega⟩
  · cases u with
    | b x => obtain ⟨old, h⟩ := h; exact .inr ⟨old, hB _ h⟩
    | c i => exact .inr (hB _ h)

theorem Fresh.append {B₁ B₂ : List Un} {n : Nat} (h : Fresh (B₁ ++ B₂) n) :
    Fresh B₁ n ∧ Fresh B₂ n ∧ ∀ u ∈ B₁, ∀ v ∈ B₂, u.id ≠ v.id := by
  obtain ⟨h1, h2⟩ := h
  rw [List.map_append, List.nodup_append] at h1
  exact ⟨⟨h1.1, fun u hu => h2 u (List.mem_append_left _ hu)⟩, ⟨h1.2.1, fun u hu => h2 u (List.mem_append_right _ hu)⟩,
    fun u hu v hv => h1.2.2 _ (List.mem_map_of_mem hu) _ (List.mem_map_of_mem hv)⟩

theorem Fresh.mono {B : List Un} {n m : Nat} (h : Fresh B n) (hm : n ≤ m) : Fresh B m :=
  ⟨h.1, fun u hu => Nat.lt_of_lt_of_le (h.2 u hu) hm⟩

theorem Upd.fresh {B A : List Un} {now mid later : List Op} {n m : Nat} (h : Upd B A now mid later n m) (hB : Fresh B n) :
    Fresh A m := ⟨h.nod, fun u hu => (h.org u hu).lt hB.2 h.le⟩

/-- The order of the operations of one phase, and of the content, does not matter. -/
theorem Upd.congr {B A A' : List Un} {now now' mid mid' later later' : List Op} {n m : Nat}
    (h : Upd B A now mid later n m) (hA : A.Perm A') (hp : now.Perm now') (h2 : ∀ o, o ∈ mid ↔ o ∈ mid')
    (h3 : ∀ o, o ∈ later ↔ o ∈ later') : Upd B A' now' mid' later' n m where
  le := h.le
  nod := (hA.map _).nodup_iff.1 h.nod
  org u hu := h.org u (hA.mem_iff.2 hu)
  once := (hp.filterMap _).nodup_iff.1 h.once
  now_ o ho := by
    rcases h.now_ o (hp.mem_iff.2 ho) with h | ⟨x, a, b, c⟩
    · exact .inl h
    · exact .inr ⟨x, a, b, fun u hu => c u (hA.mem_iff.2 hu)⟩
  keep x hx := by
    rcases h.keep x hx with h | ⟨ps, a, b⟩
    · exact .inl (hp.mem_iff.1 h)
    · exact .inr ⟨ps, hA.mem_iff.1 a, b.imp_right (h2 _).1⟩
  mid_ o ho := by
    obtain ⟨x, ps, a, b, c⟩ := h.mid_ o ((h2 o).2 ho)
    exact ⟨x, ps, a, hA.mem_iff.1 b, c⟩
  later_ o ho := by
    rcases h.later_ o ((h3 o).2 ho) with h | ⟨x, a, b⟩
    · exact .inl h
    · exact .inr ⟨x, hA.mem_iff.1 a, b⟩
  new x hx hn := (h3 _).1 (h.new x (hA.mem_iff.2 hx) hn)

/-- The numbers may start earlier when nothing uses those below. -/
theorem Upd.lower {A : List Un} {now mid later : List Op} {n n' m : Nat} (h : Upd [] A now mid later n m) (hn : n' ≤ n) :
    Upd [] A now mid later n' m where
  le := Nat.le_trans hn h.le
  nod := h.nod
  org u hu := (h.org u hu).mono (fun _ h => h) hn (Nat.le_refl _)
  now_ := h.now_
  once := h.once
  keep := h.keep
  mid_ := h.mid_
  later_ o ho := by
    rcases h.later_ o ho with ⟨c, l, a, b, d⟩ | ⟨x, a, b, d⟩
    · exact .inl ⟨c, l, a, by omega, d⟩
    · exact .inr ⟨x, a, by omega, d⟩
  new x hx _ := by
    rcases h.org _ hx with a | ⟨_, a⟩
    · exact h.new x hx a.1
    · cases a

theorem Upd.empty (n : Nat) : Upd [] [] [] [] [] n n := by
  constructor <;> simp

/-- Two parts of the page that are updated one after the other. -/
theorem Upd.merge {B₁ B₂ A₁ A₂ : List Un} {now₁ now₂ mid₁ mid₂ later₁ later₂ : List Op} {n m k : Nat}
    (h₁ : Upd B₁ A₁ now₁ mid₁ later₁ n m) (h₂ : Upd B₂ A₂ now₂ mid₂ later₂ m k) (hf : Fresh (B₁ ++ B₂) n) :
    Upd (B₁ ++ B₂) (A₁ ++ A₂) (now₁ ++ now₂) (mid₁ ++ mid₂) (later₁ ++ later₂) n k := by
  obtain ⟨f1, f2, f3⟩ := hf.append
  have l1 := h₁.le
  have l2 := h₂.le
  -- numbers of the two results
  have c12 : ∀ u ∈ A₁, ∀ v ∈ A₂, u.id ≠ v.id := by
    intro u hu v hv e
    have hlt := (h₁.org u hu).lt f1.2 l1
    rcases (h₂.org v hv).old with a | ⟨v', a, b⟩
    · omega
    · have := f2.2 v' a
      rcases (h₁.org u hu).old with c | ⟨u', c, d⟩
      · omega
      · exact f3 u' c v' a (by omega)
  refine ⟨Nat.le_trans l1 l2, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [List.map_append, List.nodup_append]
    refine ⟨h₁.nod, h₂.nod, ?_⟩
    intro a ha b hb
    obtain ⟨u, hu, rfl⟩ := List.mem_map.1 ha
    obtain ⟨v, hv, rfl⟩ := List.mem_map.1 hb
    exact c12 u hu v hv
  · intro u hu
    rcases List.mem_append.1 hu with hu | hu
    · exact (h₁.org u hu).mono (fun _ h => List.mem_append_left _ h) (Nat.le_refl _) l2
    · exact (h₂.org u hu).mono (fun _ h => List.mem_append_right _ h) l1 (Nat.le_refl _)
  · intro o ho
    rcases List.mem_append.1 ho with ho | ho
    · rcases h₁.now_ o ho with a | ⟨x, a, b, c⟩
      · exact .inl a
      · refine .inr ⟨x, List.mem_append_left _ a, b, ?_⟩
        intro u hu
        rcases List.mem_append.1 hu with hu | hu
        · exact c u hu
        · intro e
          have := f1.2 _ a
          rcases (h₂.org u hu).old with d | ⟨v, d, d'⟩
          · simp only [Un.id] at this; omega
          · exact f3 _ a v d (by rw [d', e]; rfl)
    · rcases h₂.now_ o ho with a | ⟨x, a, b, c⟩
      · exact .inl a
      · refine .inr ⟨x, List.mem_append_right _ a, b, ?_⟩
        intro u hu
        rcases List.mem_append.1 hu with hu | hu
        · intro e
          have := f2.2 _ a
          rcases (h₁.org u hu).old with d | ⟨v, d, d'⟩
          · simp only [Un.id] at this; omega
          · exact f3 v d _ a (by rw [d', e]; rfl)
        · exact c u hu
  · rw [List.filterMap_append, List.nodup_append]
    refine ⟨h₁.once, h₂.once, ?_⟩
    rintro i hi j hj rfl
    obtain ⟨o, ho, e⟩ := List.mem_filterMap.1 hi
    obtain ⟨o', ho', e'⟩ := List.mem_filterMap.1 hj
    obtain ⟨b, rfl, eb⟩ := Op.dropId_eq.1 e
    obtain ⟨b', rfl, eb'⟩ := Op.dropId_eq.1 e'
    rcases h₁.now_ _ ho with a | ⟨x, a, c, _⟩
    · exact a
    · cases c
      rcases h₂.now_ _ ho' with a' | ⟨x', a', c', _⟩
      · exact a'
      · cases c'; exact f3 _ a _ a' (by simp only [Un.id, eb, eb'])
  · intro x hx
    rcases List.mem_append.1 hx with hx | hx
    · rcases h₁.keep x hx with a | ⟨ps, a, b⟩
      · exact .inl (List.mem_append_left _ a)
      · exact .inr ⟨ps, List.mem_append_left _ a, b.imp_right (List.mem_append_left _)⟩
    · rcases h₂.keep x hx with a | ⟨ps, a, b⟩
      · exact .inl (List.mem_append_right _ a)
      · exact .inr ⟨ps, List.mem_append_right _ a, b.imp_right (List.mem_append_right _)⟩
  · intro o ho
    rcases List.mem_append.1 ho with ho | ho
    · obtain ⟨x, ps, a, b, c⟩ := h₁.mid_ o ho
      exact ⟨x, ps, List.mem_append_left _ a, List.mem_append_left _ b, c⟩
    · obtain ⟨x, ps, a, b, c⟩ := h₂.mid_ o ho
      exact ⟨x, ps, List.mem_append_right _ a, List.mem_append_right _ b, c⟩
  · intro o ho
    rcases List.mem_append.1 ho with ho | ho
    · rcases h₁.later_ o ho with ⟨c, l, a, b, d⟩ | ⟨x, a, b, d⟩
      · exact .inl ⟨c, l, a, b, by omega⟩
      · exact .inr ⟨x, List.mem_append_left _ a, b, d⟩
    · rcases h₂.later_ o ho with ⟨c, l, a, b, d⟩ | ⟨x, a, b, d⟩
      · exact .inl ⟨c, l, a, by omega, d⟩
      · exact .inr ⟨x, List.mem_append_right _ a, by omega, d⟩
  · intro x hx hn
    rcases List.mem_append.1 hx with hx | hx
    · exact List.mem_append_left _ (h₁.new x hx hn)
    · refine List.mem_append_right _ (h₂.new x hx ?_)
      rcases h₂.org _ hx with a | ⟨old, a⟩
      · exact a.1
      · have := f2.2 _ a; simp only [Un.id, BI.at_id] at this; omega

/-! ## Destroyed content -/

theorem destroyF_drops (l : Live) : ∀ b, .b b ∈ units l → .drop b ∈ (destroyF l).1 ∨ b ∈ (destroyF l).2 := by
  induction l with
  | nil => simp [units]
  | bind x r ih =>
    intro b hb
    simp only [units, List.mem_cons, Un.b.injEq] at hb
    simp only [destroyF, List.mem_append, List.mem_singleton]
    rcases hb with rfl | hb
    · exact .inr (.inr rfl)
    · exact (ih b hb).imp_right .inl
  | comp i s k r ihk ihr =>
    intro b hb
    simp only [units, List.mem_cons, reduceCtorEq, false_or, List.mem_append] at hb
    simp only [destroyF, List.mem_append]
    rcases hb with hb | hb
    · rcases ihk b hb with h | h
      · exact .inl (.inl (.inl h))
      · exact .inr (.inr h)
    · rcases ihr b hb with h | h
      · exact .inl (.inr h)
      · exact .inr (.inl h)
  | block src tm k r ihk ihr =>
    intro b hb
    simp only [units, List.mem_append] at hb
    simp only [destroyF, List.mem_append]
    rcases hb with hb | hb
    · rcases ihk b hb with h | h
      · exact .inl (.inl h)
      · exact .inr (.inr h)
    · rcases ihr b hb with h | h
      · exact .inl (.inr h)
      · exact .inr (.inl h)
  | node key p nid k r ihk ihr =>
    intro b hb
    simp only [units, List.mem_append] at hb
    simp only [destroyF, List.mem_append, List.mem_map, List.mem_filter]
    rcases hb with hb | hb
    · rcases ihk b hb with h | h
      · exact .inl (.inl (.inl (.inl h)))
      · by_cases ho : b.owner ∈ comps k
        · exact .inl (.inl (.inl (.inr ⟨b, ⟨h, by simpa using ho⟩, rfl⟩)))
        · exact .inr (.inr ⟨h, by simpa using ho⟩)
    · rcases ihr b hb with h | h
      · exact .inl (.inr h)
      · exact .inr (.inl h)

theorem tears_passive {c : Nat} {s : Script} {o : Op} (h : o ∈ tears c s) : ∃ l, o = .say .tear c l := by
  simp only [tears, List.mem_filterMap, Option.map_eq_some_iff] at h
  obtain ⟨e, _, l, _, rfl⟩ := h
  exact ⟨l, rfl⟩

theorem destroyF_only (l : Live) :
    (∀ o ∈ (destroyF l).1, o.passive ∨ ∃ b, .b b ∈ units l ∧ o = .drop b) ∧ ∀ b ∈ (destroyF l).2, .b b ∈ units l := by
  induction l with
  | nil => simp [destroyF]
  | bind x r ih =>
    simp only [destroyF, units, List.mem_append, List.mem_cons, List.not_mem_nil, or_false, Un.b.injEq]
    refine ⟨fun o ho => ?_, fun b hb => ?_⟩
    · exact (ih.1 o ho).imp_right (fun ⟨b, h, e⟩ => ⟨b, .inr h, e⟩)
    · rcases hb with hb | hb
      · exact .inr (ih.2 b hb)
      · exact .inl hb
  | comp i s k r ihk ihr =>
    simp only [destroyF, units, List.mem_append, List.mem_cons, reduceCtorEq, false_or]
    refine ⟨fun o ho => ?_, fun b hb => ?_⟩
    · rcases ho with (ho | ho) | ho
      · exact (ihk.1 o ho).imp_right (fun ⟨b, h, e⟩ => ⟨b, .inl h, e⟩)
      · obtain ⟨l, rfl⟩ := tears_passive ho; exact .inl trivial
      · exact (ihr.1 o ho).imp_right (fun ⟨b, h, e⟩ => ⟨b, .inr h, e⟩)
    · exact hb.elim (fun h => .inr (ihr.2 b h)) (fun h => .inl (ihk.2 b h))
  | block src tm k r ihk ihr =>
    simp only [destroyF, units, List.mem_append]
    refine ⟨fun o ho => ?_, fun b hb => ?_⟩
    · rcases ho with ho | ho
      · exact (ihk.1 o ho).imp_right (fun ⟨b, h, e⟩ => ⟨b, .inl h, e⟩)
      · exact (ihr.1 o ho).imp_right (fun ⟨b, h, e⟩ => ⟨b, .inr h, e⟩)
    · exact hb.elim (fun h => .inr (ihr.2 b h)) (fun h => .inl (ihk.2 b h))
  | node key p nid k r ihk ihr =>
    simp only [destroyF, units, List.mem_append, List.mem_map, List.mem_filter, List.mem_singleton]
    refine ⟨fun o ho => ?_, fun b hb => ?_⟩
    · rcases ho with ((ho | ⟨b, ⟨hb, _⟩, rfl⟩) | rfl) | ho
      · exact (ihk.1 o ho).imp_right (fun ⟨b, h, e⟩ => ⟨b, .inl h, e⟩)
      · exact .inr ⟨b, .inl (ihk.2 b hb), rfl⟩
      · exact .inl trivial
      · exact (ihr.1 o ho).imp_right (fun ⟨b, h, e⟩ => ⟨b, .inr h, e⟩)
    · exact hb.elim (fun h => .inr (ihr.2 b h)) (fun h => .inl (ihk.2 b h.1))

/-- Destroyed content: the teardown of each of its BindThis effects runs, and of no other. (bind.this.destroy) -/
theorem destroyTop_drop (nid : Nat) (k : Live) (b : BI) : .drop b ∈ destroyTop nid k ↔ .b b ∈ units k := by
  simp only [destroyTop, List.mem_append, List.mem_map, List.mem_singleton, reduceCtorEq, or_false]
  constructor
  · rintro (h | ⟨b', h, e⟩)
    · rcases (destroyF_only k).1 _ h with h | ⟨b', h, e⟩
      · exact h.elim
      · cases e; exact h
    · cases e; exact (destroyF_only k).2 _ h
  · intro h
    exact (destroyF_drops k b h).imp_right (fun h => ⟨b, h, rfl⟩)

theorem destroyTop_only (nid : Nat) (k : Live) (o : Op) (h : o ∈ destroyTop nid k) :
    o.passive ∨ ∃ b, .b b ∈ units k ∧ o = .drop b := by
  simp only [destroyTop, List.mem_append, List.mem_map, List.mem_singleton] at h
  rcases h with (h | ⟨b, h, rfl⟩) | rfl
  · exact (destroyF_only k).1 o h
  · exact .inr ⟨b, (destroyF_only k).2 b h, rfl⟩
  · exact .inl trivial

/-- The numbers of the BindThis effects of content, in order. -/
def bindIds : Live → List Nat
  | .nil => []
  | .bind b r => b.tgt.id :: bindIds r
  | .comp _ _ k r | .block _ _ k r | .node _ _ _ k r => bindIds k ++ bindIds r

theorem bindIds_sublist (l : Live) : (bindIds l).Sublist ((units l).map Un.id) := by
  induction l with
  | nil => exact .slnil
  | bind b r ih => exact ih.cons_cons _
  | comp i s k r ihk ihr => simp only [bindIds, units, List.map_cons, List.map_append]; exact (ihk.append ihr).cons _
  | block src tm k r ihk ihr => simp only [bindIds, units, List.map_append]; exact ihk.append ihr
  | node key p nid k r ihk ihr => simp only [bindIds, units, List.map_append]; exact ihk.append ihr

theorem dropIds_drops (l : List BI) : (l.map Op.drop).filterMap Op.dropId = l.map (·.tgt.id) := by
  induction l with
  | nil => rfl
  | cons b l ih => simp only [List.map_cons, List.filterMap_cons, Op.dropId, ih]

theorem dropIds_tears (c : Nat) (s : Script) : (tears c s).filterMap Op.dropId = [] := by
  rw [List.filterMap_eq_nil_iff]
  intro o ho
  obtain ⟨l, rfl⟩ := tears_passive ho
  rfl

theorem destroyF_dropIds (l : Live) :
    ((destroyF l).1.filterMap Op.dropId ++ (destroyF l).2.map (·.tgt.id)).Perm (bindIds l) := by
  induction l with
  | nil => exact .refl _
  | bind b r ih =>
    simp only [destroyF, List.map_append, bindIds, List.map_cons, List.map_nil, ← List.append_assoc]
    exact List.perm_append_singleton _ _ |>.trans (ih.cons _)
  | comp i s k r ihk ihr =>
    simp only [destroyF, List.filterMap_append, dropIds_tears, List.map_append, bindIds, List.append_nil]
    refine .trans ?_ (ihk.append ihr)
    simp only [List.perm_iff_count, List.count_append]
    intro a; omega
  | block src tm k r ihk ihr =>
    simp only [destroyF, List.filterMap_append, List.map_append, bindIds]
    refine .trans ?_ (ihk.append ihr)
    simp only [List.perm_iff_count, List.count_append]
    intro a; omega
  | node key p nid k r ihk ihr =>
    have hs := (List.filter_append_perm (fun b : BI => decide (b.owner ∈ comps k)) (destroyF k).2).map (·.tgt.id)
    rw [List.map_append] at hs
    have h0 : [Op.own nid].filterMap Op.dropId = [] := rfl
    simp only [destroyF, List.filterMap_append, dropIds_drops, List.map_append, bindIds, h0, List.append_nil]
    refine .trans ?_ (ihk.append ihr)
    simp only [List.perm_iff_count, List.count_append] at hs ⊢
    intro a
    have := hs a
    omega

/-- Destroying content runs the teardown of each BindThis once. -/
theorem destroyTop_once (nid : Nat) {k : Live} (h : ((units k).map Un.id).Nodup) :
    ((destroyTop nid k).filterMap Op.dropId).Nodup := by
  have h0 : [Op.own nid].filterMap Op.dropId = [] := rfl
  simp only [destroyTop, List.filterMap_append, dropIds_drops, h0, List.append_nil]
  exact (destroyF_dropIds k).nodup_iff.2 (h.sublist (bindIds_sublist k))

theorem Upd.gone (nid : Nat) {k : Live} (hk : ((units k).map Un.id).Nodup) (n : Nat) :
    Upd (units k) [] (destroyTop nid k) [] [] n n where
  le := Nat.le_refl _
  nod := by simp
  org := by simp
  now_ o ho := (destroyTop_only nid k o ho).imp_right (fun ⟨x, h, e⟩ => ⟨x, h, e, by simp⟩)
  once := destroyTop_once nid hk
  keep x hx := .inl ((destroyTop_drop nid k x).2 hx)
  mid_ := by simp
  later_ := by simp
  new := by simp

/-! ## The shape of content -/

/-- No branch effect at this level. -/
def noNodes : Live → Prop
  | .nil => True
  | .bind _ r | .comp _ _ _ r | .block _ _ _ r => noNodes r
  | .node _ _ _ _ _ => False

/-- Only branch effects at this level. -/
def allNodes : Live → Prop
  | .nil => True
  | .node _ _ _ _ r => allNodes r
  | _ => False

/-- The branches at this level: key and each variables. -/
def nodesOf : Live → List Entry
  | .nil => []
  | .node k p _ _ r => ⟨k, p⟩ :: nodesOf r
  | .bind _ r | .comp _ _ _ r | .block _ _ _ r => nodesOf r

/-- The children of a block are its branches, with different keys, and nothing else has branches. -/
def WF : Live → Prop
  | .nil => True
  | .bind _ r => WF r
  | .comp _ _ k r => noNodes k ∧ WF k ∧ WF r
  | .block _ _ k r => allNodes k ∧ ((nodesOf k).map (·.key)).Nodup ∧ WF k ∧ WF r
  | .node _ _ _ k r => noNodes k ∧ WF k ∧ WF r

/-- The keys of each block are different (each_key_duplicate is thrown otherwise). -/
def Ctl.ok (c : Ctl) : Prop := ∀ v, (c.list v).Nodup

theorem eachEntries_keyed (l : List Nat) : ∀ i, (eachEntries true l i).map (·.key) = l := by
  induction l with
  | nil => simp [eachEntries]
  | cons v vs ih => intro i; simp [eachEntries, ih]

theorem eachEntries_index (l : List Nat) : ∀ i, (eachEntries false l i).map (·.key) = List.range' i l.length := by
  induction l with
  | nil => simp [eachEntries]
  | cons v vs ih => intro i; simp [eachEntries, ih, List.range'_succ]

theorem Src.entries_nodup {c : Ctl} (hc : c.ok) (src : Src) : ((src.entries c).map (·.key)).Nodup := by
  cases src with
  | sel v => simp only [Src.entries]; cases c.sel v <;> simp
  | each v keyed =>
    cases keyed
    · simp only [Src.entries, eachEntries_index]; exact List.nodup_range'
    · simp only [Src.entries, eachEntries_keyed]; exact hc v

/-! ## The branches of a block -/

/-- The units of branches. -/
def itemUnits (its : List Item) : List Un := its.flatMap (fun it => units it.out.live)

theorem units_forest (its : List Item) : units (forest its) = itemUnits its := by
  induction its with
  | nil => rfl
  | cons it its ih => simp [forest, units, itemUnits, ih]

theorem perm_nowOps (gone : List Op) (its : List Item) :
    (gone ++ its.flatMap (·.out.now)).Perm (nowOps gone its) := by
  have h := (List.filter_append_perm (fun it : Item => it.fresh) its).flatMap_right (fun it => it.out.now)
  rw [List.flatMap_append] at h
  refine (h.symm.append_left gone).trans ?_
  rw [nowOps, List.append_assoc]
  exact List.perm_append_comm_assoc _ _ _

theorem assemble_congr (f : Option Part → Nat → Out) {old old' : List Item} (es : List Entry)
    (h : ∀ e ∈ es, old.find? (fun it => it.key == e.key) = old'.find? (fun it => it.key == e.key)) :
    ∀ n, assemble f old es n = assemble f old' es n := by
  induction es with
  | nil => intro n; rfl
  | cons e es ih =>
    intro n
    have ih := ih (fun x hx => h x (List.mem_cons_of_mem _ hx))
    simp only [assemble, h e List.mem_cons_self, ih]

/-- The branches after an update of a block: the kept ones in the new order, among new ones. (sec-updatebranchslot) -/
theorem assemble_spec (f : Option Part → Nat → Out)
    (hf : ∀ p m, Upd [] (units (f p m).live) (f p m).now (f p m).mid (f p m).later m (f p m).n) (es : List Entry) :
    ∀ (old : List Item) (n : Nat), (old.map (·.key)).Nodup → (∀ it ∈ old, it.key ∈ es.map (·.key)) → (es.map (·.key)).Nodup →
      ∃ new : List Item, (assemble f old es n).1.Perm (old ++ new) ∧
        (∀ it ∈ new, it.fresh = true ∧ (∃ e ∈ es, e.key = it.key ∧ it.part = e.part) ∧ it.out = f it.part (it.nid + 1) ∧
          n ≤ it.nid ∧ it.out.n ≤ (assemble f old es n).2) ∧
        new.Pairwise (fun a b => a.out.n ≤ b.nid) ∧
        Upd [] (itemUnits new) (new.flatMap (·.out.now)) (new.flatMap (·.out.mid)) (new.flatMap (·.out.later)) n
          (assemble f old es n).2 := by
  induction es with
  | nil =>
    intro old n _ h _
    cases old with
    | nil => exact ⟨[], by simp [assemble], by simp, by simp, Upd.empty n⟩
    | cons a _ => exact absurd (h a List.mem_cons_self) (by simp)
  | cons e es ih =>
    intro old n hn h he
    rw [List.map_cons, List.nodup_cons] at he
    simp only [assemble]
    split
    · rename_i it hit
      obtain ⟨hk, as, bs, rfl, has⟩ := List.find?_eq_some_iff_append.1 hit
      simp only [beq_iff_eq] at hk
      have hp : (as ++ it :: bs).Perm (it :: (as ++ bs)) := List.perm_middle
      have hn' := (hp.map (·.key)).nodup_iff.1 hn
      rw [List.map_cons, List.nodup_cons] at hn'
      have hsub : ∀ x ∈ as ++ bs, x.key ∈ es.map (·.key) := by
        intro x hx
        have := h x (hp.mem_iff.2 (List.mem_cons_of_mem _ hx))
        rw [List.map_cons, List.mem_cons] at this
        rcases this with e' | e'
        · have hm : x.key ∈ (as ++ bs).map (·.key) := List.mem_map_of_mem hx
          rw [e', ← hk] at hm
          exact absurd hm hn'.1
        · exact e'
      have hc : ∀ x ∈ es, (as ++ it :: bs).find? (fun i => i.key == x.key) = (as ++ bs).find? (fun i => i.key == x.key) := by
        intro x hx
        have : (it.key == x.key) = false := by
          simp only [beq_eq_false_iff_ne, ne_eq]
          intro e'
          exact he.1 (by rw [← hk, e']; exact List.mem_map_of_mem hx)
        simp [List.find?_append, this]
      obtain ⟨new, h1, h2, hw, h3⟩ := ih (as ++ bs) n hn'.2 hsub he.2
      rw [← assemble_congr f es hc n] at h1 h2 h3
      refine ⟨new, ?_, ?_, hw, h3⟩
      · exact (h1.cons it).trans ((hp.symm).append_right new)
      · intro x hx
        obtain ⟨a, ⟨e', b, c⟩, d⟩ := h2 x hx
        exact ⟨a, ⟨e', List.mem_cons_of_mem _ b, c⟩, d⟩
    · rename_i hnone
      rw [List.find?_eq_none] at hnone
      have hsub : ∀ x ∈ old, x.key ∈ es.map (·.key) := by
        intro x hx
        have := h x hx
        rw [List.map_cons, List.mem_cons] at this
        exact this.resolve_left (by simpa using hnone x hx)
      obtain ⟨new, h1, h2, hw, h3⟩ := ih old (f e.part (n + 1)).n hn hsub he.2
      have hle := (hf e.part (n + 1)).le
      refine ⟨⟨e.key, e.part, n, true, f e.part (n + 1)⟩ :: new, ?_, ?_, ?_, ?_⟩
      · exact (h1.cons _).trans List.perm_middle.symm
      · intro x hx
        rcases List.mem_cons.1 hx with rfl | hx
        · exact ⟨rfl, ⟨e, List.mem_cons_self, rfl, rfl⟩, rfl, Nat.le_refl _, h3.le⟩
        · obtain ⟨a, ⟨e', b, c⟩, d, d', d''⟩ := h2 x hx
          exact ⟨a, ⟨e', List.mem_cons_of_mem _ b, c⟩, d, by omega, d''⟩
      · exact List.pairwise_cons.2 ⟨fun x hx => (h2 x hx).2.2.2.1, hw⟩
      · exact ((hf e.part (n + 1)).lower (Nat.le_succ n)).merge h3 ⟨by simp, by simp⟩

/-- The branches of a block after an update, as an update of the block's content. -/
theorem assemble_upd (f : Option Part → Nat → Out)
    (hf : ∀ p m, Upd [] (units (f p m).live) (f p m).now (f p m).mid (f p m).later m (f p m).n) (es : List Entry)
    {old : List Item} {B : List Un} {gone : List Op} {n m : Nat} (hB : Fresh B n)
    (hu : Upd B (itemUnits old) (gone ++ old.flatMap (·.out.now)) (old.flatMap (·.out.mid)) (old.flatMap (·.out.later)) n m)
    (h1 : (old.map (·.key)).Nodup) (h2 : ∀ it ∈ old, it.key ∈ es.map (·.key)) (h3 : (es.map (·.key)).Nodup) :
    Upd B (units (forest (assemble f old es m).1)) (nowOps gone (assemble f old es m).1)
      ((assemble f old es m).1.flatMap (·.out.mid)) ((assemble f old es m).1.flatMap (·.out.later)) n (assemble f old es m).2 := by
  obtain ⟨new, hp, _, _, hn⟩ := assemble_spec f hf es old m h1 h2 h3
  have := hu.merge hn (by simpa using hB)
  rw [List.append_nil] at this
  refine this.congr ?_ ?_ ?_ ?_
  · rw [units_forest]
    simp only [itemUnits, ← List.flatMap_append]
    exact (hp.flatMap_right _).symm
  · refine .trans ?_ (perm_nowOps _ _)
    rw [List.append_assoc, ← List.flatMap_append]
    exact ((hp.flatMap_right _).symm).append_left gone
  all_goals
    intro o
    simp only [List.mem_append, List.mem_flatMap, hp.mem_iff]
    grind

/-! ## New content -/

theorem runs_effect {c : Nat} {s : Script} {o : Op} (h : o ∈ runs c s) : ∃ l, o = .say .effect c l := by
  simp only [runs, List.mem_filterMap, Option.map_eq_some_iff] at h
  obtain ⟨e, _, l, _, rfl⟩ := h
  exact ⟨l, rfl⟩

/-- New content: only reads happen at once; each of its BindThis effects has a first run among the user effects.
    (sec-instantiatefragment, sec-bindthis step 2) -/
theorem create_upd {c : Ctl} (hc : c.ok) (tm : Tm) : ∀ (owners : List Nat) (env : List Part) (n : Nat),
    Upd [] (units (create c tm owners env n).live) (create c tm owners env n).now (create c tm owners env n).mid
      (create c tm owners env n).later n (create c tm owners env n).n := by
  induction tm with
  | nil => intro _ _ n; exact Upd.empty n
  | bind d r ih =>
    intro owners env n
    have h1 : Upd [] [.b ⟨⟨n, d.inst⟩, d, owners.getD d.up 0, partsOf d.refs env⟩] [] []
        [.init ⟨⟨n, d.inst⟩, d, owners.getD d.up 0, partsOf d.refs env⟩] n (n + 1) := by
      constructor <;> simp [Origin, Un.id]
    exact h1.merge (ih owners env (n + 1)) ⟨by simp, by simp⟩
  | comp s k r ihk ihr =>
    intro owners env n
    have h1 : Upd [] [.c n] (s.init.map (.say .script n) ++ s.pre.map (.say .pre n)) [] (runs n s) n (n + 1) := by
      constructor
      · omega
      · simp
      · simp [Origin, Un.id]
      · intro o ho
        simp only [List.mem_append, List.mem_map] at ho
        rcases ho with ⟨l, _, rfl⟩ | ⟨l, _, rfl⟩ <;> exact .inl trivial
      · have h0 : (s.init.map (Op.say .script n) ++ s.pre.map (Op.say .pre n)).filterMap Op.dropId = [] := by
          rw [List.filterMap_eq_nil_iff]
          intro o ho
          simp only [List.mem_append, List.mem_map] at ho
          rcases ho with ⟨l, _, rfl⟩ | ⟨l, _, rfl⟩ <;> rfl
        rw [h0]; exact List.nodup_nil
      · simp
      · simp
      · intro o ho
        obtain ⟨l, rfl⟩ := runs_effect ho
        exact .inl ⟨n, l, rfl, Nat.le_refl _, Nat.lt_succ_self _⟩
      · simp
    have h2 := (h1.merge (ihk (n :: owners) env (n + 1)) ⟨by simp, by simp⟩).merge
      (ihr owners env (create c k (n :: owners) env (n + 1)).n) ⟨by simp, by simp⟩
    refine h2.congr ?_ ?_ ?_ ?_
    · simp [create, units]
    · exact .of_eq (by simp [create])
    all_goals intro o; simp only [create, List.mem_append, List.nil_append]; try grind
  | block src k r ihk ihr =>
    intro owners env n
    have h1 := assemble_upd (fun p m => create c k owners (push p env) m) (fun p m => ihk owners (push p env) m)
      (src.entries c) (old := []) (B := []) (gone := []) (n := n) (m := n) ⟨by simp, by simp⟩ (Upd.empty n) (by simp) (by simp)
      (src.entries_nodup hc)
    exact h1.merge (ihr owners env _) ⟨by simp, by simp⟩

/-! ## Updated content -/

theorem nodesOf_noNodes {l : Live} (h : noNodes l) : nodesOf l = [] := by
  induction l <;> simp_all [noNodes, nodesOf]

/-- An update of any content of a page: a BindThis whose branch is destroyed has its teardown; one that stays has a run of its
    render effect if the values of its parts changed; the new ones have a first run among the user effects. The first part is
    about content, the second about the branches of a block. (sec-bindthis, sec-updatebranchslot, bind.this.element,
    bind.this.each) -/
theorem update_upd {c : Ctl} (hc : c.ok) (l : Live) : ∀ (ents : List Entry) (owners : List Nat) (env : List Part) (n : Nat),
    WF l → Fresh (units l) n →
    (noNodes l → (update c l ents owners env n).2 = [] ∧
      Upd (units l) (units (update c l ents owners env n).1.live) (update c l ents owners env n).1.now
        (update c l ents owners env n).1.mid (update c l ents owners env n).1.later n (update c l ents owners env n).1.n) ∧
    (allNodes l → (update c l ents owners env n).1.live = .nil ∧
      Upd (units l) (itemUnits (update c l ents owners env n).2)
        ((update c l ents owners env n).1.now ++ (update c l ents owners env n).2.flatMap (·.out.now))
        ((update c l ents owners env n).2.flatMap (·.out.mid))
        ((update c l ents owners env n).2.flatMap (·.out.later)) n (update c l ents owners env n).1.n ∧
      ((update c l ents owners env n).2.map (·.key)).Sublist ((nodesOf l).map (·.key)) ∧
      ∀ it ∈ (update c l ents owners env n).2, it.key ∈ ents.map (·.key)) := by
  induction l with
  | nil =>
    intro ents owners env n _ _
    exact ⟨fun _ => ⟨rfl, Upd.empty n⟩, fun _ => ⟨rfl, Upd.empty n, by simp [update], by simp [update]⟩⟩
  | bind b r ih =>
    intro ents owners env n hw hf
    refine ⟨fun hn => ?_, fun h => h.elim⟩
    have hf' : Fresh ([.b b] ++ units r) n := hf
    obtain ⟨h1, h2⟩ := (ih ents owners env n hw hf'.append.2.1).1 hn
    refine ⟨h1, ?_⟩
    have h3 : Upd [.b b] [.b (b.at (partsOf b.dir.refs env))] []
        (if partsOf b.dir.refs env = b.parts then [] else [.rerun (b.at (partsOf b.dir.refs env)) b.parts]) [] n n := by
      have hb : b.tgt.id < n := hf.2 (.b b) (by simp [units])
      constructor
      · omega
      · simp
      · intro u hu
        rw [List.mem_singleton] at hu
        subst hu
        exact .inr ⟨b.parts, by simp⟩
      · simp
      · simp
      · intro x hx
        cases List.mem_singleton.1 hx
        refine .inr ⟨_, List.mem_singleton_self _, ?_⟩
        by_cases e : partsOf b.dir.refs env = b.parts
        · exact .inl e
        · exact .inr (by simp [e])
      · intro o ho
        refine ⟨b, _, List.mem_singleton_self _, List.mem_singleton_self _, ?_⟩
        split at ho
        · simp at ho
        · simpa using ho
      · simp
      · intro x hx hn'
        cases List.mem_singleton.1 hx
        simp only [BI.at_id] at hn'
        omega
    have := h3.merge h2 hf'
    simpa [update, units, BI.at] using this
  | comp i s k r ihk ihr =>
    intro ents owners env n hw hf
    refine ⟨fun hn => ?_, fun h => h.elim⟩
    have hf' : Fresh ([.c i] ++ (units k ++ units r)) n := hf
    have hf1 := hf'.append.2.1
    obtain ⟨_, h2⟩ := (ihk [] (i :: owners) env n hw.2.1 hf1.append.1).1 hw.1
    obtain ⟨h3, h4⟩ := (ihr ents owners env _ hw.2.2 (hf1.append.2.1.mono h2.le)).1 hn
    refine ⟨h3, ?_⟩
    have h0 : Upd [.c i] [.c i] [] [] [] n n := by
      constructor <;> simp [Origin]
    simpa [update, units] using h0.merge (h2.merge h4 hf1) hf'
  | block src tm k r ihk ihr =>
    intro ents owners env n hw hf
    refine ⟨fun hn => ?_, fun h => h.elim⟩
    obtain ⟨_, h1, h2, h3⟩ := (ihk (src.entries c) owners env n hw.2.2.1 hf.append.1).2 hw.1
    have h4 := assemble_upd (fun p m => create c tm owners (push p env) m) (fun p m => create_upd hc tm owners (push p env) m)
      (src.entries c) hf.append.1 h1 (h2.nodup hw.2.1) h3 (src.entries_nodup hc)
    obtain ⟨h5, h6⟩ := (ihr ents owners env _ hw.2.2.2 (hf.append.2.1.mono h4.le)).1 hn
    exact ⟨h5, h4.merge h6 hf⟩
  | node key p nid k r ihk ihr =>
    intro ents owners env n hw hf
    refine ⟨fun h => h.elim, fun hn => ?_⟩
    simp only [update]
    split
    · rename_i e he
      have hk := List.mem_of_find?_eq_some he
      have hk' := List.find?_some he
      simp only [beq_iff_eq] at hk'
      obtain ⟨_, h2⟩ := (ihk [] owners (push e.part env) n hw.2.1 hf.append.1).1 hw.1
      obtain ⟨h3, h4, h5, h6⟩ := (ihr ents owners env _ hw.2.2 (hf.append.2.1.mono h2.le)).2 hn
      refine ⟨h3, ?_, ?_, ?_⟩
      · refine (h2.merge h4 hf).congr ?_ ?_ ?_ ?_
        · simp [itemUnits]
        · simp only [List.flatMap_cons]
          exact List.perm_append_comm_assoc _ _ _
        all_goals intro o; simp only [List.mem_append, List.flatMap_cons]; try grind
      · simpa [nodesOf] using h5
      · intro it hit
        rcases List.mem_cons.1 hit with rfl | hit
        · rw [← hk']; exact List.mem_map_of_mem hk
        · exact h6 it hit
    · obtain ⟨h3, h4, h5, h6⟩ := (ihr ents owners env n hw.2.2 hf.append.2.1).2 hn
      refine ⟨h3, ?_, ?_, h6⟩
      · refine ((Upd.gone nid hf.append.1.1 n).merge h4 hf).congr ?_ ?_ ?_ ?_
        · simp
        · exact .of_eq (by simp)
        all_goals intro o; simp only [List.nil_append]; try grind
      · exact h5.trans (by simp [nodesOf])

end SvelteRender.Pkg11Bindings08
