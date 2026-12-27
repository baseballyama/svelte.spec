/-
  Annex D.1, package 07-reactivity-11: the clauses of `Undone` are right, complete and exclusive.

  Clause references: sec-teardown-view, sec-ensurebatch, sec-flushbatch, sec-processbatch,
  reactivity.inv.teardown-view.
-/
import SvelteReactivity.Pkg07Reactivity11Hist

namespace SvelteReactivity.Pkg07Reactivity11

open SvelteReactivity

set_option linter.unusedSectionVars false

variable {V : Type} [Inhabited V] [DecidableEq V]

/-! ### Facts about possible histories -/

/-- Batches are numbered in the order in which they are created, and CurrentBatch is the newest one. -/
structure Num (t : Tr V) : Prop where
  cur : ∀ b, t.cur = some b → b + 1 = t.nb
  wrs : ∀ b i, t.wrs b i = true → b < t.nb
  proc : ∀ p ∈ t.ents, p.1 < t.nb
  tag : ∀ p ∈ t.ents, ∀ i b v, p.2 i = some (b, v) → b < t.nb ∧ t.wrs b i = true ∧ v = t.sts b i

theorem num {vals : Nat → V} (A : List (Ev V)) : Valid vals A → Num (tr vals A) := by
  induction A using snocInd with
  | h0 => exact fun _ => ⟨fun _ h => (by cases h), fun _ _ h => (by cases h), fun _ h => (by cases h), fun _ h => (by cases h)⟩
  | h1 A e ih =>
    intro hv
    have he := hv A e [] rfl
    obtain ⟨h1, h2, h3, h4⟩ := ih hv.prefix
    rw [tr_snoc]
    generalize tr vals A = t at he h1 h2 h3 h4
    have hmark : ∀ {b j b' i}, t.wrs b' i = true → mark2 t.wrs b j b' i = true := fun h => (mark2_iff ..).mpr (Or.inr h)
    cases e with
    | rd s v => exact ⟨h1, h2, h3, h4⟩
    | drop => exact ⟨fun _ h => (by cases h), h2, h3, h4⟩
    | closeF =>
      exact ⟨fun _ h => (by cases h), h2, fun p hp => h3 p (List.mem_of_mem_tail hp), fun p hp => h4 p (List.mem_of_mem_tail hp)⟩
    | batch b =>
      obtain ⟨hc, rfl⟩ : t.cur = none ∧ b = t.nb := he
      refine ⟨fun b h => (by cases h; rfl), fun b i h => Nat.lt_succ_of_lt (h2 b i h),
        fun p hp => Nat.lt_succ_of_lt (h3 p hp), fun p hp i b v h => ?_⟩
      obtain ⟨a1, a2, a3⟩ := h4 p hp i b v h
      refine ⟨Nat.lt_succ_of_lt a1, a2, ?_⟩
      show v = fset t.sts t.nb t.now b i
      rw [fset_ne _ _ (Nat.ne_of_lt a1)]; exact a3
    | tw x j w =>
      have hents : ∀ p ∈ t.ents.map (fun p => (p.1, fset p.2 j none)), ∃ q ∈ t.ents, q.1 = p.1 ∧
          ∀ i y, p.2 i = some y → q.2 i = some y := by
        intro p hp
        obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hp
        refine ⟨q, hq, rfl, fun i y h => ?_⟩
        dsimp only at h
        by_cases hij : i = j
        · subst hij; rw [fset_same] at h; cases h
        · rwa [fset_ne _ _ hij] at h
      cases x with
      | none =>
        refine ⟨h1, h2, fun p hp => ?_, fun p hp i b v h => ?_⟩
        · obtain ⟨q, hq, a, _⟩ := hents p hp; rw [← a]; exact h3 q hq
        · obtain ⟨q, hq, _, a⟩ := hents p hp; exact h4 q hq i b v (a i _ h)
      | some x =>
        have he : t.cur = some x := he
        refine ⟨h1, fun b i h => ?_, fun p hp => ?_, fun p hp i b v h => ?_⟩
        · rcases (mark2_iff ..).mp h with ⟨rfl, _⟩ | h
          · have := h1 _ he; show _ < t.nb; omega
          · exact h2 b i h
        · obtain ⟨q, hq, a, _⟩ := hents p hp; rw [← a]; exact h3 q hq
        · obtain ⟨q, hq, _, a⟩ := hents p hp
          obtain ⟨a1, a2, a3⟩ := h4 q hq i b v (a i _ h)
          exact ⟨a1, hmark a2, a3⟩
    | uw x j w =>
      have he : t.cur = some x := he
      have hx := h1 _ he
      have hold : ∀ p ∈ t.ents, ∀ i b v, p.2 i = some (b, v) → b < t.nb ∧ mark2 t.wrs x j b i = true ∧ v = t.sts b i :=
        fun p hp i b v h => by obtain ⟨a1, a2, a3⟩ := h4 p hp i b v h; exact ⟨a1, hmark a2, a3⟩
      refine ⟨h1, fun b i h => ?_, fun p hp => ?_, fun p hp i b v h => ?_⟩
      · rcases (mark2_iff ..).mp h with ⟨rfl, _⟩ | h
        · show _ < t.nb; omega
        · exact h2 b i h
      · have hp : p ∈ (match t.ents with | [] => [] | (p, e) :: l => (p, fset e j (some (x, t.sts x j))) :: l) := hp
        cases hents : t.ents with
        | nil => rw [hents] at hp; cases hp
        | cons q l =>
          rw [hents] at hp
          rcases List.mem_cons.mp hp with rfl | hp
          · exact h3 q (by rw [hents]; exact List.mem_cons_self ..)
          · exact h3 p (by rw [hents]; exact List.mem_cons_of_mem _ hp)
      · have hp : p ∈ (match t.ents with | [] => [] | (p, e) :: l => (p, fset e j (some (x, t.sts x j))) :: l) := hp
        cases hents : t.ents with
        | nil => rw [hents] at hp; cases hp
        | cons q l =>
          rw [hents] at hp
          rcases List.mem_cons.mp hp with rfl | hp
          · dsimp only at h
            by_cases hij : i = j
            · subst hij; rw [fset_same] at h; cases h
              exact ⟨by show _ < t.nb; omega, (mark2_iff ..).mpr (Or.inl ⟨rfl, rfl⟩), rfl⟩
            · rw [fset_ne _ _ hij] at h
              exact hold q (by rw [hents]; exact List.mem_cons_self ..) i b v h
          · exact hold p (by rw [hents]; exact List.mem_cons_of_mem _ hp) i b v h
    | openF x =>
      have he : t.cur = some x := he
      have hx := h1 _ he
      refine ⟨h1, h2, fun p hp => ?_, fun p hp i b v h => ?_⟩
      · rcases List.mem_cons.mp hp with rfl | hp
        · show x < t.nb; omega
        · exact h3 p hp
      · rcases List.mem_cons.mp hp with rfl | hp
        · dsimp only at h
          split at h
          · rename_i hw; cases h; exact ⟨h2 _ _ hw, hw, rfl⟩
          · unfold Tr.hd at h
            cases hents : t.ents with
            | nil => rw [hents] at h; cases h
            | cons q l => rw [hents] at h; exact h4 q (by rw [hents]; exact List.mem_cons_self ..) i b v h
        · exact h4 p hp i b v h
    | next x =>
      obtain ⟨he, q, l, hents, _⟩ : t.cur = some x ∧ ∃ p l, t.ents = p :: l ∧ x ≠ p.1 := he
      have hx := h1 _ he
      have hst : (t.step (.next x)).ents = (x, fun i => match q.2 i with
          | some (b', v) => if b' = x then some (b', v) else none
          | none => none) :: l := by
        show (match t.ents with
          | [] => []
          | (_, e) :: l => (x, fun i => match e i with
              | some (b', v) => if b' = x then some (b', v) else none
              | none => none) :: l) = _
        rw [hents]
      refine ⟨h1, h2, fun p hp => ?_, fun p hp i b v h => ?_⟩
      · rw [hst] at hp
        rcases List.mem_cons.mp hp with rfl | hp
        · show x < t.nb; omega
        · exact h3 p (by rw [hents]; exact List.mem_cons_of_mem _ hp)
      · rw [hst] at hp
        rcases List.mem_cons.mp hp with rfl | hp
        · dsimp only at h
          split at h
          · rename_i b1 v1 hq
            split at h
            · cases h; exact h4 q (by rw [hents]; exact List.mem_cons_self ..) i _ _ hq
            · cases h
          · cases h
        · exact h4 p (by rw [hents]; exact List.mem_cons_of_mem _ hp) i b v h

/-- The number of batches grows. -/
theorem nb_mono {vals : Nat → V} {A : List (Ev V)} (B : List (Ev V)) : Valid vals (A ++ B) →
    (tr vals A).nb ≤ (tr vals (A ++ B)).nb := by
  induction B using snocInd with
  | h0 => intro _; rw [List.append_nil]; exact Nat.le_refl _
  | h1 B e ih =>
    intro hv
    rw [← List.append_assoc] at hv ⊢
    have he := hv (A ++ B) e [] rfl
    have := ih hv.prefix
    rw [tr_snoc]
    cases e with
    | batch b =>
      obtain ⟨_, rfl⟩ : _ ∧ b = _ := he
      exact Nat.le_succ_of_le this
    | _ => exact this

theorem mem_batch {vals : Nat → V} (A : List (Ev V)) : Valid vals A → ∀ b, .batch b ∈ A ↔ b < (tr vals A).nb := by
  induction A using snocInd with
  | h0 => intro _ b; simp [tr, Tr.start]
  | h1 A e ih =>
    intro hv b
    have he := hv A e [] rfl
    have ih := ih hv.prefix b
    rw [tr_snoc]
    cases e with
    | batch x =>
      obtain ⟨_, rfl⟩ : _ ∧ x = _ := he
      simp only [List.mem_append, ih, List.mem_singleton, Ev.batch.injEq]
      show _ ↔ b < (tr vals A).nb + 1
      omega
    | _ => simp only [List.mem_append, ih, List.mem_singleton, reduceCtorEq, or_false]; exact Iff.rfl

theorem before_append {b : Nat} : ∀ {A : List (Ev V)} (B : List (Ev V)), .batch b ∈ A → before b (A ++ B) = before b A
  | [], _, h => by cases h
  | e :: A, B, h => by
    have ih : .batch b ∈ A → before b (A ++ B) = before b A := before_append B
    rcases List.mem_cons.mp h with rfl | h'
    · simp [before]
    · cases e <;> simp only [List.cons_append, before, ih h']

theorem before_new {b : Nat} : ∀ {A : List (Ev V)}, .batch b ∉ A → before b (A ++ [.batch b]) = A
  | [], _ => by simp [before]
  | e :: A, h => by
    have ih := before_new (A := A) (fun h' => h (List.mem_cons_of_mem _ h'))
    cases e with
    | batch x =>
      have hx : x ≠ b := by rintro rfl; exact h (List.mem_cons_self ..)
      simp only [List.cons_append, before, hx, ↓reduceIte, ih]
    | _ => simp only [List.cons_append, before, ih]

theorem since_append {b : Nat} : ∀ {A : List (Ev V)} (B : List (Ev V)), .batch b ∈ A →
    since b (A ++ B) = since b A ++ B
  | [], _, h => by cases h
  | e :: A, B, h => by
    have ih : .batch b ∈ A → since b (A ++ B) = since b A ++ B := since_append B
    cases e with
    | batch x =>
      simp only [List.cons_append, since]
      split
      · rfl
      · rename_i hx
        rcases List.mem_cons.mp h with h | h
        · cases h; exact absurd rfl hx
        · exact ih h
    | _ =>
      rcases List.mem_cons.mp h with h | h
      · cases h
      · simp only [List.cons_append, since]; exact ih h

/-- The recorded values of a batch are those that the sources had before it. -/
theorem sts_before {vals : Nat → V} (A : List (Ev V)) : Valid vals A → ∀ b, b < (tr vals A).nb →
    (tr vals A).sts b = now vals (before b A) := by
  induction A using snocInd with
  | h0 => intro _ b h; simp [tr, Tr.start] at h
  | h1 A e ih =>
    intro hv b hb
    have he := hv A e [] rfl
    have ih := ih hv.prefix b
    have hm := mem_batch A hv.prefix b
    rw [tr_snoc] at hb ⊢
    cases e with
    | batch x =>
      obtain ⟨_, rfl⟩ : _ ∧ x = _ := he
      show fset (tr vals A).sts _ (tr vals A).now b = _
      by_cases hx : b = (tr vals A).nb
      · subst hx
        rw [fset_same, before_new (fun h => Nat.lt_irrefl _ (hm.mp h))]; rfl
      · have : b < (tr vals A).nb := by have hb : b < (tr vals A).nb + 1 := hb; omega
        rw [fset_ne _ _ hx, ih this, before_append _ (hm.mpr this)]
    | _ =>
      have hb : b < (tr vals A).nb := hb
      rw [before_append _ (hm.mpr hb)]; exact ih hb

theorem sts_append {vals : Nat → V} {A B : List (Ev V)} (hv : Valid vals (A ++ B)) {b : Nat}
    (hb : b < (tr vals A).nb) : (tr vals (A ++ B)).sts b = (tr vals A).sts b := by
  rw [sts_before _ hv b (Nat.lt_of_lt_of_le hb (nb_mono B hv)), sts_before _ hv.prefix b hb,
    before_append _ ((mem_batch A hv.prefix b).mpr hb)]

theorem wrs_iff {vals : Nat → V} (A : List (Ev V)) (b i : Nat) : (tr vals A).wrs b i = true ↔ Wrote b i A := by
  induction A using snocInd with
  | h0 => constructor
          · intro h; cases h
          · rintro ⟨w, h | h⟩ <;> cases h
  | h1 A e ih =>
    rw [tr_snoc]
    have hw : Wrote b i (A ++ [e]) ↔ Wrote b i A ∨ ∃ w, e = .uw b i w ∨ e = .tw (some b) i w := by
      unfold Wrote
      simp only [List.mem_append, List.mem_singleton]
      constructor
      · rintro ⟨w, (h | h) | (h | h)⟩
        · exact Or.inl ⟨w, Or.inl h⟩
        · exact Or.inr ⟨w, Or.inl h.symm⟩
        · exact Or.inl ⟨w, Or.inr h⟩
        · exact Or.inr ⟨w, Or.inr h.symm⟩
      · rintro (⟨w, h | h⟩ | ⟨w, h | h⟩)
        · exact ⟨w, Or.inl (Or.inl h)⟩
        · exact ⟨w, Or.inr (Or.inl h)⟩
        · exact ⟨w, Or.inl (Or.inr h.symm)⟩
        · exact ⟨w, Or.inr (Or.inr h.symm)⟩
    rw [hw, ← ih]
    cases e with
    | tw x j w =>
      cases x with
      | none => simp [Tr.step]
      | some x =>
        show mark2 _ x j b i = true ↔ _
        rw [mark2_iff]
        constructor
        · rintro (⟨rfl, rfl⟩ | h)
          · exact Or.inr ⟨w, Or.inr rfl⟩
          · exact Or.inl h
        · rintro (h | ⟨w', h | h⟩)
          · exact Or.inr h
          · cases h
          · cases h; exact Or.inl ⟨rfl, rfl⟩
    | uw x j w =>
      show mark2 _ x j b i = true ↔ _
      rw [mark2_iff]
      constructor
      · rintro (⟨rfl, rfl⟩ | h)
        · exact Or.inr ⟨w, Or.inl rfl⟩
        · exact Or.inl h
      · rintro (h | ⟨w', h | h⟩)
        · exact Or.inr h
        · cases h; exact Or.inl ⟨rfl, rfl⟩
        · cases h
    | _ => simp [Tr.step]

theorem ents_length : ∀ (M : List (Ev V)) (t : Tr V) (n m k : Nat), lvl n M = some m → t.ents.length = n + k →
    (runT t M).ents.length = m + k
  | [], t, n, m, k, h, ht => by simp only [lvl, Option.some.injEq] at h; subst h; exact ht
  | a :: M, t, n, m, k, h, ht => by
    show (runT (t.step a) M).ents.length = _
    cases a with
    | rd s v => exact ents_length M _ n m k h ht
    | batch x => exact ents_length M _ n m k h ht
    | drop => exact ents_length M _ n m k h ht
    | openF x => exact ents_length M _ (n + 1) m k h (by show t.ents.length + 1 = _; omega)
    | closeF =>
      cases n with
      | zero => cases h
      | succ n => exact ents_length M _ n m k h (by show t.ents.tail.length = _; rw [List.length_tail]; omega)
    | tw x j w => exact ents_length M _ n m k h (by show (t.ents.map _).length = _; rw [List.length_map]; exact ht)
    | uw x j w =>
      refine ents_length M _ n m k h ?_
      show (match t.ents with | [] => [] | (p, e) :: l => (p, fset e j (some (x, t.sts x j))) :: l).length = _
      rw [← ht]; cases t.ents <;> rfl
    | next x =>
      refine ents_length M _ n m k h ?_
      show (match t.ents with
          | [] => []
          | (_, e) :: l => (x, fun i => match e i with
              | some (b', v) => if b' = x then some (b', v) else none
              | none => none) :: l).length = _
      rw [← ht]; cases t.ents <;> rfl

theorem split_len {α : Type} : ∀ {l : List α} {m : Nat}, m < l.length → ∃ E p L, l = E ++ p :: L ∧ E.length = m
  | p :: l, 0, _ => ⟨[], p, l, rfl, rfl⟩
  | p :: l, m + 1, h => by
    obtain ⟨E, q, L, h1, h2⟩ := split_len (l := l) (m := m) (by simpa using h)
    exact ⟨p :: E, q, L, by rw [h1]; rfl, by simp [h2]⟩

/-- In a possible history no flush ends that has not started. -/
theorem lvl_valid {vals : Nat → V} (A : List (Ev V)) : Valid vals A → lvl 0 A = some (tr vals A).ents.length := by
  induction A using snocInd with
  | h0 => intro _; rfl
  | h1 A e ih =>
    intro hv
    have he := hv A e [] rfl
    rw [lvl_append, ih hv.prefix, tr_snoc]
    simp only [Option.bind_some]
    generalize tr vals A = t at he
    cases e with
    | rd s v => rfl
    | batch x => rfl
    | drop => rfl
    | openF x => rfl
    | closeF =>
      have he : t.ents ≠ [] := he
      show lvl _ [.closeF] = some t.ents.tail.length
      cases h : t.ents with
      | nil => exact absurd h he
      | cons p l => rfl
    | tw x j w => show some _ = some (t.ents.map _).length; rw [List.length_map]
    | uw x j w =>
      show some _ = some (match t.ents with | [] => [] | (p, e) :: l => (p, fset e j (some (x, t.sts x j))) :: l).length
      cases t.ents <;> rfl
    | next x =>
      show some _ = some (match t.ents with
          | [] => []
          | (_, e) :: l => (x, fun i => match e i with
              | some (b', v) => if b' = x then some (b', v) else none
              | none => none) :: l).length
      cases t.ents <;> rfl

/-- The batch that a flush processes is never older than the one it started with. -/
theorem proc_ge {vals : Nat → V} : ∀ (M A : List (Ev V)), Valid vals (A ++ M) → ∀ (E L : List (Nat × (Nat → Option (Nat × V))))
    (b : Nat) (e : Nat → Option (Nat × V)), (tr vals A).ents = E ++ (b, e) :: L → lvl E.length M = some 0 →
    ∃ b' e' L', (tr vals (A ++ M)).ents = (b', e') :: L' ∧ b ≤ b' := by
  intro M
  induction M with
  | nil =>
    intro A _ E L b e ht hl
    have : E = [] := by simp only [lvl, Option.some.injEq] at hl; exact List.length_eq_zero_iff.mp hl
    subst this
    rw [List.append_nil]
    exact ⟨b, e, L, ht, Nat.le_refl _⟩
  | cons a M ih =>
    intro A hv E L b e ht hl
    have ha := hv A a M rfl
    have hn := num A hv.prefix
    have h2 : A ++ a :: M = (A ++ [a]) ++ M := by simp
    rw [h2] at hv ⊢
    have key := fun E1 L1 b1 e1 => ih (A ++ [a]) hv E1 L1 b1 e1
    rw [tr_snoc] at key
    generalize tr vals A = t at ht ha hn key
    cases a with
    | rd s v => exact key E L b e ht hl
    | batch x => exact key E L b e ht hl
    | drop => exact key E L b e ht hl
    | openF x => exact key (_ :: E) L b e (by show _ :: t.ents = _; rw [ht]; rfl) hl
    | closeF =>
      cases E with
      | nil => simp [lvl] at hl
      | cons p E => exact key E L b e (by show t.ents.tail = _; rw [ht]; rfl) hl
    | tw x j w =>
      exact key _ _ b _ (by show t.ents.map _ = _; rw [ht, out_shape]) (by rw [List.length_map]; exact hl)
    | uw x j w =>
      have hs : (t.step (.uw x j w)).ents =
          (match t.ents with | [] => [] | (p, e) :: l => (p, fset e j (some (x, t.sts x j))) :: l) := rfl
      rw [ht] at hs
      cases E with
      | nil => exact key [] _ _ _ hs hl
      | cons p E => exact key (_ :: E) _ _ _ hs hl
    | next x =>
      obtain ⟨hc, q, l, hents, hne⟩ : t.cur = some x ∧ ∃ p l, t.ents = p :: l ∧ x ≠ p.1 := ha
      have hs : (t.step (.next x)).ents = (match t.ents with
          | [] => []
          | (_, e) :: l => (x, fun i => match e i with
              | some (b', v) => if b' = x then some (b', v) else none
              | none => none) :: l) := rfl
      rw [ht] at hs
      cases E with
      | nil =>
        obtain ⟨b', e', L', h3, h4⟩ := key [] _ _ _ hs hl
        have h5 := hn.cur x hc
        have h6 := hn.proc (b, e) (by rw [ht]; exact List.mem_cons_self ..)
        exact ⟨b', e', L', h3, by have : b < t.nb := h6; omega⟩
      | cons p E => exact key (_ :: E) _ _ _ hs hl

/-! ### The clauses are right -/

/-- The start of the flush in progress. -/
theorem open_ents {vals : Nat → V} (A1 : List (Ev V)) (b : Nat) : (tr vals (A1 ++ [.openF b])).ents =
    (b, fun i => if (tr vals A1).wrs b i then some (b, (tr vals A1).sts b i) else (tr vals A1).hd i) ::
      (tr vals A1).ents := by rw [tr_snoc]; rfl

theorem split3 (A1 M : List (Ev V)) (e : Ev V) : A1 ++ e :: M = (A1 ++ [e]) ++ M := by simp

/-- The moment of an event in the flush: `E` are the entries of the flushes nested in it then. -/
theorem at_event {vals : Nat → V} {A1 X Y : List (Ev V)} {e : Ev V} {b : Nat}
    (hl : lvl 0 (X ++ e :: Y) = some 0) :
    ∃ E b' e' L, (tr vals (A1 ++ .openF b :: X)).ents = E ++ (b', e') :: L ∧ lvl E.length (e :: Y) = some 0 := by
  rw [lvl_append] at hl
  cases hX : lvl 0 X with
  | none => rw [hX] at hl; cases hl
  | some d =>
    rw [hX] at hl
    have h1 := ents_length X (tr vals (A1 ++ [.openF b])) 0 d ((tr vals A1).ents.length + 1) hX (by
      rw [open_ents, List.length_cons, Nat.zero_add])
    rw [split3, tr_append]
    obtain ⟨E, p, L, h2, h3⟩ := split_len (l := (runT (tr vals (A1 ++ [.openF b])) X).ents) (m := d) (by omega)
    exact ⟨E, p.1, p.2, L, h2, by rw [h3]; exact hl⟩

/-- A flush that goes on to batch `c` goes on to a newer batch than the one it started with. -/
theorem next_gt {vals : Nat → V} {A1 M : List (Ev V)} {b c : Nat} (hv : Valid vals (A1 ++ .openF b :: M))
    {X Y : List (Ev V)} (hM : M = X ++ .next c :: Y) (hl : lvl 0 M = some 0) (hY : lvl 0 Y = some 0) : b < c := by
  subst hM
  have hX : lvl 0 X = some 0 := by
    rw [lvl_append] at hl
    cases hX : lvl 0 X with
    | none => rw [hX] at hl; cases hl
    | some d =>
      rw [hX] at hl
      have hl : lvl d Y = some 0 := hl
      rw [lvl_zero hl hY]
  have hv2 : Valid vals ((A1 ++ [.openF b]) ++ X) := by
    have h2 : A1 ++ .openF b :: (X ++ .next c :: Y) = ((A1 ++ [.openF b]) ++ X) ++ .next c :: Y := by simp
    rw [h2] at hv; exact hv.prefix
  obtain ⟨b', e', L', h1, h2⟩ := proc_ge X (A1 ++ [.openF b]) hv2 [] _ b _ (open_ents A1 b) hX
  have h3 := hv ((A1 ++ [.openF b]) ++ X) (.next c) Y (by simp)
  have h3 : (tr vals ((A1 ++ [.openF b]) ++ X)).cur = some c ∧
    ∃ p l, (tr vals ((A1 ++ [.openF b]) ++ X)).ents = p :: l ∧ c ≠ p.1 := h3
  obtain ⟨hc, q, l, hents, hne⟩ := h3
  have hn := num _ hv2
  rw [h1] at hents
  cases hents
  have h5 := hn.cur c hc
  have h6 : b' < _ := hn.proc _ (by rw [h1]; exact List.mem_cons_self ..)
  have hne : c ≠ b' := hne
  omega

/-- **The clauses are right**: the entry of the innermost view is the one that `Undone` says. -/
theorem Undone.sound {vals : Nat → V} {A : List (Ev V)} {i : Nat} {o : Option V} (h : Undone vals A i o) :
    Valid vals A → ∃ b e L, (tr vals A).ents = (b, e) :: L ∧ (e i).map (·.2) = o := by
  induction h with
  | @td A A1 M X Y b i x w h1 h2 h3 h4 h5 =>
    intro hv
    subst h1 h3
    obtain ⟨E, b1, e1, L, h6, h7⟩ := at_event (vals := vals) (A1 := A1) (b := b) h2
    have h8 : A1 ++ .openF b :: (X ++ .tw x i w :: Y) = ((A1 ++ .openF b :: X) ++ [.tw x i w]) ++ Y := by simp
    rw [h8, tr_append, tr_snoc]
    obtain ⟨b', e', L', k1, _, k3⟩ := stay i Y ((tr vals (A1 ++ .openF b :: X)).step (.tw x i w))
      (E.map (fun p => (p.1, fset p.2 i none))) (L.map (fun p => (p.1, fset p.2 i none))) b1 (fset e1 i none)
      (by show (tr vals _).ents.map _ = _; rw [h6, out_shape]) (by rw [List.length_map]; exact h7)
    refine ⟨b', e', L', k1, ?_⟩
    have := (k3 h5).1
    rw [fset_same] at this
    rw [this.elim id id]; rfl
  | @eff A A1 M X Y b b1 i w h1 h2 h3 h4 h5 h6 h7 =>
    intro hv
    subst h1 h3
    obtain ⟨E, b2, e2, L, h8, h9⟩ := at_event (vals := vals) (A1 := A1) (b := b) h2
    have h9 : lvl E.length Y = some 0 := h9
    have hE : E = [] := List.length_eq_zero_iff.mp (lvl_zero h9 h4)
    subst hE
    have h10 : A1 ++ .openF b :: (X ++ .uw b1 i w :: Y) = ((A1 ++ .openF b :: X) ++ [.uw b1 i w]) ++ Y := by simp
    have hv1 := hv
    rw [h10] at hv1
    have hcur : (tr vals (A1 ++ .openF b :: X)).cur = some b1 := hv1.prefix _ _ [] rfl
    have hlt : b1 < (tr vals (A1 ++ .openF b :: X)).nb := by
      have := (num _ hv1.prefix.prefix).cur b1 hcur; omega
    have hsts : (tr vals (A1 ++ .openF b :: X)).sts b1 = now vals (before b1 (A1 ++ .openF b :: (X ++ .uw b1 i w :: Y))) := by
      rw [sts_before _ hv1.prefix.prefix b1 hlt, h10, List.append_assoc,
        before_append _ ((mem_batch _ hv1.prefix.prefix b1).mpr hlt)]
    rw [← hsts, h10, tr_append, tr_snoc]
    obtain ⟨b', e', L', k1, _, k3⟩ := stay i Y ((tr vals (A1 ++ .openF b :: X)).step (.uw b1 i w)) [] L b2
      (fset e2 i (some (b1, (tr vals (A1 ++ .openF b :: X)).sts b1 i)))
      (by show (match (tr vals _).ents with | [] => [] | (p, e) :: l => (p, fset e i (some (b1, (tr vals _).sts b1 i))) :: l) = _
          rw [h8]; rfl) h4
    refine ⟨b', e', L', k1, ?_⟩
    have := (k3 h6).2 h5 (fun x hx c hc => by rw [fset_same] at hx; cases hx; exact h7 c hc)
    rw [this, fset_same]; rfl
  | @over A A1 M X Y b b1 c i w h1 h2 h3 h4 h5 h6 h7 h7' =>
    intro hv
    subst h1 h3
    obtain ⟨E, b2, e2, L, h8, h9⟩ := at_event (vals := vals) (A1 := A1) (b := b) h2
    have h9 : lvl E.length Y = some 0 := h9
    have hE : E = [] := List.length_eq_zero_iff.mp (lvl_zero h9 h4)
    subst hE
    have h10 : A1 ++ .openF b :: (X ++ .uw b1 i w :: Y) = ((A1 ++ .openF b :: X) ++ [.uw b1 i w]) ++ Y := by simp
    rw [h10, tr_append, tr_snoc]
    -- the entry when the flush goes on to `c`
    obtain ⟨Y1, Y2, rfl, h11⟩ := mem_own.mp h7
    have hY1 : lvl 0 Y1 = some 0 := by
      rw [lvl_append] at h4
      cases hd : lvl 0 Y1 with
      | none => rw [hd] at h4; cases h4
      | some d => rw [hd] at h4; have h4 : lvl d Y2 = some 0 := h4; rw [lvl_zero h4 h11]
    have hown1 : ¬ EffW i (own Y1) := by
      rintro ⟨c', w', hw'⟩
      obtain ⟨P, Q, rfl, hQ⟩ := mem_own.mp hw'
      refine h6 ⟨c', w', mem_own.mpr ⟨P, Q ++ .next c :: Y2, by simp, ?_⟩⟩
      rw [lvl_append, hQ]; exact h11
    have hown2 : ¬ EffW i (own Y2) := by
      rintro ⟨c', w', hw'⟩
      obtain ⟨P, Q, rfl, hQ⟩ := mem_own.mp hw'
      exact h6 ⟨c', w', mem_own.mpr ⟨Y1 ++ .next c :: P, Q, by simp, hQ⟩⟩
    obtain ⟨b3, e3, L3, k1, _, k3⟩ := stay i Y1 ((tr vals (A1 ++ .openF b :: X)).step (.uw b1 i w)) [] L b2
      (fset e2 i (some (b1, (tr vals (A1 ++ .openF b :: X)).sts b1 i)))
      (by show (match (tr vals _).ents with | [] => [] | (p, e) :: l => (p, fset e i (some (b1, (tr vals _).sts b1 i))) :: l) = _
          rw [h8]; rfl) hY1
    have k4 := (k3 hown1).1
    rw [fset_same] at k4
    show ∃ b' e' L', (runT _ (Y1 ++ .next c :: Y2)).ents = _ ∧ _
    unfold runT at k1 ⊢
    rw [List.foldl_append, List.foldl_cons]
    generalize List.foldl Tr.step ((tr vals (A1 ++ .openF b :: X)).step (.uw b1 i w)) Y1 = t at k1
    obtain ⟨b4, e4, L4, m1, _, m3⟩ := stay i Y2 (t.step (.next c)) [] L3 c (fun i => match e3 i with
            | some (b', v) => if b' = c then some (b', v) else none
            | none => none)
      (by show (match t.ents with
            | [] => []
            | (_, e) :: l => (c, fun i => match e i with
                | some (b', v) => if b' = c then some (b', v) else none
                | none => none) :: l) = _
          rw [k1]; rfl) h11
    refine ⟨b4, e4, L4, m1, ?_⟩
    have m4 := (m3 hown2).1
    have hnone : (match e3 i with
            | some (b', v) => if b' = c then some (b', v) else none
            | none => none) = none := by
      rcases k4 with k4 | k4
      · rw [k4]; dsimp only; rw [ite_eq_right (Ne.symm h7')]
      · rw [k4]
    rw [hnone] at m4
    rw [m4.elim id id]; rfl
  | @first A A1 M b i h1 h2 h3 h4 h5 h6 =>
    intro hv
    subst h1
    have hw := (wrs_iff (vals := vals) A1 b i).mpr h6
    rw [split3] at hv ⊢
    have hlt := (num A1 hv.prefix.prefix).wrs b i hw
    have hsts : (tr vals A1).sts b = now vals (before b ((A1 ++ [.openF b]) ++ M)) := by
      rw [sts_before _ hv.prefix.prefix b hlt, List.append_assoc,
        before_append _ ((mem_batch _ hv.prefix.prefix b).mpr hlt)]
    rw [← hsts, tr_append]
    obtain ⟨b', e', L', k1, _, k3⟩ := stay i M (tr vals (A1 ++ [.openF b])) [] _ b _ (open_ents A1 b) h2
    refine ⟨b', e', L', k1, ?_⟩
    have := (k3 h4).2 h3 (fun x hx c hc => absurd hc (h5 c))
    rw [this, hw]; rfl
  | @inherit A A1 M b i o h1 h2 h3 h4 h5 h6 _ ih =>
    intro hv
    subst h1
    have hw : (tr vals A1).wrs b i = false := by
      cases h : (tr vals A1).wrs b i with
      | false => rfl
      | true => exact absurd ((wrs_iff A1 b i).mp h) h6
    rw [split3] at hv ⊢
    obtain ⟨b0, e0, L0, j1, j2⟩ := ih hv.prefix.prefix
    rw [tr_append]
    obtain ⟨b', e', L', k1, _, k3⟩ := stay i M (tr vals (A1 ++ [.openF b])) [] _ b _ (open_ents A1 b) h2
    refine ⟨b', e', L', k1, ?_⟩
    have := (k3 h4).2 h3 (fun x hx c hc => absurd hc (h5 c))
    rw [this, hw]
    simp only [Bool.false_eq_true, ↓reduceIte, Tr.hd, j1]; exact j2
  | @outer A A1 M b i h1 h2 h3 h4 h5 h6 h7 =>
    intro hv
    subst h1
    have hw : (tr vals A1).wrs b i = false := by
      cases h : (tr vals A1).wrs b i with
      | false => rfl
      | true => exact absurd ((wrs_iff A1 b i).mp h) h6
    rw [split3] at hv ⊢
    have h8 : (tr vals A1).ents = [] := by
      have := lvl_valid A1 hv.prefix.prefix
      rw [h7] at this
      exact List.length_eq_zero_iff.mp (Option.some.inj this).symm
    rw [tr_append]
    obtain ⟨b', e', L', k1, _, k3⟩ := stay i M (tr vals (A1 ++ [.openF b])) [] _ b _ (open_ents A1 b) h2
    refine ⟨b', e', L', k1, ?_⟩
    have := (k3 h4).2 h3 (fun x hx c hc => absurd hc (h5 c))
    rw [this, hw]
    simp only [Bool.false_eq_true, ↓reduceIte, Tr.hd, h8]; rfl
  | @later A A1 M b c i h1 h2 h3 h4 h5 =>
    intro hv
    subst h1
    obtain ⟨M1, M2, rfl, h6⟩ := mem_own.mp h5
    have hc := next_gt hv rfl h2 h6
    have hM1 : lvl 0 M1 = some 0 := by
      rw [lvl_append] at h2
      cases hd : lvl 0 M1 with
      | none => rw [hd] at h2; cases h2
      | some d => rw [hd] at h2; have h2 : lvl d M2 = some 0 := h2; rw [lvl_zero h2 h6]
    have hown1 : ¬ EffW i (own M1) := by
      rintro ⟨c', w', hw'⟩
      obtain ⟨P, Q, rfl, hQ⟩ := mem_own.mp hw'
      refine h4 ⟨c', w', mem_own.mpr ⟨P, Q ++ .next c :: M2, by simp, ?_⟩⟩
      rw [lvl_append, hQ]; exact h6
    have hown2 : ¬ EffW i (own M2) := by
      rintro ⟨c', w', hw'⟩
      obtain ⟨P, Q, rfl, hQ⟩ := mem_own.mp hw'
      exact h4 ⟨c', w', mem_own.mpr ⟨M1 ++ .next c :: P, Q, by simp, hQ⟩⟩
    rw [split3] at hv ⊢
    -- the entry at the start is of a batch that is not newer than `b`
    have hb0 : ∀ x, (if (tr vals A1).wrs b i then some (b, (tr vals A1).sts b i) else (tr vals A1).hd i) = some x →
        x.1 ≤ b := by
      have hcur : (tr vals A1).cur = some b := hv.prefix _ _ [] rfl
      have hn := num A1 hv.prefix.prefix
      have hnb := hn.cur b hcur
      intro x hx
      split at hx
      · cases hx; exact Nat.le_refl _
      · unfold Tr.hd at hx
        cases hents : (tr vals A1).ents with
        | nil => rw [hents] at hx; cases hx
        | cons p l =>
          rw [hents] at hx
          have := (hn.tag p (by rw [hents]; exact List.mem_cons_self ..) i x.1 x.2 hx).1
          omega
    rw [tr_append]
    obtain ⟨b3, e3, L3, k1, _, k3⟩ := stay i M1 (tr vals (A1 ++ [.openF b])) [] _ b _ (open_ents A1 b) hM1
    have k4 := (k3 hown1).1
    unfold runT at k1 
    rw [List.foldl_append, List.foldl_cons]
    generalize List.foldl Tr.step (tr vals (A1 ++ [.openF b])) M1 = t at k1
    obtain ⟨b4, e4, L4, m1, _, m3⟩ := stay i M2 (t.step (.next c)) [] L3 c (fun i => match e3 i with
            | some (b', v) => if b' = c then some (b', v) else none
            | none => none)
      (by show (match t.ents with
            | [] => []
            | (_, e) :: l => (c, fun i => match e i with
                | some (b', v) => if b' = c then some (b', v) else none
                | none => none) :: l) = _
          rw [k1]; rfl) h6
    refine ⟨b4, e4, L4, m1, ?_⟩
    have m4 := (m3 hown2).1
    have hnone : (match e3 i with
            | some (b', v) => if b' = c then some (b', v) else none
            | none => none) = none := by
      rcases k4 with k4 | k4
      · cases h : e3 i with
        | none => rfl
        | some x =>
          have := hb0 x (by rw [← k4, h])
          dsimp only
          rw [ite_eq_right (by omega)]
      · rw [k4]
    rw [hnone] at m4
    rw [m4.elim id id]; rfl

/-- The clauses never disagree. -/
theorem Undone.unique {vals : Nat → V} {A : List (Ev V)} {i : Nat} {o o' : Option V} (hv : Valid vals A)
    (h : Undone vals A i o) (h' : Undone vals A i o') : o = o' := by
  obtain ⟨b, e, L, h1, h2⟩ := h.sound hv
  obtain ⟨b', e', L', h1', h2'⟩ := h'.sound hv
  rw [h1] at h1'
  cases h1'
  rw [← h2, ← h2']

/-! ### The clauses cover everything -/

/-- The start of the flush that has `j` flushes nested in it that have not ended. -/
theorem open_split (A : List (Ev V)) : ∀ (m j : Nat), lvl 0 A = some m → j < m →
    ∃ A1 b M, A = A1 ++ .openF b :: M ∧ lvl 0 M = some j := by
  induction A using snocInd with
  | h0 => intro m j h hj; simp only [lvl, Option.some.injEq] at h; omega
  | h1 A e ih =>
    intro m j h hj
    rw [lvl_append] at h
    cases hA : lvl 0 A with
    | none => rw [hA] at h; cases h
    | some d =>
      rw [hA] at h
      have h : lvl d [e] = some m := h
      -- an event that changes no level, or ends a flush
      have go : ∀ j' , j' < d → (∀ M, lvl 0 M = some j' → lvl 0 (M ++ [e]) = some j) →
          ∃ A1 b M, A ++ [e] = A1 ++ .openF b :: M ∧ lvl 0 M = some j := by
        intro j' hj' hM
        obtain ⟨A1, b, M, rfl, h2⟩ := ih d j' hA hj'
        exact ⟨A1, b, M ++ [e], by simp, hM M h2⟩
      cases e with
      | openF x =>
        have h : d + 1 = m := Option.some.inj h
        cases j with
        | zero => exact ⟨A, x, [], rfl, rfl⟩
        | succ j => exact go j (by omega) (fun M hM => by rw [lvl_append, hM]; rfl)
      | closeF =>
        cases d with
        | zero => cases h
        | succ d =>
          have h : d = m := Option.some.inj h
          exact go (j + 1) (by omega) (fun M hM => by rw [lvl_append, hM]; rfl)
      | _ =>
        have h : d = m := Option.some.inj h
        exact go j (by omega) (fun M hM => by rw [lvl_append, hM]; rfl)

/-- The last event with a property, which may depend on what comes after it. -/
theorem last_event {α : Type} (P : α → List α → Prop) (M : List α) (h : ∃ X e Y, M = X ++ e :: Y ∧ P e Y) :
    ∃ X e Y, M = X ++ e :: Y ∧ P e Y ∧ ∀ X' e' Y', Y = X' ++ e' :: Y' → ¬ P e' Y' := by
  induction M with
  | nil => obtain ⟨X, e, Y, h, _⟩ := h; simp at h
  | cons a M ih =>
    by_cases hM : ∃ X e Y, M = X ++ e :: Y ∧ P e Y
    · obtain ⟨X, e, Y, rfl, h2, h3⟩ := ih hM; exact ⟨a :: X, e, Y, rfl, h2, h3⟩
    · obtain ⟨X, e, Y, h1, h2⟩ := h
      cases X with
      | nil =>
        simp only [List.nil_append, List.cons.injEq] at h1
        obtain ⟨rfl, rfl⟩ := h1
        exact ⟨[], a, M, rfl, h2, fun X' e' Y' h3 h4 => hM ⟨X', e', Y', h3, h4⟩⟩
      | cons x X =>
        simp only [List.cons_append, List.cons.injEq] at h1
        exact absurd ⟨X, e, Y, h1.2, h2⟩ hM

/-- **The clauses cover every source at every moment of every flush.** -/
theorem Undone.total {vals : Nat → V} (i : Nat) (A : List (Ev V)) (hv : Valid vals A) (hA : lvl 0 A ≠ some 0) :
    ∃ o, Undone vals A i o := by
  have hl := lvl_valid A hv
  have hpos : 0 < (tr vals A).ents.length := by
    rcases Nat.eq_zero_or_pos (tr vals A).ents.length with h | h
    · rw [h] at hl; exact absurd hl hA
    · exact h
  obtain ⟨A1, b, M, rfl, hM⟩ := open_split A _ 0 hl hpos
  let P : Ev V → List (Ev V) → Prop := fun e Y => (∃ x w, e = .tw x i w) ∨ ((∃ x w, e = .uw x i w) ∧ lvl 0 Y = some 0)
  by_cases hP : ∃ X e Y, M = X ++ e :: Y ∧ P e Y
  · obtain ⟨X, e, Y, hMe, he, hlast⟩ := last_event P M hP
    have h1 : ¬ TdW i Y := by
      rintro ⟨x, w, h⟩
      obtain ⟨X', Y', h⟩ := List.append_of_mem h
      exact hlast X' _ Y' h (Or.inl ⟨x, w, rfl⟩)
    have h2 : ¬ EffW i (own Y) := by
      rintro ⟨x, w, h⟩
      obtain ⟨X', Y', h, h'⟩ := mem_own.mp h
      exact hlast X' _ Y' h (Or.inr ⟨⟨x, w, rfl⟩, h'⟩)
    rcases he with ⟨x, w, rfl⟩ | ⟨⟨x, w, rfl⟩, hY⟩
    · exact ⟨_, .td rfl hM hMe h1 h2⟩
    · by_cases hn : ∃ c, .next c ∈ own Y ∧ c ≠ x
      · obtain ⟨c, hc, hcx⟩ := hn
        exact ⟨_, .over rfl hM hMe hY h1 h2 hc hcx⟩
      · exact ⟨_, .eff rfl hM hMe hY h1 h2 (fun c hc => Classical.byContradiction (fun h => hn ⟨c, hc, h⟩))⟩
  · have h1 : ¬ TdW i M := by
      rintro ⟨x, w, h⟩
      obtain ⟨X', Y', h⟩ := List.append_of_mem h
      exact hP ⟨X', _, Y', h, Or.inl ⟨x, w, rfl⟩⟩
    have h2 : ¬ EffW i (own M) := by
      rintro ⟨x, w, h⟩
      obtain ⟨X', Y', h, h'⟩ := mem_own.mp h
      exact hP ⟨X', _, Y', h, Or.inr ⟨⟨x, w, rfl⟩, h'⟩⟩
    by_cases hn : ∃ c, .next c ∈ own M
    · obtain ⟨c, hc⟩ := hn
      exact ⟨_, .later rfl hM h1 h2 hc⟩
    · have hn : ∀ c, .next c ∉ own M := fun c hc => hn ⟨c, hc⟩
      by_cases hw : Wrote b i A1
      · exact ⟨_, .first rfl hM h1 h2 hn hw⟩
      · by_cases h0 : lvl 0 A1 = some 0
        · exact ⟨_, .outer rfl hM h1 h2 hn hw h0⟩
        · obtain ⟨o, ho⟩ := Undone.total i A1 hv.prefix h0
          exact ⟨o, .inherit rfl hM h1 h2 hn hw ho⟩
termination_by A.length
decreasing_by subst_vars; simp only [List.length_append, List.length_cons]; omega

end SvelteReactivity.Pkg07Reactivity11
