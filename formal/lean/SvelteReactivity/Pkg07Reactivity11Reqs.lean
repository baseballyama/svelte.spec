/-
  Annex D.1, package 07-reactivity-11: the requirements on the teardown view, with nested flushes.

  Every theorem is about every state that the operations of `Run` reach, so about every program of the
  machine (`Pkg07Reactivity11Machine.lean`), at every read of a teardown: `A` is the history before the
  read, `rd s v` the read.

  Clause references: reactivity.effect.teardown-previous-values, reactivity.effect.teardown-own-writes,
  reactivity.effect.teardown-view-batches, reactivity.inv.teardown-view, sec-teardown-view.
-/
import SvelteReactivity.Pkg07Reactivity11Undone
import SvelteReactivity.Pkg07Reactivity11Machine

namespace SvelteReactivity.Pkg07Reactivity11

open SvelteReactivity
open SvelteReactivity.Pkg05DerivedEffects06 (valueOf)

set_option linter.unusedSectionVars false

variable {V : Type} [Inhabited V] [DecidableEq V]

/-! ### The present values -/

/-- The event writes source `i`, whose value is `w` afterwards. -/
def Writes (i : Nat) (w : V) (e : Ev V) : Prop := (∃ b, e = .uw b i w) ∨ ∃ b, e = .tw b i w

/-- No event of the history writes source `i`. -/
def Quiet (i : Nat) (A : List (Ev V)) : Prop := ∀ e ∈ A, ∀ w, ¬ Writes i w e

theorem now_quiet {i : Nat} : ∀ (B : List (Ev V)) (t : Tr V), Quiet i B → (runT t B).now i = t.now i
  | [], _, _ => rfl
  | e :: B, t, h => by
    show (runT (t.step e) B).now i = _
    rw [now_quiet B _ (fun e' he' => h e' (List.mem_cons_of_mem _ he'))]
    have he := h e (List.mem_cons_self ..)
    cases e with
    | uw b j w =>
      have : i ≠ j := by rintro rfl; exact he w (Or.inl ⟨b, rfl⟩)
      exact fset_ne _ _ this
    | tw b j w =>
      have : i ≠ j := by rintro rfl; exact he w (Or.inr ⟨b, rfl⟩)
      exact fset_ne _ _ this
    | _ => rfl

/-- `now` is the initial value of a source that nothing wrote. -/
theorem now_initial {vals : Nat → V} {i : Nat} {A : List (Ev V)} (h : Quiet i A) : now vals A i = vals i :=
  now_quiet A (Tr.start vals) h

/-- `now` is the value that the last write left. -/
theorem now_last {vals : Nat → V} {i : Nat} {w : V} {X Y : List (Ev V)} {e : Ev V} (he : Writes i w e)
    (h : Quiet i Y) : now vals (X ++ e :: Y) i = w := by
  unfold now
  rw [split3, tr_append]
  show (runT _ Y).now i = w
  rw [now_quiet Y _ h, tr_snoc]
  rcases he with ⟨b, rfl⟩ | ⟨b, rfl⟩ <;> exact fset_same _ _ _

theorem now_quiet_append {vals : Nat → V} {i : Nat} {A B : List (Ev V)} (h : Quiet i B) :
    now vals (A ++ B) i = now vals A i := by
  unfold now; rw [tr_append]; exact now_quiet B _ h

/-- The history before the batch `b`, its creation, and the history since. -/
theorem before_since {b : Nat} : ∀ {A : List (Ev V)}, .batch b ∈ A → A = before b A ++ .batch b :: since b A
  | [], h => by cases h
  | e :: A, h => by
    have ih : .batch b ∈ A → A = before b A ++ .batch b :: since b A := before_since
    cases e with
    | batch x =>
      by_cases hx : x = b
      · subst hx; simp [before, since]
      · have hA : .batch b ∈ A := by
          rcases List.mem_cons.mp h with h | h
          · cases h; exact absurd rfl hx
          · exact h
        simp only [before, since, hx, ↓reduceIte, List.cons_append]; rw [← ih hA]
    | _ =>
      have hA : .batch b ∈ A := by
        rcases List.mem_cons.mp h with h | h
        · cases h
        · exact h
      simp only [before, since, List.cons_append]; rw [← ih hA]

/-- A source that nothing wrote since the batch `b` was created has the value that it had then. -/
theorem now_before {vals : Nat → V} {b i : Nat} {A : List (Ev V)} (hb : .batch b ∈ A) (h : Quiet i (since b A)) :
    now vals A i = now vals (before b A) i := by
  rw [before_since hb]
  have h1 : before b (before b A ++ .batch b :: since b A) = before b A := by rw [← before_since hb]
  rw [h1]
  refine now_quiet_append (fun e he w => ?_)
  rcases List.mem_cons.mp he with rfl | he
  · rintro (⟨_, h⟩ | ⟨_, h⟩) <;> cases h
  · exact h e he w

/-! ### What a teardown sees -/

/-- **The values `f` that a teardown sees after the history `A`** (reactivity.inv.teardown-view): the
  present ones if no flush is in progress; otherwise, for each source, the older value that the clauses
  of `Undone` give, or the present one if they give none. -/
def Sees (vals : Nat → V) (A : List (Ev V)) (f : Nat → V) : Prop :=
  ∀ i, (lvl 0 A = some 0 ∧ f i = now vals A i) ∨ ∃ o, Undone vals A i o ∧ f i = o.getD (now vals A i)

/-- `Undone` speaks about a moment in a flush. -/
theorem Undone.inFlush {vals : Nat → V} {A : List (Ev V)} {i : Nat} {o : Option V} (h : Undone vals A i o) :
    lvl 0 A ≠ some 0 := by
  have key : ∀ (A1 M : List (Ev V)) (b : Nat), A = A1 ++ .openF b :: M → lvl 0 M = some 0 → lvl 0 A ≠ some 0 := by
    intro A1 M b h1 h2 h3
    rw [h1, lvl_append] at h3
    cases hd : lvl 0 A1 with
    | none => rw [hd] at h3; cases h3
    | some d =>
      rw [hd] at h3
      have h3 : lvl (d + 1) M = some 0 := h3
      have := lvl_zero h3 h2
      omega
  cases h with
  | td h1 h2 => exact key _ _ _ h1 h2
  | eff h1 h2 => exact key _ _ _ h1 h2
  | over h1 h2 => exact key _ _ _ h1 h2
  | first h1 h2 => exact key _ _ _ h1 h2
  | inherit h1 h2 => exact key _ _ _ h1 h2
  | outer h1 h2 => exact key _ _ _ h1 h2
  | later h1 h2 => exact key _ _ _ h1 h2

/-- `Sees` leaves no value open. -/
theorem Sees.unique {vals : Nat → V} {A : List (Ev V)} {f f' : Nat → V} (hv : Valid vals A) (h : Sees vals A f)
    (h' : Sees vals A f') : f = f' := by
  funext i
  rcases h i with ⟨h1, h2⟩ | ⟨o, h1, h2⟩ <;> rcases h' i with ⟨h3, h4⟩ | ⟨o', h3, h4⟩
  · rw [h2, h4]
  · exact absurd h1 h3.inFlush
  · exact absurd h3 h1.inFlush
  · rw [h2, h4, h1.unique hv h3]

theorem seen_sees {vals : Nat → V} {A : List (Ev V)} (hv : Valid vals A) : Sees vals A (tr vals A).seen := by
  intro i
  have hl := lvl_valid A hv
  by_cases h0 : lvl 0 A = some 0
  · refine Or.inl ⟨h0, ?_⟩
    rw [h0] at hl
    have : (tr vals A).ents = [] := List.length_eq_zero_iff.mp (Option.some.inj hl).symm
    simp [Tr.seen, Tr.hd, this, now]
  · obtain ⟨o, ho⟩ := Undone.total i A hv h0
    refine Or.inr ⟨o, ho, ?_⟩
    obtain ⟨b, e, L, h1, h2⟩ := ho.sound hv
    rw [← h2]
    simp only [Tr.seen, Tr.hd, h1, now]
    cases e i <;> rfl

section
variable {g : Graph V} {vals : Nat → V} {c : Core V}

/-- **The teardown view** (reactivity.inv.teardown-view): every read of a teardown, of a source or of a
  derived, during a flush at any depth or outside a flush, gives the value of the signal for the source
  values `f` that `Sees` describes, and these are determined. -/
theorem teardown_view_inv (hgr : g.Acyclic) (hrm : g.Std) (h : Run g vals c) {A B : List (Ev V)} {s : Sig} {v : V}
    (hs : c.log = A ++ .rd s v :: B) :
    ∃ f, Sees vals A f ∧ (∀ f', Sees vals A f' → f' = f) ∧ v = valueOf g f s := by
  have hg := run_good hgr hrm h
  have hv : Valid vals A := by have := hg.valid; rw [hs] at this; exact this.prefix
  exact ⟨_, seen_sees hv, fun f' h' => h'.unique hv (seen_sees hv), hg.reads A s v B hs⟩

/-- The histories of the states are possible: the hypothesis `Valid` of the theorems below. -/
theorem run_valid (hgr : g.Acyclic) (hrm : g.Std) (h : Run g vals c) {A B : List (Ev V)} (hs : c.log = A ++ B) :
    Valid vals A := by
  have := (run_good hgr hrm h).valid; rw [hs] at this; exact this.prefix

/-- **Outside a flush** a teardown sees the present values (reactivity.inv.teardown-view). -/
theorem teardown_outside (hgr : g.Acyclic) (hrm : g.Std) (h : Run g vals c) {A B : List (Ev V)} {s : Sig} {v : V}
    (hs : c.log = A ++ .rd s v :: B) (h0 : lvl 0 A = some 0) : v = valueOf g (now vals A) s := by
  obtain ⟨f, h1, _, h3⟩ := teardown_view_inv hgr hrm h hs
  have : f = now vals A := by
    funext i
    rcases h1 i with ⟨_, h⟩ | ⟨o, h, _⟩
    · exact h
    · exact absurd h0 h.inFlush
  rw [h3, this]

end

/-! ### Which batch a flush processes -/

/-- Two ways to say which flush started last and has not ended are the same. -/
theorem open_unique {A1 A1' M M' : List (Ev V)} {b b' : Nat} (h : A1 ++ .openF b :: M = A1' ++ .openF b' :: M')
    (hM : lvl 0 M = some 0) (hM' : lvl 0 M' = some 0) : A1 = A1' ∧ b = b' ∧ M = M' := by
  have key : ∀ {M N Z : List (Ev V)} {b : Nat}, M = Z ++ .openF b :: N → lvl 0 M = some 0 → lvl 0 N = some 0 → False := by
    intro M N Z b h1 h2 h3
    rw [h1, lvl_append] at h2
    cases hd : lvl 0 Z with
    | none => rw [hd] at h2; cases h2
    | some d =>
      rw [hd] at h2
      have h2 : lvl (d + 1) N = some 0 := h2
      have := lvl_zero h2 h3
      omega
  rcases List.append_eq_append_iff.mp h with ⟨Z, h1, h2⟩ | ⟨Z, h1, h2⟩
  · cases Z with
    | nil =>
      simp only [List.nil_append, List.cons.injEq, Ev.openF.injEq] at h2
      exact ⟨by rw [h1, List.append_nil], h2.1, h2.2⟩
    | cons z Z =>
      simp only [List.cons_append, List.cons.injEq] at h2
      exact (key h2.2 hM hM').elim
  · cases Z with
    | nil =>
      simp only [List.nil_append, List.cons.injEq, Ev.openF.injEq] at h2
      exact ⟨by rw [h1, List.append_nil], h2.1.symm, h2.2.symm⟩
    | cons z Z =>
      simp only [List.cons_append, List.cons.injEq] at h2
      exact (key h2.2 hM' hM).elim

/-- The flush in progress at the end of `A` started with batch `b` when no flush was in progress, and it
  is still processing it (steps 1 to 10 of sec-processbatch, so also while its user effects run). -/
def FirstBatch (b : Nat) (A : List (Ev V)) : Prop :=
  ∃ A1 M, A = A1 ++ .openF b :: M ∧ lvl 0 M = some 0 ∧ lvl 0 A1 = some 0 ∧ ∀ c, .next c ∉ own M

/-- The flush in progress at the end of `A`, nested or not, is processing batch `b` after other batches;
  `Y` is the history since it went on to `b`. -/
def LaterBatch (b : Nat) (A Y : List (Ev V)) : Prop :=
  ∃ A1 b0 X, A = A1 ++ .openF b0 :: (X ++ .next b :: Y) ∧ lvl 0 X = some 0 ∧ lvl 0 Y = some 0 ∧ ∀ c, .next c ∉ own Y

/-- **Only batch `b` has changed source `i`** since it was created: no teardown wrote the source since
  then, no other batch received a write of it (the user effects of the batch did not write it), and no
  effect run by a nested flush that has ended wrote it. These are the exceptions of
  reactivity.effect.teardown-previous-values. -/
def Only (b i : Nat) (A : List (Ev V)) : Prop :=
  ¬ TdW i (since b A) ∧ ∀ X x w Y, since b A = X ++ .uw x i w :: Y → x = b ∧ lvl 0 Y ≠ none

theorem lvl_none {l : List (Ev V)} {n : Nat} (h : lvl n l = none) : lvl 0 l = none := by
  cases h0 : lvl 0 l with
  | none => rfl
  | some m => have := lvl_shift l 0 n m h0; rw [Nat.zero_add, h] at this; cases this

/-- The batch of a write, of a flush and of a step of a flush exists. -/
theorem cur_batch {vals : Nat → V} {X : List (Ev V)} {b : Nat} (hv : Valid vals X) (hc : (tr vals X).cur = some b) :
    .batch b ∈ X ∧ b + 1 = (tr vals X).nb := by
  have := (num X hv).cur b hc
  exact ⟨(mem_batch X hv b).mpr (by omega), this⟩

theorem split_since {b : Nat} {A : List (Ev V)} (hb : .batch b ∈ A) : ∀ {X Y : List (Ev V)} {e : Ev V},
    A = X ++ e :: Y → .batch b ∈ X → ∃ X', since b A = X' ++ e :: Y := by
  rintro X Y e rfl hX
  exact ⟨since b X, since_append _ hX⟩

/-- A write that is not in the history since batch `b` came before the batch. -/
theorem quiet_since {b i : Nat} {A : List (Ev V)} (h1 : ¬ TdW i (since b A))
    (h2 : ∀ x w, .uw x i w ∉ since b A) : Quiet i (since b A) := by
  rintro e he w (⟨x, rfl⟩ | ⟨x, rfl⟩)
  · exact h2 x w he
  · exact h1 ⟨x, w, he⟩

theorem mem_since {b : Nat} {e : Ev V} : ∀ {A : List (Ev V)}, e ∈ since b A → e ∈ A
  | [], h => by cases h
  | a :: A, h => by
    have ih : e ∈ since b A → e ∈ A := mem_since
    cases a with
    | batch x =>
      simp only [since] at h
      split at h
      · exact List.mem_cons_of_mem _ h
      · exact List.mem_cons_of_mem _ (ih h)
    | _ => exact List.mem_cons_of_mem _ (ih h)

/-- If a source has only the writes of `Only`, and no effect of the flush itself wrote it since, then
  nothing did. -/
theorem only_quiet {b i : Nat} {A B Z : List (Ev V)} (ho : Only b i A) (hA : since b A = B ++ Z)
    (hB : ∀ x w, .uw x i w ∉ B) (hZ : lvl 0 Z = some 0) (hne : ¬ EffW i (own Z)) : Quiet i (since b A) := by
  refine quiet_since ho.1 (fun x w hm => ?_)
  rw [hA] at hm
  rcases List.mem_append.mp hm with hm | hm
  · exact hB x w hm
  · obtain ⟨X, Y, hXY⟩ := List.append_of_mem hm
    have h1 := (ho.2 (B ++ X) x w Y (by rw [hA, hXY, List.append_assoc])).2
    cases hY : lvl 0 Y with
    | none => exact h1 hY
    | some k =>
      rw [hXY, lvl_append] at hZ
      cases hd : lvl 0 X with
      | none => rw [hd] at hZ; cases hZ
      | some d =>
        rw [hd] at hZ
        have hZ : lvl d Y = some 0 := hZ
        have h2 := lvl_shift Y 0 d k hY
        rw [Nat.zero_add, hZ] at h2
        have hk : k = 0 := by have := Option.some.inj h2; omega
        subst hk
        exact hne ⟨x, w, mem_own.mpr ⟨X, Y, hXY, hY⟩⟩

/-- **A source that only the first batch of a flush changed shows its value from before the batch.** -/
theorem first_only {vals : Nat → V} {A : List (Ev V)} {b i : Nat} {o : Option V} (hv : Valid vals A)
    (hb : FirstBatch b A) (ho : Only b i A) (hu : Undone vals A i o) :
    o.getD (now vals A i) = now vals (before b A) i := by
  obtain ⟨A1, M, hA, hM, h0, hnx⟩ := hb
  have hv1 : Valid vals A1 := by rw [hA] at hv; exact hv.prefix
  have hc : (tr vals A1).cur = some b := hv A1 (.openF b) M hA
  have hbA1 := (cur_batch hv1 hc).1
  have hbA : .batch b ∈ A := by rw [hA]; exact List.mem_append_left _ hbA1
  have hsince : since b A = (since b A1 ++ [.openF b]) ++ M := by rw [hA, since_append _ hbA1]; simp
  have same : ∀ {A1' M' : List (Ev V)} {b' : Nat}, A = A1' ++ .openF b' :: M' → lvl 0 M' = some 0 →
      A1 = A1' ∧ b = b' ∧ M = M' := fun h1 h2 => open_unique (hA.symm.trans h1) hM h2
  cases hu with
  | @td _ _ _ X Y _ _ x w h1 h2 h3 =>
    obtain ⟨rfl, rfl, rfl⟩ := same h1 h2
    exact absurd ⟨x, w, by rw [hsince, h3]; simp⟩ ho.1
  | @eff _ _ _ X Y _ b' _ w h1 h2 h3 =>
    obtain ⟨rfl, rfl, rfl⟩ := same h1 h2
    obtain ⟨rfl, _⟩ := ho.2 ((since b A1 ++ [.openF b]) ++ X) b' w Y (by rw [hsince, h3]; simp)
    rfl
  | @over _ _ _ X Y _ b' c _ w h1 h2 h3 h4 _ _ h7 =>
    obtain ⟨rfl, rfl, rfl⟩ := same h1 h2
    obtain ⟨P, Q, rfl, hQ⟩ := mem_own.mp h7
    exact absurd (mem_own.mpr ⟨X ++ .uw b' i w :: P, Q, by rw [h3]; simp, hQ⟩) (hnx c)
  | first h1 h2 => obtain ⟨rfl, rfl, rfl⟩ := same h1 h2; rfl
  | inherit h1 h2 h3 h4 h5 h6 h7 =>
    obtain ⟨rfl, rfl, rfl⟩ := same h1 h2
    exact absurd h0 h7.inFlush
  | outer h1 h2 h3 h4 h5 h6 h7 =>
    obtain ⟨rfl, rfl, rfl⟩ := same h1 h2
    refine now_before hbA (only_quiet ho hsince ?_ hM h4)
    intro x w hm
    rcases List.mem_append.mp hm with hm | hm
    · obtain ⟨X, Y, hXY⟩ := List.append_of_mem hm
      obtain ⟨rfl, _⟩ := ho.2 X x w (Y ++ .openF b :: M) (by rw [hsince, hXY]; simp)
      exact h6 ⟨w, Or.inl (mem_since hm)⟩
    · simp at hm
  | later h1 h2 h3 h4 h5 => obtain ⟨rfl, rfl, rfl⟩ := same h1 h2; exact absurd h5 (hnx _)

/-- The facts about a flush that has gone on to batch `b`: the batch was created in the flush. -/
theorem later_facts {vals : Nat → V} {A1 X Y : List (Ev V)} {b0 b : Nat}
    (hv : Valid vals (A1 ++ .openF b0 :: (X ++ .next b :: Y))) (hX : lvl 0 X = some 0) (hY : lvl 0 Y = some 0) :
    (tr vals (A1 ++ .openF b0 :: X)).cur = some b ∧ .batch b ∉ A1 ∧ .batch b ∈ X := by
  have hsp : A1 ++ .openF b0 :: (X ++ .next b :: Y) = (A1 ++ .openF b0 :: X) ++ .next b :: Y := by simp
  have hv2 : Valid vals (A1 ++ .openF b0 :: X) := by rw [hsp] at hv; exact hv.prefix
  have hc : (tr vals (A1 ++ .openF b0 :: X)).cur = some b := (hv _ _ _ hsp).1
  have hv1 : Valid vals A1 := hv.prefix
  have hc0 : (tr vals A1).cur = some b0 := hv A1 _ _ rfl
  have hl : lvl 0 (X ++ .next b :: Y) = some 0 := by rw [lvl_append, hX]; exact hY
  have hgt := next_gt hv rfl hl hY
  have hn : .batch b ∉ A1 := by
    intro h
    have h1 := (mem_batch A1 hv1 b).mp h
    have h2 := (cur_batch hv1 hc0).2
    omega
  refine ⟨hc, hn, ?_⟩
  rcases List.mem_append.mp (cur_batch hv2 hc).1 with h | h
  · exact absurd h hn
  · rcases List.mem_cons.mp h with h | h
    · cases h
    · exact h

/-- Two splits of a list at an element. -/
theorem two_splits {α : Type} {X X' Y Y' : List α} {a a' : α} (h : X ++ a :: Y = X' ++ a' :: Y') :
    (∃ Z, Y = Z ++ a' :: Y' ∧ X' = X ++ a :: Z) ∨ (X = X' ∧ a = a' ∧ Y = Y') ∨
      ∃ Z, Y' = Z ++ a :: Y ∧ X = X' ++ a' :: Z := by
  rcases List.append_eq_append_iff.mp h with ⟨Z, h1, h2⟩ | ⟨Z, h1, h2⟩
  · cases Z with
    | nil =>
      simp only [List.nil_append, List.cons.injEq] at h2
      exact Or.inr (Or.inl ⟨by rw [h1, List.append_nil], h2.1, h2.2⟩)
    | cons z Z =>
      simp only [List.cons_append, List.cons.injEq] at h2
      obtain ⟨rfl, h2⟩ := h2
      exact Or.inl ⟨Z, h2, h1⟩
  · cases Z with
    | nil =>
      simp only [List.nil_append, List.cons.injEq] at h2
      exact Or.inr (Or.inl ⟨by rw [h1, List.append_nil], h2.1.symm, h2.2.symm⟩)
    | cons z Z =>
      simp only [List.cons_append, List.cons.injEq] at h2
      obtain ⟨rfl, h2⟩ := h2
      exact Or.inr (Or.inr ⟨Z, h2, h1⟩)

/-- **A later batch does not undo what it did not write**: neither the writes of the earlier batches of
  the flush nor, in a nested flush, those that the enclosing flush undoes. -/
theorem later_unwritten {vals : Nat → V} {A Y : List (Ev V)} {b i : Nat} {o : Option V}
    (hb : LaterBatch b A Y) (hw : ¬ Wrote b i A) (hne : ¬ EffW i (own Y)) (hu : Undone vals A i o) : o = none := by
  obtain ⟨A1, b0, X, hA, hX, hY, hnx⟩ := hb
  have hM : lvl 0 (X ++ .next b :: Y) = some 0 := by rw [lvl_append, hX]; exact hY
  have hown : .next b ∈ own (X ++ .next b :: Y) := mem_own.mpr ⟨X, Y, rfl, hY⟩
  have same : ∀ {A1' M' : List (Ev V)} {b' : Nat}, A = A1' ++ .openF b' :: M' → lvl 0 M' = some 0 →
      A1 = A1' ∧ b0 = b' ∧ X ++ .next b :: Y = M' := fun h1 h2 => open_unique (hA.symm.trans h1) hM h2
  cases hu with
  | td => rfl
  | @eff _ _ _ X' Y' _ b' _ w h1 h2 h3 h4 h5 h6 h7 =>
    obtain ⟨rfl, rfl, rfl⟩ := same h1 h2
    rcases two_splits h3 with ⟨Z, h8, _⟩ | ⟨_, h8, _⟩ | ⟨Z, h8, _⟩
    · exact absurd ⟨b', w, mem_own.mpr ⟨Z, Y', h8, h4⟩⟩ hne
    · cases h8
    · have := h7 b (mem_own.mpr ⟨Z, Y, h8, hY⟩)
      subst this
      exact absurd ⟨w, Or.inl (by rw [h1, h3]; simp)⟩ hw
  | over => rfl
  | first h1 h2 h3 h4 h5 => obtain ⟨rfl, rfl, rfl⟩ := same h1 h2; exact absurd hown (h5 b)
  | inherit h1 h2 h3 h4 h5 => obtain ⟨rfl, rfl, rfl⟩ := same h1 h2; exact absurd hown (h5 b)
  | outer => rfl
  | later => rfl

/-- **A source that only the later batch `b` of a flush changed since the batch was created shows its
  value from before the batch**, after the writes of all the batches before it. -/
theorem later_only {vals : Nat → V} {A Y : List (Ev V)} {b i : Nat} {o : Option V} (hv : Valid vals A)
    (hb : LaterBatch b A Y) (ho : Only b i A) (hu : Undone vals A i o) :
    o.getD (now vals A i) = now vals (before b A) i := by
  obtain ⟨A1, b0, X, hA, hX, hY, hnx⟩ := hb
  have hM : lvl 0 (X ++ .next b :: Y) = some 0 := by rw [lvl_append, hX]; exact hY
  have hown : .next b ∈ own (X ++ .next b :: Y) := mem_own.mpr ⟨X, Y, rfl, hY⟩
  have same : ∀ {A1' M' : List (Ev V)} {b' : Nat}, A = A1' ++ .openF b' :: M' → lvl 0 M' = some 0 →
      A1 = A1' ∧ b0 = b' ∧ X ++ .next b :: Y = M' := fun h1 h2 => open_unique (hA.symm.trans h1) hM h2
  subst hA
  obtain ⟨hc, hbA1, hbX⟩ := later_facts hv hX hY
  have hbA : .batch b ∈ A1 ++ .openF b0 :: (X ++ .next b :: Y) := by simp [hbX]
  have hbA' : .batch b ∈ A1 ++ .openF b0 :: X := by simp [hbX]
  have hsp : A1 ++ .openF b0 :: (X ++ .next b :: Y) = (A1 ++ .openF b0 :: X) ++ .next b :: Y := by simp
  -- if no teardown and no effect of the flush wrote the source since a moment before the batch, nothing did
  have quiet0 : ∀ {X' Q0 S : List (Ev V)}, X ++ .next b :: Y = X' ++ (Q0 ++ S) →
      since b (A1 ++ .openF b0 :: (X ++ .next b :: Y)) = S → ¬ TdW i (Q0 ++ S) → ¬ EffW i (own (Q0 ++ S)) →
      Quiet i (since b (A1 ++ .openF b0 :: (X ++ .next b :: Y))) := by
    intro X' Q0 S h1 hs h2 h3
    refine quiet_since (fun ⟨x, w, h⟩ => h2 ⟨x, w, ?_⟩) (fun x w h => ?_)
    · rw [hs] at h; exact List.mem_append_right _ h
    · rw [hs] at h
      obtain ⟨P, Q, hPQ⟩ := List.append_of_mem h
      have h6 := (ho.2 P x w Q (by rw [hs, hPQ])).2
      cases hQ : lvl 0 Q with
      | none => exact h6 hQ
      | some k =>
        have h8 : lvl 0 ((X' ++ (Q0 ++ P)) ++ .uw x i w :: Q) = some 0 := by
          rw [← hM, h1, hPQ]; simp
        rw [lvl_append] at h8
        cases hd : lvl 0 (X' ++ (Q0 ++ P)) with
        | none => rw [hd] at h8; cases h8
        | some d =>
          rw [hd] at h8
          have h8 : lvl d Q = some 0 := h8
          have h9 := lvl_shift Q 0 d k hQ
          rw [Nat.zero_add, h8] at h9
          have hk : k = 0 := by have := Option.some.inj h9; omega
          subst hk
          exact h3 ⟨x, w, mem_own.mpr ⟨Q0 ++ P, Q, by rw [hPQ]; simp, hQ⟩⟩
  have skip : ∀ (l r : List (Ev V)), .batch b ∉ l → since b (l ++ r) = since b r := by
    intro l r
    induction l with
    | nil => intro _; rfl
    | cons a l ih =>
      intro hl
      have ih := ih (fun h => hl (List.mem_cons_of_mem _ h))
      cases a with
      | batch x =>
        have : x ≠ b := by rintro rfl; exact hl (List.mem_cons_self ..)
        simp only [List.cons_append, since, this, ↓reduceIte, ih]
      | _ => simp only [List.cons_append, since, ih]
  have quiet : ∀ {X' Y' : List (Ev V)} {e : Ev V}, X ++ .next b :: Y = X' ++ e :: Y' → ¬ TdW i Y' →
      ¬ EffW i (own Y') → .batch b ∉ X' → e ≠ .batch b → Quiet i (since b (A1 ++ .openF b0 :: (X ++ .next b :: Y))) := by
    intro X' Y' e h1 h2 h3 h4 h5
    have hbY : .batch b ∈ Y' := by
      have : .batch b ∈ X' ++ e :: Y' := by rw [← h1]; simp [hbX]
      rcases List.mem_append.mp this with h | h
      · exact absurd h h4
      · rcases List.mem_cons.mp h with h | h
        · exact absurd h.symm h5
        · exact h
    have h6 : Y' = (before b Y' ++ [.batch b]) ++ since b Y' := by
      have := before_since hbY; rw [List.append_assoc]; exact this
    refine quiet0 (X' := X' ++ [e]) (Q0 := before b Y' ++ [.batch b]) (S := since b Y') ?_ ?_ ?_ ?_
    · rw [← h6, h1]; simp
    · have : A1 ++ .openF b0 :: (X ++ .next b :: Y) = (A1 ++ .openF b0 :: (X' ++ [e])) ++ Y' := by rw [h1]; simp
      rw [this, skip]
      simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false, reduceCtorEq, false_or, not_or]
      exact ⟨hbA1, h4, fun h => h5 h.symm⟩
    · rw [← h6]; exact h2
    · rw [← h6]; exact h3
  -- where the last write of an effect of the flush is
  have place : ∀ {X' Y' : List (Ev V)} {b' : Nat} {w : V}, X ++ .next b :: Y = X' ++ .uw b' i w :: Y' →
      .batch b ∈ X' → b' = b := by
    intro X' Y' b' w h1 h2
    obtain ⟨P, hP⟩ := split_since (b := b) (X := A1 ++ .openF b0 :: X') (Y := Y') (e := .uw b' i w) hbA
      (by rw [h1]; simp) (by simp [h2])
    exact (ho.2 P b' w Y' hP).1
  have curOf : ∀ {X' Y' : List (Ev V)} {b' : Nat} {w : V}, X ++ .next b :: Y = X' ++ .uw b' i w :: Y' →
      Valid vals (A1 ++ .openF b0 :: X') ∧ (tr vals (A1 ++ .openF b0 :: X')).cur = some b' := by
    intro X' Y' b' w h1
    have h2 : A1 ++ .openF b0 :: (X ++ .next b :: Y) = (A1 ++ .openF b0 :: X') ++ .uw b' i w :: Y' := by rw [h1]; simp
    exact ⟨by rw [h2] at hv; exact hv.prefix, hv _ _ _ h2⟩
  cases hu with
  | @td _ _ _ X' Y' _ _ x w h1 h2 h3 h4 h5 =>
    obtain ⟨rfl, rfl, rfl⟩ := same h1 h2
    refine now_before hbA (quiet h3 h4 h5 (fun h => ?_) (by simp))
    obtain ⟨P, hP⟩ := split_since (b := b) (X := A1 ++ .openF b0 :: X') (Y := Y') (e := .tw x i w) hbA
      (by rw [h3]; simp) (by simp [h])
    exact ho.1 ⟨x, w, by rw [hP]; simp⟩
  | @eff _ _ _ X' Y' _ b' _ w h1 h2 h3 h4 h5 h6 h7 =>
    obtain ⟨rfl, rfl, rfl⟩ := same h1 h2
    by_cases hbX' : .batch b ∈ X'
    · rw [place h3 hbX']; rfl
    · -- the flush has gone on to `b` since
      rcases two_splits h3 with ⟨Z, _, h9⟩ | ⟨_, h8, _⟩ | ⟨Z, h8, _⟩
      · exact absurd (by rw [h9]; simp [hbX]) hbX'
      · cases h8
      · rw [← h7 b (mem_own.mpr ⟨Z, Y, h8, hY⟩)]; rfl
  | @over _ _ _ X' Y' _ b' c _ w h1 h2 h3 h4 h5 h6 h7 h8 =>
    obtain ⟨rfl, rfl, rfl⟩ := same h1 h2
    by_cases hbX' : .batch b ∈ X'
    · -- between the write into `b` and the step to `b` the flush cannot go on to another batch
      have hb' := place h3 hbX'
      subst hb'
      exfalso
      obtain ⟨P, Q, hPQ, hQ⟩ := mem_own.mp h7
      have h9 : X ++ .next b' :: Y = (X' ++ .uw b' i w :: P) ++ .next c :: Q := by rw [h3, hPQ]; simp
      rcases two_splits h9 with ⟨Z, h10, _⟩ | ⟨_, h10, _⟩ | ⟨Z, h10, h11⟩
      · exact hnx c (mem_own.mpr ⟨Z, Q, h10, hQ⟩)
      · cases h10; exact h8 rfl
      · obtain ⟨v1, c1⟩ := curOf h3
        have n1 := (cur_batch v1 c1).2
        have e2 : A1 ++ .openF b0 :: (X ++ .next b' :: Y) =
            (A1 ++ .openF b0 :: (X' ++ .uw b' i w :: P)) ++ .next c :: Q := by rw [h9]; simp
        have v2 : Valid vals (A1 ++ .openF b0 :: (X' ++ .uw b' i w :: P)) := by rw [e2] at hv; exact hv.prefix
        have c2 : (tr vals (A1 ++ .openF b0 :: (X' ++ .uw b' i w :: P))).cur = some c := (hv _ _ _ e2).1
        have n2 := (cur_batch v2 c2).2
        have v3 : Valid vals (A1 ++ .openF b0 :: X) := by rw [hsp] at hv; exact hv.prefix
        have n3 := (cur_batch v3 hc).2
        have m1 : (tr vals (A1 ++ .openF b0 :: X')).nb ≤ (tr vals (A1 ++ .openF b0 :: (X' ++ .uw b' i w :: P))).nb := by
          have e : A1 ++ .openF b0 :: (X' ++ .uw b' i w :: P) = (A1 ++ .openF b0 :: X') ++ .uw b' i w :: P := by simp
          rw [e] at v2 ⊢; exact nb_mono _ v2
        have m2 : (tr vals (A1 ++ .openF b0 :: (X' ++ .uw b' i w :: P))).nb ≤ (tr vals (A1 ++ .openF b0 :: X)).nb := by
          have e : A1 ++ .openF b0 :: X = (A1 ++ .openF b0 :: (X' ++ .uw b' i w :: P)) ++ .next c :: Z := by
            rw [h11]; simp
          rw [e] at v3 ⊢; exact nb_mono _ v3
        omega
    · exact now_before hbA (quiet h3 h5 h6 hbX' (by simp))
  | first h1 h2 h3 h4 h5 => obtain ⟨rfl, rfl, rfl⟩ := same h1 h2; exact absurd hown (h5 b)
  | inherit h1 h2 h3 h4 h5 => obtain ⟨rfl, rfl, rfl⟩ := same h1 h2; exact absurd hown (h5 b)
  | outer h1 h2 h3 h4 h5 => obtain ⟨rfl, rfl, rfl⟩ := same h1 h2; exact absurd hown (h5 b)
  | later h1 h2 h3 h4 h5 =>
    obtain ⟨rfl, rfl, rfl⟩ := same h1 h2
    have h6 : X = (before b X ++ [.batch b]) ++ since b X := by
      have := before_since hbX; rw [List.append_assoc]; exact this
    have h7 : X ++ .next b :: Y = [] ++ ((before b X ++ [.batch b]) ++ (since b X ++ .next b :: Y)) := by
      rw [List.nil_append, ← List.append_assoc, ← h6]
    refine now_before hbA (quiet0 h7 ?_ ?_ ?_)
    · have : A1 ++ .openF b0 :: (X ++ .next b :: Y) = (A1 ++ [.openF b0]) ++ (X ++ .next b :: Y) := by simp
      rw [this, skip _ _ (by simp [hbA1]), since_append _ hbX]
    · rw [List.nil_append] at h7; rw [← h7]; exact h3
    · rw [List.nil_append] at h7; rw [← h7]; exact h4

/-! ### The requirements -/

section
variable {g : Graph V} {vals : Nat → V} {c : Core V}

/-- **Previous values** (reactivity.effect.teardown-previous-values). A teardown that a flush calls while
  it processes the batch `b`, the first one of the flush or a later one, sees for every source that only
  the batch changed the value from before the writes of the batch; and if that is so for all sources, it
  reads every signal, source or derived, as it was before the batch. The flush is one that no effect
  started (`FirstBatch`), or it has gone on to `b` (`LaterBatch`). -/
theorem teardown_previous_values (hgr : g.Acyclic) (hrm : g.Std) (h : Run g vals c) {A B : List (Ev V)} {s : Sig}
    {v : V} (hs : c.log = A ++ .rd s v :: B) {b : Nat} (hb : FirstBatch b A ∨ ∃ Y, LaterBatch b A Y) :
    (∃ f, Sees vals A f ∧ v = valueOf g f s ∧ ∀ i, Only b i A → f i = now vals (before b A) i) ∧
    ((∀ i, Only b i A) → v = valueOf g (now vals (before b A)) s) := by
  obtain ⟨f, h1, _, h3⟩ := teardown_view_inv hgr hrm h hs
  have hv := run_valid hgr hrm h hs
  have key : ∀ i, Only b i A → f i = now vals (before b A) i := by
    intro i ho
    rcases h1 i with ⟨h4, _⟩ | ⟨o, h4, h5⟩
    · exfalso
      rcases hb with ⟨A1, M, h6, h7, _⟩ | ⟨Y, A1, b0, X, h6, h7, h8, _⟩
      · subst h6
        rw [lvl_append] at h4
        cases hd : lvl 0 A1 with
        | none => rw [hd] at h4; cases h4
        | some d => rw [hd] at h4; have h4 : lvl (d + 1) M = some 0 := h4; have := lvl_zero h4 h7; omega
      · subst h6
        have h9 : lvl 0 (X ++ .next b :: Y) = some 0 := by rw [lvl_append, h7]; exact h8
        rw [lvl_append] at h4
        cases hd : lvl 0 A1 with
        | none => rw [hd] at h4; cases h4
        | some d =>
          rw [hd] at h4
          have h4 : lvl (d + 1) (X ++ .next b :: Y) = some 0 := h4
          have := lvl_zero h4 h9; omega
    · rw [h5]
      rcases hb with hb | ⟨Y, hb⟩
      · exact first_only hv hb ho h4
      · exact later_only hv hb ho h4
  refine ⟨⟨f, h1, h3, key⟩, fun hall => ?_⟩
  rw [h3]
  congr 1
  funext i; exact key i (hall i)

/-- **Own writes** (reactivity.effect.teardown-own-writes). In a flush at any depth, a source that a
  teardown wrote, here or in a flush nested in it, and that no effect of this flush has written since,
  shows its present value; if nothing has written it since, this is the value that the write left, also
  when the write changed nothing. Every read, of a source or a derived, is computed from these values. -/
theorem teardown_own_writes (hgr : g.Acyclic) (hrm : g.Std) (h : Run g vals c) {A B : List (Ev V)} {s : Sig}
    {v : V} (hs : c.log = A ++ .rd s v :: B) {A1 M : List (Ev V)} {b : Nat} (hA : A = A1 ++ .openF b :: M)
    (hM : lvl 0 M = some 0) :
    ∃ f, Sees vals A f ∧ v = valueOf g f s ∧ ∀ (i : Nat) (x : Option Nat) (w : V) (X Y : List (Ev V)),
      M = X ++ .tw x i w :: Y → ¬ EffW i (own Y) → f i = now vals A i ∧ (Quiet i Y → f i = w) := by
  obtain ⟨f, h1, _, h3⟩ := teardown_view_inv hgr hrm h hs
  refine ⟨f, h1, h3, fun i x w X Y hX hY => ?_⟩
  have h4 : f i = now vals A i := by
    rcases h1 i with ⟨_, h4⟩ | ⟨o, h4, h5⟩
    · exact h4
    · suffices o = none by rw [h5, this]; rfl
      have same : ∀ {A1' M' : List (Ev V)} {b' : Nat}, A = A1' ++ .openF b' :: M' → lvl 0 M' = some 0 →
          A1 = A1' ∧ b = b' ∧ M = M' := fun h1 h2 => open_unique (hA.symm.trans h1) hM h2
      have htd : TdW i M := ⟨x, w, by rw [hX]; simp⟩
      cases h4 with
      | td => rfl
      | @eff _ _ _ X' Y' _ b' _ w' k1 k2 k3 k4 k5 k6 k7 =>
        obtain ⟨rfl, rfl, rfl⟩ := same k1 k2
        rcases two_splits (hX.symm.trans k3) with ⟨Z, h8, _⟩ | ⟨_, h8, _⟩ | ⟨Z, h8, _⟩
        · exact absurd ⟨b', w', mem_own.mpr ⟨Z, Y', h8, k4⟩⟩ hY
        · cases h8
        · exact absurd ⟨x, w, by rw [h8]; simp⟩ k5
      | over => rfl
      | first h1 h2 h3 => obtain ⟨rfl, rfl, rfl⟩ := same h1 h2; exact absurd htd h3
      | inherit h1 h2 h3 => obtain ⟨rfl, rfl, rfl⟩ := same h1 h2; exact absurd htd h3
      | outer => rfl
      | later => rfl
  refine ⟨h4, fun hq => ?_⟩
  rw [h4, hA, hX]
  have : A1 ++ .openF b :: (X ++ .tw x i w :: Y) = (A1 ++ .openF b :: X) ++ .tw x i w :: Y := by simp
  rw [this]
  exact now_last (Or.inr ⟨x, rfl⟩) hq

/-- **A teardown sees its own write at once** (reactivity.effect.teardown-own-writes), in every state,
  during a flush or outside one, and also when it wrote a value that the source considers equal to its
  value: a read of the source right after it gives the present value, which is the written one or, in
  that case, the equal one that the source kept. -/
theorem teardown_write_now (hgr : g.Acyclic) (hrm : g.Std) (h : Run g vals c) (i : Nat) (v : V) :
    ((c.tdWrite g i v).read g (.src i)).2 = (c.tdWrite g i v).src.val i ∧
    ((c.tdWrite g i v).src.val i = v ∨ g.srcEquals i v ((c.tdWrite g i v).src.val i) = true) := by
  have h1 : Run g vals (c.tdWrite g i v) := .tdWrite i v h
  have hg := run_good hgr hrm h1
  have hr := (run_good hgr hrm (.read (.src i) h1)).reads (c.tdWrite g i v).log (.src i) _ [] rfl
  have hv : ((c.tdWrite g i v).read g (.src i)).2 = (tr vals (c.tdWrite g i v).log).seen i := by
    refine Eq.trans hr ?_
    unfold valueOf; rw [trueVal]
  have hlast : ∃ L x w, (c.tdWrite g i v).log = L ++ [.tw x i w] := by
    unfold Core.tdWrite
    split
    · exact ⟨_, _, _, rfl⟩
    · exact ⟨_, _, _, rfl⟩
  constructor
  · rw [hv, hg.rel.now]
    obtain ⟨L, x, w, hL⟩ := hlast
    rw [hL, tr_snoc]
    have : ((tr vals L).step (.tw x i w)).hd i = none := by
      generalize tr vals L = t
      unfold Tr.hd
      have : (t.step (.tw x i w)).ents = t.ents.map (fun p => (p.1, fset p.2 i none)) := rfl
      rw [this]
      cases t.ents with
      | nil => rfl
      | cons p l => exact fset_same _ _ _
    unfold Tr.seen; rw [this]
  · unfold Core.tdWrite
    split
    · rename_i he; exact Or.inr he
    · rename_i he
      refine Or.inl ?_
      have he' : ¬ g.srcEquals i v (c.ensure.src.val i) = true := by rw [ensure_val]; exact he
      show ((c.ensure).store g i v).src.val i = v
      rw [(store_fields he').1]; exact fset_same _ _ _

/-- **Batches** (reactivity.effect.teardown-view-batches). A teardown that a flush, nested or not, calls
  while it processes a batch `b` after other batches sees the present value of every source that this
  batch did not write, so it sees the writes of the earlier batches of the flush (and, in a nested flush,
  those of the enclosing one); of a source that only this batch changed it sees the value from before the
  batch, after all the earlier batches. (`Y` is the history since the flush went on to `b`: a source that
  a user effect has written in it is the exception of reactivity.inv.teardown-view.) -/
theorem teardown_view_batches (hgr : g.Acyclic) (hrm : g.Std) (h : Run g vals c) {A B : List (Ev V)} {s : Sig}
    {v : V} (hs : c.log = A ++ .rd s v :: B) {b : Nat} {Y : List (Ev V)} (hb : LaterBatch b A Y) :
    ∃ f, Sees vals A f ∧ v = valueOf g f s ∧
      (∀ i, ¬ Wrote b i A → ¬ EffW i (own Y) → f i = now vals A i) ∧
      ∀ i, Only b i A → f i = now vals (before b A) i := by
  obtain ⟨⟨f, h1, h2, h3⟩, _⟩ := teardown_previous_values hgr hrm h hs (Or.inr ⟨Y, hb⟩)
  refine ⟨f, h1, h2, fun i h4 h5 => ?_, h3⟩
  rcases h1 i with ⟨_, h6⟩ | ⟨o, h6, h7⟩
  · exact h6
  · rw [h7, later_unwritten hb h4 h5 h6]; rfl

/-- **The first batch of a nested flush** (reactivity.inv.teardown-view, step 1 of sec-flushbatch): `A1`
  is the history before the call of `flushSync()`, during a flush. As long as nothing writes the source
  in the nested flush, a source that the batch had written before the call, also in a teardown, shows the
  value from before the first of these writes, and any other source shows what a teardown of the
  enclosing flush would have seen at the call. -/
theorem nested_first {A A1 M : List (Ev V)} {b i : Nat} {f fA1 : Nat → V} (hv : Valid vals A)
    (hA : A = A1 ++ .openF b :: M) (hM : lvl 0 M = some 0) (h1 : lvl 0 A1 ≠ some 0) (hnx : ∀ c, .next c ∉ own M)
    (hq : Quiet i M) (hf : Sees vals A f) (hf1 : Sees vals A1 fA1) :
    (Wrote b i A1 → f i = now vals (before b A) i) ∧ (¬ Wrote b i A1 → f i = fA1 i) := by
  have hv1 : Valid vals A1 := by rw [hA] at hv; exact hv.prefix
  have ht : ¬ TdW i M := fun ⟨x, w, h⟩ => hq _ h w (Or.inr ⟨x, rfl⟩)
  have he : ¬ EffW i (own M) := fun ⟨x, w, h⟩ => hq _ (own_mem h) w (Or.inl ⟨x, rfl⟩)
  have hn : now vals A i = now vals A1 i := by
    rw [hA]; refine now_quiet_append (fun e he w => ?_)
    rcases List.mem_cons.mp he with rfl | he
    · rintro (⟨_, h⟩ | ⟨_, h⟩) <;> cases h
    · exact hq e he w
  have key : ∀ {o}, Undone vals A i o → f i = o.getD (now vals A i) := by
    intro o ho
    rcases hf i with ⟨h2, _⟩ | ⟨o', h2, h3⟩
    · exact absurd h2 ho.inFlush
    · rw [h3, h2.unique hv ho]
  constructor
  · intro hw; rw [key (.first hA hM ht he hnx hw)]; rfl
  · intro hw
    rcases hf1 i with ⟨h2, _⟩ | ⟨o, h2, h3⟩
    · exact absurd h2 h1
    · rw [key (.inherit hA hM ht he hnx hw h2), h3, hn]

/-- **While the user effects of a batch run, and after a nested flush** (reactivity.inv.teardown-view): a
  source whose last write in the flush was made by an effect of the flush itself, into batch `x`, shows
  the value from before `x`, unless the flush has gone on to a batch after `x`. For a user effect `x` is
  the batch that received its writes, a new one after a `flushSync()`; so the value is the one that the
  source had when the user effects started, or after the nested flush. -/
theorem effect_write {A A1 M X Y : List (Ev V)} {b x i : Nat} {w : V} {f : Nat → V} (hv : Valid vals A)
    (hA : A = A1 ++ .openF b :: M) (hM : lvl 0 M = some 0) (hX : M = X ++ .uw x i w :: Y) (hY : lvl 0 Y = some 0)
    (ht : ¬ TdW i Y) (he : ¬ EffW i (own Y)) (hnx : ∀ c, .next c ∈ own Y → c = x) (hf : Sees vals A f) :
    f i = now vals (before x A) i := by
  have ho : Undone vals A i _ := .eff hA hM hX hY ht he hnx
  rcases hf i with ⟨h2, _⟩ | ⟨o', h2, h3⟩
  · exact absurd h2 ho.inFlush
  · rw [h3, h2.unique hv ho]; rfl

/-- **After a nested flush** (reactivity.inv.teardown-view): `N` is the history of a flush nested in the
  one that `A` ends in, `openF b' :: N ++ [closeF]`. What the effects of the nested flush write does not
  change which older value the enclosing flush shows, so a source that it does not undo shows the present
  value, with these writes, and a source that it undoes keeps the older one; only the writes of
  teardowns are seen instead. -/
theorem nested_after {A N : List (Ev V)} {b' i : Nat} {o : Option V} (hv : Valid vals (A ++ .openF b' :: (N ++ [.closeF])))
    (hN : lvl 0 N = some 0) (ht : ¬ TdW i N) (ho : Undone vals A i o) :
    ∃ o', Undone vals (A ++ .openF b' :: (N ++ [.closeF])) i o' ∧ o' = o := by
  have hv1 : Valid vals A := hv.prefix
  have hN' : lvl 0 (.openF b' :: (N ++ [.closeF])) = some 0 := by
    show lvl 1 (N ++ [.closeF]) = some 0
    rw [lvl_append, lvl_shift N 0 1 0 hN]; rfl
  have hlvl : lvl 0 (A ++ .openF b' :: (N ++ [.closeF])) = lvl 0 A := by
    rw [lvl_append]
    cases hA : lvl 0 A with
    | none => rfl
    | some d => simpa using lvl_shift _ 0 d 0 hN'
  obtain ⟨o', ho'⟩ := Undone.total i _ hv (by rw [hlvl]; exact ho.inFlush)
  refine ⟨o', ho', ?_⟩
  obtain ⟨b1, e1, L1, h1, h2⟩ := ho.sound hv1
  obtain ⟨b2, e2, L2, h3, h4⟩ := ho'.sound hv
  have hown : ∀ e, e ∉ own (.openF b' :: (N ++ [.closeF])) ∨ e = .closeF := by
    intro e
    by_cases he : e = .closeF
    · exact Or.inr he
    · refine Or.inl (fun h => ?_)
      obtain ⟨X, Y, h5, h6⟩ := mem_own.mp h
      cases X with
      | nil =>
        simp only [List.nil_append, List.cons.injEq] at h5
        rw [← h5.2, lvl_append, hN] at h6; cases h6
      | cons z X =>
        simp only [List.cons_append, List.cons.injEq] at h5
        rcases snoc_split h5.2 with ⟨_, h7, _⟩ | ⟨Y', h7, h8⟩
        · exact he h7
        · rw [h7, lvl_append] at h6
          cases hd : lvl 0 Y' with
          | none => rw [hd] at h6; cases h6
          | some k =>
            rw [hd] at h6
            cases k with
            | zero => cases h6
            | succ k =>
              rw [h8, lvl_append] at hN
              cases hX : lvl 0 X with
              | none => rw [hX] at hN; cases hN
              | some d =>
                rw [hX] at hN
                have hN : lvl d (e :: Y') = some 0 := hN
                have : ∃ m, lvl m Y' = some 0 := by
                  cases e with
                  | openF _ => exact ⟨_, hN⟩
                  | closeF => exact absurd rfl he
                  | _ => exact ⟨_, hN⟩
                obtain ⟨m, hm⟩ := this
                have := lvl_shift Y' 0 m _ hd
                rw [Nat.zero_add, hm] at this
                have := Option.some.inj this; omega
  obtain ⟨b3, e3, L3, k1, _, k3⟩ := stay i (.openF b' :: (N ++ [.closeF])) (tr vals A) [] L1 b1 e1 h1 hN'
  rw [tr_append] at h3
  have k1 := h3.symm.trans k1
  cases k1
  have := (k3 (fun ⟨x, w, h⟩ => (hown _).elim (fun h' => h' h) (fun h' => by cases h'))).2
    (fun ⟨x, w, h⟩ => ht ⟨x, w, by simpa using h⟩)
    (fun x _ c hc => (hown _).elim (fun h' => absurd hc h') (fun h' => by cases h'))
  rw [← h2, ← h4, this]

end

end SvelteReactivity.Pkg07Reactivity11
