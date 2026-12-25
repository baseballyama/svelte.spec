/-
  Annex D.1, package 05-derived-effects-06: a user effect that has observed a write of its round
  (effect.order.rounds.observed-write).

  After a run that leaves the effect clean, every value that it read is the current one, the writes
  of the earlier effects of the round included, and in the rest of the flush the effect runs again
  only when a dependency has another version than the one that this run recorded, that is, because of
  a later change (`observed_write`).

  Clause references: sec-effect-ordering, sec-runusereffects, sec-isdirty, sec-updatereaction.
-/
import SvelteReactivity.Pkg05DerivedEffects06Rounds

namespace SvelteReactivity.Pkg05DerivedEffects06

open SvelteReactivity

set_option linter.unusedSectionVars false

variable {V : Type} [Inhabited V] [DecidableEq V]

section
variable (g : Graph V) (Q : St V → List Nat)

/-- The round that starts at `st` visits the effect `e` from the state `b`: `b` is the state after
  the visits before `e`, in the traversal (sec-traverseeffecttree) or in phase 2
  (sec-runusereffects). -/
inductive Visits (st : St V) (e : Nat) : St V → Prop
  | trav {l1 l2 : List Nat} : travList g = l1 ++ e :: l2 →
      Visits st e (l1.foldl (visit g) { st with sched := [], again := false })
  | user {l1 l2 : List Nat} : (pass g st).exc = false → (pass g st).again = false →
      userRunQ g Q (pass g st) = l1 ++ e :: l2 →
      gen (l1.foldl (visitC g (gen (pass g st))) { pass g st with prev := fun _ => none }) e = gen (pass g st) e →
      Visits st e (l1.foldl (visitC g (gen (pass g st))) { pass g st with prev := fun _ => none })

/-- The states at which the rounds after the limit start in `overLoop g Q k st` (step 5.a of
  sec-processbatch), in order: the definition follows `overLoop`. -/
def overStarts : Nat → St V → List (St V)
  | 0, _ => []
  | k + 1, st => if settled st then [] else if (raise g st).exc = true then [] else
    raise g st :: if (step g Q (raise g st)).exc = true then [] else overStarts k (step g Q (raise g st))

/-- The states at which the rounds of `flushLoop g Q k n st` start (step 3 of sec-flushbatch, step 5
  of sec-processbatch), in order: the definition follows `flushLoop`. -/
def flushStarts (k : Nat) : Nat → St V → List (St V)
  | 0, st => overStarts g Q k st
  | n + 1, st => if settled st then [] else
    st :: if (step g Q st).exc = true then [] else flushStarts k n (step g Q st)

/-- `b` is a state at which a round of `flushLoop g Q k n st` visits `e`. -/
def VisitedAt (k n : Nat) (st : St V) (e : Nat) (b : St V) : Prop :=
  ∃ s ∈ flushStarts g Q k n st, Visits g Q s e b

/-- What ends the validity of the last run of `e`, made before the state `a0`, in the later events
  `L`: before any other run of `e`, `e` is destroyed, or a visit runs it, from a state `b` of `P`
  (the visits of `e` in the rest of the flush, `VisitedAt`), after the events `L1`, when a dependency
  that the run recorded has another version there, i.e. it has changed after the run. -/
def Ended (P : St V → Prop) (e : Nat) (a0 : St V) (L : List Event) : Prop :=
  (∃ L1 L2, L = L1 ++ .destroy e :: L2 ∧ ¬ Touched e L1) ∨
  ∃ L1 L2 b, L = L1 ++ L2 ∧ ¬ Touched e L1 ∧ Fe L1 a0 b ∧ P b ∧ b.exc = false ∧ b.live e = true ∧
    (isDirtyEff g b e).1 = true ∧
    ∃ d ∈ a0.effDeps e, curVer b.src (isDirtyEff g b e).2.ds d.sig ≠ d.ver

theorem Ended.append {P : St V → Prop} {e : Nat} {a0 : St V} {L : List Event} (h : Ended g P e a0 L)
    (L' : List Event) : Ended g P e a0 (L ++ L') := by
  rcases h with ⟨L1, L2, h1, h2⟩ | ⟨L1, L2, b, h1, h2⟩
  · exact Or.inl ⟨L1, L2 ++ L', by rw [h1]; simp, h2⟩
  · exact Or.inr ⟨L1, L2 ++ L', b, by rw [h1]; simp, h2⟩

/-- A part `a → b` of a flush, with the events `L`, keeps the last run of `e` valid or ends it. -/
def Part (P : St V → Prop) (e : Nat) (a0 : St V) (L : List Event) (a b : St V) : Prop :=
  Fe L a b ∧ ∀ L0, Fe L0 a0 a → ¬ Touched e L0 → ¬ Touched e L ∨ Ended g P e a0 (L0 ++ L)

variable {g}

theorem Part.mono {P P' : St V → Prop} (hP : ∀ b, P b → P' b) {e : Nat} {a0 a b : St V} {L : List Event}
    (h : Part g P e a0 L a b) : Part g P' e a0 L a b := by
  refine ⟨h.1, fun L0 hf ht => (h.2 L0 hf ht).imp id ?_⟩
  rintro (k | ⟨L1, L2, c, h1, h2, h3, h4, h5⟩)
  · exact Or.inl k
  · exact Or.inr ⟨L1, L2, c, h1, h2, h3, hP c h4, h5⟩

theorem Part.trans {P : St V → Prop} {e : Nat} {a0 a b c : St V} {L1 L2 : List Event} (h1 : Part g P e a0 L1 a b)
    (h2 : Part g P e a0 L2 b c) : Part g P e a0 (L1 ++ L2) a c := by
  refine ⟨h1.1.trans h2.1, fun L0 hf ht => ?_⟩
  rcases h1.2 L0 hf ht with h | h
  · have h' : ¬ Touched e (L0 ++ L1) := by rw [touched_append]; exact fun k => k.elim ht h
    rcases h2.2 (L0 ++ L1) (hf.trans h1.1) h' with k | k
    · left; rw [touched_append]; exact fun j => j.elim h k
    · right; rw [← List.append_assoc]; exact k
  · right; rw [← List.append_assoc]; exact h.append g L2

theorem destroy_first {e : Nat} : ∀ (L : List Event), Event.destroy e ∈ L → (∀ b, Event.run e b ∉ L) →
    ∃ L1 L2, L = L1 ++ .destroy e :: L2 ∧ ¬ Touched e L1
  | [], h, _ => by simp at h
  | x :: L, h, hr => by
    by_cases hx : x = .destroy e
    · subst hx; exact ⟨[], L, rfl, by simp [Touched]⟩
    · have h' : Event.destroy e ∈ L := (List.mem_cons.mp h).resolve_left (fun k => hx k.symm)
      obtain ⟨L1, L2, h1, h2⟩ := destroy_first L h' (fun b hb => hr b (List.mem_cons_of_mem _ hb))
      refine ⟨x :: L1, L2, by rw [h1]; rfl, ?_⟩
      rintro (⟨b, hb⟩ | hb)
      · rcases List.mem_cons.mp hb with hb | hb
        · exact hr b (hb ▸ List.mem_cons_self ..)
        · exact h2 (Or.inl ⟨b, hb⟩)
      · rcases List.mem_cons.mp hb with hb | hb
        · exact hx hb.symm
        · exact h2 (Or.inr hb)

/-- A part without a run of `e` leaves it alone or destroys it. -/
theorem Part.of_norun {P : St V → Prop} {e : Nat} {a0 a b : St V} {L : List Event} (h : Fe L a b)
    (hr : ∀ c, Event.run e c ∉ L) : Part g P e a0 L a b := by
  refine ⟨h, fun L0 _ ht => ?_⟩
  by_cases hd : Event.destroy e ∈ L
  · right
    obtain ⟨L1, L2, h1, h2⟩ := destroy_first L hd hr
    exact Or.inl ⟨L0 ++ L1, L2, by rw [h1]; simp, by
      rw [touched_append]; exact fun k => k.elim ht h2⟩
  · left; exact fun k => k.elim (fun ⟨c, k⟩ => hr c k) hd

/-- In the segment of another effect, a run of `e` comes after a creation of `e`. -/
theorem Seg.run_created {x e : Nat} {L : List Event} (hs : Seg g x L) (hx : ¬ x = e) :
    ∀ P b B, L = P ++ .run e b :: B → Event.create e ∈ P := by
  intro P b B h
  obtain ⟨Q, c, L2, hL, hq, ho, _⟩ := hs
  rw [hL] at h
  rcases List.append_eq_append_iff.mp h with ⟨C, h1, h2⟩ | ⟨C, h1, h2⟩
  · cases C with
    | nil =>
      simp only [List.nil_append, List.cons.injEq, Event.run.injEq] at h2
      exact absurd h2.1.1 hx
    | cons y C =>
      simp only [List.cons_append, List.cons.injEq] at h2
      obtain ⟨rfl, h2⟩ := h2
      rw [h2] at ho
      rw [h1]
      exact List.mem_append_right _ (List.mem_cons_of_mem _ ((Own.split g C [] e b B ho).1.resolve_left (by simp)))
  · cases C with
    | nil =>
      simp only [List.nil_append, List.cons.injEq, Event.run.injEq] at h2
      exact absurd h2.1.1.symm hx
    | cons y C =>
      simp only [List.cons_append, List.cons.injEq] at h2
      obtain ⟨rfl, _⟩ := h2
      exact absurd rfl ((hq _ (by rw [h1]; simp)).2 e b)

/-- An existing effect is created again only after it has been destroyed (`Aut`,
  sec-reactivity-effect-lifecycle): if each run of `e` in the list is of an `e` that the list
  created, the first event that concerns the existing `e` is its destruction. -/
theorem first_destroy {e : Nat} : ∀ (L : List Event) (A : Aut), A.alive e = true → (A.run g L).isSome = true →
    (∀ P b B, L = P ++ .run e b :: B → Event.create e ∈ P) → Touched e L →
    ∃ L1 L2, L = L1 ++ .destroy e :: L2 ∧ ¬ Touched e L1
  | [], _, _, _, _, h => by simp [Touched] at h
  | x :: L, A, ha, hr, hc, ht => by
    by_cases hx : x = .destroy e
    · subst hx; exact ⟨[], L, rfl, by simp [Touched]⟩
    · have hok : A.ok g x = true := by
        apply Classical.byContradiction
        intro hn; simp [Aut.run, hn] at hr
      have hr' : ((A.next x).run g L).isSome = true := by simpa [Aut.run, hok] using hr
      have hrx : ∀ b, x ≠ .run e b := by
        rintro b rfl
        have := hc [] b L rfl
        simp at this
      have hcx : x ≠ .create e := by
        rintro rfl
        simp [Aut.ok, ha] at hok
      have hal : (A.next x).alive e = true := by
        cases x with
        | create y =>
          simp only [Aut.next, fset]
          split
          · rfl
          · exact ha
        | destroy y =>
          have : e ≠ y := fun h => hx (by rw [h])
          simp only [Aut.next, fset_ne _ _ this]; exact ha
        | run _ _ => exact ha
        | teardown _ _ => exact ha
        | suspend _ => exact ha
      have ht' : Touched e L := by
        rcases ht with ⟨b, hb⟩ | hb
        · exact Or.inl ⟨b, (List.mem_cons.mp hb).resolve_left (fun h => hrx b h.symm)⟩
        · exact Or.inr ((List.mem_cons.mp hb).resolve_left (fun h => hx h.symm))
      obtain ⟨L1, L2, h1, h2⟩ := first_destroy L (A.next x) hal hr' (fun P b B h => by
        have := hc (x :: P) b B (by rw [h]; rfl)
        exact (List.mem_cons.mp this).resolve_left (fun h => hcx h.symm)) ht'
      refine ⟨x :: L1, L2, by rw [h1]; rfl, ?_⟩
      rintro (⟨b, hb⟩ | hb)
      · exact (List.mem_cons.mp hb).elim (fun h => hrx b h.symm) (fun h => h2 (Or.inl ⟨b, h⟩))
      · exact (List.mem_cons.mp hb).elim (fun h => hx h.symm) (fun h => h2 (Or.inr h))

/-- The state after a run that left `e` clean: every dependency has the version of the run. -/
structure Fresh (e : Nat) (a0 : St V) : Prop where
  vb : VB a0
  dead : a0.dead e = false
  status : a0.effStatus e = .clean
  cur : ∀ d ∈ a0.effDeps e, curVer a0.src a0.ds d.sig = d.ver

/-- A visit: only the visit of `e` itself runs the existing effect `e`, and only if a dependency has
  changed (sec-isdirty). -/
theorem visit_part {P : St V → Prop} {e : Nat} {a0 : St V} (h0 : Fresh e a0) (x : Nat) (a : St V)
    (hP : x = e → P a) :
    ∃ L, Part g P e a0 L a (visit g a x) := by
  obtain ⟨L, h1, h2⟩ := visit_seg g a x
  refine ⟨L, ?_⟩
  rcases h2 with rfl | ⟨hs, hax, hal, hdirty⟩
  · exact Part.of_norun h1.fe (fun c h => by simp at h)
  · by_cases hx : x = e
    · subst hx
      refine ⟨h1.fe, fun L0 hf ht => Or.inr (Or.inr ⟨L0, L, a, rfl, ht, hf, hP rfl, hax, hal, hdirty, ?_⟩)⟩
      have k := hf.eff h0.vb x h0.dead ht
      unfold isDirtyEff at hdirty ⊢
      split
      · rename_i hst; simp [hst] at hdirty
      · rename_i hst
        rcases k.cause hst with h | ⟨i, hi, hlt⟩
        · rw [h0.status] at h; cases h
        · simp only [sigs, List.mem_map] at hi
          obtain ⟨d, hd, hds⟩ := hi
          refine ⟨d, hd, ?_⟩
          have := h0.cur d hd
          rw [hds] at this ⊢
          have h3 : a0.src.ver i = d.ver := this
          show a.src.ver i ≠ d.ver
          omega
      · rename_i hst
        simp only [hst] at hdirty
        have hc : (checkDepsTop g a.src (a.effDeps x) a.ds).1 = true := by
          revert hdirty
          split
          · intro _; assumption
          · intro h; cases h
        obtain ⟨d, hd, hne⟩ := checkDepsTop_true g a.src _ _ hc
        rw [k.deps] at hd
        refine ⟨d, hd, ?_⟩
        dsimp only
        rw [ite_eq_left hc]
        exact hne
    · refine ⟨h1.fe, fun L0 hf ht => ?_⟩
      by_cases ht2 : Touched e L
      · right
        have k := hf.eff h0.vb e h0.dead ht
        obtain ⟨⟨L', hL', hrun⟩, _⟩ := visit_tr g a x
        rw [h1.ev] at hL'
        have := List.append_cancel_left hL'
        subst this
        obtain ⟨L1, L2, h3, h4⟩ := first_destroy L (aut a) (by simp [aut, k.dead]) (by rw [hrun]; rfl)
          (hs.run_created hx) ht2
        exact Or.inl ⟨L0 ++ L1, L2, by rw [h3]; simp, by
          rw [touched_append]; exact fun k => k.elim ht h4⟩
      · exact Or.inl ht2

variable (g)

theorem foldl_part {P : St V → Prop} {e : Nat} {a0 : St V} (f : St V → Nat → St V) : ∀ (l : List Nat) (a : St V),
    (∀ l1 x l2, l = l1 ++ x :: l2 → ∃ L, Part g P e a0 L (l1.foldl f a) (f (l1.foldl f a) x)) →
    ∃ L, Part g P e a0 L a (l.foldl f a)
  | [], a, _ => ⟨[], Part.of_norun (Fe.refl _) (fun c h => by simp at h)⟩
  | x :: l, a, hf => by
    obtain ⟨L1, h1⟩ := hf [] x l rfl
    obtain ⟨L2, h2⟩ := foldl_part f l (f a x) (fun l1 y l2 h => hf (x :: l1) y l2 (by rw [h]; rfl))
    exact ⟨_, h1.trans h2⟩

theorem same_part {P : St V → Prop} {e : Nat} {a0 a b : St V} (h : Fe [] a b) : Part g P e a0 [] a b :=
  Part.of_norun h (fun c h => by simp at h)

theorem visitC_part {P : St V → Prop} {e : Nat} {a0 : St V} (h0 : Fresh e a0) (g0 : Nat → Nat)
    (a : St V) (x : Nat) (hP : gen a x = g0 x → x = e → P a) : ∃ L, Part g P e a0 L a (visitC g g0 a x) := by
  unfold visitC
  split
  · rename_i h; exact visit_part h0 x a (hP h)
  · exact ⟨[], same_part g (Fe.refl _)⟩

theorem step_part {e : Nat} {a0 : St V} (h0 : Fresh e a0) (a : St V) :
    ∃ L, Part g (Visits g Q a e) e a0 L a (step g Q a) := by
  have h1 : ∃ L, Part g (Visits g Q a e) e a0 L a (pass g a) := by
    obtain ⟨L, h⟩ := foldl_part g (P := Visits g Q a e) (e := e) (a0 := a0) (visit g) (travList g)
      { a with sched := [], again := false }
      (fun l1 x l2 hl => visit_part h0 x _ (fun hx => by subst hx; exact .trav hl))
    have h0 : Fe [] a { a with sched := [], again := false } := Fe.same rfl rfl rfl rfl rfl rfl rfl rfl
    exact ⟨_, (same_part g h0).trans h⟩
  obtain ⟨L1, h1⟩ := h1
  unfold step
  dsimp only
  split
  · exact ⟨_, h1⟩
  · rename_i hx
    split
    · have h2 : Fe [] (pass g a) { pass g a with mid := true } := Fe.same rfl rfl rfl rfl rfl rfl rfl rfl
      exact ⟨_, h1.trans (same_part g h2)⟩
    · rename_i ha
      obtain ⟨L2, h2⟩ := foldl_part g (P := Visits g Q a e) (e := e) (a0 := a0) (visitC g (gen (pass g a)))
        (userRunQ g Q (pass g a)) { pass g a with prev := fun _ => none }
        (fun l1 x l2 hl => visitC_part g h0 _ _ x (fun hg hxe => by
          subst hxe; exact .user (by simpa using hx) (by simpa using ha) hl hg))
      have h3 : Fe [] (pass g a) { pass g a with prev := fun _ => none } :=
        Fe.same rfl rfl rfl rfl rfl rfl rfl rfl
      exact ⟨_, h1.trans (((same_part g h3).trans h2).trans
        (same_part g (Fe.same (st' := commit g Q (pass g a)) rfl rfl rfl rfl rfl rfl rfl rfl)))⟩

theorem raise_part {P : St V → Prop} {e : Nat} {a0 : St V} (a : St V) : ∃ L, Part g P e a0 L a (raise g a) := by
  have h0 : Fe [] a { a with exc := true } := Fe.same rfl rfl rfl rfl rfl rfl rfl rfl
  unfold raise
  split
  · rename_i x _
    obtain ⟨L, hL, hc⟩ := invokeBoundary_fr g x { a with exc := true }
    exact ⟨_, (same_part g h0).trans (Part.of_norun hL.fe (fun c h => absurd rfl ((hc _ h).2 e c)))⟩
  · exact ⟨_, same_part g h0⟩

theorem overLoop_part {e : Nat} {a0 : St V} (h0 : Fresh e a0) : ∀ (k : Nat) (a : St V),
    ∃ L, Part g (fun b => ∃ s ∈ overStarts g Q k a, Visits g Q s e b) e a0 L a (overLoop g Q k a).state
  | 0, a => by
    unfold overLoop
    split
    · exact ⟨_, same_part g (Fe.refl _)⟩
    · exact ⟨_, same_part g (Fe.same rfl rfl rfl rfl rfl rfl rfl rfl)⟩
  | k + 1, a => by
    unfold overLoop overStarts
    split
    · exact ⟨_, same_part g (Fe.refl _)⟩
    · dsimp only
      split
      · exact raise_part g a
      · obtain ⟨L1, h1⟩ := raise_part (P := fun _ => False) (e := e) (a0 := a0) g a
        obtain ⟨L2, h2⟩ := step_part g Q h0 (raise g a)
        have h12 := (h1.mono (fun _ h => h.elim)).trans h2
        split
        · exact ⟨_, h12.mono (fun b hb => ⟨_, List.mem_cons_self .., hb⟩)⟩
        · obtain ⟨L3, h3⟩ := overLoop_part h0 k (step g Q (raise g a))
          exact ⟨_, (h12.mono (fun b hb => ⟨_, List.mem_cons_self .., hb⟩)).trans
            (h3.mono (fun b ⟨s, hs, hb⟩ => ⟨s, List.mem_cons_of_mem _ hs, hb⟩))⟩

theorem flushLoop_part {e : Nat} {a0 : St V} (h0 : Fresh e a0) (k : Nat) :
    ∀ (n : Nat) (a : St V), ∃ L, Part g (VisitedAt g Q k n a e) e a0 L a (flushLoop g Q k n a).state
  | 0, a => by unfold flushLoop VisitedAt flushStarts; exact overLoop_part g Q h0 k a
  | n + 1, a => by
    unfold flushLoop VisitedAt flushStarts
    split
    · exact ⟨_, same_part g (Fe.refl _)⟩
    · obtain ⟨L1, h1⟩ := step_part g Q h0 a
      dsimp only
      split
      · exact ⟨_, h1.mono (fun b hb => ⟨_, List.mem_cons_self .., hb⟩)⟩
      · rename_i hx
        obtain ⟨L2, h2⟩ := flushLoop_part h0 k n (step g Q a)
        exact ⟨_, (h1.mono (fun b hb => ⟨_, List.mem_cons_self .., hb⟩)).trans
          (h2.mono (fun b ⟨s, hs, hb⟩ => ⟨s, List.mem_cons_of_mem _ hs, hb⟩))⟩

/-- Every round of a flush starts in a state of `InFlush`, not settled and without an exception. -/
theorem overStarts_inFlush (st0 : St V) : ∀ (k : Nat) (st : St V), InFlush g Q st0 st → st.exc = false →
    ∀ s ∈ overStarts g Q k st, InFlush g Q st0 s ∧ s.exc = false
  | 0, _, _, _, s, hs => by simp [overStarts] at hs
  | k + 1, st, h, hx, s, hs => by
    unfold overStarts at hs
    split at hs
    · simp at hs
    · split at hs
      · simp at hs
      · rename_i hx1
        have h1 := InFlush.raise h hx
        have hx1 : (raise g st).exc = false := by simpa using hx1
        rcases List.mem_cons.mp hs with rfl | hs
        · exact ⟨h1, hx1⟩
        · split at hs
          · simp at hs
          · rename_i hx2
            exact overStarts_inFlush st0 k _ (InFlush.step h1 hx1) (by simpa using hx2) s hs

theorem flushStarts_inFlush (st0 : St V) (k : Nat) : ∀ (n : Nat) (st : St V), InFlush g Q st0 st →
    st.exc = false → ∀ s ∈ flushStarts g Q k n st, InFlush g Q st0 s ∧ s.exc = false
  | 0, st, h, hx, s, hs => overStarts_inFlush g Q st0 k st h hx s hs
  | n + 1, st, h, hx, s, hs => by
    unfold flushStarts at hs
    split at hs
    · simp at hs
    · rcases List.mem_cons.mp hs with rfl | hs
      · exact ⟨h, hx⟩
      · split at hs
        · simp at hs
        · rename_i hx1
          exact flushStarts_inFlush st0 k n _ (InFlush.step h hx) (by simpa using hx1) s hs

/-- **The hypotheses `InvF` and `exc = false` of the theorems about a round** hold for every round of
  every flush from a reachable state (sec-flush). -/
theorem rounds_inv (hgr : g.Acyclic) (hrm : g.Std) {st : St V} (h : Reach g st) (k n : Nat) :
    ∀ s ∈ flushStarts g Q k n (flushStart st), InvF g s ∧ s.exc = false := by
  intro s hs
  obtain ⟨h1, h2⟩ := flushStarts_inFlush g Q (flushStart st) k n _ .start rfl s hs
  exact ⟨h1.inv g Q hgr hrm (InvF.start g (reach_inv g hgr hrm h)), h2⟩

/-- The events of a flush only grow. -/
theorem raise_grow (a : St V) : ∃ L, (raise g a).ev = a.ev ++ L := by
  unfold raise
  split
  · rename_i z _
    obtain ⟨L', h, _⟩ := invokeBoundary_fr g z { a with exc := true }
    exact ⟨L', h.ev⟩
  · exact ⟨[], by simp⟩

theorem overLoop_grow : ∀ (k : Nat) (a : St V), ∃ L, (overLoop g Q k a).state.ev = a.ev ++ L
  | 0, a => by unfold overLoop; split <;> exact ⟨[], by simp [Outcome.state]⟩
  | k + 1, a => by
    unfold overLoop
    split
    · exact ⟨[], by simp [Outcome.state]⟩
    · obtain ⟨L1, h1⟩ := raise_grow g a
      have h2 := round_events g Q (raise g a)
      dsimp only
      split
      · exact ⟨L1, h1⟩
      · split
        · exact ⟨_, by show (step g Q (raise g a)).ev = _; rw [h2, h1, List.append_assoc]⟩
        · obtain ⟨L3, h3⟩ := overLoop_grow k (step g Q (raise g a))
          exact ⟨_, by rw [h3, h2, h1, List.append_assoc, List.append_assoc]⟩

theorem flushLoop_grow (k : Nat) : ∀ (n : Nat) (a : St V), ∃ L, (flushLoop g Q k n a).state.ev = a.ev ++ L
  | 0, a => by unfold flushLoop; exact overLoop_grow g Q k a
  | n + 1, a => by
    unfold flushLoop
    split
    · exact ⟨[], by simp [Outcome.state]⟩
    · have h1 := round_events g Q a
      dsimp only
      split
      · exact ⟨_, h1⟩
      · obtain ⟨L2, h2⟩ := flushLoop_grow k n (step g Q a)
        exact ⟨_, by rw [h2, h1, List.append_assoc]⟩

/-- **A write that a user effect has observed does not run it again**
  (effect.order.rounds.observed-write). Let the user effect `e` run in phase 2 of the round that
  starts at `st`. The round visits `e` from a state `b` (`Visits`: after the visits of the collected
  effects before `e`), and `visit g b e` is the state right after: `A0` are the events of phase 2
  before the visit, `R` the segment of the run of `e`, and `C` the events of the user effects after
  it. If the run left `e` alive and clean (it did not invalidate itself) and did not throw, then

  * every value that the run recorded is the current one after the visit: a value written by an
    earlier user effect of the round is what `e` observed;
  * in the rest `C ++ L` of the flush, whatever its outcome, `e` is not run at all, or, before any
    other run of it, it is destroyed, or the visit that runs it, in a later round, finds a dependency
    with another version than the recorded one, given by a change made after the run (`Ended`). -/
theorem observed_write (hgr : g.Acyclic) (hrm : g.Std) (k n : Nat) {st : St V} (hi : InvF g st)
    {e : Nat} (hk : g.kind e = .user) {b : Bool} (he : Event.run e b ∈ phase2 g Q st) :
    ∃ b A0 R C L, Visits g Q st e b ∧ b.ev = (pass g st).ev ++ A0 ∧ (visit g b e).ev = b.ev ++ R ∧
      Seg g e R ∧ phase2 g Q st = A0 ++ R ++ C ∧
      (flushLoop g Q k n (step g Q st)).state.ev = (visit g b e).ev ++ (C ++ L) ∧
      ((visit g b e).exc = false → (visit g b e).live e = true → (visit g b e).effStatus e = .clean →
        e ∉ (visit g b e).failed →
        (∀ d ∈ (visit g b e).effDeps e, curVer (visit g b e).src (visit g b e).ds d.sig = d.ver ∧
          d.val = trueVal g (visit g b e).src d.sig) ∧
        (¬ Touched e (C ++ L) ∨ Ended g (VisitedAt g Q k n (step g Q st) e) e (visit g b e) (C ++ L))) := by
  have hc : (pass g st).exc = false ∧ (pass g st).again = false := by
    apply Classical.byContradiction
    intro hc
    have : (step g Q st).ev = (pass g st).ev := by
      unfold step
      dsimp only
      split
      · rfl
      · split
        · rfl
        · rename_i a b; exact absurd ⟨by simpa using a, by simpa using b⟩ hc
    unfold phase2 at he; rw [this] at he; simp at he
  have hs : step g Q st = commit g Q (pass g st) := by unfold step; simp [hc.1, hc.2]
  have hiP := pass_ok g hgr hrm st hi
  unfold excR at hiP; rw [ite_eq_right (by simp [hc.1])] at hiP
  have hpg := hc
  generalize hp : pass g st = p at hs hiP hc
  let p0 : St V := { p with prev := fun _ => none }
  have hf0 : Fe [] p p0 := Fe.same rfl rfl rfl rfl rfl rfl rfl rfl
  -- `e` was collected
  have hmem : e ∈ userRunQ g Q p := by
    obtain ⟨T, U, hr⟩ := step_round g Q st
    have : e ∈ userRuns g (phase2 g Q st) := by
      simp only [userRuns, List.mem_filter, decide_eq_true_eq]
      exact ⟨(mem_runs _).mpr ⟨b, he⟩, hk⟩
    rw [hr.runs2] at this
    rw [← hp]; exact hr.uord.subset this
  obtain ⟨l1, l2, hl⟩ := List.append_of_mem hmem
  have hsort := userRun_sorted g Q (List.Sublist.refl (userRunQ g Q p))
  rw [hl] at hsort
  have hn1 : e ∉ l1 := fun h => Nat.lt_irrefl _ ((List.pairwise_append.mp hsort).2.2 e h e (List.mem_cons_self ..))
  have hn2 : e ∉ l2 := fun h => Nat.lt_irrefl _
    ((List.pairwise_cons.mp (List.pairwise_append.mp hsort).2.1).1 e h)
  -- the visits before `e`, of `e`, and after `e`
  have norun : ∀ (S : List (Nat × List Event)) (l : List Nat), Segs g S → (S.map (·.1)).Sublist l → e ∉ l →
      ∀ c, Event.run e c ∉ flat S := by
    intro S l hS hsub hn c hm
    have : e ∈ userRuns g (flat S) := by
      simp only [userRuns, List.mem_filter, decide_eq_true_eq]
      exact ⟨(mem_runs _).mpr ⟨c, hm⟩, hk⟩
    rw [userRuns_flat g S hS] at this
    exact hn (hsub.subset (List.mem_filter.mp this).1)
  obtain ⟨S1, s1, s2, s3, _⟩ := foldl_visitC_segs g p.ev l1 p0 [] (by simp [p0])
  have hg0 : gen p = fun e => p.ev.count (.create e) := rfl
  rw [← hg0] at s1
  generalize ha1 : l1.foldl (visitC g (gen p)) p0 = a1 at s1
  have hv : ∃ R, Fe R a1 (visitC g (gen p) a1 e) ∧ (R = [] ∨ (Seg g e R ∧ gen a1 e = gen p e)) := by
    unfold visitC
    split
    · rename_i hge
      obtain ⟨R, r1, r2⟩ := visit_seg g a1 e
      exact ⟨R, r1.fe, r2.imp id (fun h => ⟨h.1, hge⟩)⟩
    · exact ⟨[], Fe.refl _, Or.inl rfl⟩
  obtain ⟨R, r1, r2⟩ := hv
  generalize ha : visitC g (gen p) a1 e = a at r1
  have hrest : ∃ S2, Fe (flat S2) a (l2.foldl (visitC g (gen p)) a) ∧ Segs g S2 ∧ (S2.map (·.1)).Sublist l2 := by
    have : a.ev = p.ev ++ (flat S1 ++ R) := by rw [r1.ev, s1.ev, List.append_assoc]
    obtain ⟨S2, t1, t2, t3, _⟩ := foldl_visitC_segs g p.ev l2 a _ this
    exact ⟨S2, t1.fe, t2, t3⟩
  obtain ⟨S2, t1, t2, t3⟩ := hrest
  have hend : l2.foldl (visitC g (gen p)) a = (userRunQ g Q p).foldl (visitC g (gen p)) p0 := by
    rw [hl, List.foldl_append, List.foldl_cons, ha1, ha]
  have hcm : Fe [] (l2.foldl (visitC g (gen p)) a) (step g Q st) := by
    rw [hend, hs]; exact Fe.same rfl rfl rfl rfl rfl rfl rfl rfl
  have hp2 : phase2 g Q st = flat S1 ++ R ++ flat S2 := by
    unfold phase2
    rw [hcm.ev, t1.ev, r1.ev, s1.ev, hp]
    simp [p0]
  have hR : Seg g e R ∧ gen a1 e = gen p e := by
    rcases r2 with rfl | r2
    · exfalso
      rw [hp2] at he
      simp only [List.append_nil, List.mem_append] at he
      rcases he with he | he
      · exact norun S1 l1 s2 s3 hn1 b he
      · exact norun S2 l2 t2 t3 hn2 b he
    · exact r2
  obtain ⟨L, hL⟩ := flushLoop_grow g Q k n (step g Q st)
  obtain ⟨hR, hge⟩ := hR
  have hva : visit g a1 e = a := by rw [← ha]; unfold visitC; exact (ite_eq_left hge).symm
  have hvis : Visits g Q st e a1 := by
    have := Visits.user (g := g) (Q := Q) (st := st) (e := e) (l1 := l1) (l2 := l2) hpg.1 hpg.2 (by rw [hp]; exact hl)
      (by rw [hp]; show gen (l1.foldl (visitC g (gen p)) p0) e = _; rw [ha1]; exact hge)
    rw [hp] at this
    have h2 : l1.foldl (visitC g (gen p)) { p with prev := fun _ => none } = a1 := ha1
    rwa [h2] at this
  refine ⟨a1, flat S1, R, flat S2, L, hvis, s1.ev, by rw [hva]; exact r1.ev, hR, hp2, ?_, ?_⟩
  all_goals rw [hva]
  · rw [hL, hcm.ev, t1.ev]; simp
  · intro hax hal hac haf
    simp only [St.live, Bool.and_eq_true, Bool.not_eq_true'] at hal
    -- the invariant at `a`
    have hia : InvR g a l2 := by
      have h0 : InvR g p0 (excR g p0 ((l1 ++ [e]) ++ l2)) := by
        rw [List.append_assoc, List.singleton_append, ← hl]
        exact InvR.toExc g ((InvR.userRunQ g Q hiP).of_eq g ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩)
      have h1 := foldl_visitC_ok g hgr hrm p0 l2 (l1 ++ [e]) p0 [] (by simp)
        (Sg.easy (fun _ h => h) rfl (fun _ h => h) (fun _ => by simp))
        (fun x hx => mem_userRun_kind g Q (st := p) (by
          rw [hl]
          rcases List.mem_append.mp hx with hx | hx
          · exact List.mem_append_left _ hx
          · simp only [List.mem_singleton] at hx; subst hx; simp)) h0
      have h2 : (l1 ++ [e]).foldl (visitC g (gen p0)) p0 = a := by
        rw [List.foldl_append]
        show visitC g (gen p) (l1.foldl (visitC g (gen p)) p0) e = a
        rw [ha1, ha]
      rw [h2] at h1
      unfold excR at h1; rw [ite_eq_right (by simp [hax])] at h1; exact h1
    obtain ⟨hg, _, _, hef, hout⟩ := hia
    have hlt : e < g.nEff := (mem_userRun_kind g Q hmem).1
    have hdeps := (hef.clean e hlt hal.1 hac haf).2
    have hfr : Fresh e a := ⟨hg.srcVer, hal.1, hac, fun d hd => (hdeps d hd).1⟩
    refine ⟨fun d hd => ⟨(hdeps d hd).1, ?_⟩, ?_⟩
    · rw [← hef.ghost e d hd (hdeps d hd).1]
      cases hsg : d.sig with
      | src i => rfl
      | der j =>
        have := hg.ok_val hgr j ((hdeps d hd).2 j hsg)
        simp [curVal, trueVal, this]
    · obtain ⟨L1, p1⟩ := foldl_part g (P := VisitedAt g Q k n (step g Q st) e) (e := e) (a0 := a) (visitC g (gen p)) l2 a
        (fun m1 x m2 hm => visitC_part g hfr _ _ x (fun _ hx => absurd (by rw [hm, ← hx]; simp) hn2))
      obtain ⟨L2, p2⟩ := flushLoop_part g Q hfr k n (step g Q st)
      have p3 := (p1.trans (same_part g hcm)).trans p2
      have he1 : L1 = flat S2 := by
        have := p1.1.ev; rw [t1.ev] at this; exact (List.append_cancel_left this).symm
      have he2 : L2 = L := by
        have := p2.1.ev; rw [hL] at this; exact (List.append_cancel_left this).symm
      have := p3.2 [] (Fe.refl _) (by simp [Touched])
      rw [he1, he2] at this
      simpa using this

end

end SvelteReactivity.Pkg05DerivedEffects06
