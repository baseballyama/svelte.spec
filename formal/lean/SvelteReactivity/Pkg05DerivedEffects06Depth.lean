/-
  Annex D.1, package 05-derived-effects-06: the round limit of a flush (effect.update-depth).

  * `Handler`: the error boundary that InvokeErrorBoundary finds from an effect.
  * `raise_handled`, `raise_unhandled`: what the error `effect_update_depth_exceeded` does.
  * `depth_thrown`: a flush that has not settled after `n` rounds, with no error boundary for the
    effect scheduled last, makes exactly `n` rounds and throws the error.
  * `depth_handled`: with an error boundary, the error does not leave the flush.
  * `hard_limit`: at the hard limit the flush throws the error, whatever the error boundaries are.
  * `flush_outcomes`: how a flush ends.

  Clause references: sec-processbatch, sec-invokeerrorboundary, sec-reactivity-update-depth.
-/
import SvelteReactivity.Pkg05DerivedEffects06Flush

namespace SvelteReactivity.Pkg05DerivedEffects06

open SvelteReactivity

set_option linter.unusedSectionVars false

variable {V : Type} [Inhabited V] [DecidableEq V]

section
variable (g : Graph V) (Q : St V → List Nat)

/-! ### Destruction does not touch the exception in progress -/

theorem runTd_exc : ∀ (p : Eff V) (st : St V), (runTd g p st).exc = st.exc
  | .done, _ => rfl
  | .read _ _, st => by simp only [runTd]; exact runTd_exc _ st
  | .readU _ _, st => by simp only [runTd]; exact runTd_exc _ st
  | .throw, _ => rfl
  | .write i v next, st => by
    simp only [runTd]; rw [runTd_exc next]; exact set_exc g st i v

theorem runTeardown_exc (d : Bool) (e : Nat) (st : St V) : (runTeardown g d e st).exc = st.exc := by
  unfold runTeardown
  split
  · rfl
  · rw [runTd_exc]

theorem destroy_exc : ∀ (n e : Nat) (st : St V), g.nEff - e = n → (destroy g e st).exc = st.exc := by
  intro n
  induction n using Nat.strongRecOn with
  | ind n ih =>
  intro e st hn
  rw [destroy_eq]
  have hk : (destroyKids g (fun c => decide (g.kind c ≠ .root)) e st).exc = st.exc := by
    unfold destroyKids
    exact foldl_induct (I := fun (a : St V) => a.exc = st.exc) _ _ rfl (by
      intro b c hc hb
      dsimp only
      split
      · have := ((mem_children g).mp hc)
        rw [ih (g.nEff - c) (by omega) c b rfl]; exact hb
      · exact hb)
  unfold destroyTail
  show (runTeardown g true e _).exc = st.exc
  rw [runTeardown_exc]; exact hk

theorem destroyKids_exc (P : Nat → Bool) (e : Nat) (st : St V) :
    (destroyKids g P e st).exc = st.exc := by
  unfold destroyKids
  exact foldl_induct (I := fun (a : St V) => a.exc = st.exc) _ _ rfl (by
    intro b c _ hb
    split
    · rw [destroy_exc g _ c b rfl]; exact hb
    · exact hb)

/-! ### The search of the boundary -/

/-- The first effect of an error boundary, not destroyed, that the search of InvokeErrorBoundary
  finds from `a` through [[Parent]] (step 2 of sec-invokeerrorboundary). An effect root that its
  creator has left in place has a null [[Parent]] (step 2.b of sec-destroyeffectchildren). -/
inductive Handler (st : St V) : Nat → Nat → Prop
  | here {a : Nat} : g.boundary a = true → st.dead a = false → Handler st a a
  | up {a p b : Nat} : ¬ (g.boundary a = true ∧ st.dead a = false) → g.parent a = some p → p < a →
      ¬ (g.kind a = .root ∧ st.born a p ≠ st.kidsGen p) → Handler st p b → Handler st a b

/-- InvokeErrorBoundary with a boundary whose content has been created: the exception is handled,
  and the content is destroyed. -/
theorem boundaryUp_handled {st : St V} {a b : Nat} (h : Handler g st a b) (hr : st.effRan b = true) :
    boundaryUp g a st = destroyKids g (fun c => decide (g.kind c ≠ .root)) b
      { st with exc := false, kidsGen := fset st.kidsGen b (st.kidsGen b + 1) } := by
  induction h with
  | here h1 h2 =>
    rw [boundaryUp, ite_eq_left ⟨h1, h2⟩, ite_eq_left hr]
  | @up a p b h1 h2 h3 h4 _ ih =>
    rw [boundaryUp, ite_eq_right h1]
    simp only [h2, dite_eq_left h3, ite_eq_right h4]
    exact ih hr

/-- With no such boundary, the exception goes on (step 3 of sec-invokeerrorboundary). -/
theorem boundaryUp_unhandled {st : St V} : ∀ (a : Nat), (∀ b, ¬ Handler g st a b) → boundaryUp g a st = st := by
  intro a
  induction a using Nat.strongRecOn with
  | ind a ih =>
    intro h
    rw [boundaryUp]
    split
    · rename_i h1; exact absurd (.here h1.1 h1.2) (h a)
    · rename_i h1
      split
      · rfl
      · rename_i p hp
        split
        · rename_i hlt
          split
          · rfl
          · rename_i h4
            exact ih p hlt (fun b hb => h b (.up h1 hp hlt h4 hb))
        · rfl

/-- **The error goes to the nearest error boundary** (effect.update-depth,
  batch.depth-exceeded-boundary): if the effect scheduled last exists and is inside an error
  boundary `b` whose content exists, the error does not leave the flush, and the content of `b`
  (its children that are not effect roots) is destroyed. -/
theorem raise_handled (hrm : g.Std) {st : St V} {R : List Nat} (hi : InvR g st R) {e b : Nat}
    (hl : st.sched.getLast? = some e) (hd : st.dead e = false) (h : Handler g st e b)
    (hr : st.effRan b = true) :
    (raise g st).exc = false ∧ ∀ c ∈ children g b, g.kind c ≠ .root → (raise g st).dead c = true := by
  have h' : Handler g { st with exc := true } e b := by
    clear hr hl hd
    induction h with
    | here h1 h2 => exact .here h1 h2
    | up h1 h2 h3 h4 _ ih => exact .up h1 h2 h3 h4 ih
  have he : raise g st = destroyKids g (fun c => decide (g.kind c ≠ .root)) b
      { st with exc := false, kidsGen := fset st.kidsGen b (st.kidsGen b + 1) } := by
    unfold raise invokeBoundary
    simp only [hl]
    rw [ite_eq_right (by simp [hd]), boundaryUp_handled g h' hr]
  rw [he]
  obtain ⟨_, _, k3⟩ := destroyKids_ok g hrm (fun c => decide (g.kind c ≠ .root)) b
    { st with exc := false, kidsGen := fset st.kidsGen b (st.kidsGen b + 1) }
    (hi.of_eq g ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩)
  exact ⟨by rw [destroyKids_exc], fun c hc hk => k3 c hc (by simpa using hk)⟩

/-- With no error boundary above the effect scheduled last (which exists), the error propagates. -/
theorem raise_unhandled {st : St V} {e : Nat} (hl : st.sched.getLast? = some e) (hd : st.dead e = false)
    (h : ∀ b, ¬ Handler g st e b) : raise g st = { st with exc := true } := by
  have h' : ∀ b, ¬ Handler g { st with exc := true } e b := by
    intro b hb
    apply h b
    clear h hl hd
    induction hb with
    | here h1 h2 => exact .here h1 h2
    | up h1 h2 h3 h4 _ ih => exact .up h1 h2 h3 h4 ih
  unfold raise invokeBoundary
  simp only [hl]
  rw [ite_eq_right (by simp [hd]), boundaryUp_unhandled g e h']

/-- The state after `n` rounds. -/
def rounds : Nat → St V → St V
  | 0, st => st
  | n + 1, st => rounds n (step g Q st)

/-- Rounds that neither settle nor throw. -/
def Busy (n : Nat) (st : St V) : Prop :=
  ∀ j < n, ¬ settled (rounds g Q j st) ∧ (rounds g Q (j + 1) st).exc = false

/-- A flush makes a round while it has not settled, up to the limit. -/
theorem flushLoop_busy (k : Nat) : ∀ (n : Nat) (st : St V), Busy g Q n st →
    flushLoop g Q k n st = overLoop g Q k (rounds g Q n st)
  | 0, _, _ => rfl
  | n + 1, st, h => by
    have h0 := h 0 (Nat.succ_pos n)
    have hs : ¬ settled st := h0.1
    have hx : (step g Q st).exc = false := h0.2
    unfold flushLoop
    rw [ite_eq_right hs]
    dsimp only
    rw [ite_eq_right (by simp [hx])]
    exact flushLoop_busy k n (step g Q st) (fun j hj => h (j + 1) (Nat.succ_lt_succ hj))

/-- **A flush that does not settle throws** (effect.update-depth, batch.depth-exceeded). If after
  the `n` rounds of the limit effects are still scheduled, and no error boundary handles the error
  (the effect scheduled last, `e`, exists and has none above it), then the flush stops there: it
  makes no other round and throws `effect_update_depth_exceeded`. -/
theorem depth_thrown (k n : Nat) {st : St V} (h : Busy g Q n (flushStart st))
    (hs : ¬ settled (rounds g Q n (flushStart st))) {e : Nat}
    (hl : (rounds g Q n (flushStart st)).sched.getLast? = some e)
    (hd : (rounds g Q n (flushStart st)).dead e = false)
    (hb : ∀ b, ¬ Handler g (rounds g Q n (flushStart st)) e b) :
    flush g Q n (k + 1) st = .depthExceeded (flushDrop g { rounds g Q n (flushStart st) with exc := true }) := by
  unfold flush
  rw [flushLoop_busy g Q (k + 1) n _ h]
  unfold overLoop
  rw [ite_eq_right hs]
  dsimp only
  rw [raise_unhandled g hl hd hb]
  rfl

/-- **With an error boundary, the error does not leave the flush** (effect.update-depth,
  batch.depth-exceeded-boundary): at the limit the content of the nearest error boundary of the
  effect scheduled last is destroyed (`raise_handled`) and the flush goes on with a round; the
  limit stays exceeded (`overLoop`), so the next round, if there is one, starts with the error
  again. -/
theorem depth_handled (hgr : g.Acyclic) (hrm : g.Std) (k n : Nat) {st : St V} (hi : InvH g st)
    (h : Busy g Q n (flushStart st))
    (hs : ¬ settled (rounds g Q n (flushStart st))) {e b : Nat}
    (hl : (rounds g Q n (flushStart st)).sched.getLast? = some e)
    (hd : (rounds g Q n (flushStart st)).dead e = false)
    (hb : Handler g (rounds g Q n (flushStart st)) e b) (hr : (rounds g Q n (flushStart st)).effRan b = true) :
    (∀ c ∈ children g b, g.kind c ≠ .root → (raise g (rounds g Q n (flushStart st))).dead c = true) ∧
    flushLoop g Q (k + 1) n (flushStart st) =
      (if (step g Q (raise g (rounds g Q n (flushStart st)))).exc = true
        then .error (step g Q (raise g (rounds g Q n (flushStart st))))
        else overLoop g Q k (step g Q (raise g (rounds g Q n (flushStart st))))) := by
  have hinv : ∀ (m : Nat) (a : St V), InvF g a → InvF g (rounds g Q m a) := by
    intro m
    induction m with
    | zero => intro a h; exact h
    | succ m ih => intro a h; exact ih _ (step_ok g Q hgr hrm a h)
  have hin : InvF g (rounds g Q n (flushStart st)) := hinv n _ (InvF.start g hi)
  obtain ⟨h1, h2⟩ := raise_handled g hrm hin hl hd hb hr
  refine ⟨h2, ?_⟩
  rw [flushLoop_busy g Q (k + 1) n _ h]
  conv => lhs; unfold overLoop
  rw [ite_eq_right hs]
  dsimp only
  rw [ite_eq_right (by simp [h1])]

/-- `k` rounds after the round limit that neither settle nor throw: each began with the error, which
  an error boundary handled (step 5.a.iii of sec-processbatch). -/
def Over : Nat → St V → Prop
  | 0, _ => True
  | k + 1, st => ¬ settled st ∧ (raise g st).exc = false ∧ (step g Q (raise g st)).exc = false ∧
      Over k (step g Q (raise g st))

/-- The state after `k` rounds that began with the error. -/
def overs : Nat → St V → St V
  | 0, st => st
  | k + 1, st => overs k (step g Q (raise g st))

/-- **The hard limit** (step 5.a.ii of sec-processbatch, effect.update-depth): a flush that settles
  neither in the `n` rounds of the round limit nor in the `k` rounds after it, although error
  boundaries handle the error in each of them, makes no other round and throws
  `effect_update_depth_exceeded`. -/
theorem hard_limit (k n : Nat) {st : St V} (h : Busy g Q n (flushStart st))
    (ho : Over g Q k (rounds g Q n (flushStart st)))
    (hs : ¬ settled (overs g Q k (rounds g Q n (flushStart st)))) :
    flush g Q n k st =
      .depthExceeded (flushDrop g { overs g Q k (rounds g Q n (flushStart st)) with exc := true }) := by
  have hO : ∀ (k : Nat) (a : St V), Over g Q k a → ¬ settled (overs g Q k a) →
      overLoop g Q k a = .depthExceeded { overs g Q k a with exc := true } := by
    intro k
    induction k with
    | zero =>
      intro a _ hn
      have hn : ¬ settled a := hn
      unfold overLoop
      rw [ite_eq_right hn]; rfl
    | succ k ih =>
      intro a hv hn
      obtain ⟨h1, h2, h3, h4⟩ := hv
      unfold overLoop
      rw [ite_eq_right h1]
      dsimp only
      rw [ite_eq_right (by simp [h2]), ite_eq_right (by simp [h3])]
      exact ih _ h4 hn
  unfold flush
  rw [flushLoop_busy g Q k n _ h, hO k _ ho hs]

/-- How a flush can end (effect.update-depth): with nothing scheduled and no batch in progress; or
  with an exception, `effect_update_depth_exceeded` or that of an effect. So a flush that never
  settles throws, also when an error boundary handles the error in every round. -/
theorem flush_outcomes (n k : Nat) (st : St V) :
    (∃ s, flushLoop g Q k n (flushStart st) = .ok s ∧ settled s ∧ s.exc = false) ∨
    (∃ s, flush g Q n k st = .depthExceeded (flushDrop g s) ∧ s.exc = true) ∨
    ∃ s, flush g Q n k st = .error (flushDrop g s) ∧ s.exc = true := by
  have hO : ∀ (k : Nat) (a : St V), (∀ s, overLoop g Q k a = .depthExceeded s → s.exc = true) ∧
      ∀ s, overLoop g Q k a = .error s → s.exc = true := by
    intro k
    induction k with
    | zero => intro a; unfold overLoop; constructor <;> intro s h <;> split at h <;> cases h; rfl
    | succ k ih =>
      intro a
      unfold overLoop
      constructor <;> intro s h <;> split at h <;> try cases h
      all_goals dsimp only at h; split at h
      all_goals first | (cases h; assumption) | (cases h; done) | skip
      all_goals split at h
      all_goals first | (cases h; assumption) | (cases h; done) | exact (ih _).1 s h | exact (ih _).2 s h
  have hF : ∀ (n : Nat) (a : St V), (∀ s, flushLoop g Q k n a = .depthExceeded s → s.exc = true) ∧
      ∀ s, flushLoop g Q k n a = .error s → s.exc = true := by
    intro n
    induction n with
    | zero => intro a; exact hO k a
    | succ n ih =>
      intro a
      unfold flushLoop
      constructor <;> intro s h <;> split at h <;> try cases h
      all_goals dsimp only at h; split at h
      all_goals first | (cases h; assumption) | (cases h; done) | exact (ih _).1 s h | exact (ih _).2 s h
  have hok := (flushLoop_inFlush g Q (flushStart st) k n (flushStart st) .start rfl).2
  unfold flush
  cases h : flushLoop g Q k n (flushStart st) with
  | ok s => exact Or.inl ⟨s, rfl, hok s h⟩
  | depthExceeded s => exact Or.inr (Or.inl ⟨s, rfl, (hF n _).1 s h⟩)
  | error s => exact Or.inr (Or.inr ⟨s, rfl, (hF n _).2 s h⟩)

end

end SvelteReactivity.Pkg05DerivedEffects06
