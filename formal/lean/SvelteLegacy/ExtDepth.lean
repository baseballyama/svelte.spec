/-
  Annex D (SvelteLegacy, area "ext"): flushes whose callbacks keep invalidating each other, on the
  effect machine of SvelteLegacy/LegacyFullLifecycle.lean (batch.depth-exceeded,
  batch.depth-limit, sec-flushbatch). See spec/93-annex-d-formal/11-legacy.md
  (sec-annex-d-legacy-ext).

  `flushL` runs at most `fuel` batches and then stops, whatever is still dirty. `flushD` is the
  flush with the round limit of batch.depth-limit: after `limit` batches, if effects are still
  dirty, it ends by throwing `effect_update_depth_exceeded` (batch.depth-exceeded).
-/
import SvelteLegacy.LegacyFullLifecycle

set_option linter.unusedSimpArgs false

namespace SvelteLegacy.LegacyFull
namespace Ext

variable {S V : Type} [DecidableEq S] [DecidableEq V]

section
variable (effs : List (Eff S)) (body : Nat → (S → Option V) → List (S × V))

/-- FlushBatch with the round limit (sec-flushbatch, batch.depth-limit, batch.depth-exceeded):
    batches while some effect is dirty; when `limit` batches have run and some effect is still
    dirty, the flush throws `effect_update_depth_exceeded`. -/
def flushD : Nat → LState S V → Except String (LState S V)
  | 0, st => if pending effs st then .error "effect_update_depth_exceeded" else .ok st
  | f + 1, st => if pending effs st then flushD f (batch effs body st) else .ok st

/-- batch.depth-limit and batch.depth-exceeded: the flush with the round limit completes with the
    state of `flushL` (so every theorem about `flushL` applies to it) exactly when no effect is
    dirty after at most `limit` batches, and throws `effect_update_depth_exceeded` otherwise. -/
theorem flushD_eq (limit : Nat) (st : LState S V) :
    flushD effs body limit st =
      if pending effs (flushL effs body limit st) then .error "effect_update_depth_exceeded"
      else .ok (flushL effs body limit st) := by
  induction limit generalizing st with
  | zero => rfl
  | succ f ih =>
    simp only [flushD, flushL]
    by_cases hp : pending effs st = true
    · simp only [hp, ite_true]; exact ih _
    · simp [hp]

/-- Once no effect is dirty, more batches of `flushL` change nothing. -/
theorem flushL_settled (n : Nat) (st : LState S V) (h : pending effs (flushL effs body n st) = false) :
    ∀ k, flushL effs body (n + k) st = flushL effs body n st := by
  induction n generalizing st with
  | zero =>
    intro k
    simp only [flushL] at h
    cases k with
    | zero => rfl
    | succ k => simp [flushL, h]
  | succ f ih =>
    intro k
    rw [Nat.add_right_comm]
    simp only [flushL] at h ⊢
    by_cases hp : pending effs st = true
    · simp only [hp, ite_true] at h ⊢; exact ih _ h k
    · simp only [hp, Bool.false_eq_true, ite_false]

/-- A round limit allowed by batch.depth-limit: at least 1000 rounds per flush. -/
def AllowedLimit (limit : Nat) : Prop := 1000 ≤ limit

/-- batch.depth-limit ("a flush in which effects re-run fewer than 1000 times in a row completes
    normally"): for every round limit the requirement allows, a flush whose effects settle after
    `n < 1000` batches completes normally, with the state of those `n` batches of `flushL`. -/
theorem flushD_settles (limit : Nat) (hl : AllowedLimit limit) (n : Nat) (hn : n < 1000)
    (st : LState S V) (h : pending effs (flushL effs body n st) = false) :
    flushD effs body limit st = .ok (flushL effs body n st) := by
  obtain ⟨k, rfl⟩ : ∃ k, limit = n + k := ⟨limit - n, by unfold AllowedLimit at hl; omega⟩
  rw [flushD_eq, flushL_settled effs body n st h k, h]; rfl

end

/-! ### Two `afterUpdate` callbacks that keep invalidating each other -/

/-- The `afterUpdate` effects of two legacy instances A and B (sec-legacy-lifecycle-client step 3):
    A's reads the source `false` (A's subscription to a store `s1`), B's the source `true` (B's
    subscription to a store `s2`). -/
def cyc : List (Eff Bool) := [⟨.user, [false]⟩, ⟨.user, [true]⟩]

/-- Their callbacks: A's calls `s2.set($s1 + 1)`, which writes B's source; B's calls
    `s1.set($s2 + 1)`, which writes A's source. -/
def cycBody : Nat → (Bool → Option Nat) → List (Bool × Nat)
  | 0, env => match env false with | some v => [(true, v + 1)] | none => []
  | 1, env => match env true with | some v => [(false, v + 1)] | none => []
  | _, _ => []

/-- The state between two batches in which the effect `k` (0 or 1) is the only dirty one, both
    sources exist (with values `x` and `y`), and each effect depends on the source it reads. -/
structure Cyc (k : Nat) (x y : Nat) (st : LState Bool Nat) : Prop where
  stale : ∀ j, st.stale j = (j == k)
  next : ∀ j, st.next j = false
  deps : ∀ j, st.deps j = readsAt cyc j
  ex : st.env false = some x
  ey : st.env true = some y

theorem readsAt_cyc (j : Nat) :
    readsAt cyc j = if j = 0 then [false] else if j = 1 then [true] else [] := by
  match j with
  | 0 => rfl
  | 1 => rfl
  | j + 2 => rfl

theorem userAt_cyc (j : Nat) : userAt cyc j = decide (j < 2) := by
  match j with
  | 0 => rfl
  | 1 => rfl
  | j + 2 => simp [userAt, cyc]

theorem traverse_cyc (st : LState Bool Nat) : traverse cyc cycBody st = st := by
  simp [traverse, cyc, List.range_succ, travStep, userAt, EKind.isUser]

/-- A run of A's callback when A is dirty and B's source holds another value: B becomes dirty for
    the next batch, A becomes clean. -/
theorem batch_cyc0 (x y : Nat) (st : LState Bool Nat) (h : Cyc 0 x y st) (hne : y ≠ x + 1) :
    Cyc 1 x (x + 1) (batch cyc cycBody st) := by
  obtain ⟨hs, hn, hd, hx, hy⟩ := h
  simp only [batch]; rw [traverse_cyc]
  simp only [userPhase, cyc, List.length_cons, List.length_nil,
    List.range_succ, List.range_zero, List.nil_append, List.foldl_cons, List.foldl_nil]
  have hs0 : st.stale 0 = true := by simp [hs]
  have hs1 : st.stale 1 = false := by simp [hs]
  constructor
  · intro j
    simp [endBatch, userStep, runEff, userAt, EKind.isUser, cyc, hs0, cycBody, hx, write1, setAt, hy, hne, hne.symm, markNow, markNext,
      readsAt, hd, hn, hs1]
    rcases j with _ | _ | j <;> simp
  · intro j; simp [endBatch]
  · intro j
    simp [endBatch, userStep, runEff, userAt, EKind.isUser, cyc, hs0, cycBody, hx, write1, setAt, hy, hne, hne.symm, markNow, markNext,
      readsAt, hd, hs1]
    rcases j with _ | _ | j <;> simp
  · simp [endBatch, userStep, runEff, userAt, EKind.isUser, cyc, hs0, cycBody, hx, write1, setAt, hy, hne, hne.symm, markNow, markNext, hs1]
  · simp [endBatch, userStep, runEff, userAt, EKind.isUser, cyc, hs0, cycBody, hx, write1, setAt, hy, hne, hne.symm, markNow, markNext, hs1]

/-- A run of B's callback when B is dirty and A's source holds another value: A becomes dirty for
    the next batch, B becomes clean. -/
theorem batch_cyc1 (x y : Nat) (st : LState Bool Nat) (h : Cyc 1 x y st) (hne : x ≠ y + 1) :
    Cyc 0 (y + 1) y (batch cyc cycBody st) := by
  obtain ⟨hs, hn, hd, hx, hy⟩ := h
  simp only [batch]; rw [traverse_cyc]
  simp only [userPhase, cyc, List.length_cons, List.length_nil,
    List.range_succ, List.range_zero, List.nil_append, List.foldl_cons, List.foldl_nil]
  have hs0 : st.stale 0 = false := by simp [hs]
  have hs1 : st.stale 1 = true := by simp [hs]
  constructor
  · intro j
    simp [endBatch, userStep, runEff, userAt, EKind.isUser, cyc, hs0, hs1, cycBody, hx, write1, setAt, hy, hne, hne.symm, markNow, markNext,
      readsAt, hd, hn]
    rcases j with _ | _ | j <;> simp
  · intro j; simp [endBatch]
  · intro j
    simp [endBatch, userStep, runEff, userAt, EKind.isUser, cyc, hs0, hs1, cycBody, hx, write1, setAt, hy, hne, hne.symm, markNow, markNext,
      readsAt, hd]
    rcases j with _ | _ | j <;> simp
  · simp [endBatch, userStep, runEff, userAt, EKind.isUser, cyc, hs0, hs1, cycBody, hx, write1, setAt, hy, hne, hne.symm, markNow, markNext]
  · simp [endBatch, userStep, runEff, userAt, EKind.isUser, cyc, hs0, hs1, cycBody, hx, write1, setAt, hy, hne, hne.symm, markNow, markNext]

theorem pending_cyc (k x y : Nat) (st : LState Bool Nat) (h : Cyc k x y st) (hk : k < 2) :
    pending cyc st = true := by
  simp only [pending, List.any_eq_true, List.mem_range]
  exact ⟨k, by simpa [cyc] using hk, by simp [h.stale]⟩

/-- batch.depth-exceeded, in general: when an invariant of the states between batches implies that
    some effect is dirty and is kept by every batch, the effects keep invalidating each other, and
    the flush throws `effect_update_depth_exceeded` for every round limit. -/
theorem exceeds_of_inv (effs : List (Eff S)) (body : Nat → (S → Option V) → List (S × V))
    (I : LState S V → Prop) (hp : ∀ st, I st → pending effs st = true)
    (hb : ∀ st, I st → I (batch effs body st)) :
    ∀ limit st, I st → flushD effs body limit st = .error "effect_update_depth_exceeded" := by
  intro limit
  induction limit with
  | zero => intro st h; simp [flushD, hp st h]
  | succ f ih => intro st h; simp only [flushD, hp st h, ite_true]; exact ih _ (hb st h)

/-- The states of the cycle: A dirty and B's source not holding A's next value, or B dirty and A's
    source not holding B's next value. -/
def CycInv (st : LState Bool Nat) : Prop :=
  ∃ x y, (Cyc 0 x y st ∧ y < x + 1) ∨ (Cyc 1 x y st ∧ x < y + 1)

/-- batch.depth-exceeded: two `afterUpdate` callbacks of legacy instances that write each other's
    store with a new value each time keep each other dirty forever, so for every round limit the
    flush throws `effect_update_depth_exceeded`. -/
theorem cyc_exceeds (limit : Nat) (st : LState Bool Nat) (h : CycInv st) :
    flushD cyc cycBody limit st = .error "effect_update_depth_exceeded" := by
  refine exceeds_of_inv cyc cycBody CycInv ?_ ?_ limit st h
  · rintro st ⟨x, y, ⟨hc, _⟩ | ⟨hc, _⟩⟩
    · exact pending_cyc 0 x y st hc (by decide)
    · exact pending_cyc 1 x y st hc (by decide)
  · rintro st ⟨x, y, ⟨hc, hy⟩ | ⟨hc, hx⟩⟩
    · exact ⟨x, x + 1, Or.inr ⟨batch_cyc0 x y st hc (by omega), by omega⟩⟩
    · exact ⟨y + 1, y, Or.inl ⟨batch_cyc1 x y st hc (by omega), by omega⟩⟩

/-- The first batch of a flush after both callbacks were scheduled (the first flush after `mount`,
    reactivity.effect.user-after-mount: both user effects are dirty, neither has run, so neither has
    dependencies): A runs and writes B's source, B runs and writes A's source, which A recorded, so
    A is dirty in the next batch, and the cycle has started (`cyc_exceeds` applies), whatever the
    initial values of the two stores. -/
theorem cyc_first (st : LState Bool Nat) (hs : ∀ j, st.stale j = decide (j < 2))
    (hn : ∀ j, st.next j = false) (hd : ∀ j, st.deps j = []) (x y : Nat)
    (hx : st.env false = some x) (hy : st.env true = some y) :
    CycInv (batch cyc cycBody st) := by
  have h2 : x ≠ x + 1 + 1 := by omega
  by_cases hne : y = x + 1
  · subst hne
    refine ⟨x + 2, x + 1, Or.inl ⟨⟨?_, ?_, ?_, ?_, ?_⟩, by omega⟩⟩
    all_goals simp only [batch]; rw [traverse_cyc]
    all_goals simp only [userPhase, cyc, List.length_cons, List.length_nil,
      List.range_succ, List.range_zero, List.nil_append, List.foldl_cons, List.foldl_nil]
    · intro j
      simp [endBatch, userStep, runEff, userAt, EKind.isUser, cyc, hs, cycBody, hx, write1, setAt, hy, markNow, markNext, h2,
        readsAt, hd, hn]
      rcases j with _ | _ | j <;> simp
    · intro j; simp [endBatch]
    · intro j
      simp [endBatch, userStep, runEff, userAt, EKind.isUser, cyc, hs, cycBody, hx, write1, setAt, hy, markNow, markNext, h2,
        readsAt, hd]
      rcases j with _ | _ | j <;> simp
    · simp [endBatch, userStep, runEff, userAt, EKind.isUser, cyc, hs, cycBody, hx, write1, setAt, hy, markNow, markNext, h2, readsAt, hd]
    · simp [endBatch, userStep, runEff, userAt, EKind.isUser, cyc, hs, cycBody, hx, write1, setAt, hy, markNow, markNext, h2, readsAt, hd]
  have hne : y ≠ x + 1 := hne
  refine ⟨x + 2, x + 1, Or.inl ⟨⟨?_, ?_, ?_, ?_, ?_⟩, by omega⟩⟩
  all_goals simp only [batch]; rw [traverse_cyc]
  all_goals simp only [userPhase, cyc, List.length_cons, List.length_nil,
    List.range_succ, List.range_zero, List.nil_append, List.foldl_cons, List.foldl_nil]
  · intro j
    simp [endBatch, userStep, runEff, userAt, EKind.isUser, cyc, hs, cycBody, hx, write1, setAt, hy, hne, hne.symm, markNow, markNext, h2,
      readsAt, hd, hn]
    rcases j with _ | _ | j <;> simp
  · intro j; simp [endBatch]
  · intro j
    simp [endBatch, userStep, runEff, userAt, EKind.isUser, cyc, hs, cycBody, hx, write1, setAt, hy, hne, hne.symm, markNow, markNext, h2,
      readsAt, hd]
    rcases j with _ | _ | j <;> simp
  · simp [endBatch, userStep, runEff, userAt, EKind.isUser, cyc, hs, cycBody, hx, write1, setAt, hy, hne, hne.symm, markNow, markNext, h2, readsAt, hd]
  · simp [endBatch, userStep, runEff, userAt, EKind.isUser, cyc, hs, cycBody, hx, write1, setAt, hy, hne, hne.symm, markNow, markNext, h2, readsAt, hd]

/-- The callbacks with a cap: A's calls `s2.set(Math.min($s1 + 1, cap))` and B's
    `s1.set(Math.min($s2 + 1, cap))`; without a cap they are `cycBody`. Used by the executable
    (`legacy-ext`, kind depth) for flushes that settle and for those that exceed the limit. -/
def capBody (cap : Option Nat) : Nat → (Bool → Option Nat) → List (Bool × Nat)
  | 0, env => match env false with | some v => [(true, (cap.map (min (v + 1))).getD (v + 1))] | none => []
  | 1, env => match env true with | some v => [(false, (cap.map (min (v + 1))).getD (v + 1))] | none => []
  | _, _ => []

theorem capBody_none : capBody none = cycBody := by
  funext i env
  match i with
  | 0 => simp only [capBody, cycBody]; cases env false <;> rfl
  | 1 => simp only [capBody, cycBody]; cases env true <;> rfl
  | _ + 2 => rfl

end Ext
end SvelteLegacy.LegacyFull
