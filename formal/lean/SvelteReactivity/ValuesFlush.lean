/-
  Annex D.1, reactivity values: nested flushes (a `flushSync()` called by an effect) and the
  round counter of FlushBatch (sec-flushbatch, req reactivity.inv.termination,
  req batch.depth-exceeded, req batch.flushsync.nested).

  The base machine has no `flushSync()` inside an effect. This file models only what nesting
  does to the rounds of a flush, over an abstract program: a run of effect `e` schedules the
  effects `pre e` (its writes before the call), then, if `nested e`, performs a nested FlushBatch
  of what is pending, then schedules `post e` (its writes after the call). Values, dependencies and
  batches are left out: which effects a write schedules is the program (Theorems E' and E'' of
  the base machine say which ones the reactivity machine schedules).

  A frame is one FlushBatch in progress, innermost first. A round starts (step 5 of ProcessBatch,
  sec-processbatch) when the current round of the innermost frame is done and effects are
  pending; it fails with `effect_update_depth_exceeded` when the shared counter is at the limit.
  With `reset = true`, the end of every FlushBatch sets the counter to 0, as the reference does
  (the NOTE of sec-flushbatch, sec-annex-f-inv-nested-rounds); with `reset = false`, only the end
  of the outermost one does (step 4 of sec-flushbatch).
-/
import SvelteReactivity.ValuesDomain

namespace SvelteReactivity.Values.Flush

/-- The program of the effects: what a run of each effect schedules (ScheduleEffect,
  sec-scheduleeffect) before and after its `flushSync()` call, and whether it calls it
  (req batch.flushsync.nested). -/
structure Prog where
  pre : Nat → List Nat
  nested : Nat → Bool
  post : Nat → List Nat

/-- One FlushBatch in progress (sec-flushbatch): the effects of the current round not run yet,
  the effects scheduled for the next round, and, for a nested flush, the effects that the effect
  that called `flushSync()` schedules when the call returns. -/
structure Frame where
  cur : List Nat
  next : List Nat
  post : List Nat
  deriving DecidableEq, Repr

/-- The state: the frames in progress (innermost first) and the round counter (step 5 of
  sec-processbatch). -/
structure FS where
  frames : List Frame
  count : Nat
  deriving DecidableEq, Repr

/-- How a flush ends (sec-flushbatch): with nothing scheduled, or with
  `effect_update_depth_exceeded` (req batch.depth-exceeded). -/
inductive Res where
  | done
  | exceeded
  deriving DecidableEq, Repr

/-- One step (sec-flushbatch, sec-processbatch): run the next effect of the current round, start a
  round, or end the innermost FlushBatch (`.error` when the outermost one ends or the limit is
  reached). -/
def step (reset : Bool) (P : Prog) (limit : Nat) (s : FS) : Except Res FS :=
  match s.frames with
  | [] => .error .done
  | f :: rest =>
    match f.cur with
    | e :: es =>
      if P.nested e then
        -- the effect runs, writes, and calls flushSync(): a nested FlushBatch of what is pending
        .ok ⟨⟨[], f.next ++ P.pre e, P.post e⟩ :: ⟨es, [], f.post⟩ :: rest, s.count⟩
      else .ok ⟨⟨es, f.next ++ P.pre e ++ P.post e, f.post⟩ :: rest, s.count⟩
    | [] =>
      match f.next with
      | _ :: _ =>
        -- step 5 of ProcessBatch: a new round, counted against the limit
        if s.count < limit then .ok ⟨⟨f.next, [], f.post⟩ :: rest, s.count + 1⟩
        else .error .exceeded
      | [] =>
        -- step 4 of FlushBatch: this FlushBatch ends
        match rest with
        | [] => .error .done
        | g :: rest' =>
          .ok ⟨⟨g.cur, g.next ++ f.post, g.post⟩ :: rest', if reset then 0 else s.count⟩

/-- The effects of the current rounds of all frames (sec-processbatch). -/
def sumCur : List Frame → Nat
  | [] => 0
  | f :: fs => f.cur.length + sumCur fs

/-- The measure of a state: the rounds left, then the effects left in the current rounds, then
  the frames (req reactivity.inv.termination). -/
def μ (limit : Nat) (s : FS) : Nat × Nat × Nat := (limit - s.count, sumCur s.frames, s.frames.length)

theorem lex3 {a b c a' b' c' : Nat}
    (h : a' < a ∨ (a' = a ∧ (b' < b ∨ (b' = b ∧ c' < c)))) :
    Prod.Lex (· < ·) (Prod.Lex (· < ·) (· < ·)) (a', b', c') (a, b, c) := by
  rcases h with h | ⟨rfl, h | ⟨rfl, h⟩⟩
  · exact Prod.Lex.left _ _ h
  · exact Prod.Lex.right _ (Prod.Lex.left _ _ h)
  · exact Prod.Lex.right _ (Prod.Lex.right _ h)

/-- Each step of the specified flush (no reset) decreases the measure, lexicographically. -/
theorem step_dec (P : Prog) (limit : Nat) (s s' : FS) (h : step false P limit s = .ok s') :
    Prod.Lex (· < ·) (Prod.Lex (· < ·) (· < ·)) (μ limit s') (μ limit s) := by
  unfold step at h
  rcases s with ⟨frames, count⟩
  simp only at h
  match frames, h with
  | [], h => simp at h
  | f :: rest, h =>
    simp only at h
    match hc : f.cur, h with
    | e :: es, h =>
      simp only at h
      split at h <;> (cases h; apply lex3; simp [sumCur, hc])
    | [], h =>
      simp only at h
      match hn : f.next, h with
      | _ :: _, h =>
        simp only at h
        split at h
        · cases h; apply lex3; simp only; omega
        · cases h
      | [], h =>
        simp only at h
        match rest, h with
        | [], h => cases h
        | g :: rest', h =>
          simp only [Bool.false_eq_true, ↓reduceIte] at h
          cases h; apply lex3; simp [sumCur, hc]

/-- The specified flush, run to its end. Lean checks that the definition terminates, by
  `step_dec`: every flush with nested flushes ends (req reactivity.inv.termination). -/
def run (P : Prog) (limit : Nat) (s : FS) : Res :=
  match _h : step false P limit s with
  | .error r => r
  | .ok s' => run P limit s'
termination_by μ limit s
decreasing_by exact step_dec P limit s s' _h

/-- The steps of a flush, `n` at a time (sec-flushbatch). -/
def steps (reset : Bool) (P : Prog) (limit : Nat) : Nat → FS → Except Res FS
  | 0, s => .ok s
  | n + 1, s => match step reset P limit s with
    | .ok s' => steps reset P limit n s'
    | .error r => .error r

/-- The counter never exceeds the limit: the rounds of the outer flush and of all the nested
  flushes together are at most `limit` (sec-flushbatch: "its rounds count towards the same
  limit"). -/
theorem step_count_le (P : Prog) (limit : Nat) (s s' : FS) (hs : s.count ≤ limit)
    (h : step false P limit s = .ok s') : s'.count ≤ limit := by
  unfold step at h
  rcases s with ⟨frames, count⟩
  simp only at h hs
  match frames, h with
  | [], h => simp at h
  | f :: rest, h =>
    simp only at h
    match hc : f.cur, h with
    | e :: es, h =>
      simp only at h
      split at h <;> (cases h; exact hs)
    | [], h =>
      simp only at h
      match hn : f.next, h with
      | _ :: _, h =>
        simp only at h
        split at h
        · cases h; simp only; omega
        · cases h
      | [], h =>
        simp only at h
        match rest, h with
        | [], h => cases h
        | g :: rest', h =>
          simp only [Bool.false_eq_true, ↓reduceIte] at h
          cases h; exact hs

/-- The counter never decreases in the specified flush: a nested flush does not restart it. -/
theorem step_count_mono (P : Prog) (limit : Nat) (s s' : FS)
    (h : step false P limit s = .ok s') : s.count ≤ s'.count := by
  unfold step at h
  rcases s with ⟨frames, count⟩
  simp only at h
  match frames, h with
  | [], h => simp at h
  | f :: rest, h =>
    simp only at h
    match hc : f.cur, h with
    | e :: es, h =>
      simp only at h
      split at h <;> (cases h; exact Nat.le_refl _)
    | [], h =>
      simp only at h
      match hn : f.next, h with
      | _ :: _, h =>
        simp only at h
        split at h
        · cases h; simp only; omega
        · cases h
      | [], h =>
        simp only at h
        match rest, h with
        | [], h => cases h
        | g :: rest', h =>
          simp only [Bool.false_eq_true, ↓reduceIte] at h
          cases h; exact Nat.le_refl _

/-- So, along any number of steps of the specified flush, the counter stays at most the limit:
  together, the outer flush and all the flushes nested in it start at most `limit` rounds. -/
theorem steps_count_le (P : Prog) (limit : Nat) :
    ∀ n (s s' : FS), s.count ≤ limit → steps false P limit n s = .ok s' → s'.count ≤ limit := by
  intro n
  induction n with
  | zero => intro s s' hs h; cases h; exact hs
  | succ n ih =>
    intro s s' hs h
    simp only [steps] at h
    split at h
    · next s'' h' => exact ih s'' s' (step_count_le P limit s s'' hs h') h
    · cases h

/-- The effect of sec-annex-f-inv-nested-rounds: it writes a source nobody reads, calls
  `flushSync()`, then writes a source it read, so that it is scheduled again. -/
def selfFlush : Prog := ⟨fun _ => [], fun _ => true, fun e => [e]⟩

/-- The state while the first round of a flush runs effect 0 (sec-annex-f-inv-nested-rounds). -/
def s1 : FS := ⟨[⟨[0], [], []⟩], 1⟩

/-- With the reference's reset (the NOTE of sec-flushbatch), three steps lead back to the same
  state, for every limit of at least 1: the nested flush ends and sets the counter to 0, and
  the next round sets it to 1 again. -/
theorem reset_cycle (limit : Nat) (hl : 1 ≤ limit) :
    steps true selfFlush limit 3 s1 = .ok s1 := by
  simp [steps, step, s1, selfFlush, show 0 < limit by omega]

theorem steps_add (r : Bool) (P : Prog) (limit a b : Nat) (s : FS) :
    steps r P limit (a + b) s = (steps r P limit a s).bind (steps r P limit b) := by
  induction a generalizing s with
  | zero => simp [steps, Except.bind]
  | succ a ih =>
    rw [Nat.succ_add]
    simp only [steps]
    split <;> simp_all [Except.bind]

/-- So the reference's flush never ends: no number of steps reaches an end. -/
theorem reset_never_ends (limit : Nat) (hl : 1 ≤ limit) (n : Nat) :
    ∃ s, steps true selfFlush limit n s1 = .ok s := by
  have per : ∀ k, steps true selfFlush limit (3 * k) s1 = .ok s1 := by
    intro k
    induction k with
    | zero => rfl
    | succ k ih =>
      rw [Nat.mul_succ, steps_add, ih]
      simp only [Except.bind]
      exact reset_cycle limit hl
  rw [← Nat.div_add_mod n 3, steps_add, per]
  simp only [Except.bind]
  have hm : n % 3 < 3 := Nat.mod_lt _ (by decide)
  match n % 3, hm with
  | 0, _ => exact ⟨_, rfl⟩
  | 1, _ => exact ⟨_, rfl⟩
  | 2, _ => exact ⟨_, rfl⟩

/-- The specified flush of the same effect ends with `effect_update_depth_exceeded` (here for a
  limit of 3; req batch.depth-exceeded, sec-annex-f-inv-nested-rounds). -/
theorem shared_exceeds : run selfFlush 3 s1 = .exceeded := by
  repeat (rw [run]; simp [step, s1, selfFlush])

end SvelteReactivity.Values.Flush
