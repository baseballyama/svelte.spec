/-
  Annex D (SvelteLegacy, area "r1920b"): cycles of any number of `afterUpdate` callbacks that keep
  invalidating each other, on the effect machine of SvelteLegacy/LegacyFullLifecycle.lean with the
  round limit of SvelteLegacy/ExtDepth.lean (batch.depth-exceeded, batch.depth-limit,
  sec-flushbatch, sec-legacy-lifecycle-client). See spec/93-annex-d-formal/11-legacy.md
  (sec-annex-d-legacy-r1920b).

  `ExtDepth.lean` proves `cyc_exceeds` for two hand-built effects. Here the cycle has `n ≥ 2`
  legacy instances `0, …, n-1`; the `afterUpdate` callback of instance `i` reads its own store
  (source `i`) and writes the store of the next instance (source `(i + 1) % n`) with the value it
  read plus one. The theorems hold for every `n ≥ 2`, every initial value of the stores and every
  round limit, and are reached from `mount` (`ring_mount`), not assumed.
-/
import SvelteLegacy.ExtDepth

set_option linter.unusedSimpArgs false

namespace SvelteLegacy.LegacyFull
namespace R1920B

open Ext

/-! ## The cycle -/

/-- The `afterUpdate` effects of `n` legacy instances, in tree order (sec-legacy-lifecycle-client
    step 3, sec-createeffect): the effect of instance `i` is a `user` effect whose update signal is
    its subscription to its own store, the source `i`. -/
def ring (n : Nat) : List (Eff Nat) := (List.range n).map fun i => ⟨.user, [i]⟩

/-- `Math.min(v, cap)` when there is a cap, `v` otherwise (the executable's settling variant). -/
def capV (cap : Option Nat) (v : Nat) : Nat := (cap.map (min v)).getD v

/-- The callbacks (sec-legacy-lifecycle-client, sec-store-set): the callback of instance `i < n`
    calls `next.set(Math.min($own + 1, cap))` (or `$own + 1` without a cap), which writes the source
    `(i + 1) % n` (the store of the next instance, InternalSet, sec-internalset). -/
def ringBody (n : Nat) (cap : Option Nat) : Nat → (Nat → Option Nat) → List (Nat × Nat)
  | i, env =>
    if i < n then
      match env i with
      | some v => [((i + 1) % n, capV cap (v + 1))]
      | none => []
    else []

theorem ring_length (n : Nat) : (ring n).length = n := by simp [ring]

theorem userAt_ring (n j : Nat) : userAt (ring n) j = decide (j < n) := by
  unfold userAt ring
  by_cases h : j < n
  · simp [h, EKind.isUser]
  · simp [h]

theorem readsAt_ring (n j : Nat) : readsAt (ring n) j = if j < n then [j] else [] := by
  unfold readsAt ring
  by_cases h : j < n
  · simp [h]
  · simp [h]

/-! ## Batches of the cycle -/

section
variable (n : Nat) (cap : Option Nat)

/-- The traversal of a batch runs nothing: every entry is a user effect
    (sec-traverseeffecttree step 2.d). -/
theorem traverse_ring (st : LState Nat Nat) : traverse (ring n) (ringBody n cap) st = st := by
  unfold traverse
  rw [ring_length]
  have hid : ∀ (L : List Nat) (st : LState Nat Nat), (∀ j ∈ L, j < n) →
      L.foldl (travStep (ring n) (ringBody n cap)) st = st := by
    intro L
    induction L with
    | nil => intro st _; rfl
    | cons j L ih =>
      intro st hL
      simp only [List.foldl_cons]
      have hj : j < n := hL j (List.mem_cons_self ..)
      have : travStep (ring n) (ringBody n cap) st j = st := by
        unfold travStep; simp [userAt_ring, hj]
      rw [this]; exact ih st (fun x hx => hL x (List.mem_cons_of_mem _ hx))
  exact hid _ st (fun j hj => List.mem_range.mp hj)

/-- Writes made by user effects mark nothing for the current batch (sec-scheduleeffect step 3,
    reactivity.effect.invalidated-during-user-effects). -/
theorem write1_user_stale (effs : List (Eff Nat)) (i : Nat) (st : LState Nat Nat) (w : Nat × Nat) :
    (write1 effs .user i st w).stale = st.stale := by
  unfold write1; split
  · rfl
  · funext j; simp [markNow]

theorem writes_user_stale (effs : List (Eff Nat)) (i : Nat) :
    ∀ (ws : List (Nat × Nat)) (st : LState Nat Nat), (ws.foldl (write1 effs .user i) st).stale = st.stale
  | [], _ => rfl
  | w :: ws, st => by
    simp only [List.foldl_cons]; rw [writes_user_stale effs i ws, write1_user_stale]

theorem runEff_user_stale (effs : List (Eff Nat)) (body : Nat → (Nat → Option Nat) → List (Nat × Nat))
    (i : Nat) (st : LState Nat Nat) :
    (runEff effs body .user i st).stale = setAt st.stale i false := by
  unfold runEff; rw [writes_user_stale]

/-- RunUserEffects with a clean machine: nothing runs. -/
theorem userSteps_clean (effs : List (Eff Nat)) (body : Nat → (Nat → Option Nat) → List (Nat × Nat)) :
    ∀ (L : List Nat) (st : LState Nat Nat), (∀ j, st.stale j = false) →
      L.foldl (userStep effs body) st = st
  | [], _, _ => rfl
  | j :: L, st, h => by
    simp only [List.foldl_cons]
    have : userStep effs body st j = st := by unfold userStep; simp [h j]
    rw [this]; exact userSteps_clean effs body L st h

/-- RunUserEffects when exactly the user effect `k` is dirty: it is the only run. -/
theorem userSteps_single (effs : List (Eff Nat)) (body : Nat → (Nat → Option Nat) → List (Nat × Nat))
    (k : Nat) (hu : userAt effs k = true) :
    ∀ (L : List Nat) (st : LState Nat Nat), k ∈ L → L.Nodup → (∀ j, st.stale j = decide (j = k)) →
      L.foldl (userStep effs body) st = runEff effs body .user k st
  | [], _, hk, _, _ => absurd hk (List.not_mem_nil)
  | j :: L, st, hk, hnd, hs => by
    simp only [List.foldl_cons]
    by_cases hj : j = k
    · subst hj
      have h1 : userStep effs body st j = runEff effs body .user j st := by
        unfold userStep; simp [hu, hs]
      rw [h1]
      apply userSteps_clean
      intro i
      rw [runEff_user_stale]
      unfold setAt
      by_cases hi : i = j
      · simp [hi]
      · simp [hi, hs]
    · have h1 : userStep effs body st j = st := by unfold userStep; simp [hs, hj]
      rw [h1]
      have hk' : k ∈ L := by
        rcases List.mem_cons.mp hk with h | h
        · exact absurd h.symm hj
        · exact h
      exact userSteps_single effs body k hu L st hk' (List.nodup_cons.mp hnd).2 hs

/-- The state between two batches of the cycle: only the effect of instance `k` is dirty, nothing
    is marked for the next batch, every effect that ran recorded its store, and the stores hold the
    values `x`. -/
structure RingSt (k : Nat) (x : Nat → Nat) (st : LState Nat Nat) : Prop where
  stale : ∀ j, st.stale j = decide (j = k)
  next : ∀ j, st.next j = false
  deps : ∀ j, st.deps j = readsAt (ring n) j
  env : ∀ j, j < n → st.env j = some (x j)

/-- One batch of the cycle: when the next store does not already hold the value that the dirty
    callback writes, that write marks the next instance's callback for the next batch (and only
    it: the writer is not marked, MarkReactions step 1.a), so the dirty effect moves one step
    around the cycle. -/
theorem batch_ring (hn : 2 ≤ n) (k : Nat) (hk : k < n) (x : Nat → Nat) (st : LState Nat Nat)
    (h : RingSt n k x st) (hne : x ((k + 1) % n) ≠ x k + 1) :
    RingSt n ((k + 1) % n) (fun j => if j = (k + 1) % n then x k + 1 else x j)
      (batch (ring n) (ringBody n none) st) := by
  have hk1 : (k + 1) % n < n := Nat.mod_lt _ (by omega)
  have hkk : (k + 1) % n ≠ k := by
    intro he
    by_cases hlt : k + 1 < n
    · rw [Nat.mod_eq_of_lt hlt] at he; omega
    · have : k + 1 = n := by omega
      rw [this, Nat.mod_self] at he; omega
  have hu : userAt (ring n) k = true := by simp [userAt_ring, hk]
  have hb : batch (ring n) (ringBody n none) st =
      endBatch (runEff (ring n) (ringBody n none) .user k st) := by
    unfold batch; rw [traverse_ring]; unfold userPhase; rw [ring_length]
    rw [userSteps_single (ring n) (ringBody n none) k hu _ st (List.mem_range.mpr hk)
      List.nodup_range h.stale]
  rw [hb]
  have hbody : ringBody n none k st.env = [((k + 1) % n, x k + 1)] := by
    simp [ringBody, hk, h.env k hk, capV]
  have henv1 : st.env ((k + 1) % n) = some (x ((k + 1) % n)) := h.env _ hk1
  have hne' : ¬ (st.env ((k + 1) % n) = some (x k + 1)) := by
    rw [henv1]; simp [hne]
  unfold runEff
  rw [hbody]
  simp only [List.foldl_cons, List.foldl_nil]
  unfold write1
  simp only [hne', ite_false]
  constructor
  · intro j
    simp only [endBatch, setAt, h.next, markNext]
    by_cases hj : j = (k + 1) % n
    · subst hj
      simp [hkk, h.deps, readsAt_ring, hk1]
    · by_cases hjk : j = k
      · subst hjk; simp [hj]
      · simp [hj, hjk, h.deps, readsAt_ring]
        intro _ he; exact hj he.symm
  · intro j; simp [endBatch]
  · intro j
    simp only [endBatch, setAt]
    by_cases hjk : j = k
    · subst hjk
      simp [readsAt_ring, hk, h.env j hk]
    · simp [hjk, h.deps]
  · intro j hj
    simp only [endBatch]
    by_cases hjk : j = (k + 1) % n
    · simp [hjk]
    · simp [hjk, h.env j hj]

/-- The states of the cycle: some instance `k` is the only dirty one, and its store holds the
    largest value, so its write always changes the next store. -/
def RingInv (st : LState Nat Nat) : Prop :=
  ∃ k x, k < n ∧ RingSt n k x st ∧ ∀ j, j < n → x j ≤ x k

theorem ringInv_pending (st : LState Nat Nat) (h : RingInv n st) :
    pending (ring n) st = true := by
  obtain ⟨k, x, hk, hs, _⟩ := h
  simp only [pending, List.any_eq_true, List.mem_range, ring_length]
  exact ⟨k, hk, by simp [hs.stale]⟩

theorem ringInv_batch (hn : 2 ≤ n) (st : LState Nat Nat) (h : RingInv n st) :
    RingInv n (batch (ring n) (ringBody n none) st) := by
  obtain ⟨k, x, hk, hs, hmax⟩ := h
  have hk1 : (k + 1) % n < n := Nat.mod_lt _ (by omega)
  have hne : x ((k + 1) % n) ≠ x k + 1 := by have := hmax _ hk1; omega
  refine ⟨(k + 1) % n, _, hk1, batch_ring n hn k hk x st hs hne, ?_⟩
  intro j hj
  by_cases hjk : j = (k + 1) % n
  · simp [hjk]
  · simp only [hjk, ite_false, ite_true]; have := hmax j hj; omega

/-- batch.depth-exceeded for every cycle of `n ≥ 2` `afterUpdate` callbacks: from every state of
    the cycle, the flush throws `effect_update_depth_exceeded` for every round limit. -/
theorem ring_exceeds (hn : 2 ≤ n) (limit : Nat) (st : LState Nat Nat) (h : RingInv n st) :
    Ext.flushD (ring n) (ringBody n none) limit st = .error "effect_update_depth_exceeded" :=
  exceeds_of_inv (ring n) (ringBody n none) (RingInv n) (ringInv_pending n)
    (ringInv_batch n hn) limit st h

/-! ## The first flush after `mount` -/

/-- `mount` creates the instances: their `afterUpdate` effects are user effects, which do not run
    during creation (reactivity.effect.user-after-mount), so the state is the initial one. -/
theorem creation_ring (env : Nat → Option Nat) :
    creation (ring n) (ringBody n cap) (start env) = start env := by
  unfold creation
  rw [ring_length]
  have hid : ∀ (L : List Nat) (st : LState Nat Nat), (∀ j ∈ L, j < n) →
      L.foldl (createStep (ring n) (ringBody n cap)) st = st := by
    intro L
    induction L with
    | nil => intro st _; rfl
    | cons j L ih =>
      intro st hL
      simp only [List.foldl_cons]
      have hj : j < n := hL j (List.mem_cons_self ..)
      have : createStep (ring n) (ringBody n cap) st j = st := by
        unfold createStep; simp [userAt_ring, hj]
      rw [this]; exact ih st (fun x hx => hL x (List.mem_cons_of_mem _ hx))
  exact hid _ _ (fun j hj => List.mem_range.mp hj)

/-- The state after the callbacks of instances `0, …, m-1` ran in the first batch after `mount`
    (every effect dirty, none recorded anything yet): the callbacks of `m, …` are still dirty, each
    callback that ran recorded its own store, instance `j ≤ m` holds `x0 0 + j`, and once the last
    callback has run, the store of instance 0 holds `x0 0 + n` and its callback, which recorded it,
    is marked for the next batch. -/
structure FirstSt (x0 : Nat → Nat) (m : Nat) (st : LState Nat Nat) : Prop where
  stale : ∀ j, st.stale j = decide (m ≤ j)
  next : ∀ j, st.next j = decide (m = n ∧ j = 0)
  deps : ∀ j, st.deps j = if j < m then [j] else []
  env : ∀ j, j < n → st.env j =
    some (if 1 ≤ j ∧ j ≤ m then x0 0 + j else if j = 0 ∧ m = n then x0 0 + n else x0 j)

/-- The fields after a run of a user effect whose callback makes one write `s = w`
    (RunEffect, sec-runeffect; InternalSet, sec-internalset; MarkReactions, sec-markreactions). -/
theorem runEff_one (effs : List (Eff Nat)) (body : Nat → (Nat → Option Nat) → List (Nat × Nat))
    (i : Nat) (st : LState Nat Nat) (s w : Nat) (hb : body i st.env = [(s, w)]) :
    (runEff effs body .user i st).stale = setAt st.stale i false ∧
    (∀ t, (runEff effs body .user i st).env t = if t = s then some w else st.env t) ∧
    (∀ j, (runEff effs body .user i st).deps j =
      setAt st.deps i ((readsAt effs i).filter fun t => (st.env t).isSome) j) ∧
    (∀ j, (runEff effs body .user i st).next j =
      (setAt st.next i false j || (decide (st.env s ≠ some w) && decide (j ≠ i) &&
        decide (s ∈ setAt st.deps i ((readsAt effs i).filter fun t => (st.env t).isSome) j)))) := by
  refine ⟨runEff_user_stale effs body i st, ?_, ?_, ?_⟩
  · intro t
    unfold runEff; rw [hb]
    simp only [List.foldl_cons, List.foldl_nil]
    unfold write1
    by_cases he : st.env s = some w
    · simp only [he, ite_true]
      by_cases ht : t = s
      · subst ht; simp [he]
      · simp [ht]
    · simp [he]
  · intro j
    unfold runEff; rw [hb]
    simp only [List.foldl_cons, List.foldl_nil]
    rw [write1_deps]
  · intro j
    unfold runEff; rw [hb]
    simp only [List.foldl_cons, List.foldl_nil]
    unfold write1
    by_cases he : st.env s = some w
    · simp [he]
    · simp [he, markNext]

theorem first_step (hn : 2 ≤ n) (x0 : Nat → Nat) (m : Nat) (hm : m < n) (st : LState Nat Nat)
    (h : FirstSt n x0 m st) :
    FirstSt n x0 (m + 1) (userStep (ring n) (ringBody n none) st m) := by
  have hu : userAt (ring n) m = true := by simp [userAt_ring, hm]
  have hstep : userStep (ring n) (ringBody n none) st m = runEff (ring n) (ringBody n none) .user m st := by
    unfold userStep; simp [hu, h.stale]
  rw [hstep]
  have hv : st.env m = some (if m = 0 then x0 0 else x0 0 + m) := by
    rw [h.env m hm]
    by_cases h0 : m = 0
    · subst h0; simp; try omega
    · simp [h0]; try omega
  have hbody : ringBody n none m st.env =
      [((m + 1) % n, (if m = 0 then x0 0 else x0 0 + m) + 1)] := by
    simp [ringBody, hm, hv, capV]
  have hwv : (if m = 0 then x0 0 else x0 0 + m) + 1 = x0 0 + (m + 1) := by split <;> omega
  rw [hwv] at hbody
  obtain ⟨hS, hE, hD, hN⟩ := runEff_one (ring n) (ringBody n none) m st _ _ hbody
  have hdeps : ∀ j, setAt st.deps m ((readsAt (ring n) m).filter fun t => (st.env t).isSome) j =
      if j < m + 1 then [j] else [] := by
    intro j
    simp only [setAt]
    by_cases hjm : j = m
    · subst hjm; simp [readsAt_ring, hm, hv]
    · simp only [hjm, ite_false, h.deps]
      by_cases hjl : j < m
      · have : j < m + 1 := by omega
        simp [hjl, this]
      · have : ¬ j < m + 1 := by omega
        simp [hjl, this]
  constructor
  · intro j; rw [hS]; simp only [setAt, h.stale]
    by_cases hjm : j = m
    · subst hjm; simp
    · simp only [hjm, ite_false]; simp; omega
  · intro j
    rw [hN, hdeps]
    simp only [setAt, h.next]
    by_cases hlast : m + 1 = n
    · have hmod : (m + 1) % n = 0 := by rw [hlast, Nat.mod_self]
      rw [hmod]
      have he0 : st.env 0 = some (x0 0) := by
        rw [h.env 0 (by omega)]; simp; omega
      rw [he0]
      have hne0 : some (x0 0) ≠ some (x0 0 + (m + 1)) := by simp
      by_cases hj : j = 0
      · subst hj
        have h0m : (0 : Nat) ≠ m := by omega
        have hmem : (0 : Nat) ∈ (if (0 : Nat) < m + 1 then [0] else []) := by simp
        simp only [h0m, ite_false, hne0, hmem, hlast]
        simp; omega
      · have hmem : ¬ ((0 : Nat) ∈ (if j < m + 1 then [j] else [])) := by
          split <;> simp; omega
        by_cases hjm : j = m
        · subst hjm; simp [hj]
        · simp only [hjm, ite_false, hmem]
          simp [hj]
    · have hlt : m + 1 < n := by omega
      rw [Nat.mod_eq_of_lt hlt]
      have hmem : ¬ (m + 1 ∈ (if j < m + 1 then [j] else [])) := by
        split <;> simp; omega
      by_cases hjm : j = m
      · subst hjm; simp [hlast]
      · simp only [hjm, ite_false, hmem]
        simp [hlast]
        omega
  · intro j; rw [hD, hdeps]
  · intro j hj
    rw [hE, h.env j hj]
    by_cases hlast : m + 1 = n
    · have hmod : (m + 1) % n = 0 := by rw [hlast, Nat.mod_self]
      rw [hmod]
      by_cases hj0 : j = 0
      · subst hj0; simp [hlast]
      · have hc : (1 ≤ j ∧ j ≤ m) ↔ (1 ≤ j ∧ j ≤ m + 1) := by omega
        simp only [hj0, ite_false, false_and]
        by_cases h1 : 1 ≤ j ∧ j ≤ m
        · rw [ite_eq_left_of_eq_true _ _ (eq_true h1), ite_eq_left_of_eq_true _ _ (eq_true (hc.mp h1))]
        · rw [ite_eq_right_of_eq_false _ _ (eq_false h1), ite_eq_right_of_eq_false _ _ (eq_false (fun h' => h1 (hc.mpr h')))]
    · have hlt : m + 1 < n := by omega
      rw [Nat.mod_eq_of_lt hlt]
      by_cases hj1 : j = m + 1
      · subst hj1; simp
      · simp only [hj1, ite_false]
        have hc : (1 ≤ j ∧ j ≤ m) ↔ (1 ≤ j ∧ j ≤ m + 1) := by omega
        have hc2 : (j = 0 ∧ m = n) ↔ (j = 0 ∧ m + 1 = n) := by omega
        by_cases h1 : 1 ≤ j ∧ j ≤ m
        · rw [ite_eq_left_of_eq_true _ _ (eq_true h1), ite_eq_left_of_eq_true _ _ (eq_true (hc.mp h1))]
        · rw [ite_eq_right_of_eq_false _ _ (eq_false h1), ite_eq_right_of_eq_false _ _ (eq_false (fun h' => h1 (hc.mpr h')))]
          by_cases h2 : j = 0 ∧ m = n
          · omega
          · rw [ite_eq_right_of_eq_false _ _ (eq_false h2), ite_eq_right_of_eq_false _ _ (eq_false (fun h' => h2 (hc2.mpr h')))]

theorem first_steps (hn : 2 ≤ n) (x0 : Nat → Nat) :
    ∀ m, m ≤ n → ∀ st, FirstSt n x0 0 st →
      FirstSt n x0 m ((List.range m).foldl (userStep (ring n) (ringBody n none)) st)
  | 0, _, st, h => by simpa using h
  | m + 1, hm, st, h => by
    rw [List.range_succ, List.foldl_append]
    simp only [List.foldl_cons, List.foldl_nil]
    exact first_step n hn x0 m (by omega) _ (first_steps hn x0 m (by omega) st h)

/-- The first batch of the flush after `mount` reaches a state of the cycle, whatever the initial
    values of the stores: every callback runs once, in tree order; the last one writes the store
    of instance 0, whose callback recorded it, with a new value. -/
theorem ring_first (hn : 2 ≤ n) (x0 : Nat → Nat) (env : Nat → Option Nat)
    (he : ∀ j, j < n → env j = some (x0 j)) :
    RingInv n (batch (ring n) (ringBody n none) (creation (ring n) (ringBody n none) (start env))) := by
  rw [creation_ring]
  have h0 : FirstSt n x0 0 (start env) := by
    constructor
    · intro j; simp [start]
    · intro j; simp [start]; omega
    · intro j; simp [start]
    · intro j hj; show env j = _; rw [he j hj]
      have h1 : ¬ (1 ≤ j ∧ j ≤ 0) := by omega
      have h2 : ¬ (j = 0 ∧ 0 = n) := by omega
      rw [ite_eq_right_of_eq_false _ _ (eq_false h1), ite_eq_right_of_eq_false _ _ (eq_false h2)]
  have hfin := first_steps n hn x0 n (Nat.le_refl n) _ h0
  have hb : batch (ring n) (ringBody n none) (start env) =
      endBatch ((List.range n).foldl (userStep (ring n) (ringBody n none)) (start env)) := by
    unfold batch; rw [traverse_ring]; unfold userPhase; rw [ring_length]
  rw [hb]
  refine ⟨0, fun j => if j = 0 then x0 0 + n else x0 0 + j, by omega, ?_, ?_⟩
  · constructor
    · intro j; simp [endBatch, hfin.next]
    · intro j; simp [endBatch]
    · intro j
      simp only [endBatch, hfin.deps, readsAt_ring]
    · intro j hj
      simp only [endBatch, hfin.env j hj]
      by_cases hj0 : j = 0
      · subst hj0; simp
      · simp [hj0]; omega
  · intro j hj
    by_cases hj0 : j = 0
    · simp [hj0]
    · simp [hj0]; omega

/-- batch.depth-exceeded, reached from `mount`: for every `n ≥ 2` legacy instances whose
    `afterUpdate` callbacks each write the next instance's store with their own value plus one
    (the last one writing the first's), whatever the initial values of the stores and whatever the
    round limit, the first flush after `mount` throws `effect_update_depth_exceeded`. -/
theorem ring_mount (hn : 2 ≤ n) (x0 : Nat → Nat) (env : Nat → Option Nat)
    (he : ∀ j, j < n → env j = some (x0 j)) (limit : Nat) :
    Ext.flushD (ring n) (ringBody n none) limit
      (creation (ring n) (ringBody n none) (start env)) = .error "effect_update_depth_exceeded" := by
  have hp : pending (ring n) (creation (ring n) (ringBody n none) (start env)) = true := by
    rw [creation_ring]
    simp only [pending, List.any_eq_true, List.mem_range, ring_length]
    exact ⟨0, by omega, by simp [start]⟩
  cases limit with
  | zero => simp [Ext.flushD, hp]
  | succ f =>
    simp only [Ext.flushD, hp, ite_true]
    exact ring_exceeds n hn f _ (ring_first n hn x0 env he)

end

end R1920B
end SvelteLegacy.LegacyFull
