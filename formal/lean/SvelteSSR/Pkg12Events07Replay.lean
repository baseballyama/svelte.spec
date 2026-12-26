/-
  Annex D.7 (SvelteSSR), work package 12-events-07: a recorded event is dispatched again only if the element
  is connected when the microtask runs (event.replay.disconnected).

  The theorems are about runs of `rRun` (`SvelteRender/BindEventsIntReplay.lean`): any sequence of events
  fired by the host, the hydration, microtasks, and code that removes the element from the document or
  inserts it again. Whether the element is connected is read from the sequence of steps (`connAfter`), not
  from the state of the machine.

  * `disconnected_run`: if the element is not connected at any microtask of the run, no recorded event is
    dispatched again, and the calls of handlers are exactly those of the events fired after hydration.
  * `replay_iff`: the recorded event is dispatched again if and only if the element is connected when the
    first microtask after hydration runs, whatever happened in between.
-/
import SvelteSSR.Pkg12Events07Output

namespace SvelteSSR.Pkg12Events07

open SvelteRender.BindEvents SvelteRender.BindEventsInt

variable {V : Type}

/-- Whether the element is connected after a step, from whether it was before. -/
def connStep (c : Bool) : RStep → Bool
  | .disconnect => false
  | .connect => true
  | _ => c

/-- Whether the element is connected after some steps; it is when the server output has been parsed. -/
def connAfter (steps : List RStep) : Bool := steps.foldl connStep true

/-- The element is not connected at any microtask of the steps, when it is connected before them iff `c`. -/
def NeverConnected : Bool → List RStep → Prop
  | _, [] => True
  | c, .micro :: ss => c = false ∧ NeverConnected c ss
  | c, s :: ss => NeverConnected (connStep c s) ss

/-- The events that the host fires after the hydration, with `h` the hydration has happened. -/
def firedAfter : Bool → List RStep → List (Nat × String)
  | _, [] => []
  | _, .hydrate :: ss => firedAfter true ss
  | true, .fire i t :: ss => (i, t) :: firedAfter true ss
  | h, _ :: ss => firedAfter h ss

/-- The calls of the dispatch of an event on the element. -/
def callsOf (R : RElem V) (stops : V → Bool) (e : Nat × String) : List (Nat × V) :=
  (elemCalls R stops e.2).map (e.1, ·)

/-- The machine follows the steps: whether the element is connected. -/
theorem conn_run (R : RElem V) (stops : V → Bool) : ∀ (ss : List RStep) (st : RSt V),
    (ss.foldl (rStep R stops) st).connected = ss.foldl connStep st.connected
  | [], _ => rfl
  | s :: ss, st => by
    rw [List.foldl_cons, List.foldl_cons, conn_run R stops ss]
    congr 1
    cases s with
    | fire i t => simp only [rStep, connStep]; split <;> (try split) <;> rfl
    | hydrate => simp only [rStep, connStep]; split <;> rfl
    | micro => simp only [rStep, connStep]; split <;> (try split) <;> simp_all
    | disconnect => rfl
    | connect => rfl

theorem disconnected_from (R : RElem V) (stops : V → Bool) : ∀ (ss : List RStep) (st : RSt V),
    NeverConnected st.connected ss →
      (ss.foldl (rStep R stops) st).replays = st.replays ∧
      (ss.foldl (rStep R stops) st).calls = st.calls ++ (firedAfter st.hydrated ss).flatMap (callsOf R stops)
  | [], st, _ => by cases h : st.hydrated <;> simp [firedAfter]
  | s :: ss, st, h => by
    rw [List.foldl_cons]
    cases s with
    | fire i t =>
      have ih := disconnected_from R stops ss (rStep R stops st (.fire i t))
      cases hh : st.hydrated with
      | true =>
        have e : rStep R stops st (.fire i t) = { st with calls := st.calls ++ callsOf R stops (i, t) } := by
          simp [rStep, hh, callsOf]
        rw [e] at ih ⊢
        obtain ⟨i1, i2⟩ := ih h
        refine ⟨i1, ?_⟩
        rw [i2]; simp [firedAfter, hh, List.append_assoc]
      | false =>
        have e : (rStep R stops st (.fire i t)).connected = st.connected ∧ (rStep R stops st (.fire i t)).replays = st.replays ∧
            (rStep R stops st (.fire i t)).calls = st.calls ∧ (rStep R stops st (.fire i t)).hydrated = false := by
          simp only [rStep, hh, Bool.false_eq_true, ite_false]
          split
          · exact ⟨rfl, rfl, rfl, rfl⟩
          · exact ⟨rfl, rfl, rfl, hh⟩
        obtain ⟨i1, i2⟩ := ih (by rw [e.1]; exact h)
        refine ⟨i1.trans e.2.1, ?_⟩
        rw [i2, e.2.2.1, e.2.2.2]; rfl
    | hydrate =>
      have ih := disconnected_from R stops ss (rStep R stops st .hydrate)
      have e : (rStep R stops st .hydrate).connected = st.connected ∧ (rStep R stops st .hydrate).replays = st.replays ∧
          (rStep R stops st .hydrate).calls = st.calls ∧ (rStep R stops st .hydrate).hydrated = true := by
        simp only [rStep]
        split
        · rename_i hh; exact ⟨rfl, rfl, rfl, hh⟩
        · exact ⟨rfl, rfl, rfl, rfl⟩
      obtain ⟨i1, i2⟩ := ih (by rw [e.1]; exact h)
      refine ⟨i1.trans e.2.1, ?_⟩
      rw [i2, e.2.2.1, e.2.2.2]; simp [firedAfter]
    | micro =>
      obtain ⟨h1, h2⟩ := h
      have ih := disconnected_from R stops ss (rStep R stops st .micro)
      have e : (rStep R stops st .micro).connected = st.connected ∧ (rStep R stops st .micro).replays = st.replays ∧
          (rStep R stops st .micro).calls = st.calls ∧ (rStep R stops st .micro).hydrated = st.hydrated := by
        simp only [rStep]
        split
        · exact ⟨rfl, rfl, rfl, rfl⟩
        · simp [h1, RSt.replays]
      obtain ⟨i1, i2⟩ := ih (by rw [e.1]; exact h2)
      refine ⟨i1.trans e.2.1, ?_⟩
      rw [i2, e.2.2.1, e.2.2.2]
      cases st.hydrated <;> rfl
    | disconnect =>
      obtain ⟨i1, i2⟩ := disconnected_from R stops ss (rStep R stops st .disconnect) h
      refine ⟨i1, i2.trans ?_⟩
      show st.calls ++ (firedAfter st.hydrated ss).flatMap _ = _
      cases st.hydrated <;> rfl
    | connect =>
      obtain ⟨i1, i2⟩ := disconnected_from R stops ss (rStep R stops st .connect) h
      refine ⟨i1, i2.trans ?_⟩
      show st.calls ++ (firedAfter st.hydrated ss).flatMap _ = _
      cases st.hydrated <;> rfl

/-- **event.replay.disconnected**, for every run: any events before and after the hydration, any removals and
    insertions of the element, any number of microtasks. If the element is not connected at any time when a
    microtask runs, no recorded event is dispatched again, and the handlers called, in order, are exactly
    those that the events fired after the hydration call. -/
theorem disconnected_run (R : RElem V) (stops : V → Bool) (steps : List RStep) (h : NeverConnected true steps) :
    (rRun R stops steps).replays = [] ∧
      (rRun R stops steps).calls = (firedAfter false steps).flatMap (callsOf R stops) := by
  have := disconnected_from R stops steps (rInit R) h
  simpa [rRun, rInit, RSt.replays] using this

/-! ## The microtask of the replay -/

/-- No microtask runs in the steps. -/
def NoMicro (ss : List RStep) : Prop := .micro ∉ ss

theorem before_micro (R : RElem V) (stops : V → Bool) : ∀ (ss : List RStep) (st : RSt V), NoMicro ss →
    st.hydrated = true →
      (ss.foldl (rStep R stops) st).micro = st.micro ∧ (ss.foldl (rStep R stops) st).handled = st.handled
  | [], _, _, _ => ⟨rfl, rfl⟩
  | s :: ss, st, h, hh => by
    simp only [NoMicro, List.mem_cons, not_or] at h
    rw [List.foldl_cons]
    have e : (rStep R stops st s).micro = st.micro ∧ (rStep R stops st s).handled = st.handled ∧
        (rStep R stops st s).hydrated = true := by
      cases s with
      | fire i t => simp [rStep, hh]
      | hydrate => simp [rStep, hh]
      | micro => exact absurd rfl h.1
      | disconnect => exact ⟨rfl, rfl, hh⟩
      | connect => exact ⟨rfl, rfl, hh⟩
    obtain ⟨i1, i2⟩ := before_micro R stops ss _ h.2 e.2.2
    exact ⟨i1.trans e.1, i2.trans e.2.1⟩

/-- **event.replay.disconnected**, both directions: take any events before the hydration (`pre`), and any
    steps between the hydration and the next microtask (`mid`: the element may be removed and inserted
    again, and events may be fired), and any steps after it. The event dispatched again is the most recent
    recorded one if the element is connected when that microtask runs, and none otherwise, also if the
    element is connected again later. -/
theorem replay_iff (R : RElem V) (stops : V → Bool) (pre mid post : List RStep) (h : NoHydrate pre) (hm : NoMicro mid) :
    (rRun R stops (pre ++ .hydrate :: mid ++ .micro :: post)).replays =
      if connAfter (pre ++ .hydrate :: mid) then (lastRec R pre).toList else [] := by
  -- the state when the microtask runs
  obtain ⟨b1, b2, b3, b4, b5, _⟩ := before_hydration R stops pre h
  have hs : rRun R stops (pre ++ .hydrate :: mid) = mid.foldl (rStep R stops) (rStep R stops (rRun R stops pre) .hydrate) := by
    simp [rRun, List.foldl_append]
  have hq : (rRun R stops (pre ++ .hydrate :: mid)).micro = (lastRec R pre).toList ∧
      (rRun R stops (pre ++ .hydrate :: mid)).handled = [] := by
    rw [hs]
    obtain ⟨m1, m2⟩ := before_micro R stops mid _ hm
      (by simp [rStep, b1] : (rStep R stops (rRun R stops pre) .hydrate).hydrated = true)
    rw [m1, m2]
    simp [rStep, b1, b3, b4, b5]
  have hcon : (rRun R stops (pre ++ .hydrate :: mid)).connected = connAfter (pre ++ .hydrate :: mid) :=
    conn_run R stops _ (rInit R)
  have hhyd : (rRun R stops (pre ++ .hydrate :: mid)).hydrated = true ∧ (rRun R stops (pre ++ .hydrate :: mid)).attrs = [] ∧
      (rRun R stops (pre ++ .hydrate :: mid)).recd = none := by
    rw [hs]
    obtain ⟨a, b, c, _⟩ := after_hydration R stops mid (rStep R stops (rRun R stops pre) .hydrate)
      (by simp [rStep, b1]) (by simp [rStep, b1]) (by simp [rStep, b1])
    exact ⟨a, b, c⟩
  have hrun : rRun R stops (pre ++ .hydrate :: mid ++ .micro :: post) =
      post.foldl (rStep R stops) (rStep R stops (rRun R stops (pre ++ .hydrate :: mid)) .micro) := by
    simp only [rRun, List.foldl_append, List.foldl_cons]
  rw [hrun]
  generalize rRun R stops (pre ++ .hydrate :: mid) = st at hq hcon hhyd ⊢
  obtain ⟨q1, q2⟩ := hq
  obtain ⟨y1, y2, y3⟩ := hhyd
  have hstep : (rStep R stops st .micro).micro = [] ∧ (rStep R stops st .micro).replays =
      (if connAfter (pre ++ .hydrate :: mid) then (lastRec R pre).toList else []) ∧
      (rStep R stops st .micro).hydrated = true ∧ (rStep R stops st .micro).attrs = [] ∧
      (rStep R stops st .micro).recd = none := by
    rw [← hcon]
    cases hl : lastRec R pre with
    | none =>
      rw [hl] at q1
      simp only [Option.toList] at q1
      simp [rStep, q1, q2, RSt.replays, y1, y2, y3]
    | some e =>
      rw [hl] at q1
      simp only [Option.toList] at q1
      cases hc : st.connected <;> simp [rStep, q1, q2, hc, RSt.replays, y1, y2, y3]
  obtain ⟨s1, s2, s3, s4, s5⟩ := hstep
  obtain ⟨_, _, _, o, o1, o2⟩ := after_hydration R stops post _ s3 s4 s5
  rw [s1] at o2
  have : o = [] := by
    have := congrArg List.length o2
    simp only [List.length_append, List.length_map, List.length_nil] at this
    exact List.eq_nil_of_length_eq_zero (by omega)
  rw [← s2]
  simp only [RSt.replays, o1, this, List.append_nil]

end SvelteSSR.Pkg12Events07
