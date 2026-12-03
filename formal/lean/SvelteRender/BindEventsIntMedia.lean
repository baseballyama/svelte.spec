/-
  Annex D.6 (SvelteRender), bindings and events, integrated: read-only bindings and the two-way
  media bindings `bind:volume` and `bind:playbackRate` on a host that queues its events as tasks
  (chapter 11, sec-bind-runtime-read-only, sec-bind-media-read-only, sec-bind-media-two-way).

  The models of `SvelteRender/BindEventsExtBindings.lean` take one step for a change of the element
  and the event that reports it. Here they are separate steps of a machine: the host changes the
  property and queues the events that report the change (HTML queues media events as tasks, HTML
  "queue a media element task"); a later task dispatches the first queued event, and the listener
  of the binding reads the property at that time, not at the time of the change. The program
  assigns the bound value between tasks; the binding effect then runs in the flush that follows the
  assignment (sec-flush). HTML is an external standard: which events the host queues for a change
  is the parameter `HostRO.fires`, and ECMAScript ToNumber and IsStrictlyEqual are the oracles
  `NOracle` and `BOracle` of `SvelteRender/BindEventsExtBindings.lean`, whose laws are hypotheses.

  Theorems (invariants of every reachable state, `QReach`, `NReach`):

  * `ro_quiescent`: a read-only binding whose event table covers the events that the host queues
    for every change of the value assigns, in every state with no queued event, the value of the
    property (bind.readonly.initial, bind.media.event-table, bind.focused,
    bind.dimensions.element-size); `ro_queue_listened` is the invariant behind it;
  * `num_quiescent` (bind.media.volume, bind.media.playback-rate): for `bind:volume` and
    `bind:playbackRate`, in every reachable state with no queued event, ToNumber of the bound value
    is the property or NaN; `num_dispatch_no_write`: an event never makes the binding write the
    property (no echo of the binding's own writes), and the bound value after it is the property at
    dispatch time (`num_dispatch_reads_now`), so an assignment made while an earlier event was
    queued is not lost (`num_no_lost_assignment`);
  * one-step lemmas, which formalize nothing by themselves: `num_dispatch_no_write`,
    `num_dispatch_reads_now`, `q_assigns_only_listened`, and the setups `rate_setup_number`
    (after the setup of `bind:playbackRate`, ToNumber of the bound value is the property) and
    `volume_setup_nullish` (a nullish initial value of `bind:volume` takes the property).

  These models are separate step systems, not on the reactivity machine: an assignment runs the
  binding effect (`nEffect`) in the same step, without a flush. `Covers` is a hypothesis here;
  `SvelteRender/BindEventsIntFocus.lean` discharges it for `bind:focused`.

  See spec/93-annex-d-formal/06-render.md, sec-annex-d-render-bindings-events-int.
-/
import SvelteRender.BindEventsExtBindings

namespace SvelteRender.BindEventsInt

open SvelteRender.BindEvents SvelteRender.BindEventsExt

variable {V : Type}

/-! ## Read-only bindings on a host that queues its events -/

/-- What the host does when the property that a read-only binding reads changes from `p` to `p'`:
    the events it queues, in order (HTML, "queue a media element task"; the `focus` and `blur`
    events of the focus update steps; the notifications of a resize observer). An oracle of the
    external standards (sec-bind-runtime-read-only). -/
structure HostRO (P : Type) where
  fires : P → P → List HEv

/-- The state of a read-only binding on a host that queues events: the property, the bound value,
    the events queued and not yet dispatched, and the values the binding assigned
    (sec-bind-runtime-read-only). -/
structure QSt (P V : Type) where
  prop : P
  bound : V
  queue : List HEv
  sets : List V

/-- A step: the host changes the property (queuing the events of `HostRO.fires`), or a task
    dispatches the first queued event, whose listener, if the binding listens to it, reads the
    property at that time and assigns it (bind.media.event-table). -/
inductive QStep (P : Type) where
  | change (p : P)
  | dispatch

/-- One step of a read-only binding on a host that queues events (sec-bind-runtime-read-only). -/
def qStep {P : Type} (B : ROBind P V) (H : HostRO P) (st : QSt P V) : QStep P → QSt P V
  | .change p => { st with prop := p, queue := st.queue ++ H.fires st.prop p }
  | .dispatch => match st.queue with
    | [] => st
    | e :: q =>
      if B.listens e then { st with queue := q, bound := B.conv st.prop, sets := st.sets ++ [B.conv st.prop] }
      else { st with queue := q }

/-- The setup (bind.readonly.initial): the binding assigns the property when it is set up, if it
    does (`ROBind.initial`). -/
def qSetup {P : Type} (B : ROBind P V) (p0 : P) (v0 : V) : QSt P V :=
  if B.initial then ⟨p0, B.conv p0, [], [B.conv p0]⟩ else ⟨p0, v0, [], []⟩

/-- The reachable states: the setup, then any steps (sec-bind-runtime-read-only). -/
inductive QReach {P : Type} (B : ROBind P V) (H : HostRO P) : QSt P V → Prop
  | setup (p0 : P) (v0 : V) : QReach B H (qSetup B p0 v0)
  | step {st : QSt P V} (s : QStep P) : QReach B H st → QReach B H (qStep B H st s)

/-- The event table covers the host: every change of the value assigned is reported by at least
    one queued event that the binding listens to (sec-bind-runtime-read-only). -/
def Covers {P : Type} (B : ROBind P V) (H : HostRO P) : Prop :=
  ∀ p p', B.conv p ≠ B.conv p' → ∃ e ∈ H.fires p p', B.listens e = true

/-- **The invariant behind `ro_quiescent`**: in every reachable state, the bound value is the
    value of the property, or an event that the binding listens to is queued. -/
theorem ro_queue_listened {P : Type} (B : ROBind P V) (H : HostRO P) (hi : B.initial = true)
    (hc : Covers B H) {st : QSt P V} (h : QReach B H st) :
    st.bound = B.conv st.prop ∨ ∃ e ∈ st.queue, B.listens e = true := by
  induction h with
  | setup p0 v0 => left; simp [qSetup, hi]
  | step s _ ih =>
    rename_i st _
    cases s with
    | change p =>
      simp only [qStep]
      by_cases hv : B.conv st.prop = B.conv p
      · rcases ih with h | ⟨e, he, hl⟩
        · left; rw [h, hv]
        · right; exact ⟨e, List.mem_append_left _ he, hl⟩
      · obtain ⟨e, he, hl⟩ := hc _ _ hv
        right; exact ⟨e, List.mem_append_right _ he, hl⟩
    | dispatch =>
      simp only [qStep]
      cases hq : st.queue with
      | nil => simpa [hq] using ih
      | cons e q =>
        simp only
        split
        · left; rfl
        · rename_i hl
          rcases ih with h | ⟨e', he', hl'⟩
          · left; exact h
          · rw [hq] at he'
            rcases List.mem_cons.mp he' with h' | h'
            · subst h'; simp [hl'] at hl
            · right; exact ⟨e', h', hl'⟩

/-- **Quiescence** (bind.readonly.initial, bind.media.event-table, bind.focused,
    bind.dimensions.element-size): when the event table of a read-only binding that assigns at
    setup covers the events that the host queues for every change of the value, then in every
    reachable state in which no event is queued, the bound value is the value of the property. -/
theorem ro_quiescent {P : Type} (B : ROBind P V) (H : HostRO P) (hi : B.initial = true)
    (hc : Covers B H) {st : QSt P V} (h : QReach B H st) (hq : st.queue = []) :
    st.bound = B.conv st.prop := by
  rcases ro_queue_listened B H hi hc h with h | ⟨e, he, _⟩
  · exact h
  · rw [hq] at he; cases he

/-- **Only listened events assign** (bind.media.event-table, bind.readonly.not-written): every
    step assigns at most once, and only the dispatch of an event the binding listens to; the
    property is never written by the binding. -/
theorem q_assigns_only_listened {P : Type} (B : ROBind P V) (H : HostRO P) (st : QSt P V) :
    (∀ p, (qStep B H st (.change p)).sets = st.sets ∧ (qStep B H st (.change p)).prop = p) ∧
    (∀ e q, st.queue = e :: q → B.listens e = false → (qStep B H st .dispatch).sets = st.sets) ∧
    (qStep B H st .dispatch).prop = st.prop := by
  refine ⟨fun p => ⟨rfl, rfl⟩, fun e q hq hl => ?_, ?_⟩
  · simp [qStep, hq, hl]
  · simp only [qStep]; split
    · rfl
    · split <;> rfl

/-! ## `bind:volume` and `bind:playbackRate` -/

/-- The state of `bind:volume` or `bind:playbackRate` (bind.media.volume,
    bind.media.playback-rate): the bound value, the property, the number of `volumechange` or
    `ratechange` events queued by changes of the property and not yet dispatched, and the values
    the binding wrote to the property. -/
structure NSt (V N : Type) where
  bound : V
  prop : N
  queued : Nat
  writes : List N

/-- The binding effect (bind.media.volume, bind.media.playback-rate): when ToNumber of the bound
    value is not NaN and differs from the property, it writes the property, and the host queues a
    change event (HTML: setting `volume` or `playbackRate` to a different value queues a
    `volumechange` or `ratechange` task). -/
def nEffect {N : Type} (NO : NOracle V N) (st : NSt V N) : NSt V N :=
  match NO.toNum st.bound with
  | some n => if NO.eqN n st.prop then st else { st with prop := n, queued := st.queued + 1, writes := st.writes ++ [n] }
  | none => st

/-- An assignment of the bound value (by the program, or by the binding's own listener), after
    which the binding effect runs in the next flush if the value changed (it is not IsStrictlyEqual
    to the old one, state.equality.strict). -/
def nAssign {N : Type} (O : BOracle V) (NO : NOracle V N) (st : NSt V N) (v : V) : NSt V N :=
  if O.strictEq st.bound v then { st with bound := v } else nEffect NO { st with bound := v }

/-- A step: an assignment by the program; a change of the property by the user or the host (the
    volume slider of the browser, or a script that writes the property), which queues a change event
    when the value differs; or a task that dispatches one queued change event, whose listener assigns
    the property as it is at that time (bind.media.volume, bind.media.playback-rate). -/
inductive NStep (V N : Type) where
  | assign (v : V)
  | user (n : N)
  | dispatch

/-- One step of `bind:volume` or `bind:playbackRate`. -/
def nStep {N : Type} (O : BOracle V) (NO : NOracle V N) (st : NSt V N) : NStep V N → NSt V N
  | .assign v => nAssign O NO st v
  | .user n => if NO.eqN n st.prop then { st with prop := n } else { st with prop := n, queued := st.queued + 1 }
  | .dispatch => if st.queued = 0 then st else nAssign O NO { st with queued := st.queued - 1 } (NO.ofNum st.prop)

/-- The setup of `bind:volume` (bind.media.volume): a nullish bound value is assigned the volume
    property (its listener is called once), then the binding effect runs. -/
def volSetup {N : Type} (O : BOracle V) (NO : NOracle V N) (v : V) (p : N) : NSt V N :=
  nEffect NO ⟨if O.nullish v then NO.ofNum p else v, p, 0, []⟩

/-- The setup of `bind:playbackRate` (bind.media.playback-rate): the first effect writes ToNumber
    of the bound value when it is not NaN and differs; the second one assigns the property, which
    runs the first effect again if the value changed. -/
def rateSetup' {N : Type} (O : BOracle V) (NO : NOracle V N) (v : V) (p : N) : NSt V N :=
  let st := nEffect NO ⟨v, p, 0, []⟩
  nAssign O NO st (NO.ofNum st.prop)

/-- The reachable states of `bind:volume` (`rate = false`) and of `bind:playbackRate`
    (`rate = true`): the setup, then any steps. -/
inductive NReach {N : Type} (O : BOracle V) (NO : NOracle V N) (rate : Bool) : NSt V N → Prop
  | setup (v : V) (p : N) : NReach O NO rate (if rate then rateSetup' O NO v p else volSetup O NO v p)
  | step {st : NSt V N} (s : NStep V N) : NReach O NO rate st → NReach O NO rate (nStep O NO st s)

/-- The laws of ECMAScript Numbers that the theorems use (hypotheses, not axioms): ToNumber of a
    Number is that Number, IsStrictlyEqual of Numbers that are not NaN is an equivalence, and an
    assignment of a value IsStrictlyEqual to the bound value does not change ToNumber of it. -/
structure NLaws {N : Type} (O : BOracle V) (NO : NOracle V N) : Prop where
  toNum_ofNum : ∀ n, NO.toNum (NO.ofNum n) = some n
  eqN_refl : ∀ n, NO.eqN n n = true
  eqN_symm : ∀ a b, NO.eqN a b = NO.eqN b a
  eqN_trans : ∀ a b c, NO.eqN a b = true → NO.eqN b c = true → NO.eqN a c = true
  strictEq_toNum : ∀ a b, O.strictEq a b = true → NO.toNum a = NO.toNum b

/-- The agreement of a state: ToNumber of the bound value is NaN or IsStrictlyEqual to the
    property. -/
def NAgree {N : Type} (NO : NOracle V N) (st : NSt V N) : Prop :=
  NO.toNum st.bound = none ∨ ∃ n, NO.toNum st.bound = some n ∧ NO.eqN n st.prop = true

theorem nEffect_agree {N : Type} (O : BOracle V) (NO : NOracle V N) (L : NLaws O NO) (st : NSt V N) :
    NAgree NO (nEffect NO st) := by
  unfold nEffect NAgree
  cases h : NO.toNum st.bound with
  | none => left; simpa using h
  | some n =>
    simp only
    split
    · rename_i he; right; exact ⟨n, h, he⟩
    · right; exact ⟨n, by simpa using h, L.eqN_refl n⟩

theorem nEffect_queued {N : Type} (NO : NOracle V N) (st : NSt V N) :
    st.queued ≤ (nEffect NO st).queued := by
  unfold nEffect; split
  · split
    · exact Nat.le_refl _
    · simp
  · exact Nat.le_refl _

theorem nAssign_agree {N : Type} (O : BOracle V) (NO : NOracle V N) (L : NLaws O NO) (st : NSt V N)
    (v : V) (h : NAgree NO st) : NAgree NO (nAssign O NO st v) := by
  unfold nAssign
  split
  · rename_i hs
    have := L.strictEq_toNum _ _ hs
    unfold NAgree at h ⊢
    simp only
    rw [← this]; exact h
  · exact nEffect_agree O NO L _

/-- An assignment of the property itself agrees, whatever the state (the listener of a change
    event, bind.media.volume, bind.media.playback-rate). -/
theorem nAssign_ofNum_agree {N : Type} (O : BOracle V) (NO : NOracle V N) (L : NLaws O NO)
    (st : NSt V N) : NAgree NO (nAssign O NO st (NO.ofNum st.prop)) := by
  unfold nAssign
  split
  · right; exact ⟨st.prop, L.toNum_ofNum _, L.eqN_refl _⟩
  · exact nEffect_agree O NO L _

/-- The invariant of the two-way media bindings: the bound value agrees with the property, or a
    change event is queued. -/
def NInv {N : Type} (NO : NOracle V N) (st : NSt V N) : Prop := NAgree NO st ∨ 0 < st.queued

theorem nAssign_inv {N : Type} (O : BOracle V) (NO : NOracle V N) (st : NSt V N)
    (v : V) (hq : 0 < st.queued) : 0 < (nAssign O NO st v).queued := by
  unfold nAssign; split
  · exact hq
  · exact Nat.lt_of_lt_of_le hq (nEffect_queued NO { st with bound := v })

/-- **The invariant of the two-way media bindings holds in every reachable state.** -/
theorem num_inv {N : Type} (O : BOracle V) (NO : NOracle V N) (L : NLaws O NO) (rate : Bool)
    {st : NSt V N} (h : NReach O NO rate st) : NInv NO st := by
  induction h with
  | setup v p =>
    left
    cases rate with
    | true =>
      simp only [ite_true, rateSetup']
      exact nAssign_agree O NO L _ _ (nEffect_agree O NO L _)
    | false => show NAgree NO (volSetup O NO v p); exact nEffect_agree O NO L _
  | step s _ ih =>
    rename_i st _
    cases s with
    | assign v =>
      simp only [nStep]
      by_cases hq : 0 < st.queued
      · right; exact nAssign_inv O NO st v hq
      · rcases ih with h | h
        · left; exact nAssign_agree O NO L st v h
        · exact absurd h hq
    | user n =>
      simp only [nStep]
      split
      · rename_i he
        rcases ih with h | h
        · left
          rcases h with h | ⟨m, hm, hmp⟩
          · left; exact h
          · right; exact ⟨m, hm, L.eqN_trans _ _ _ hmp (by rw [L.eqN_symm]; exact he)⟩
        · right; exact h
      · right; simp
    | dispatch =>
      simp only [nStep]
      split
      · exact ih
      · left; exact nAssign_ofNum_agree O NO L _

/-- **Quiescence of `bind:volume` and `bind:playbackRate`** (bind.media.volume,
    bind.media.playback-rate): in every reachable state in which no change event is queued, ToNumber
    of the bound value is NaN or IsStrictlyEqual to the property: the binding effect wrote every
    bound value that is a number, and every change of the property by the user was assigned. -/
theorem num_quiescent {N : Type} (O : BOracle V) (NO : NOracle V N) (L : NLaws O NO) (rate : Bool)
    {st : NSt V N} (h : NReach O NO rate st) (hq : st.queued = 0) : NAgree NO st := by
  rcases num_inv O NO L rate h with h | h
  · exact h
  · omega

/-- **No echo** (bind.media.volume, bind.media.playback-rate): the listener of a change event
    never makes the binding write the property, whatever the state: the value it assigns is the
    property, whose ToNumber is the property. -/
theorem num_dispatch_no_write {N : Type} (O : BOracle V) (NO : NOracle V N) (L : NLaws O NO)
    (st : NSt V N) : (nStep O NO st .dispatch).writes = st.writes ∧
      (nStep O NO st .dispatch).prop = st.prop := by
  simp only [nStep]
  split
  · exact ⟨rfl, rfl⟩
  · unfold nAssign
    split
    · exact ⟨rfl, rfl⟩
    · simp [nEffect, L.toNum_ofNum, L.eqN_refl]

/-- **The listener reads the property when the event is dispatched** (bind.media.volume,
    bind.media.playback-rate): a change event assigns the property as it is at dispatch time,
    which may be a later value than the one whose change queued the event. -/
theorem num_dispatch_reads_now {N : Type} (O : BOracle V) (NO : NOracle V N) (L : NLaws O NO)
    (st : NSt V N) (hq : 0 < st.queued) :
    NO.toNum (nStep O NO st .dispatch).bound = some st.prop ∧
      (nStep O NO st .dispatch).queued = st.queued - 1 := by
  simp only [nStep, show st.queued ≠ 0 by omega, ite_false]
  unfold nAssign
  split
  · exact ⟨L.toNum_ofNum _, rfl⟩
  · simp [nEffect, L.toNum_ofNum, L.eqN_refl]

/-- An assignment of the property itself leaves the bound value equal to the Number of the
    property and the property unchanged (the listener of a change event). -/
theorem nAssign_ofNum_bound {N : Type} (O : BOracle V) (NO : NOracle V N) (L : NLaws O NO)
    (st : NSt V N) : (nAssign O NO st (NO.ofNum st.prop)).bound = NO.ofNum st.prop ∧
      (nAssign O NO st (NO.ofNum st.prop)).prop = st.prop := by
  unfold nAssign
  split
  · exact ⟨rfl, rfl⟩
  · simp [nEffect, L.toNum_ofNum, L.eqN_refl]

/-- The state after an assignment of a number `n` that changed the bound value: the property and
    ToNumber of the bound value are IsStrictlyEqual to `n`. -/
def Holds {N : Type} (NO : NOracle V N) (n : N) (st : NSt V N) : Prop :=
  NO.eqN st.prop n = true ∧ ∃ m, NO.toNum st.bound = some m ∧ NO.eqN m n = true

theorem dispatch_holds {N : Type} (O : BOracle V) (NO : NOracle V N) (L : NLaws O NO) (n : N)
    (st : NSt V N) (h : Holds NO n st) : Holds NO n (nStep O NO st .dispatch) := by
  simp only [nStep]
  split
  · exact h
  · obtain ⟨hb, hp⟩ := nAssign_ofNum_bound O NO L { st with queued := st.queued - 1 }
    refine ⟨by rw [hp]; exact h.1, st.prop, ?_, h.1⟩
    rw [hb]; exact L.toNum_ofNum _

/-- **No lost assignment** (bind.media.volume, bind.media.playback-rate): an assignment that
    changes the bound value to a value whose ToNumber is the Number `n` is written to the property
    (or the property already is `n`), and the change events dispatched afterwards, including those
    that earlier writes or changes by the user queued, keep it: the property and ToNumber of the
    bound value stay IsStrictlyEqual to `n`. -/
theorem num_no_lost_assignment {N : Type} (O : BOracle V) (NO : NOracle V N) (L : NLaws O NO)
    (st : NSt V N) (v : V) (n : N) (hv : NO.toNum v = some n) (hc : O.strictEq st.bound v = false)
    (k : Nat) :
    Holds NO n ((List.replicate k NStep.dispatch).foldl (nStep O NO) (nStep O NO st (.assign v))) := by
  have h0 : Holds NO n (nStep O NO st (.assign v)) := by
    simp only [nStep, nAssign, hc, Bool.false_eq_true, ite_false, nEffect, hv]
    split
    · rename_i he; exact ⟨by rw [L.eqN_symm]; exact he, n, hv, L.eqN_refl n⟩
    · exact ⟨L.eqN_refl n, n, hv, L.eqN_refl n⟩
  generalize nStep O NO st (.assign v) = s0 at h0
  induction k generalizing s0 with
  | zero => exact h0
  | succ k ih =>
    simp only [List.replicate_succ, List.foldl_cons]
    exact ih _ (dispatch_holds O NO L n s0 h0)

/-- **`bind:playbackRate` at setup** (bind.media.playback-rate): whatever the initial bound value
    (also one whose ToNumber is NaN, such as undefined), after the setup ToNumber of the bound value
    is the playback rate of the element. -/
theorem rate_setup_number {N : Type} (O : BOracle V) (NO : NOracle V N) (L : NLaws O NO) (v : V) (p : N) :
    NO.toNum (rateSetup' O NO v p).bound = some (rateSetup' O NO v p).prop := by
  obtain ⟨hb, hp⟩ := nAssign_ofNum_bound O NO L (nEffect NO ⟨v, p, 0, []⟩)
  simp only [rateSetup']
  rw [hb, hp]; exact L.toNum_ofNum _

/-- **`bind:volume` at setup** (bind.media.volume): a nullish initial bound value takes the volume
    of the element, and the binding writes nothing. -/
theorem volume_setup_nullish {N : Type} (O : BOracle V) (NO : NOracle V N) (L : NLaws O NO) (v : V)
    (p : N) (hn : O.nullish v = true) :
    NO.toNum (volSetup O NO v p).bound = some p ∧ (volSetup O NO v p).prop = p ∧
      (volSetup O NO v p).writes = [] := by
  simp [volSetup, hn, nEffect, L.toNum_ofNum, L.eqN_refl]

end SvelteRender.BindEventsInt
