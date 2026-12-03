/-
  Annex D.6 (SvelteRender), bindings and events, integrated: `bind:scrollX` and `bind:scrollY` of
  `svelte:window` on a model of the event loop with time, timers and queued `scroll` events
  (chapter 16, sec-svelte-window-bindings).

  `SvelteRender/BindEventsExtBindings.lean` (`scrollStep`) takes one step for a `scroll` event
  and the change of position that causes it, and keeps "the window is considered scrolling" as a
  deadline. Here the parts are separate steps of a machine, as the binding is built
  (sec-svelte-window-bindings, steps 4 to 7): the listener of `scroll` events marks the window as
  scrolling and starts a timer that clears the mark after the busy period (the reference: 100 ms);
  the binding effect, which runs in the flush after an assignment that changed the bound value,
  scrolls the window when the value is a number and the window is not marked, marks it and starts
  the timer; the initial read is the listener run by an effect after the mount. The host is a
  parameter of the machine only through its steps: a position change (by the user or by a scroll
  of the binding) queues a `scroll` event, which a later task dispatches and whose listener reads
  the position at that time; timers run when time reaches their deadline. Where `scrollTo` leaves
  the window is the host's (CSSOM View clamps the target to the scrollable range): the parameter
  `cl`, an oracle of that external standard. ECMAScript equality of positions is decidable
  equality of a type `N`.

  Theorems: `sInv_reach`, `scroll_quiet_write` and `scroll_bounded` are invariants of every
  reachable state (`SReach`); `scroll_nullish`, `scroll_setup_none`, `scroll_listener_no_scroll`
  and `scroll_event_reads_now` are one-step lemmas. The machine is a separate step system, not on
  the reactivity machine: an assignment runs the binding effect in the same step.

  * `scroll_quiet_write` (svelte-window.bind.scroll-write): for every busy period of at most 500
    ms, an assignment that changes the bound value to a number at least 500 ms after the last
    `scroll` event, the initial read and the last scroll of the binding calls `scrollTo` with it
    (the position the window takes is the host's, `cl`);
  * `scroll_nullish` and `scroll_setup_none` (svelte-window.bind.scroll-write,
    svelte-window.bind.scroll-initial): no scroll for an undefined or null value, none at setup;
  * `scroll_listener_no_scroll` (no feedback loop): a `scroll` event, including one caused by a
    scroll of the binding, never makes the binding scroll; so the number of scrolls of the binding
    is at most the number of assignments that changed the bound value (`scroll_bounded`);
  * `scroll_event_reads_now` (svelte-window.bind.scroll-event): a `scroll` event assigns the
    position at the time it is dispatched.

  See spec/93-annex-d-formal/06-render.md, sec-annex-d-render-bindings-events-int.
-/
import SvelteRender.BindEventsExtBindings

namespace SvelteRender.BindEventsInt

/-- The state of a scroll binding of `svelte:window` (sec-svelte-window-bindings): the bound value
    (`none` for undefined and null), the position of the window on the axis, whether the binding
    considers the window to be scrolling, the deadline of its timer, the current time, the time of
    the last activity (initial read, `scroll` event or scroll of the binding), the `scroll` events
    queued by the host, the positions the binding scrolled to, and the number of assignments that
    changed the bound value. -/
structure SSt (N : Type) where
  bound : Option N
  pos : N
  scrolling : Bool
  timer : Option Nat
  now : Nat
  lastAct : Nat
  queued : Nat
  scrolls : List N
  changes : Nat

/-- A step (sec-svelte-window-bindings): time advances to `t` and the timer runs if its deadline
    is reached (it clears the mark); the user scrolls the window to `p`, which queues a `scroll`
    event; a task dispatches a queued `scroll` event; the program assigns the bound value (followed
    by the flush in which the binding effect runs). -/
inductive SStep (N : Type) where
  | advance (t : Nat)
  | user (p : N)
  | dispatch
  | assign (v : Option N)

variable {N : Type} [DecidableEq N]

/-- The listener of `scroll` events (step 5 of the binding of sec-svelte-window-bindings, the
    reference `target_handler`): the window is marked as scrolling, the timer is restarted, and the
    position is assigned; the binding effect that this assignment runs again sees the mark and does
    not scroll. -/
def sListener (busy : Nat) (st : SSt N) : SSt N :=
  { st with scrolling := true, timer := some (st.now + busy), lastAct := st.now, bound := some st.pos }

/-- The binding effect after an assignment that changed the bound value (step 7): it calls
    `scrollTo` with a number when the window is not marked (recorded in `scrolls`), marks it and
    starts the timer; the window moves to the position `cl n` that the host gives the target `n`
    (CSSOM View, `scrollTo` clamps to the scrollable range), and the host queues a `scroll` event
    when the position changes. -/
def sEffect (busy : Nat) (cl : N → N) (st : SSt N) : SSt N :=
  match st.bound with
  | some n =>
    if st.scrolling then st else
    { st with pos := cl n, scrolling := true, timer := some (st.now + busy), lastAct := st.now,
              scrolls := st.scrolls ++ [n], queued := if cl n = st.pos then st.queued else st.queued + 1 }
  | none => st

/-- One step of a scroll binding (sec-svelte-window-bindings). -/
def sStep (busy : Nat) (cl : N → N) (st : SSt N) : SStep N → SSt N
  | .advance t =>
    let st1 := { st with now := max t st.now }
    match st1.timer with
    | some d => if d ≤ st1.now then { st1 with scrolling := false, timer := none } else st1
    | none => st1
  | .user p => if p = st.pos then st else { st with pos := p, queued := st.queued + 1 }
  | .dispatch => if st.queued = 0 then st else sListener busy { st with queued := st.queued - 1 }
  | .assign v => if v = st.bound then st else sEffect busy cl { st with bound := v, changes := st.changes + 1 }

/-- The setup at time `t0` with the position `p` (svelte-window.bind.scroll-initial): the first
    run of the binding effect does not scroll; then the effect that runs the listener once reads the
    position. -/
def sSetup (busy : Nat) (p : N) (v : Option N) (t0 : Nat) : SSt N :=
  sListener busy ⟨v, p, false, none, t0, t0, 0, [], 0⟩

/-- The reachable states: the setup, then any steps. -/
inductive SReach (busy : Nat) (cl : N → N) : SSt N → Prop
  | setup (p : N) (v : Option N) (t0 : Nat) : SReach busy cl (sSetup busy p v t0)
  | step {st : SSt N} (s : SStep N) : SReach busy cl st → SReach busy cl (sStep busy cl st s)

/-- The invariant of the timer: the window is marked exactly while the timer is pending, its
    deadline is the last activity plus the busy period, and it is after the current time. -/
def SInv (busy : Nat) (st : SSt N) : Prop :=
  (st.scrolling = true ↔ st.timer.isSome) ∧ (∀ d, st.timer = some d → d = st.lastAct + busy ∧ st.now < d) ∧
    st.lastAct ≤ st.now

theorem sInv_reach (busy : Nat) (cl : N → N) (hb : 0 < busy) {st : SSt N} (h : SReach busy cl st) :
    SInv busy st := by
  induction h with
  | setup p v t0 =>
    simp only [SInv, sSetup, sListener]
    refine ⟨by simp, fun d hd => ?_, Nat.le_refl _⟩
    simp at hd ⊢; omega
  | step s _ ih =>
    rename_i st _
    obtain ⟨i1, i2, i3⟩ := ih
    cases s with
    | advance t =>
      simp only [sStep]
      have hle : st.lastAct ≤ max t st.now := Nat.le_trans i3 (Nat.le_max_right _ _)
      cases ht : st.timer with
      | none =>
        simp only
        exact ⟨by simp [i1, ht], fun d hd => by simp at hd, hle⟩
      | some d =>
        simp only
        have := i2 d ht
        split
        · exact ⟨by simp, fun d' hd' => by simp at hd', hle⟩
        · rename_i hlt
          refine ⟨by simp [i1, ht], fun d' hd' => ?_, hle⟩
          simp at hd'; subst hd'; exact ⟨this.1, by simp only at hlt ⊢; omega⟩
    | user p =>
      simp only [sStep]; split
      · exact ⟨i1, i2, i3⟩
      · exact ⟨i1, i2, i3⟩
    | dispatch =>
      simp only [sStep]; split
      · exact ⟨i1, i2, i3⟩
      · simp only [SInv, sListener]
        refine ⟨by simp, fun d hd => ?_, Nat.le_refl _⟩
        simp at hd ⊢; omega
    | assign v =>
      simp only [sStep]; split
      · exact ⟨i1, i2, i3⟩
      · simp only [sEffect]
        split
        · split
          · exact ⟨i1, i2, i3⟩
          · refine ⟨by simp, fun d hd => ?_, Nat.le_refl _⟩
            simp at hd ⊢; omega
        · exact ⟨i1, i2, i3⟩

/-- **A change after a quiet period scrolls** (svelte-window.bind.scroll-write): for a busy period
    of at most 500 ms, in every reachable state, an assignment that changes the bound value to a
    number at a time at least 500 ms after the last activity (the initial read, the last `scroll`
    event and the last scroll of the binding) calls `scrollTo` with it, which is what the
    requirement asks; the window then is where the host puts it (`cl n`). -/
theorem scroll_quiet_write (busy : Nat) (cl : N → N) (hb : 0 < busy) (hb5 : busy ≤ 500) {st : SSt N}
    (h : SReach busy cl st) (n : N) (hn : some n ≠ st.bound) (hq : st.lastAct + 500 ≤ st.now) :
    (sStep busy cl st (.assign (some n))).scrolls = st.scrolls ++ [n] ∧
      (sStep busy cl st (.assign (some n))).pos = cl n := by
  obtain ⟨i1, i2, _⟩ := sInv_reach busy cl hb h
  have ht : st.timer = none := by
    cases hd : st.timer with
    | none => rfl
    | some d => have := i2 d hd; omega
  have hs : st.scrolling = false := by
    cases hc : st.scrolling
    · rfl
    · have := i1.mp hc; rw [ht] at this; simp at this
  simp [sStep, hn, sEffect, hs]

/-- **No scroll for a nullish value** (svelte-window.bind.scroll-write): an assignment of undefined
    or null never scrolls. -/
theorem scroll_nullish (busy : Nat) (cl : N → N) (st : SSt N) :
    (sStep busy cl st (.assign none)).scrolls = st.scrolls ∧
      (sStep busy cl st (.assign none)).pos = st.pos := by
  simp only [sStep]; split
  · exact ⟨rfl, rfl⟩
  · simp [sEffect]

omit [DecidableEq N] in
/-- **No scroll at setup** (svelte-window.bind.scroll-initial): the setup assigns the position and
    does not scroll. -/
theorem scroll_setup_none (busy : Nat) (p : N) (v : Option N) (t0 : Nat) :
    (sSetup busy p v t0).scrolls = [] ∧ (sSetup busy p v t0).bound = some p ∧ (sSetup busy p v t0).pos = p := by
  simp [sSetup, sListener]

/-- **A `scroll` event never makes the binding scroll** (no feedback loop,
    svelte-window.bind.scroll-event): the dispatch of a `scroll` event, also one that a scroll of the
    binding caused, does not scroll the window and does not change its position. -/
theorem scroll_listener_no_scroll (busy : Nat) (cl : N → N) (st : SSt N) :
    (sStep busy cl st .dispatch).scrolls = st.scrolls ∧ (sStep busy cl st .dispatch).pos = st.pos := by
  simp only [sStep]; split
  · exact ⟨rfl, rfl⟩
  · simp [sListener]

/-- **The listener reads the position when the event is dispatched**
    (svelte-window.bind.scroll-event): a queued `scroll` event assigns the position at dispatch time. -/
theorem scroll_event_reads_now (busy : Nat) (cl : N → N) (st : SSt N) (hq : 0 < st.queued) :
    (sStep busy cl st .dispatch).bound = some st.pos := by
  simp [sStep, show st.queued ≠ 0 by omega, sListener]

/-- **The binding scrolls only for assignments** (no feedback loop): in every reachable state, the
    number of scrolls of the binding is at most the number of assignments that changed the bound
    value; no sequence of `scroll` events, timers and changes of position by the user makes it
    scroll. -/
theorem scroll_bounded (busy : Nat) (cl : N → N) {st : SSt N} (h : SReach busy cl st) :
    st.scrolls.length ≤ st.changes := by
  induction h with
  | setup p v t0 => simp [sSetup, sListener]
  | step s _ ih =>
    rename_i st _
    cases s with
    | advance t =>
      simp only [sStep]
      cases st.timer with
      | none => exact ih
      | some d => simp only; split <;> exact ih
    | user p => simp only [sStep]; split <;> exact ih
    | dispatch => simp only [sStep]; split
                  · exact ih
                  · simp only [sListener]; exact ih
    | assign v =>
      simp only [sStep]; split
      · exact ih
      · simp only [sEffect]
        split
        · split
          · simp only; omega
          · simp only [List.length_append, List.length_singleton]; omega
        · simp only; omega

end SvelteRender.BindEventsInt
