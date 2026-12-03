/-
  Annex D.6 (SvelteRender), bindings and events, integrated: `bind:focused` of any number of
  elements on a model of the focus of a document (chapter 11, sec-bind-focused, bind.focused).

  `SvelteRender/BindEventsIntMedia.lean` proves `ro_quiescent` for every host whose changes fire an
  event of the binding's table (`Covers`), but discharges `Covers` for no host. Here the host is a
  model of the focus of one document, after the HTML focusing steps, unfocusing steps and focus
  update steps (an external standard; [HTML, focus update steps](https://html.spec.whatwg.org/multipage/interaction.html#focus-update-steps)):

  * `focus()` of an element that is not the focused area: the focused element, if any, stops being
    the active element and receives a `blur` event; then the element becomes the active element and
    receives a `focus` event. Focusing the focused area does nothing;
  * `blur()` of the focused element: it stops being the active element and receives `blur`;
  * a script dispatches a `focus` or `blur` event on an element (`dispatchEvent`): no change of
    the active element.

  The events are fired synchronously, so each step of this machine changes the property of the
  `QSt` model of each element whose property changes and dispatches the events that the change
  fires before the step ends. Every element carries the binding `roByName "focused"` with the event
  table `roEvents "focused"` of `SvelteRender/BindEventsExtBindings.lean`: the property is whether
  the element is the active element (bind.focused).

  Theorems:

  * `focus_covers` (bind.focused): the event table of `bind:focused` covers this host, so
    `ro_quiescent` holds for it (`QSt` with script-dispatched events, `qs_quiescent`);
  * `focused_agrees` (bind.focused, bind.readonly.initial): in every reachable state of the
    document, the value bound by the `bind:focused` of every element is whether it is the active
    element, after any sequence of `focus()`, `blur()` and dispatched `focus` and `blur` events.

  See spec/93-annex-d-formal/06-render.md, sec-annex-d-render-bindings-events-int.
-/
import SvelteRender.BindEventsIntMedia

namespace SvelteRender.BindEventsInt

open SvelteRender.BindEvents SvelteRender.BindEventsExt

variable {V : Type}

/-! ## Read-only bindings with events dispatched by a script -/

/-- A step of a read-only binding on a host that queues events (`QStep`), or the synchronous
    dispatch by a script of an event `e` (`dispatchEvent`) without a change of the property; the
    binding's listener, if it listens to `e`, reads the property and assigns it
    (sec-bind-runtime-read-only, bind.readonly.initial). -/
inductive QStepS (P : Type) where
  | host (s : QStep P)
  | synth (e : HEv)

/-- One step (sec-bind-runtime-read-only). -/
def qStepS {P : Type} (B : ROBind P V) (H : HostRO P) (st : QSt P V) : QStepS P → QSt P V
  | .host s => qStep B H st s
  | .synth e =>
    if B.listens e then { st with bound := B.conv st.prop, sets := st.sets ++ [B.conv st.prop] } else st

/-- The reachable states: the setup, then any steps (sec-bind-runtime-read-only). -/
inductive QReachS {P : Type} (B : ROBind P V) (H : HostRO P) : QSt P V → Prop
  | setup (p0 : P) (v0 : V) : QReachS B H (qSetup B p0 v0)
  | step {st : QSt P V} (s : QStepS P) : QReachS B H st → QReachS B H (qStepS B H st s)

/-- The invariant of `ro_queue_listened`: the bound value is the converted property, or an event
    that the binding listens to is queued. -/
def QInv {P : Type} (B : ROBind P V) (st : QSt P V) : Prop :=
  st.bound = B.conv st.prop ∨ ∃ e ∈ st.queue, B.listens e = true

theorem qInv_step {P : Type} (B : ROBind P V) (H : HostRO P) (hc : Covers B H) (st : QSt P V)
    (ih : QInv B st) (s : QStepS P) : QInv B (qStepS B H st s) := by
  cases s with
  | synth e =>
    simp only [qStepS]
    split
    · left; rfl
    · exact ih
  | host s =>
    simp only [qStepS]
    cases s with
    | change p =>
      simp only [qStep]
      by_cases hv : B.conv st.prop = B.conv p
      · rcases ih with h | ⟨e, he, hl⟩
        · left; show st.bound = B.conv p; rw [h, hv]
        · right; exact ⟨e, List.mem_append_left _ he, hl⟩
      · obtain ⟨e, he, hl⟩ := hc _ _ hv
        right; exact ⟨e, List.mem_append_right _ he, hl⟩
    | dispatch =>
      simp only [qStep]
      cases hq : st.queue with
      | nil => simpa [QInv, hq] using ih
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

/-- **The invariant holds in every reachable state**, with events dispatched by scripts
    (bind.readonly.initial, bind.media.event-table). -/
theorem qs_queue_listened {P : Type} (B : ROBind P V) (H : HostRO P) (hi : B.initial = true)
    (hc : Covers B H) {st : QSt P V} (h : QReachS B H st) : QInv B st := by
  induction h with
  | setup p0 v0 => left; simp [qSetup, hi]
  | step s _ ih => exact qInv_step B H hc _ ih s

/-- **Quiescence with events dispatched by scripts** (bind.readonly.initial,
    bind.media.event-table): when the event table covers the host, in every reachable state with no
    queued event, the bound value is the converted property. -/
theorem qs_quiescent {P : Type} (B : ROBind P V) (H : HostRO P) (hi : B.initial = true)
    (hc : Covers B H) {st : QSt P V} (h : QReachS B H st) (hq : st.queue = []) :
    st.bound = B.conv st.prop := by
  rcases qs_queue_listened B H hi hc h with h | ⟨e, he, _⟩
  · exact h
  · rw [hq] at he; cases he

/-- The dispatch of `n` queued events, one task each (sec-bind-runtime-read-only). -/
def qDrain {P : Type} (B : ROBind P V) (H : HostRO P) : Nat → QSt P V → QSt P V
  | 0, st => st
  | n + 1, st => qDrain B H n (qStep B H st .dispatch)

theorem qStep_dispatch_queue {P : Type} (B : ROBind P V) (H : HostRO P) (st : QSt P V) :
    (qStep B H st .dispatch).queue = st.queue.tail ∧ (qStep B H st .dispatch).prop = st.prop := by
  simp only [qStep]
  cases hq : st.queue with
  | nil => simp [hq]
  | cons e q => simp only [List.tail_cons]; split <;> exact ⟨rfl, rfl⟩

theorem qDrain_spec {P : Type} (B : ROBind P V) (H : HostRO P) :
    ∀ (n : Nat) (st : QSt P V), QReachS B H st → st.queue.length ≤ n →
      QReachS B H (qDrain B H n st) ∧ (qDrain B H n st).queue = [] ∧ (qDrain B H n st).prop = st.prop
  | 0, st, h, hl => by
    exact ⟨h, List.eq_nil_of_length_eq_zero (show st.queue.length = 0 by omega), rfl⟩
  | n + 1, st, h, hl => by
    simp only [qDrain]
    obtain ⟨hq, hp⟩ := qStep_dispatch_queue B H st
    have h' : QReachS B H (qStep B H st .dispatch) := .step (.host .dispatch) h
    obtain ⟨r1, r2, r3⟩ := qDrain_spec B H n _ h' (by rw [hq, List.length_tail]; omega)
    exact ⟨r1, r2, by rw [r3, hp]⟩

/-! ## The focus of a document -/

/-- The host of `bind:focused` (HTML focus update steps): when an element stops being the active
    element it receives `blur`, when it becomes the active element it receives `focus`; nothing
    otherwise. -/
def focusHost : HostRO Bool where
  fires p p' := if p = p' then [] else if p' then [⟨"focus", false⟩] else [⟨"blur", false⟩]

/-- The binding `bind:focused` (bind.focused): it reads whether the element is the active element,
    when it is set up and after each `focus` and `blur` event (`roEvents "focused"`). -/
def focusedB : ROBind Bool Bool := roByName "focused"

/-- **The event table of `bind:focused` covers the focus of a document** (bind.focused): every
    change of whether an element is the active element fires an event of its table. -/
theorem focus_covers : Covers focusedB focusHost := by
  intro p p' hne
  cases p <;> cases p' <;> simp_all [focusHost, focusedB, roByName, roEvents]

/-- The state of a document with elements `0, 1, …` that carry `bind:focused`: the active element
    among them, if any, and the state of the binding of each element (sec-bind-focused). -/
structure FSt where
  active : Option Nat
  ins : Nat → QSt Bool Bool

/-- A step (HTML focusing, unfocusing and focus update steps): `focus()` of element `i`, `blur()`
    of the active element, or a script that dispatches an event of type `t` on element `i`. -/
inductive FStep where
  | focus (i : Nat)
  | blur
  | synth (i : Nat) (t : String)

/-- Element `i` stops or starts being the active element: the change of its property and the
    dispatch of the events that it fires, synchronously (HTML focus update steps). -/
def fSet (ins : Nat → QSt Bool Bool) (i : Nat) (p : Bool) : Nat → QSt Bool Bool := fun k =>
  if k = i then
    let st := qStep focusedB focusHost (ins k) (.change p)
    qDrain focusedB focusHost st.queue.length st
  else ins k

/-- The active element loses the focus: it receives `blur` (HTML unfocusing steps). -/
def fBlur (st : FSt) : FSt :=
  match st.active with
  | some j => ⟨none, fSet st.ins j false⟩
  | none => st

/-- One step of the document (HTML focusing steps: focusing the focused area does nothing; otherwise
    the old focused element receives `blur` before the new one receives `focus`). -/
def fStep (st : FSt) : FStep → FSt
  | .focus i =>
    if st.active = some i then st else
    let st1 := fBlur st
    ⟨some i, fSet st1.ins i true⟩
  | .blur => fBlur st
  | .synth i t => ⟨st.active, fun k => if k = i then qStepS focusedB focusHost (st.ins k) (.synth ⟨t, false⟩) else st.ins k⟩

/-- The initial state: no element is active, and every binding is set up (bind.readonly.initial). -/
def fInit : FSt := ⟨none, fun _ => qSetup focusedB false false⟩

/-- The reachable states of the document. -/
inductive FReach : FSt → Prop
  | init : FReach fInit
  | step {st : FSt} (s : FStep) : FReach st → FReach (fStep st s)

/-- The invariant of the document: the binding of each element is in a reachable state with no
    queued event, and its property is whether the element is the active element. -/
def FInv (st : FSt) : Prop :=
  ∀ k, QReachS focusedB focusHost (st.ins k) ∧ (st.ins k).queue = [] ∧
    (st.ins k).prop = decide (st.active = some k)

theorem fSet_spec (st : FSt) (hi : FInv st) (i : Nat) (p : Bool) :
    QReachS focusedB focusHost (fSet st.ins i p i) ∧ (fSet st.ins i p i).queue = [] ∧
      (fSet st.ins i p i).prop = p := by
  obtain ⟨h1, _, _⟩ := hi i
  have hc : QReachS focusedB focusHost (qStep focusedB focusHost (st.ins i) (.change p)) :=
    .step (.host (.change p)) h1
  obtain ⟨r1, r2, r3⟩ := qDrain_spec focusedB focusHost _ _ hc (Nat.le_refl _)
  simp only [fSet, ite_true]
  exact ⟨r1, r2, by rw [r3]; rfl⟩

theorem fBlur_inv (st : FSt) (hi : FInv st) : FInv (fBlur st) := by
  unfold fBlur
  cases ha : st.active with
  | none => simpa [FInv, ha] using hi
  | some j =>
    intro k
    by_cases hk : k = j
    · subst hk
      obtain ⟨r1, r2, r3⟩ := fSet_spec st hi k false
      exact ⟨r1, r2, by simp [r3]⟩
    · obtain ⟨h1, h2, h3⟩ := hi k
      simp only [fSet, hk, ite_false]
      refine ⟨h1, h2, ?_⟩
      rw [h3, ha]; simp [Ne.symm hk]

/-- **The invariant holds in every reachable state of the document.** -/
theorem fInv_reach {st : FSt} (h : FReach st) : FInv st := by
  induction h with
  | init =>
    intro k
    exact ⟨.setup false false, by simp [fInit, qSetup, focusedB, roByName], by simp [fInit, qSetup, focusedB, roByName]⟩
  | step s _ ih =>
    rename_i st _
    cases s with
    | focus i =>
      simp only [fStep]
      split
      · exact ih
      · have hb := fBlur_inv st ih
        intro k
        by_cases hk : k = i
        · subst hk
          obtain ⟨r1, r2, r3⟩ := fSet_spec (fBlur st) hb k true
          exact ⟨r1, r2, by simp [r3]⟩
        · obtain ⟨h1, h2, h3⟩ := hb k
          simp only [fSet, hk, ite_false]
          refine ⟨h1, h2, ?_⟩
          rw [h3]
          have hn : (fBlur st).active = none := by
            cases hs : st.active with
            | none => simp [fBlur, hs]
            | some j => simp [fBlur, hs]
          rw [hn]; simp [Ne.symm hk]
    | blur => exact fBlur_inv st ih
    | synth i t =>
      intro k
      obtain ⟨h1, h2, h3⟩ := ih k
      simp only [fStep]
      by_cases hk : k = i
      · simp only [hk, ite_true]
        subst hk
        refine ⟨.step (.synth ⟨t, false⟩) h1, ?_, ?_⟩
        · simp only [qStepS]; split <;> exact h2
        · simp only [qStepS]; split <;> exact h3
      · simp only [hk, ite_false]; exact ⟨h1, h2, h3⟩

/-- **`bind:focused` agrees with the active element** (bind.focused, bind.readonly.initial): in
    every reachable state of a document whose elements carry `bind:focused`, after any sequence of
    `focus()`, `blur()` and events dispatched by scripts, the value bound by the binding of each
    element is whether that element is the active element. -/
theorem focused_agrees {st : FSt} (h : FReach st) (k : Nat) :
    (st.ins k).bound = decide (st.active = some k) := by
  obtain ⟨h1, h2, h3⟩ := fInv_reach h k
  rw [qs_quiescent focusedB focusHost (by rfl) focus_covers h1 h2, ← h3]
  rfl

end SvelteRender.BindEventsInt
