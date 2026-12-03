/-
  Annex D (SvelteLegacy): the `on:` directive and component events (sec-on-directive):
  OnDirectiveHandler and its modifiers (sec-ondirectivehandler), the listener map and
  DispatchComponentEvent (sec-component-events, sec-dispatchcomponentevent),
  createEventDispatcher (sec-createeventdispatcher) and the `$on` method of the Svelte 4
  component API (sec-createclasscomponent). See spec/93-annex-d-formal/11-legacy.md.
-/
import Lean.Data.Json

namespace SvelteLegacy

/-! ## OnDirectiveHandler -/

/-- The modifiers of an `on:` directive on an element (legacy.on.early.modifier, sec-on-directive-syntax, sec-ondirectivehandler). -/
inductive Modifier where
  | preventDefault
  | stopPropagation
  | stopImmediatePropagation
  | capture
  | once
  | passive
  | nonpassive
  | self
  | trusted
deriving Repr, DecidableEq, Inhabited, Lean.ToJson, Lean.FromJson

/-- What a call of the handler of an `on:` directive does, in order: one of the three event
    methods (DOM `preventDefault()`, `stopPropagation()`, `stopImmediatePropagation()`), or the
    call of the handler expression's value (sec-ondirectivehandler step 2). -/
inductive Act where
  | preventDefault
  | stopPropagation
  | stopImmediatePropagation
  | call
deriving Repr, DecidableEq, Inhabited, Lean.ToJson, Lean.FromJson

/-- The facts about an event that the modifiers read: whether its target is the element that
    the listener was added to (the this value, step 7) and its `isTrusted` (step 8, sec-ondirectivehandler). -/
structure Ev where
  atSelf : Bool
  trusted : Bool
deriving Repr, DecidableEq, Inhabited, Lean.ToJson, Lean.FromJson

/-- Steps 2 to 8 of OnDirectiveHandler (sec-ondirectivehandler): what one call of the handler
    does, before `once` (step 9) is applied. Each step tests whether the modifier is among the
    directive's modifiers, so neither their order nor repetitions matter. -/
def innerHandler (mods : List Modifier) : Ev → List Act :=
  let h0 : Ev → List Act := fun _ => [.call]
  let h1 := if decide (Modifier.stopPropagation ∈ mods) then fun e => .stopPropagation :: h0 e else h0
  let h2 := if decide (Modifier.stopImmediatePropagation ∈ mods)
    then fun e => .stopImmediatePropagation :: h1 e else h1
  let h3 := if decide (Modifier.preventDefault ∈ mods) then fun e => .preventDefault :: h2 e else h2
  let h4 := if decide (Modifier.self ∈ mods) then fun e => if e.atSelf then h3 e else [] else h3
  let h5 := if decide (Modifier.trusted ∈ mods) then fun e => if e.trusted then h4 e else [] else h4
  h5

/-- What successive calls of the handler of an `on:` directive with modifiers `mods` do
    (sec-ondirectivehandler): step 9 (`once`) lets only the first call through. -/
def handlerRuns (mods : List Modifier) (evs : List Ev) : List (List Act) :=
  if decide (Modifier.once ∈ mods) then
    match evs with
    | [] => []
    | e :: rest => innerHandler mods e :: rest.map fun _ => []
  else evs.map (innerHandler mods)

/-- **Modifier order and repetition** (legacy.on.modifier.order, legacy.on.modifier.duplicate).
    Two directives whose modifiers are the same set behave the same, whatever their order and
    repetitions in the source. -/
theorem handlerRuns_congr (mods mods' : List Modifier) (h : ∀ m, m ∈ mods ↔ m ∈ mods')
    (evs : List Ev) : handlerRuns mods evs = handlerRuns mods' evs := by
  have hd : ∀ m, decide (m ∈ mods) = decide (m ∈ mods') := fun m => by
    simp only [decide_eq_decide]; exact h m
  simp only [handlerRuns, innerHandler, hd]

/-- **once** (legacy.on.modifier.once). With `once`, the handler is called at most once. -/
theorem once_at_most (mods : List Modifier) (h : Modifier.once ∈ mods) (evs : List Ev) :
    ((handlerRuns mods evs).filter fun l => decide (Act.call ∈ l)).length ≤ 1 := by
  simp only [handlerRuns, h, decide_true, ↓reduceIte]
  cases evs with
  | nil => simp
  | cons e rest =>
    have : (rest.map fun _ => ([] : List Act)).filter (fun l => decide (Act.call ∈ l)) = [] := by
      induction rest with
      | nil => rfl
      | cons _ t ih => simpa using ih
    simp only [List.filter_cons]
    split <;> simp [this]

/-- **self** (legacy.on.modifier.self, sec-ondirectivehandler). With `self`, an event whose
    target is not the element does nothing: the handler is not called and, since step 7 wraps
    steps 4 to 6, `preventDefault()` and the propagation methods are not called either. -/
theorem self_rejects (mods : List Modifier) (h : Modifier.self ∈ mods) (e : Ev)
    (he : e.atSelf = false) : innerHandler mods e = [] := by
  simp only [innerHandler, h, decide_true, ↓reduceIte]
  split <;> simp_all

/-- **once is checked first** (sec-ondirectivehandler step 9). With `once` and `self`, a first
    event whose target is not the element uses up the handler: no later event calls it, even one
    whose target is the element. -/
theorem once_consumed_by_rejected (mods : List Modifier) (ho : Modifier.once ∈ mods)
    (hs : Modifier.self ∈ mods) (e : Ev) (he : e.atSelf = false) (rest : List Ev) :
    handlerRuns mods (e :: rest) = [] :: rest.map fun _ => [] := by
  simp only [handlerRuns, ho, decide_true, ↓reduceIte, self_rejects mods hs e he]

/-- **preventDefault comes first** (legacy.on.modifier.prevent-default,
    legacy.on.modifier.stop-propagation, legacy.on.modifier.stop-immediate-propagation). When
    the handler does anything, it ends with the call of the handler expression's value, after
    the event methods of its modifiers, and `preventDefault()` comes first. -/
theorem innerHandler_shape (mods : List Modifier) (e : Ev) (hne : innerHandler mods e ≠ []) :
    innerHandler mods e =
      (if decide (Modifier.preventDefault ∈ mods) then [Act.preventDefault] else []) ++
      (if decide (Modifier.stopImmediatePropagation ∈ mods) then [Act.stopImmediatePropagation]
        else []) ++
      (if decide (Modifier.stopPropagation ∈ mods) then [Act.stopPropagation] else []) ++
      [Act.call] := by
  revert hne
  obtain ⟨a, t⟩ := e
  simp only [innerHandler]
  cases a <;> cases t <;>
  by_cases h1 : Modifier.stopPropagation ∈ mods <;>
  by_cases h2 : Modifier.stopImmediatePropagation ∈ mods <;>
  by_cases h3 : Modifier.preventDefault ∈ mods <;>
  by_cases h4 : Modifier.self ∈ mods <;>
  by_cases h5 : Modifier.trusted ∈ mods <;> simp [h1, h2, h3, h4, h5]

/-! ## Component events -/

/-- The listener map of a props object (sec-component-events): the component event listeners,
    each with its event type, in the order in which they were added (listener `n` is the `n`-th
    function added; their behaviour is not modelled). -/
abbrev ListenerMap := List (String × Nat)

/-- The listeners for `type`, in order (DispatchComponentEvent step 1,
    sec-dispatchcomponentevent). -/
def listenersOf (m : ListenerMap) (type : String) : List Nat :=
  (m.filter fun p => decide (p.1 = type)).map Prod.snd

/-- Adding a listener (an `on:` directive of the component element, the `events` option of
    `mount`, or `$on`, sec-component-events, sec-createclasscomponent step 5.c). -/
def addListener (m : ListenerMap) (type : String) (id : Nat) : ListenerMap := m ++ [(type, id)]

/-- The function returned by `$on` (sec-createclasscomponent step 5.c, legacy.api.v4.on): it
    removes the listener it added. -/
def removeListener (m : ListenerMap) (type : String) (id : Nat) : ListenerMap := m.erase (type, id)

/-- **Dispatch order** (legacy.dispatcher.dispatch, sec-dispatchcomponentevent step 2). A listener
    added for a type is called after the listeners added for that type before it. -/
theorem listenersOf_add (m : ListenerMap) (type : String) (id : Nat) :
    listenersOf (addListener m type id) type = listenersOf m type ++ [id] := by
  simp [listenersOf, addListener, List.filter_append]

/-- Listeners for other types are not affected (legacy.on.component). -/
theorem listenersOf_add_other (m : ListenerMap) (type type' : String) (id : Nat)
    (h : type' ≠ type) : listenersOf (addListener m type id) type' = listenersOf m type' := by
  simp [listenersOf, addListener, List.filter_append, Ne.symm h]

/-- **$on returns a remover** (legacy.api.v4.on). Removing the listener that `$on` added restores
    the listener map. -/
theorem remove_add (m : ListenerMap) (type : String) (id : Nat) (h : (type, id) ∉ m) :
    removeListener (addListener m type id) type id = m := by
  simp only [removeListener, addListener]
  rw [List.erase_append_right _ h]
  simp

/-- What a dispatcher of createEventDispatcher does, in order (sec-createeventdispatcher step
    3): read its options argument (step 3.c, which can throw), or call a listener (step 3.e). -/
inductive DispatchAct where
  | readOptions
  | call (n : Nat)
deriving Repr, DecidableEq, Inhabited

/-- One call of a dispatcher of createEventDispatcher for an event `type`
    (sec-createeventdispatcher steps 3.a to 3.f): what it does, in order, and the value it
    returns. `cancelable` is the value that step 3.c reads from the options, and `prevents n` is
    whether listener `n` calls `preventDefault()` on the event (the listeners are JavaScript, a
    parameter). The canceled flag of the event starts false; `preventDefault()` sets it only when
    the event is cancelable (DOM); step 3.f returns whether it is still false. -/
def dispatch (m : ListenerMap) (type : String) (cancelable : Bool) (prevents : Nat → Bool) :
    List DispatchAct × Bool :=
  let ls := listenersOf m type
  if ls.isEmpty then ([], true)
  else
    let canceled := ls.foldl (fun c n => c || (prevents n && cancelable)) false
    (.readOptions :: ls.map .call, !canceled)

theorem foldl_cancel (prevents : Nat → Bool) (cancelable : Bool) : ∀ (ls : List Nat) (c : Bool),
    ls.foldl (fun c n => c || (prevents n && cancelable)) c =
      (c || (cancelable && ls.any prevents)) := by
  intro ls
  induction ls with
  | nil => intro c; simp
  | cons n t ih =>
    intro c
    simp only [List.foldl_cons, ih, List.any_cons]
    cases c <;> cases cancelable <;> cases prevents n <;> simp

/-- **Dispatcher calls and result** (legacy.dispatcher.dispatch, legacy.dispatcher.result,
    legacy.dispatcher.options, sec-createeventdispatcher). A dispatcher calls the listeners of the
    type in the order of the listener map; it reads its options exactly when there are
    listeners, and then before calling any of them; and it returns false exactly when the event
    is cancelable and a listener called `preventDefault()` (so true when there is no
    listener). -/
theorem dispatch_spec (m : ListenerMap) (type : String) (cancelable : Bool)
    (prevents : Nat → Bool) :
    (dispatch m type cancelable prevents).1 =
        (if listenersOf m type = [] then [] else .readOptions :: (listenersOf m type).map .call) ∧
      ((dispatch m type cancelable prevents).2 = false ↔
        cancelable = true ∧ ∃ n ∈ listenersOf m type, prevents n = true) := by
  unfold dispatch
  cases hl : listenersOf m type with
  | nil => simp
  | cons a t =>
    simp only [List.isEmpty_cons, Bool.false_eq_true, ↓reduceIte, reduceCtorEq, true_and]
    rw [foldl_cancel]
    simp only [← hl, Bool.false_or, Bool.not_eq_eq_eq_not, Bool.not_false, Bool.and_eq_true,
      List.any_eq_true]

end SvelteLegacy
