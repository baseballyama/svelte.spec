/-
  Annex D.12 (SvelteElements), custom renderers: events of renderer content
  (sec-custom-renderer-events) and exceptions of renderers (sec-crossrenderers,
  sec-custom-renderer-mount).

  Events: an event attribute adds one listener with the renderer's `addEventListener`, never
  removed and never added again, which calls the current handler (renderer.event.listener,
  renderer.event.handler-update, renderer.event.no-remove-on-destroy); its type and options come
  from its name (renderer.event.capture); an event property of a spread adds a listener when it
  becomes non-nullish and removes it, with the arguments used to add it, when it becomes nullish
  or disappears (renderer.event.spread). The calls are traced as a renderer records them.

  Exceptions: an exception of `embed` or `host` propagates and no node is inserted
  (renderer.cross.connection-error), `renderer_cannot_cross` likewise (renderer.cross.error), and
  the current renderer is restored when rendering throws (sec-crossrenderers step 13,
  sec-custom-renderer-mount step 4, renderer.mount.class-component-new-dom-target).
  See spec/93-annex-d-formal/12-elements.md (sec-annex-d-elements-full).
-/
import SvelteElements.Crossing

namespace SvelteElements.Full

open SvelteElements

/-! ## Event names -/

/-- The event type and the `capture` option of an event attribute name (sec-event-attributes,
    renderer.event.capture): `on` followed by the type, whose case is kept; a name ending with
    `capture`, other than `ongotpointercapture` and `onlostpointercapture`, is the type without
    the suffix, with `capture: true`. -/
def eventOf (name : String) : Option (String × Bool) :=
  if name.startsWith "on" && name.length > 2 then
    let rest := name.drop 2
    if rest.endsWith "capture" && name != "ongotpointercapture" && name != "onlostpointercapture"
    then some ((rest.dropEnd 7).toString, true)
    else some (rest.toString, false)
  else none

-- renderer.event.capture: examples of the rule, checked by evaluation when the file is built.
#guard eventOf "onclick" == some ("click", false)
#guard eventOf "onclickcapture" == some ("click", true)
#guard eventOf "ongotpointercapture" == some ("gotpointercapture", false)
#guard eventOf "onFooBar" == some ("FooBar", false)
#guard eventOf "on" == none

/-! ## Listener calls -/

/-- A call of the renderer's `addEventListener` or `removeEventListener` (sec-renderer-objects):
    the event type, the `capture` option, and the listener function (by identity). -/
inductive RCall where
  | add (type : String) (capture : Bool) (listener : Nat)
  | remove (type : String) (capture : Bool) (listener : Nat)
deriving DecidableEq, Repr

/-- The state of the event attributes of one element (sec-custom-renderer-events): for each
    attribute name its current handler
    (none: nullish), the listener attached for each name (spread properties), the calls made, and
    the next listener identity. -/
structure EvEl where
  handlers : List (String × Option Nat)
  attached : List (String × Nat)
  calls : List RCall
  next : Nat
deriving DecidableEq, Repr

/-- An element before its attributes are applied (sec-custom-renderer-events): no handler, no
    listener, no call. -/
def EvEl.new : EvEl := { handlers := [], attached := [], calls := [], next := 0 }

/-- The creation of an event attribute `name` (not spread) with the handler `hd`
    (renderer.event.listener): one listener is added; it calls the current handler. -/
def attrCreate (e : EvEl) (name : String) (hd : Option Nat) : EvEl :=
  match eventOf name with
  | some (t, c) =>
    { handlers := SvelteElements.setAttr name hd e.handlers
      attached := SvelteElements.setAttr name e.next e.attached
      calls := e.calls ++ [.add t c e.next]
      next := e.next + 1 }
  | none => e

/-- An update of an event attribute (not spread) to the handler `hd`
    (renderer.event.handler-update): the listener is kept and calls the new handler. -/
def attrUpdate (e : EvEl) (name : String) (hd : Option Nat) : EvEl :=
  { e with handlers := SvelteElements.setAttr name hd e.handlers }

/-- The handler that the listener of `name` calls when the renderer calls it
    (renderer.event.listener, renderer.event.arguments). -/
def invoke (e : EvEl) (name : String) : Option Nat := (SvelteElements.getAttr name e.handlers).join

/-- An event property `name` of a spread attribute taking the value `hd` (none: nullish or absent)
    (renderer.event.spread): a listener is added when the property becomes non-nullish without
    one, and removed, with the arguments used to add it, when it becomes nullish or disappears;
    otherwise the listener is kept and calls the new handler. -/
def spreadSet (e : EvEl) (name : String) (hd : Option Nat) : EvEl :=
  match eventOf name with
  | none => e
  | some (t, c) =>
    let e1 := { e with handlers := SvelteElements.setAttr name hd e.handlers }
    match SvelteElements.getAttr name e.attached, hd with
    | none, some _ =>
      { e1 with
        attached := SvelteElements.setAttr name e.next e.attached
        calls := e.calls ++ [.add t c e.next]
        next := e.next + 1 }
    | some l, none =>
      { e1 with
        attached := SvelteElements.remAttr name e.attached
        calls := e.calls ++ [.remove t c l] }
    | _, _ => e1

/-- A sequence of handler values of one event attribute (renderer.event.handler-update). -/
def attrRun (e : EvEl) (name : String) : List (Option Nat) → EvEl
  | [] => e
  | hd :: hs => attrRun (attrUpdate e name hd) name hs

theorem getAttr_setAttr_self {W : Type} (k : String) (v : W) :
    ∀ l : List (String × W), SvelteElements.getAttr k (SvelteElements.setAttr k v l) = some v
  | [] => by simp [SvelteElements.setAttr, SvelteElements.getAttr]
  | (k', v') :: as => by
    unfold SvelteElements.setAttr
    by_cases h : k' = k
    · simp [h, SvelteElements.getAttr]
    · simp [h, SvelteElements.getAttr, getAttr_setAttr_self k v as]

/-- renderer.event.listener, renderer.event.handler-update: an event attribute adds exactly one
    listener, with its type and options, and whatever the later values of its handler, no other
    call is made; the listener calls the last handler. renderer.event.no-remove-on-destroy is not
    proved: the model has no destruction step (the generated `revents` tests check it). -/
theorem attr_listener_once (name t : String) (c : Bool) (he : eventOf name = some (t, c))
    (hd : Option Nat) (hs : List (Option Nat)) :
    (attrRun (attrCreate EvEl.new name hd) name hs).calls = [.add t c 0] ∧
      invoke (attrRun (attrCreate EvEl.new name hd) name hs) name = (hs.getLast?.getD hd) := by
  have key : ∀ (hs : List (Option Nat)) (e : EvEl) (h0 : Option Nat),
      SvelteElements.getAttr name e.handlers = some h0 →
      (attrRun e name hs).calls = e.calls ∧ invoke (attrRun e name hs) name = (hs.getLast?.getD h0) := by
    intro hs
    induction hs with
    | nil => intro e h0 h; simp [attrRun, invoke, h]
    | cons x xs ih =>
      intro e h0 _
      obtain ⟨c1, c2⟩ := ih (attrUpdate e name x) x (by simp [attrUpdate, getAttr_setAttr_self])
      simp only [attrRun]
      refine ⟨c1, ?_⟩
      rw [c2]
      cases xs with
      | nil => simp
      | cons y ys =>
        cases hl : (y :: ys).getLast? with
        | none => simp at hl
        | some z => simp [List.getLast?_cons_cons, hl]
  have h0 : SvelteElements.getAttr name (attrCreate EvEl.new name hd).handlers = some hd := by
    simp [attrCreate, he, getAttr_setAttr_self]
  obtain ⟨c1, c2⟩ := key hs _ hd h0
  refine ⟨?_, c2⟩
  rw [c1]
  simp [attrCreate, he, EvEl.new]

/-- A sequence of values of an event property of a spread (renderer.event.spread). -/
def spreadRun (e : EvEl) (name : String) : List (Option Nat) → EvEl
  | [] => e
  | hd :: hs => spreadRun (spreadSet e name hd) name hs

/-- The calls made for one name (renderer.event.spread, sec-renderer-objects), starting with a
    listener attached or not, are balanced: they
    alternate between `add` (when none is attached) and `remove` (when one is), and each `remove`
    has the type, options and listener of the `add` before it; `f` is what is attached at the
    end. -/
def BalFrom (t : String) (c : Bool) : Option Nat → List RCall → Option Nat → Prop
  | s, [], f => s = f
  | none, .add t' c' l :: rest, f => t' = t ∧ c' = c ∧ BalFrom t c (some l) rest f
  | some l, .remove t' c' l' :: rest, f => t' = t ∧ c' = c ∧ l' = l ∧ BalFrom t c none rest f
  | _, _, _ => False

theorem balFrom_append (t : String) (c : Bool) :
    ∀ (xs : List RCall) (s m f : Option Nat) (ys : List RCall),
      BalFrom t c s xs m → BalFrom t c m ys f → BalFrom t c s (xs ++ ys) f
  | [], s, m, f, ys, h1, h2 => by simp only [BalFrom] at h1; subst h1; exact h2
  | .add t' c' l :: rest, none, m, f, ys, ⟨a, b, h⟩, h2 =>
    ⟨a, b, balFrom_append t c rest (some l) m f ys h h2⟩
  | .remove t' c' l' :: rest, some l, m, f, ys, ⟨a, b, d, h⟩, h2 =>
    ⟨a, b, d, balFrom_append t c rest none m f ys h h2⟩
  | .add _ _ _ :: _, some _, _, _, _, h1, _ => by simp [BalFrom] at h1
  | .remove _ _ _ :: _, none, _, _, _, h1, _ => by simp [BalFrom] at h1

theorem getAttr_remAttr_self {W : Type} (k : String) :
    ∀ l : List (String × W), SvelteElements.getAttr k (SvelteElements.remAttr k l) = none
  | [] => rfl
  | (k', v') :: as => by
    unfold SvelteElements.remAttr
    by_cases h : k' = k
    · simp only [h, ↓reduceIte]; exact getAttr_remAttr_self k as
    · simp [h, SvelteElements.getAttr, getAttr_remAttr_self k as]

/-- The invariant of the event property `name` of a spread (renderer.event.spread): its calls
    are balanced from no
    listener to the listener attached now, and a listener is attached exactly when the current
    handler is not nullish. -/
def SpreadInv (name t : String) (c : Bool) (e : EvEl) : Prop :=
  BalFrom t c none e.calls (SvelteElements.getAttr name e.attached) ∧
    (SvelteElements.getAttr name e.attached).isSome = ((SvelteElements.getAttr name e.handlers).join).isSome

theorem spreadSet_inv (name t : String) (c : Bool) (he : eventOf name = some (t, c)) (e : EvEl)
    (hd : Option Nat) (hi : SpreadInv name t c e) : SpreadInv name t c (spreadSet e name hd) := by
  obtain ⟨hb, hs⟩ := hi
  cases ha : SvelteElements.getAttr name e.attached with
  | none =>
    rw [ha] at hb hs
    cases hd with
    | none =>
      simp only [spreadSet, he, ha]
      refine ⟨by rw [ha]; exact hb, by simp [ha, getAttr_setAttr_self]⟩
    | some x =>
      simp only [spreadSet, he, ha]
      refine ⟨?_, by simp [getAttr_setAttr_self]⟩
      simp only [getAttr_setAttr_self]
      exact balFrom_append t c _ none none _ _ hb ⟨rfl, rfl, rfl⟩
  | some l =>
    rw [ha] at hb hs
    cases hd with
    | none =>
      simp only [spreadSet, he, ha]
      refine ⟨?_, by simp [getAttr_setAttr_self, getAttr_remAttr_self]⟩
      simp only [getAttr_remAttr_self]
      exact balFrom_append t c _ none (some l) none _ hb ⟨rfl, rfl, rfl, rfl⟩
    | some x =>
      simp only [spreadSet, he, ha]
      refine ⟨by rw [ha]; exact hb, by simp [ha, getAttr_setAttr_self]⟩

/-- renderer.event.spread: for every sequence of values of an event property of a spread (none:
    nullish or absent), the calls of the renderer for it are balanced: a listener is added when
    the property becomes non-nullish, removed with the type, options and listener used to add it
    when it becomes nullish or disappears, and no other call is made; afterwards a listener is
    attached exactly when the last value is not nullish. -/
theorem spread_balanced (name t : String) (c : Bool) (he : eventOf name = some (t, c))
    (hs : List (Option Nat)) :
    BalFrom t c none (spreadRun EvEl.new name hs).calls
        (SvelteElements.getAttr name (spreadRun EvEl.new name hs).attached) ∧
      (SvelteElements.getAttr name (spreadRun EvEl.new name hs).attached).isSome =
        (hs.getLast?.getD none).isSome := by
  have key : ∀ (hs : List (Option Nat)) (e : EvEl), SpreadInv name t c e →
      SpreadInv name t c (spreadRun e name hs) ∧
        (hs ≠ [] → (SvelteElements.getAttr name (spreadRun e name hs).handlers).join = hs.getLast?.getD none) := by
    intro hs
    induction hs with
    | nil => intro e h; exact ⟨h, fun x => absurd rfl x⟩
    | cons x xs ih =>
      intro e h
      obtain ⟨r1, r2⟩ := ih _ (spreadSet_inv name t c he e x h)
      refine ⟨r1, fun _ => ?_⟩
      cases xs with
      | nil =>
        simp only [spreadRun, List.getLast?_singleton, Option.getD_some]
        unfold spreadSet; rw [he]; simp only
        split <;> simp [getAttr_setAttr_self]
      | cons y ys =>
        simp only [spreadRun] at r2 ⊢
        rw [r2 (by simp)]
        cases hl : (y :: ys).getLast? with
        | none => simp at hl
        | some z => simp [List.getLast?_cons_cons, hl]
  obtain ⟨⟨b1, b2⟩, b3⟩ := key hs EvEl.new ⟨rfl, rfl⟩
  refine ⟨b1, ?_⟩
  rw [b2]
  cases hs with
  | nil => simp [spreadRun, EvEl.new, SvelteElements.getAttr]
  | cons x xs => rw [b3 (by simp)]

/-! ## Exceptions -/

/-- The state that rendering across renderers changes (sec-crossrenderers): the current renderer,
    the nodes inserted into the host tree, and the teardowns registered. -/
structure XState where
  current : Rd
  hostNodes : List Nat
  teardowns : Nat
deriving DecidableEq, Repr

/-- CrossRenderers(guest, anchor, render) (sec-crossrenderers) with exceptions: `conn` is the
    result of `embed` or `host` (an exception, or the `node` of the connection), `marker` the
    marker node created when there is none (step 6), `render` the rendering of the content, which
    may throw. Steps 3 to 5 throw before anything is inserted; step 7 inserts the node; step 9
    makes the guest current; step 13 restores the host also when step 12 throws; step 14 registers
    the teardown also then. Returns the state and the result or the exception. -/
def crossX {E R : Type} (guest : Rd) (s : XState) (conn : Except E (Option Nat)) (marker : Nat)
    (cannot : E) (render : XState → XState × Except E R) : XState × Except E R :=
  match place s.current guest with
  | .inPlace => render s
  | .cannotCross => (s, .error cannot)
  | .embed | .host =>
    match conn with
    | .error e => (s, .error e)
    | .ok node =>
      let s1 := { s with hostNodes := node.getD marker :: s.hostNodes, current := guest }
      let (s2, r) := render s1
      ({ s2 with current := s.current, teardowns := s2.teardowns + 1 }, r)

/-- renderer.cross.connection-error, renderer.cross.error: when `embed` or `host` throws, or
    neither applies, the exception propagates and no node is inserted (the state is unchanged). -/
theorem connection_error {E R : Type} (guest : Rd) (s : XState) (e : E) (marker : Nat) (cannot : E)
    (render : XState → XState × Except E R) (hp : place s.current guest ≠ .inPlace) :
    crossX guest s (.error e) marker cannot render =
      (s, .error (if place s.current guest = .cannotCross then cannot else e)) := by
  unfold crossX
  revert hp
  cases place s.current guest <;> simp

/-- Step 13 of sec-crossrenderers: across a crossing, the current renderer is the host again
    afterwards, whether rendering the content returned or threw, and the teardown is registered
    in both cases (step 14). -/
theorem cross_restores {E R : Type} (guest : Rd) (s : XState) (node : Option Nat) (marker : Nat)
    (cannot : E) (render : XState → XState × Except E R)
    (hp : place s.current guest = .embed ∨ place s.current guest = .host) :
    (crossX guest s (.ok node) marker cannot render).1.current = s.current ∧
      (crossX guest s (.ok node) marker cannot render).1.teardowns =
        (render { s with hostNodes := node.getD marker :: s.hostNodes, current := guest }).1.teardowns + 1 ∧
      (crossX guest s (.ok node) marker cannot render).2 =
        (render { s with hostNodes := node.getD marker :: s.hostNodes, current := guest }).2 := by
  unfold crossX
  rcases hp with hp | hp <;> rw [hp] <;> exact ⟨rfl, rfl, rfl⟩

/-- MountWithRenderer (sec-custom-renderer-mount steps 2 to 4), and the instantiation of a
    component with a renderer (sec-custom-renderer-component-instantiation steps 2 and 3): the
    renderer is current while the content is rendered, and the previous renderer is current again
    afterwards, also when rendering throws (renderer.mount.class-component-new-dom-target: the
    exception of a renderer operation propagates). -/
def withRenderer {E R : Type} (r : Rd) (s : XState) (body : XState → XState × Except E R) :
    XState × Except E R :=
  let (s1, res) := body { s with current := r }
  ({ s1 with current := s.current }, res)

theorem withRenderer_restores {E R : Type} (r : Rd) (s : XState)
    (body : XState → XState × Except E R) :
    (withRenderer r s body).1.current = s.current ∧
      (withRenderer r s body).2 = (body { s with current := r }).2 := by
  unfold withRenderer
  exact ⟨rfl, rfl⟩

end SvelteElements.Full
