/-
  Annex D.12 (SvelteElements), custom elements beyond props: events of hosts
  (sec-custom-element-events). A host keeps [[PendingListeners]] and the component event
  registrations of its instance; `addEventListener` and `removeEventListener` of the class
  (sec-host-addeventlistener, sec-host-removeeventlistener) maintain them together with the DOM
  listeners of the element, and connectedCallback registers the pending listeners when it creates
  the instance (sec-host-connected steps 16 and 17).

  Two versions of `removeEventListener` are modelled: `removeSpec`, the algorithm of
  sec-host-removeeventlistener as written, and `removeReq`, which also forgets the listener in
  [[PendingListeners]] (what ce.event.remove-before-creation requires, and what Svelte 4 does,
  sveltejs/svelte#13556). `remove_before_creation_spec_called` shows that the algorithm as written
  does not satisfy ce.event.remove-before-creation; `dispatch_req` shows that the corrected one
  satisfies ce.event.dispatcher, ce.event.remove, ce.event.registration-per-type and
  ce.event.remove-before-creation for every sequence of operations. `removeRef` models the
  reference implementation (one registration per listener function, sveltejs/svelte#8457) and
  `ref_violates_per_type` its defect.
  See spec/93-annex-d-formal/12-elements.md (sec-annex-d-elements-full).
-/
import SvelteElements.Crossing

namespace SvelteElements.CE.Full

/-- The event state of a host (sec-custom-element-events): [[PendingListeners]] as a list of
    (type, listener) pairs in the order they were added, the component event registrations of
    the instance (type, listener), in order, the DOM event listeners of the element (type,
    listener; DOM ignores a second identical one), and whether an instance exists. Listeners are
    identified by numbers (function identity). The `capture` and other options are not modelled:
    each listener is added at most once per type with the same options. -/
structure EvHost where
  pending : List (String × Nat)
  regs : List (String × Nat)
  dom : List (String × Nat)
  inst : Bool
deriving DecidableEq, Repr

/-- A host before its instance is created (sec-custom-element-events: [[PendingListeners]] is
    empty and no instance exists, sec-createcustomelementclass). -/
def EvHost.new : EvHost := { pending := [], regs := [], dom := [], inst := false }

/-- `addEventListener(type, listener)` of the class (sec-host-addeventlistener): append to
    [[PendingListeners]] (step 1), register a component event callback when an instance exists
    (step 2, AddComponentEventListener, sec-addcomponenteventlistener), and add the DOM listener
    (step 3; DOM adds nothing for an identical listener). -/
def addL (h : EvHost) (t : String) (l : Nat) : EvHost :=
  { h with pending := h.pending ++ [(t, l)],
           regs := if h.inst then h.regs ++ [(t, l)] else h.regs,
           dom := if h.dom.contains (t, l) then h.dom else h.dom ++ [(t, l)] }

/-- `removeEventListener(type, listener)` as sec-host-removeeventlistener writes it: remove the
    DOM listener (step 1), and, when an instance exists, the component event registration of that
    type and listener (step 2). [[PendingListeners]] is not changed. -/
def removeSpec (h : EvHost) (t : String) (l : Nat) : EvHost :=
  { h with dom := h.dom.erase (t, l),
           regs := if h.inst then h.regs.erase (t, l) else h.regs }

/-- `removeEventListener(type, listener)` as ce.event.remove-before-creation requires it (and as
    Svelte 4 implements it): as `removeSpec`, and the listener is also removed from
    [[PendingListeners]] for that type. -/
def removeReq (h : EvHost) (t : String) (l : Nat) : EvHost :=
  { removeSpec h t l with pending := h.pending.erase (t, l) }

/-- Steps 16 and 17 of connectedCallback (sec-host-connected): when the instance is created, each
    pending listener is registered (AddComponentEventListener), in order, and
    [[PendingListeners]] becomes empty. -/
def createE (h : EvHost) : EvHost :=
  if h.inst then h else { h with inst := true, regs := h.regs ++ h.pending, pending := [] }

/-- The listeners that a component event of type `t` dispatched by the instance calls
    (sec-addcomponenteventlistener step 1, ce.event.dispatcher), in the order of their
    registrations; none without an instance. It is not a DOM event: no other listener is called
    (ce.event.dispatcher-not-dom). -/
def dispatchC (h : EvHost) (t : String) : List Nat :=
  if h.inst then (h.regs.filter (·.1 == t)).map (·.2) else []

/-- The listeners of the element that a DOM event of type `t` dispatched on it calls
    (ce.event.dom-listener; DOM). -/
def dispatchDom (h : EvHost) (t : String) : List Nat :=
  (h.dom.filter (·.1 == t)).map (·.2)

/-- An operation of a program on a host (sec-annex-d-elements-full): add or remove a listener,
    or let the instance be created (connect and let the microtask run). -/
inductive EvOp where
  | add (t : String) (l : Nat)
  | remove (t : String) (l : Nat)
  | create
deriving DecidableEq, Repr

/-- Run operations with a version of `removeEventListener` (sec-host-addeventlistener,
    sec-host-removeeventlistener, sec-host-connected steps 16 and 17). -/
def runE (rm : EvHost → String → Nat → EvHost) : EvHost → List EvOp → EvHost
  | h, [] => h
  | h, .add t l :: ops => runE rm (addL h t l) ops
  | h, .remove t l :: ops => runE rm (rm h t l) ops
  | h, .create :: ops => runE rm (createE h) ops

/-- The listeners that DOM would consider added to the element after the operations, per type,
    in the order they were added: the abstract meaning of `addEventListener` and
    `removeEventListener` (DOM, ce.event.remove, ce.event.registration-per-type). An addition of a
    pair that is already present adds nothing. -/
def active : List (String × Nat) → List EvOp → List (String × Nat)
  | a, [] => a
  | a, .add t l :: ops => active (if a.contains (t, l) then a else a ++ [(t, l)]) ops
  | a, .remove t l :: ops => active (a.erase (t, l)) ops
  | a, .create :: ops => active a ops

/-- Whether a sequence of operations never adds a pair that is already active (adding the same
    listener twice for the same type is implementation-defined for component events,
    sec-annex-e). -/
def noDupAdds : List (String × Nat) → List EvOp → Prop
  | _, [] => True
  | a, .add t l :: ops => a.contains (t, l) = false ∧ noDupAdds (a ++ [(t, l)]) ops
  | a, .remove t l :: ops => noDupAdds (a.erase (t, l)) ops
  | a, .create :: ops => noDupAdds a ops

/-- The invariant of the corrected algorithm (sec-host-removeeventlistener with the fix of
    sec-annex-d-elements-full-findings): the DOM listeners are the active pairs; with an
    instance, its registrations are the active pairs; without one, the pending listeners are and
    there is no registration. -/
def InvReq (h : EvHost) (a : List (String × Nat)) : Prop :=
  h.dom = a ∧ (h.inst = true → h.regs = a) ∧ (h.inst = false → h.pending = a ∧ h.regs = [])

theorem invReq_run :
    ∀ (ops : List EvOp) (h : EvHost) (a : List (String × Nat)), InvReq h a → noDupAdds a ops →
      InvReq (runE removeReq h ops) (active a ops)
  | [], _, _, hi, _ => hi
  | .add t l :: ops, h, a, ⟨hd, h1, h2⟩, ⟨hc, hn⟩ => by
    simp only [runE, active, hc, Bool.false_eq_true, ↓reduceIte]
    apply invReq_run ops _ _ _ hn
    refine ⟨?_, ?_, ?_⟩
    · have hm : ¬ (t, l) ∈ a := by simpa using hc
      simp [addL, hd, hm]
    · intro e; simp only [addL] at e ⊢; simp [e, h1 e]
    · intro e; simp only [addL] at e ⊢
      obtain ⟨p1, p2⟩ := h2 e
      exact ⟨by rw [p1], by simp [e, p2]⟩
  | .remove t l :: ops, h, a, ⟨hd, h1, h2⟩, hn => by
    simp only [runE, active]
    apply invReq_run ops _ _ _ hn
    refine ⟨?_, ?_, ?_⟩
    · simp [removeReq, removeSpec, hd]
    · intro e; simp only [removeReq, removeSpec] at e ⊢; simp [e, h1 e]
    · intro e; simp only [removeReq, removeSpec] at e ⊢
      obtain ⟨p1, p2⟩ := h2 e
      exact ⟨by rw [p1], by simp [e, p2]⟩
  | .create :: ops, h, a, ⟨hd, h1, h2⟩, hn => by
    simp only [runE, active]
    apply invReq_run ops _ _ _ hn
    unfold createE
    split
    · exact ⟨hd, h1, h2⟩
    · rename_i e
      have e' : h.inst = false := by simpa using e
      obtain ⟨p1, p2⟩ := h2 e'
      refine ⟨hd, fun _ => by simp [p1, p2], fun x => by simp at x⟩

/-- ce.event.dispatcher, ce.event.remove, ce.event.registration-per-type,
    ce.event.remove-before-creation, ce.event.dom-listener: with the corrected
    `removeEventListener`, for every sequence of additions, removals and the creation of the
    instance (without adding a pair that is already added), a component event of type `t`
    dispatched by the instance calls exactly the listeners added for `t` and not removed for `t`
    since, in the order they were added, whether they were added before or after the instance was
    created; a DOM event of type `t` on the element calls the same listeners. -/
theorem dispatch_req (ops : List EvOp) (hn : noDupAdds [] ops) (t : String) :
    ((runE removeReq EvHost.new ops).inst = true →
      dispatchC (runE removeReq EvHost.new ops) t = ((active [] ops).filter (·.1 == t)).map (·.2)) ∧
    dispatchDom (runE removeReq EvHost.new ops) t = ((active [] ops).filter (·.1 == t)).map (·.2) := by
  obtain ⟨hd, h1, _⟩ := invReq_run ops EvHost.new [] ⟨rfl, fun e => by simp [EvHost.new] at e, fun _ => ⟨rfl, rfl⟩⟩ hn
  refine ⟨fun e => ?_, ?_⟩
  · simp [dispatchC, e, h1 e]
  · simp [dispatchDom, hd]

/-- ce.event.dispatcher-not-dom: a component event is not a DOM event: without an instance it
    calls nothing, and it never involves the DOM listeners of the element or of its ancestors
    (`dispatchC` reads only the registrations of the instance). Restates the definition. -/
theorem dispatch_no_instance (h : EvHost) (t : String) (hi : h.inst = false) :
    dispatchC h t = [] := by simp [dispatchC, hi]

/-- The algorithm of sec-host-removeeventlistener as written does not satisfy
    ce.event.remove-before-creation: a listener added and removed before the instance exists is
    still registered when the instance is created, and is called for a component event of its
    type. (Finding of the model; the corrected algorithm `removeReq` satisfies it, `dispatch_req`.) -/
theorem remove_before_creation_spec_called (t : String) (l : Nat) :
    dispatchC (runE removeSpec EvHost.new [.add t l, .remove t l, .create]) t = [l] ∧
      active [] [.add t l, .remove t l, .create] = [] := by
  simp [runE, addL, removeSpec, createE, dispatchC, EvHost.new, active]

/-- The algorithm as written and the corrected one agree whenever [[PendingListeners]] is empty,
    in particular right after the instance is created; they differ only in what a later creation
    registers (for a removal before the first creation, `remove_before_creation_spec_called`). -/
theorem removeSpec_eq_removeReq_after (h : EvHost) (t : String) (l : Nat)
    (hp : h.pending = []) : removeSpec h t l = removeReq h t l := by
  simp [removeReq, removeSpec, hp]

/-! ## The reference implementation -/

/-- The event state of the reference implementation (sveltejs/svelte#8457; sec-annex-f-ce-remove,
    ce.event.registration-per-type): the registrations of
    the instance, and a map from each listener function to the registration last made for it,
    whatever its type. -/
structure RefEv where
  regs : List (String × Nat)
  byListener : List (Nat × String)
deriving DecidableEq, Repr

/-- Adding a listener with an instance in the reference implementation (sec-annex-f-ce-remove;
    compare sec-host-addeventlistener step 2): register it, and record
    the registration for the listener (replacing the one recorded for another type). -/
def addRef (h : RefEv) (t : String) (l : Nat) : RefEv :=
  { regs := h.regs ++ [(t, l)], byListener := (l, t) :: h.byListener.filter (·.1 != l) }

/-- Removing a listener in the reference implementation (sec-annex-f-ce-remove; compare
    sec-host-removeeventlistener step 2): the registration recorded for the
    listener is removed, whatever its type, and the record is deleted. -/
def removeRef (h : RefEv) (_t : String) (l : Nat) : RefEv :=
  match h.byListener.lookup l with
  | some t' => { regs := h.regs.erase (t', l), byListener := h.byListener.filter (·.1 != l) }
  | none => h

/-- The defect of the reference implementation described in the NOTE of
    sec-host-removeeventlistener: adding a listener for `a` and `b` and removing it for `a`
    removes the registration for `b` and keeps the one for `a`, against
    ce.event.registration-per-type (`dispatch_req` keeps exactly the one for `b`). -/
theorem ref_violates_per_type (a b : String) (hab : a ≠ b) (l : Nat) :
    (removeRef (addRef (addRef { regs := [], byListener := [] } a l) b l) a l).regs = [(a, l)] ∧
      (active [] [.create, .add a l, .add b l, .remove a l]) = [(b, l)] := by
  have hba : b ≠ a := fun e => hab e.symm
  simp [addRef, removeRef, active, hab, hba, List.erase]

end SvelteElements.CE.Full
