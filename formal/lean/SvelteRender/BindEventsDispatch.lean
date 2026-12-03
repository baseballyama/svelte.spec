/-
  Annex D.6 (SvelteRender), bindings and events: the dispatch of one DOM event through native
  listeners, managed listeners and event delegation (chapter 12).

  `domDispatch` is the dispatch of the DOM standard (capture phase from the outermost node to the
  target, then the target and, for a bubbling event, the bubble phase outwards; listeners of a
  node in the order in which they were added; the stop propagation flag checked before each
  node), applied to three kinds of listeners:

  * `native`: a listener added with `addEventListener` by user code or by a binding
    (sec-bind-runtime-events);
  * `managed`: a listener added by AddManagedListener (sec-addmanagedlistener), which first runs
    DispatchDelegated with its own node as the boundary;
  * `root`: the delegation listener of a delegation root (sec-createdelegationroot), which runs
    DispatchDelegated (sec-dispatchdelegated).

  `ddel` is DispatchDelegated, with the slots [[DelegationHandledAt]] and [[DelegationStoppedAt]]
  as indices of the event path. JavaScript is not formalized: handlers are values of an arbitrary
  type `V`, and whether a handler sets the stop propagation flag is the parameter `stops`.

  The theorems state the order requirements of sec-event-delegation-requirements:
  `capture_first`, `nonbubbling_no_delegated`, `delegated_path_order`, `native_before_delegated`,
  `stop_confines`, `stop_delegated`, `disabled_skipped`, and the bridge `delegation_eq_dispatch`
  to the dispatch of `SvelteRender/Events.lean`. See spec/93-annex-d-formal/06-render.md,
  sec-annex-d-render-bindings-events.
-/
import SvelteRender.Events

namespace SvelteRender.BindEvents

variable {V : Type}

/-! ## Listeners, nodes and calls -/

/-- A listener of a node of the event path, in the order in which it was added
    (sec-addmanagedlistener, sec-createdelegationroot): a `native` listener added with
    `addEventListener` (by user code, or by a binding, sec-bind-runtime-events), a `managed`
    listener (AddManagedListener), or the delegation listener of a delegation root, which always
    listens in the bubble phase (sec-createdelegationroot step 2.a.i). -/
inductive Lis (V : Type) where
  | native (type : String) (capture : Bool) (h : V)
  | managed (type : String) (capture : Bool) (h : V)
  | root (type : String)

/-- A node of the event path (sec-dispatchdelegated): its listeners in the order in which they
    were added, its delegated handlers (SetDelegatedHandler, sec-setdelegatedhandler: at most one
    per event type; an undefined or null handler is absent), whether it has a truthy `disabled`
    property (event.delegate.disabled), and whether it is the global document or the global object
    (step 7.b of DispatchDelegated). -/
structure DNode (V : Type) where
  listeners : List (Lis V)
  dels : List (String × V)
  disabled : Bool
  global : Bool

/-- The delegated handler of a node for an event type (sec-setdelegatedhandler). -/
def DNode.deleg (n : DNode V) (type : String) : Option V := n.dels.lookup type

/-- The kind of a call of a handler (sec-event-delegation). -/
inductive CallKind where
  | native | managed | delegated
  deriving DecidableEq, Repr

/-- A call of a handler: the handler, the node that is its `this` value and the value of
    `event.currentTarget` while it runs (event.delegate.current-target), the node whose listener
    makes the call, its kind, and whether it is made in the capture phase. -/
structure Call (V : Type) where
  h : V
  node : Nat
  at_ : Nat
  kind : CallKind
  capture : Bool

/-- The state of one dispatch: the calls made so far, the stop propagation flag, and the slots
    [[DelegationHandledAt]] and [[DelegationStoppedAt]] (sec-event-delegation) as indices of the
    event path. -/
structure DSt (V : Type) where
  log : List (Call V)
  stop : Bool
  handledAt : Option Nat
  stoppedAt : Option Nat

/-- The environment of one dispatch: the event path as `composedPath()` gives it (target first,
    sec-dispatchdelegated step 4), the event type, and whether calling a handler sets the stop
    propagation flag (`stopPropagation()`). -/
structure DEnv (V : Type) where
  path : List (DNode V)
  type : String
  stops : V → Bool

/-- Calls a handler (step 13.b.i of DispatchDelegated, sec-dispatchdelegated; step 1.a.ii of the
    listener of AddManagedListener, sec-addmanagedlistener; or a native listener): records the call
    and sets the stop propagation flag when the handler stops propagation (event.delegate.stop). -/
def callH (E : DEnv V) (st : DSt V) (c : Call V) : DSt V :=
  { st with log := st.log ++ [c], stop := st.stop || E.stops c.h }

/-- Whether the node at index `i` is the global document or the global object (step 7.b of
    DispatchDelegated, sec-dispatchdelegated). -/
def isGlobal (E : DEnv V) (i : Nat) : Bool := match E.path[i]? with
  | some n => n.global
  | none => false

/-- One iteration of the loop of step 13 of DispatchDelegated (sec-dispatchdelegated) at the
    node `i`, for the boundary `b`: its delegated handler, unless the node is disabled and is not
    the target (step 13.b). -/
def wstep (E : DEnv V) (b i : Nat) (st : DSt V) : DSt V :=
  match E.path[i]? with
  | some n => match n.deleg E.type with
    | some h => if i == 0 || !n.disabled then callH E st ⟨h, i, b, .delegated, false⟩ else st
    | none => st
  | none => st

/-- The loop of step 13 of DispatchDelegated (sec-dispatchdelegated) over the indices `is` of the
    path, for the boundary `b`; the loop exits once the stop propagation flag is set (step 13.c.ii). -/
def walk (E : DEnv V) (b : Nat) : List Nat → DSt V → DSt V
  | [], st => st
  | i :: is, st => if (wstep E b i st).stop then wstep E b i st else walk E b is (wstep E b i st)

/-- Steps 8-14 of DispatchDelegated (sec-dispatchdelegated) for the boundary `b`, starting at the index `s`, where `was`
    is whether the stop propagation flag was set on entry: nothing when the start is the boundary
    (step 9); otherwise the walk up to the boundary, excluding it, [[DelegationStoppedAt]] set to
    the boundary when a delegated handler stopped propagation (step 13.c.i), and
    [[DelegationHandledAt]] set to the boundary (step 14). -/
def ddelGo (E : DEnv V) (b : Nat) (was : Bool) (st : DSt V) (s : Nat) : DSt V :=
  if s == b then st else
  let st1 := walk E b (List.range' s (b - s)) st
  let st2 := if !was && st1.stop then { st1 with stoppedAt := some b } else st1
  { st2 with handledAt := some b }

/-- The state of DispatchDelegated after step 3 (sec-dispatchdelegated): [[DelegationStoppedAt]]
    is cleared when the stop propagation flag is not set. -/
def ddelEntry (st : DSt V) : DSt V := if st.stop then st else { st with stoppedAt := none }

/-- DispatchDelegated(boundary, event) (sec-dispatchdelegated), for the boundary at index `b` of
    the path. Steps 1-3: an event whose propagation a delegated handler stopped at this boundary is
    not walked again. Step 7: the walk continues from the node where an earlier boundary ended
    (inclusive), and a global boundary only records itself. Steps 8-14: `ddelGo`. -/
def ddel (E : DEnv V) (b : Nat) (st : DSt V) : DSt V :=
  if st.stop && st.stoppedAt == some b then st else
  match st.handledAt with
  | none => ddelGo E b st.stop (ddelEntry st) 0
  | some a => if isGlobal E b then { ddelEntry st with handledAt := some b }
    else ddelGo E b st.stop (ddelEntry st) (if a ≤ b then a else 0)

/-- Step 1.a of the listener of AddManagedListener (sec-addmanagedlistener): DispatchDelegated with
    the node `j` as boundary, unless the listener is a capture listener. -/
def managedPre (E : DEnv V) (j : Nat) (c : Bool) (st : DSt V) : DSt V :=
  if c then st else ddel E j st

/-- Step 1.b of the listener of AddManagedListener (sec-addmanagedlistener): the handler is called unless a delegated
    handler stopped propagation at this node ([[DelegationStoppedAt]]). -/
def managedCall (E : DEnv V) (j : Nat) (c : Bool) (h : V) (st : DSt V) : DSt V :=
  if c || st.stoppedAt != some j then callH E st ⟨h, j, j, .managed, c⟩ else st

/-- Invokes one listener of the node `j` in the phase `cap` (capture when true): a native listener
    calls its handler; a managed listener (sec-addmanagedlistener step 1) first runs
    DispatchDelegated with its node as boundary when it is not a capture listener, and calls its
    handler unless a delegated handler stopped propagation at this node; a delegation listener runs
    DispatchDelegated. -/
def invoke (E : DEnv V) (j : Nat) (cap : Bool) (st : DSt V) : Lis V → DSt V
  | .native t c h => if t == E.type && c == cap then callH E st ⟨h, j, j, .native, c⟩ else st
  | .managed t c h =>
    if t == E.type && c == cap then managedCall E j c h (managedPre E j c st) else st
  | .root t => if t == E.type && !cap then ddel E j st else st

/-- Invokes the listeners of the node `j` in a phase, in the order in which they were added,
    unless the stop propagation flag is set ([DOM, inner invoke](https://dom.spec.whatwg.org/#concept-event-listener-invoke)). -/
def invokeNode (E : DEnv V) (cap : Bool) (st : DSt V) (j : Nat) : DSt V :=
  if st.stop then st else
  match E.path[j]? with
  | some n => n.listeners.foldl (invoke E j cap) st
  | none => st

/-- The initial state of a dispatch: no call, the stop propagation flag unset, and both slots
    [[DelegationHandledAt]] and [[DelegationStoppedAt]] empty (sec-event-delegation). -/
def DSt.init : DSt V := ⟨[], false, none, none⟩

/-- The capture phase ([DOM, dispatch](https://dom.spec.whatwg.org/#concept-event-dispatch),
    sec-event-delegation): the nodes from the outermost to the target, the target included, capture
    listeners only (event.attr.capture, event.delegate.capture-first). -/
def capturePhase (E : DEnv V) (st : DSt V) : DSt V :=
  (List.range E.path.length).reverse.foldl (invokeNode E true) st

/-- The nodes of the bubble phase ([DOM, dispatch](https://dom.spec.whatwg.org/#concept-event-dispatch),
    sec-event-delegation): the target and, for a bubbling event, the nodes outwards
    (event.delegate.bubbles-only). -/
def bubbleNodes (E : DEnv V) (bubbles : Bool) : List Nat :=
  if bubbles then List.range E.path.length else [0]

/-- The bubble phase (sec-event-delegation): listeners that are not capture listeners, at the
    nodes of `bubbleNodes`. -/
def bubblePhase (E : DEnv V) (bubbles : Bool) (st : DSt V) : DSt V :=
  (bubbleNodes E bubbles).foldl (invokeNode E false) st

/-- One dispatch of an event of type `E.type` along the path `E.path` (sec-event-delegation):
    the capture phase, then the target and bubble phases. -/
def domDispatch (E : DEnv V) (bubbles : Bool) : DSt V :=
  bubblePhase E bubbles (capturePhase E DSt.init)

/-- The delegated calls of a log: the calls of step 13.b.i of DispatchDelegated
    (sec-dispatchdelegated, event.delegate.path-order). -/
def delegs (log : List (Call V)) : List (Call V) := log.filter (fun c => c.kind == .delegated)

/-! ## Extensions of the log -/

/-- `st'` extends the log of `st` with calls that satisfy `P`: the calls of a dispatch are only
    ever appended (sec-event-delegation). -/
def Ext (P : Call V → Prop) (st st' : DSt V) : Prop :=
  ∃ new, st'.log = st.log ++ new ∧ ∀ c ∈ new, P c

theorem Ext.refl (P : Call V → Prop) (st : DSt V) : Ext P st st := ⟨[], by simp, by simp⟩

theorem Ext.trans {P : Call V → Prop} {a b c : DSt V} (h1 : Ext P a b) (h2 : Ext P b c) :
    Ext P a c := by
  obtain ⟨n1, e1, p1⟩ := h1
  obtain ⟨n2, e2, p2⟩ := h2
  refine ⟨n1 ++ n2, by rw [e2, e1, List.append_assoc], ?_⟩
  intro x hx
  rcases List.mem_append.mp hx with h | h
  · exact p1 x h
  · exact p2 x h

theorem Ext.mono {P Q : Call V → Prop} {a b : DSt V} (h : Ext P a b) (hpq : ∀ c, P c → Q c) :
    Ext Q a b := by
  obtain ⟨n, e, p⟩ := h
  exact ⟨n, e, fun c hc => hpq c (p c hc)⟩

theorem Ext.callH {P : Call V → Prop} (E : DEnv V) (st : DSt V) (c : Call V) (hc : P c) :
    Ext P st (callH E st c) := ⟨[c], rfl, by simp [hc]⟩

theorem Ext.foldl' {α : Type} {P : Call V → Prop} (f : DSt V → α → DSt V) :
    ∀ (l : List α), (∀ st a, a ∈ l → Ext P st (f st a)) → ∀ (st : DSt V), Ext P st (l.foldl f st)
  | [], _, st => Ext.refl P st
  | a :: l, hf, st => (hf st a (List.mem_cons_self ..)).trans
      (Ext.foldl' f l (fun st b hb => hf st b (List.mem_cons_of_mem a hb)) (f st a))

theorem Ext.foldl {α : Type} {P : Call V → Prop} (f : DSt V → α → DSt V)
    (hf : ∀ st a, Ext P st (f st a)) : ∀ (l : List α) (st : DSt V), Ext P st (l.foldl f st)
  | [], st => Ext.refl P st
  | a :: l, st => (hf st a).trans (Ext.foldl f hf l (f st a))

theorem ddelEntry_log (st : DSt V) : (ddelEntry st).log = st.log := by
  simp only [ddelEntry]; split <;> rfl

theorem ddelEntry_handledAt (st : DSt V) : (ddelEntry st).handledAt = st.handledAt := by
  simp only [ddelEntry]; split <;> rfl

theorem ddelEntry_stop (st : DSt V) : (ddelEntry st).stop = st.stop := by
  simp only [ddelEntry]; split <;> rfl

/-- The calls made by one iteration of the walk: a delegated call of the node, outside the capture
    phase, by the listener of the boundary. -/
theorem wstep_ext (E : DEnv V) (b i : Nat) (st : DSt V) :
    Ext (fun c => c.kind = .delegated ∧ c.capture = false ∧ c.at_ = b ∧ c.node = i) st
      (wstep E b i st) := by
  unfold wstep
  split
  · split
    · split
      · exact Ext.callH E st _ ⟨rfl, rfl, rfl, rfl⟩
      · exact Ext.refl _ st
    · exact Ext.refl _ st
  · exact Ext.refl _ st

/-- The calls made by a walk are delegated calls of nodes of the walk, made outside the capture
    phase, by the listener of the boundary. -/
theorem walk_ext (E : DEnv V) (b : Nat) :
    ∀ (is : List Nat) (st : DSt V), Ext (fun c => c.kind = .delegated ∧ c.capture = false ∧
      c.at_ = b ∧ c.node ∈ is) st (walk E b is st)
  | [], st => Ext.refl _ st
  | i :: is, st => by
    have h1 := (wstep_ext E b i st).mono (P := _) (Q := fun c => c.kind = .delegated ∧
      c.capture = false ∧ c.at_ = b ∧ c.node ∈ i :: is) (fun c ⟨p1, p2, p3, p4⟩ =>
        ⟨p1, p2, p3, by simp [p4]⟩)
    simp only [walk]
    split
    · exact h1
    · refine h1.trans ((walk_ext E b is _).mono ?_)
      intro c ⟨p1, p2, p3, p4⟩
      exact ⟨p1, p2, p3, List.mem_cons_of_mem i p4⟩

theorem ddelGo_ext (E : DEnv V) (b : Nat) (was : Bool) (st : DSt V) (s : Nat) :
    Ext (fun c => c.kind = .delegated ∧ c.capture = false ∧ c.at_ = b ∧ c.node < b) st
      (ddelGo E b was st s) := by
  unfold ddelGo
  split
  · exact Ext.refl _ st
  · obtain ⟨n, e, p⟩ := walk_ext E b (List.range' s (b - s)) st
    refine ⟨n, ?_, ?_⟩
    · simp only; split <;> simp [e]
    · intro c hc
      obtain ⟨p1, p2, p3, p4⟩ := p c hc
      refine ⟨p1, p2, p3, ?_⟩
      rw [List.mem_range'_1] at p4
      omega

/-- The calls made by DispatchDelegated for the boundary `b` are delegated calls of nodes before
    the boundary, outside the capture phase. -/
theorem ddel_ext (E : DEnv V) (b : Nat) (st : DSt V) :
    Ext (fun c => c.kind = .delegated ∧ c.capture = false ∧ c.at_ = b ∧ c.node < b) st
      (ddel E b st) := by
  have e0 : Ext (fun c => c.kind = .delegated ∧ c.capture = false ∧ c.at_ = b ∧ c.node < b)
      st (ddelEntry st) := ⟨[], by simp [ddelEntry_log], by simp⟩
  unfold ddel
  split
  · exact Ext.refl _ st
  · split
    · exact e0.trans (ddelGo_ext E b _ _ 0)
    · split
      · exact ⟨[], by simp [ddelEntry_log], by simp⟩
      · exact e0.trans (ddelGo_ext E b _ _ _)

/-- What one listener calls in a phase: calls of that phase only; and in the capture phase, no
    delegated call. -/
theorem invoke_ext (E : DEnv V) (j : Nat) (cap : Bool) (st : DSt V) (l : Lis V) :
    Ext (fun c => c.capture = cap ∧ (cap = true → c.kind ≠ .delegated) ∧
      (c.kind = .delegated → c.at_ = j ∧ c.node < j) ∧
      (c.kind ≠ .delegated → c.at_ = j ∧ c.node = j)) st (invoke E j cap st l) := by
  cases l with
  | native t c h =>
    simp only [invoke]
    split
    · rename_i hc
      simp only [Bool.and_eq_true, beq_iff_eq] at hc
      exact Ext.callH E st _ ⟨hc.2, by simp, by simp, by simp⟩
    · exact Ext.refl _ st
  | managed t c h =>
    simp only [invoke]
    split
    · rename_i hc
      simp only [Bool.and_eq_true, beq_iff_eq] at hc
      have h1 : Ext (fun c' => c'.capture = cap ∧ (cap = true → c'.kind ≠ .delegated) ∧
          (c'.kind = .delegated → c'.at_ = j ∧ c'.node < j) ∧
          (c'.kind ≠ .delegated → c'.at_ = j ∧ c'.node = j)) st (managedPre E j c st) := by
        unfold managedPre
        split
        · exact Ext.refl _ st
        · rename_i hcf
          refine (ddel_ext E j st).mono ?_
          intro x ⟨p1, p2, p3, p4⟩
          refine ⟨by rw [p2, ← hc.2]; simp at hcf; simp [hcf], ?_, fun _ => ⟨p3, p4⟩,
            fun h => absurd p1 h⟩
          intro hcap; rw [← hc.2] at hcap; exact absurd hcap hcf
      refine h1.trans ?_
      unfold managedCall
      split
      · exact Ext.callH E _ _ ⟨hc.2, by simp, by simp, by simp⟩
      · exact Ext.refl _ _
    · exact Ext.refl _ st
  | root t =>
    simp only [invoke]
    split
    · rename_i hc
      simp only [Bool.and_eq_true, beq_iff_eq, Bool.not_eq_eq_eq_not, Bool.not_true] at hc
      refine (ddel_ext E j st).mono ?_
      intro x ⟨p1, p2, p3, p4⟩
      exact ⟨by rw [p2, hc.2], by rw [hc.2]; simp, fun _ => ⟨p3, p4⟩, fun h => absurd p1 h⟩
    · exact Ext.refl _ st

/-- What the listeners of one node call in a phase. -/
theorem invokeNode_ext (E : DEnv V) (cap : Bool) (st : DSt V) (j : Nat) :
    Ext (fun c => c.capture = cap ∧ (cap = true → c.kind ≠ .delegated) ∧
      (c.kind = .delegated → c.at_ = j ∧ c.node < j) ∧
      (c.kind ≠ .delegated → c.at_ = j ∧ c.node = j)) st (invokeNode E cap st j) := by
  simp only [invokeNode]
  split
  · exact Ext.refl _ st
  · split
    · exact Ext.foldl _ (fun st l => invoke_ext E j cap st l) _ st
    · exact Ext.refl _ st

/-! ## Capture listeners run first -/

/-- **Capture listeners run first** (event.delegate.capture-first, event.attr.capture): the calls
    of a dispatch are the calls of the capture phase, none of which is a delegated handler, followed
    by calls outside the capture phase; so every capture listener, including the handler of an
    event attribute with the `capture` suffix, runs before every delegated handler. -/
theorem capture_first (E : DEnv V) (bubbles : Bool) :
    ∃ A B, (domDispatch E bubbles).log = A ++ B ∧
      (∀ c ∈ A, c.capture = true ∧ c.kind ≠ .delegated) ∧ (∀ c ∈ B, c.capture = false) := by
  have h1 : Ext (fun c => c.capture = true ∧ c.kind ≠ .delegated) DSt.init
      (capturePhase E DSt.init) :=
    Ext.foldl _ (fun st j => (invokeNode_ext E true st j).mono
      (fun c ⟨p1, p2, _, _⟩ => ⟨p1, p2 rfl⟩)) _ _
  have h2 : Ext (fun c => c.capture = false) (capturePhase E DSt.init)
      (domDispatch E bubbles) :=
    Ext.foldl _ (fun st j => (invokeNode_ext E false st j).mono
      (fun c ⟨p1, _, _, _⟩ => p1)) _ _
  obtain ⟨A, eA, pA⟩ := h1
  obtain ⟨B, eB, pB⟩ := h2
  exact ⟨A, B, by rw [eB, eA]; rfl, pA, pB⟩

/-- **Non-bubbling events run no delegated handler** (event.delegate.bubbles-only): when the event
    does not bubble, only the target's listeners run after the capture phase, and
    DispatchDelegated with the target as boundary walks no node; so no delegated handler runs. -/
theorem nonbubbling_no_delegated (E : DEnv V) :
    ∀ c ∈ (domDispatch E false).log, c.kind ≠ .delegated := by
  have h1 : Ext (fun c => c.kind ≠ .delegated) DSt.init (capturePhase E DSt.init) :=
    Ext.foldl _ (fun st j => (invokeNode_ext E true st j).mono
      (fun c ⟨_, p2, _, _⟩ => p2 rfl)) _ _
  have h2 : Ext (fun c => c.kind ≠ .delegated) (capturePhase E DSt.init)
      (domDispatch E false) := by
    simp only [domDispatch, bubblePhase, bubbleNodes, Bool.false_eq_true, ite_false,
      List.foldl_cons, List.foldl_nil]
    refine (invokeNode_ext E false _ 0).mono ?_
    intro c ⟨_, _, p3, _⟩ hd
    exact absurd (p3 hd).2 (Nat.not_lt_zero _)
  obtain ⟨A, eA, pA⟩ := h1
  obtain ⟨B, eB, pB⟩ := h2
  intro c hc
  rw [eB, eA] at hc
  simp only [DSt.init, List.nil_append, List.mem_append] at hc
  rcases hc with h | h
  · exact pA c h
  · exact pB c h

/-! ## Delegated handlers run in path order, at most once -/

/-- The invariant of the bubble phase before the node `j` (sec-dispatchdelegated step 7): the
    delegated calls so far are in strictly increasing path order, and they are calls of nodes
    before [[DelegationHandledAt]], which is not after `j`; without it, there is none. -/
def Inv (j : Nat) (st : DSt V) : Prop :=
  ((delegs st.log).map (·.node)).Pairwise (· < ·) ∧
  match st.handledAt with
  | none => delegs st.log = []
  | some a => a ≤ j ∧ ∀ c ∈ delegs st.log, c.node < a

theorem delegs_append (a b : List (Call V)) : delegs (a ++ b) = delegs a ++ delegs b := by
  simp [delegs, List.filter_append]

theorem wstep_delegs (E : DEnv V) (b i : Nat) (st : DSt V) :
    ∃ n1, (wstep E b i st).log = st.log ++ n1 ∧ (n1.map (·.node)).Sublist [i] ∧
      delegs n1 = n1 := by
  unfold wstep
  split
  · split
    · split
      · exact ⟨[⟨_, i, b, .delegated, false⟩], rfl, by simp, rfl⟩
      · exact ⟨[], by simp, by simp, rfl⟩
    · exact ⟨[], by simp, by simp, rfl⟩
  · exact ⟨[], by simp, by simp, rfl⟩

/-- The delegated calls of a walk over strictly increasing indices are in that order. -/
theorem walk_delegs (E : DEnv V) (b : Nat) :
    ∀ (is : List Nat) (st : DSt V), ∃ new, (walk E b is st).log = st.log ++ new ∧
      (new.map (·.node)).Sublist is ∧ delegs new = new
  | [], st => ⟨[], by simp [walk], by simp, rfl⟩
  | i :: is, st => by
    obtain ⟨n1, e1, s1, d1⟩ := wstep_delegs E b i st
    simp only [walk]
    split
    · exact ⟨n1, e1, s1.trans (List.Sublist.cons_cons i (List.nil_sublist is)), d1⟩
    · obtain ⟨n2, e2, s2, d2⟩ := walk_delegs E b is (wstep E b i st)
      refine ⟨n1 ++ n2, by rw [e2, e1, List.append_assoc], ?_, ?_⟩
      · rw [List.map_append]
        have : [i] ++ is = i :: is := rfl
        rw [← this]
        exact List.Sublist.append s1 s2
      · rw [delegs_append, d1, d2]

theorem ddelGo_inv (E : DEnv V) (j : Nat) (was : Bool) (st : DSt V) (s : Nat)
    (hp : ((delegs st.log).map (·.node)).Pairwise (· < ·))
    (hs : ∀ c ∈ delegs st.log, c.node < s) (hsj : s ≤ j)
    (hbase : s = j → Inv j st) : Inv j (ddelGo E j was st s) := by
  unfold ddelGo
  split
  · rename_i h; simp only [beq_iff_eq] at h; exact hbase h
  · obtain ⟨n, e, sub, dn⟩ := walk_delegs E j (List.range' s (j - s)) st
    have hlog : ∀ st2 : DSt V, st2.log = st.log ++ n → Inv j { st2 with handledAt := some j } := by
      intro st2 hl2
      refine ⟨?_, ?_⟩
      · simp only [hl2, delegs_append, dn, List.map_append]
        rw [List.pairwise_append]
        refine ⟨hp, ((List.pairwise_lt_range' (s := s) (n := j - s)).sublist sub), ?_⟩
        intro a ha b hb
        obtain ⟨c, hc, rfl⟩ := List.mem_map.mp ha
        have := hs c hc
        have hb' := sub.subset hb
        rw [List.mem_range'_1] at hb'
        omega
      · simp only
        refine ⟨Nat.le_refl j, ?_⟩
        intro c hc
        rw [hl2, delegs_append, dn, List.mem_append] at hc
        rcases hc with hc | hc
        · have := hs c hc
          omega
        · have hm : c.node ∈ List.range' s (j - s) := sub.subset (List.mem_map_of_mem hc)
          rw [List.mem_range'_1] at hm
          omega
    simp only
    split
    · exact hlog _ (by simp [e])
    · exact hlog _ e

theorem ddel_inv (E : DEnv V) (j : Nat) (st : DSt V) (h : Inv j st) : Inv j (ddel E j st) := by
  obtain ⟨hp, hh⟩ := h
  have hpe : ((delegs (ddelEntry st).log).map (·.node)).Pairwise (· < ·) := by
    rw [ddelEntry_log]; exact hp
  have hbase : Inv j (ddelEntry st) := by
    refine ⟨hpe, ?_⟩
    rw [ddelEntry_handledAt, ddelEntry_log]; exact hh
  unfold ddel
  split
  · exact ⟨hp, hh⟩
  · split
    · rename_i hn
      simp only [hn] at hh
      exact ddelGo_inv E j _ _ 0 hpe (by rw [ddelEntry_log, hh]; simp) (Nat.zero_le j)
        (fun _ => hbase)
    · rename_i a hn
      simp only [hn] at hh
      split
      · refine ⟨by rw [ddelEntry_log]; exact hp, ?_⟩
        simp only
        refine ⟨Nat.le_refl j, fun c hc => ?_⟩
        rw [ddelEntry_log] at hc
        have := hh.2 c hc
        omega
      · simp only [hh.1, ↓reduceIte]
        exact ddelGo_inv E j _ _ a hpe (by rw [ddelEntry_log]; exact hh.2) hh.1 (fun _ => hbase)

theorem invoke_inv (E : DEnv V) (j : Nat) (st : DSt V) (l : Lis V) (h : Inv j st) :
    Inv j (invoke E j false st l) := by
  have hc : ∀ (s : DSt V) (c : Call V), c.kind ≠ .delegated → Inv j s → Inv j (callH E s c) := by
    intro s c hk ⟨p, q⟩
    have hd : delegs (s.log ++ [c]) = delegs s.log := by
      simp [delegs, List.filter_append, hk]
    refine ⟨?_, ?_⟩
    · simp only [callH]; rw [hd]; exact p
    · simp only [callH]; rw [hd]; exact q
  cases l with
  | native t c hh =>
    simp only [invoke]
    split
    · exact hc _ _ (by simp) h
    · exact h
  | managed t c hh =>
    simp only [invoke]
    split
    · have h1 : Inv j (managedPre E j c st) := by
        unfold managedPre
        split
        · exact h
        · exact ddel_inv E j st h
      unfold managedCall
      split
      · exact hc _ _ (by simp) h1
      · exact h1
    · exact h
  | root t =>
    simp only [invoke]
    split
    · exact ddel_inv E j st h
    · exact h

theorem Inv.mono {j k : Nat} {st : DSt V} (h : Inv j st) (hjk : j ≤ k) : Inv k st := by
  obtain ⟨p, q⟩ := h
  refine ⟨p, ?_⟩
  revert q
  cases st.handledAt with
  | none => exact id
  | some a => exact fun ⟨h1, h2⟩ => ⟨Nat.le_trans h1 hjk, h2⟩

theorem invokeNode_inv (E : DEnv V) (st : DSt V) (j : Nat) (h : Inv j st) :
    Inv j (invokeNode E false st j) := by
  simp only [invokeNode]
  split
  · exact h
  · split
    · rename_i n _
      have : ∀ (ls : List (Lis V)) (s : DSt V), Inv j s → Inv j (ls.foldl (invoke E j false) s) := by
        intro ls
        induction ls with
        | nil => exact fun s h => h
        | cons l ls ih => exact fun s h => ih _ (invoke_inv E j s l h)
      exact this _ _ h
    · exact h

/-- The capture phase makes no delegated call and leaves [[DelegationHandledAt]] empty. -/
theorem capture_inv (E : DEnv V) : Inv 0 (capturePhase E DSt.init) := by
  have key : ∀ (js : List Nat) (st : DSt V), delegs st.log = [] → st.handledAt = none →
      delegs (js.foldl (invokeNode E true) st).log = [] ∧
        (js.foldl (invokeNode E true) st).handledAt = none := by
    intro js
    induction js with
    | nil => exact fun st h1 h2 => ⟨h1, h2⟩
    | cons j js ih =>
      intro st h1 h2
      apply ih
      · obtain ⟨n, e, p⟩ := invokeNode_ext E true st j
        rw [e, delegs_append, h1]
        simp only [List.nil_append, delegs, List.filter_eq_nil_iff, beq_iff_eq]
        exact fun c hc => (p c hc).2.1 rfl
      · simp only [invokeNode]
        split
        · exact h2
        · split
          · have : ∀ (ls : List (Lis V)) (s : DSt V), s.handledAt = none →
                (ls.foldl (invoke E j true) s).handledAt = none := by
              intro ls
              induction ls with
              | nil => exact fun s h => h
              | cons l ls ih2 =>
                intro s hs
                apply ih2
                cases l with
                | native => simp only [invoke]; split <;> simp [callH, hs]
                | managed t c hh =>
                  simp only [invoke]
                  split
                  · rename_i hc
                    simp only [Bool.and_eq_true, beq_iff_eq] at hc
                    simp only [managedCall, managedPre, hc.2]
                    simp [callH, hs]
                  · exact hs
                | root t => simp only [invoke]; simp [hs]
            exact this _ _ h2
          · exact h2
  obtain ⟨h1, h2⟩ := key (List.range E.path.length).reverse DSt.init rfl rfl
  simp only [capturePhase, Inv]
  rw [h1, h2]
  simp

theorem bubble_inv (E : DEnv V) : ∀ (js : List Nat) (st : DSt V) (j0 : Nat),
    js.Pairwise (· ≤ ·) → (∀ j ∈ js, j0 ≤ j) → Inv j0 st →
      ∃ k, Inv k (js.foldl (invokeNode E false) st)
  | [], st, j0, _, _, h => ⟨j0, h⟩
  | j :: js, st, j0, hs, hle, h => by
    have h1 : Inv j (invokeNode E false st j) :=
      invokeNode_inv E st j (h.mono (hle j (List.mem_cons_self ..)))
    rw [List.pairwise_cons] at hs
    exact bubble_inv E js _ j hs.2 hs.1 h1

/-- **Delegated handlers run in path order, each at most once** (event.delegate.path-order,
    event.delegate.nested-roots): in one dispatch, whatever the delegation roots and managed
    listeners on the path, the nodes whose delegated handlers run are in strictly increasing path
    order (from the target outwards), so no delegated handler runs twice. -/
theorem delegated_path_order (E : DEnv V) (bubbles : Bool) :
    ((delegs (domDispatch E bubbles).log).map (·.node)).Pairwise (· < ·) := by
  have hs : (bubbleNodes E bubbles).Pairwise (· ≤ ·) := by
    simp only [bubbleNodes]
    split
    · exact List.pairwise_lt_range.imp Nat.le_of_lt
    · simp
  obtain ⟨k, hk⟩ := bubble_inv E (bubbleNodes E bubbles) _ 0 hs (fun _ _ => Nat.zero_le _)
    (capture_inv E)
  exact hk.1

/-! ## Native and managed listeners run before the delegated handlers of their nodes -/

theorem bubble_inv' (E : DEnv V) : ∀ (js : List Nat) (st : DSt V) (j0 : Nat),
    js.Pairwise (· ≤ ·) → (∀ j ∈ js, j0 ≤ j) → Inv j0 st →
      ∃ k, (k = j0 ∨ k ∈ js) ∧ Inv k (js.foldl (invokeNode E false) st)
  | [], st, j0, _, _, h => ⟨j0, .inl rfl, h⟩
  | j :: js, st, j0, hs, hle, h => by
    have h1 : Inv j (invokeNode E false st j) :=
      invokeNode_inv E st j (h.mono (hle j (List.mem_cons_self ..)))
    rw [List.pairwise_cons] at hs
    obtain ⟨k, hk, hi⟩ := bubble_inv' E js _ j hs.2 hs.1 h1
    refine ⟨k, ?_, hi⟩
    rcases hk with hk | hk
    · exact .inr (hk ▸ List.mem_cons_self ..)
    · exact .inr (List.mem_cons_of_mem j hk)

/-- The log of a dispatch split after the node `j` of the bubble phase: before, only delegated
    calls of nodes before `j`; after, only calls outside the capture phase, and native and managed
    calls of nodes after `j`. -/
theorem split_after (E : DEnv V) (bubbles : Bool) (j : Nat) :
    ∃ L R, (domDispatch E bubbles).log = L ++ R ∧
      (∀ c ∈ L, c.kind = .delegated → c.node < j) ∧
      (∀ c ∈ R, c.capture = false ∧ (c.kind ≠ .delegated → j < c.at_)) := by
  have hs : (bubbleNodes E bubbles).Pairwise (· ≤ ·) := by
    simp only [bubbleNodes]
    split
    · exact List.pairwise_lt_range.imp Nat.le_of_lt
    · simp
  -- the bubble nodes not after `j` come first
  have hsplit : bubbleNodes E bubbles =
      (bubbleNodes E bubbles).filter (· ≤ j) ++ (bubbleNodes E bubbles).filter (fun x => !(x ≤ j)) := by
    have : ∀ (l : List Nat), l.Pairwise (· ≤ ·) →
        l = l.filter (· ≤ j) ++ l.filter (fun x => !(x ≤ j)) := by
      intro l hl
      induction l with
      | nil => rfl
      | cons x l ih =>
        rw [List.pairwise_cons] at hl
        by_cases hx : x ≤ j
        · simp only [List.filter_cons, hx, decide_true, ite_true, List.cons_append,
            Bool.not_true, Bool.false_eq_true, ite_false]
          exact congrArg (x :: ·) (ih hl.2)
        · have hnone : l.filter (· ≤ j) = [] := by
            rw [List.filter_eq_nil_iff]
            intro y hy hyj
            have := hl.1 y hy
            simp at hyj
            omega
          simp only [List.filter_cons, hx, decide_false, Bool.false_eq_true, ite_false,
            Bool.not_false, ite_true, hnone, List.nil_append]
          congr 1
          have : l.filter (fun x => !decide (x ≤ j)) = l := by
            rw [List.filter_eq_self]
            intro y hy
            have := hl.1 y hy
            simp; omega
          rw [this]
    exact this _ hs
  let st0 := capturePhase E DSt.init
  let st1 := ((bubbleNodes E bubbles).filter (· ≤ j)).foldl (invokeNode E false) st0
  have hd : domDispatch E bubbles =
      ((bubbleNodes E bubbles).filter (fun x => !(x ≤ j))).foldl (invokeNode E false) st1 := by
    simp only [domDispatch, bubblePhase, st1, st0]
    conv => lhs; rw [hsplit]
    rw [List.foldl_append]
  -- before: the invariant gives delegated calls before a node not after `j`
  obtain ⟨k, hk, hi⟩ := bubble_inv' E ((bubbleNodes E bubbles).filter (· ≤ j)) st0 0
    (hs.filter _) (fun _ _ => Nat.zero_le _) (capture_inv E)
  have hkj : k ≤ j := by
    rcases hk with hk | hk
    · omega
    · simpa using (List.mem_filter.mp hk).2
  -- after: calls of the nodes after `j`
  have hR : Ext (fun c => c.capture = false ∧ (c.kind ≠ .delegated → j < c.at_)) st1
      (domDispatch E bubbles) := by
    rw [hd]
    apply Ext.foldl'
    intro st x hx
    refine (invokeNode_ext E false st x).mono ?_
    intro c ⟨p1, _, _, p4⟩
    refine ⟨p1, fun hn => ?_⟩
    rw [(p4 hn).1]
    have := (List.mem_filter.mp hx).2
    simp at this
    omega
  obtain ⟨R, eR, pR⟩ := hR
  refine ⟨st1.log, R, eR, ?_, pR⟩
  intro c hc hdel
  obtain ⟨_, hh⟩ := hi
  have hcd : c ∈ delegs st1.log := List.mem_filter.mpr ⟨hc, by simp [hdel]⟩
  revert hh
  cases st1.handledAt with
  | none => intro hh; rw [hh] at hcd; simp at hcd
  | some a => intro ⟨h1, h2⟩; have := h2 c hcd; omega

/-- **Native and managed listeners of a node run before the delegated handlers of that node and
    of the nodes before it** (event.delegate.after-native, event.delegate.same-node,
    bind.runtime.handler-order-delegated, event.attach.after-bindings): every native or managed
    call that comes after the delegated call of a node is a call of a node further out on the
    path. So the listeners that bindings add to their element (native listeners) run before the
    delegated handler of an event attribute of that element, and a native listener on an ancestor
    of the target, below the delegation root, runs before the target's delegated handler. -/
theorem native_before_delegated (E : DEnv V) (bubbles : Bool) (A B : List (Call V)) (c : Call V)
    (h : (domDispatch E bubbles).log = A ++ c :: B) (hc : c.kind = .delegated) :
    ∀ d ∈ B, d.kind ≠ .delegated → c.node < d.at_ := by
  obtain ⟨L, R, e, pL, pR⟩ := split_after E bubbles c.node
  rw [h] at e
  have hB : ∀ d ∈ B, d ∈ R := by
    rcases List.append_eq_append_iff.mp e with ⟨a', hL, hR⟩ | ⟨c', hA, hR⟩
    · cases a' with
      | nil => simp at hR; intro d hd; rw [← hR]; exact List.mem_cons_of_mem _ hd
      | cons x a' =>
        simp only [List.cons_append, List.cons.injEq] at hR
        have : c ∈ L := by rw [hL]; simp [hR.1]
        exact absurd (pL c this hc) (Nat.lt_irrefl _)
    · intro d hd; rw [hR]; simp [hd]
  intro d hd hn
  exact (pR d (hB d hd)).2 hn

/-- **Disabled ancestors** (event.delegate.disabled): the delegated handler of a node with a
    truthy `disabled` property never runs for an event whose target is another node. -/
theorem disabled_skipped (E : DEnv V) (bubbles : Bool) (i : Nat) (n : DNode V)
    (hn : E.path[i]? = some n) (hi : i ≠ 0) (hd : n.disabled = true) :
    ∀ c ∈ (domDispatch E bubbles).log, c.kind = .delegated → c.node ≠ i := by
  -- every delegated call is made by `wstep`, which skips such a node
  have hw : ∀ b k (st : DSt V), Ext (fun c => c.kind = .delegated → c.node ≠ i) st (wstep E b k st) := by
    intro b k st
    unfold wstep
    split
    · rename_i m hm
      split
      · split
        · rename_i hcond
          refine Ext.callH E st _ (fun _ hk => ?_)
          simp only at hk
          subst hk
          rw [hn] at hm
          cases hm
          simp [hi, hd] at hcond
        · exact Ext.refl _ st
      · exact Ext.refl _ st
    · exact Ext.refl _ st
  have hwalk : ∀ b (is : List Nat) (st : DSt V),
      Ext (fun c => c.kind = .delegated → c.node ≠ i) st (walk E b is st) := by
    intro b is
    induction is with
    | nil => exact fun st => Ext.refl _ st
    | cons k is ih =>
      intro st
      simp only [walk]
      split
      · exact hw b k st
      · exact (hw b k st).trans (ih _)
  have hdd : ∀ b (st : DSt V), Ext (fun c => c.kind = .delegated → c.node ≠ i) st (ddel E b st) := by
    intro b st
    have hgo : ∀ was (st0 : DSt V) s, st0.log = st.log →
        Ext (fun c => c.kind = .delegated → c.node ≠ i) st (ddelGo E b was st0 s) := by
      intro was st0 s hl
      have e0 : Ext (fun c => c.kind = .delegated → c.node ≠ i) st st0 := ⟨[], by simp [hl], by simp⟩
      unfold ddelGo
      split
      · exact e0
      · refine e0.trans ?_
        obtain ⟨n', e', p'⟩ := hwalk b (List.range' s (b - s)) st0
        refine ⟨n', ?_, p'⟩
        simp only; split <;> simp [e']
    unfold ddel
    split
    · exact Ext.refl _ st
    · split
      · exact hgo _ _ _ (ddelEntry_log st)
      · split
        · exact ⟨[], by simp [ddelEntry_log], by simp⟩
        · exact hgo _ _ _ (ddelEntry_log st)
  have hinv : ∀ j cap (st : DSt V) (l : Lis V),
      Ext (fun c => c.kind = .delegated → c.node ≠ i) st (invoke E j cap st l) := by
    intro j cap st l
    cases l with
    | native t c h =>
      simp only [invoke]; split
      · exact Ext.callH E st _ (by simp)
      · exact Ext.refl _ st
    | managed t c h =>
      simp only [invoke]; split
      · have h1 : Ext (fun c => c.kind = .delegated → c.node ≠ i) st (managedPre E j c st) := by
          unfold managedPre; split
          · exact Ext.refl _ st
          · exact hdd j st
        refine h1.trans ?_
        unfold managedCall; split
        · exact Ext.callH E _ _ (by simp)
        · exact Ext.refl _ _
      · exact Ext.refl _ st
    | root t =>
      simp only [invoke]; split
      · exact hdd j st
      · exact Ext.refl _ st
  have hnode : ∀ cap (st : DSt V) j,
      Ext (fun c => c.kind = .delegated → c.node ≠ i) st (invokeNode E cap st j) := by
    intro cap st j
    unfold invokeNode
    split
    · exact Ext.refl _ st
    · split
      · exact Ext.foldl _ (fun st l => hinv j cap st l) _ st
      · exact Ext.refl _ st
  have hall := (Ext.foldl _ (fun st j => hnode true st j) (List.range E.path.length).reverse
    DSt.init).trans (Ext.foldl _ (fun st j => hnode false st j) (bubbleNodes E bubbles)
      (capturePhase E DSt.init))
  obtain ⟨n', e', p'⟩ := hall
  intro c hc
  have : (domDispatch E bubbles).log = n' := by
    simp only [domDispatch, bubblePhase]; rw [e']; rfl
  rw [this] at hc
  exact p' c hc

/-! ## stopPropagation confines the dispatch to the current node -/

/-- `st'` extends the log of `st`, and its stop propagation flag is set exactly when it was set in
    `st` or a new call stopped propagation (the flag is never cleared during a dispatch,
    [DOM, stop propagation flag](https://dom.spec.whatwg.org/#stop-propagation-flag);
    sec-event-delegation). -/
def StopEq (E : DEnv V) (st st' : DSt V) : Prop :=
  ∃ new, st'.log = st.log ++ new ∧ st'.stop = (st.stop || new.any (fun c => E.stops c.h))

theorem StopEq.refl (E : DEnv V) (st : DSt V) : StopEq E st st := ⟨[], by simp, by simp⟩

theorem StopEq.trans {E : DEnv V} {a b c : DSt V} (h1 : StopEq E a b) (h2 : StopEq E b c) :
    StopEq E a c := by
  obtain ⟨n1, e1, s1⟩ := h1
  obtain ⟨n2, e2, s2⟩ := h2
  exact ⟨n1 ++ n2, by rw [e2, e1, List.append_assoc], by
    rw [s2, s1, List.any_append, Bool.or_assoc]⟩

theorem StopEq.callH (E : DEnv V) (st : DSt V) (c : Call V) : StopEq E st (callH E st c) :=
  ⟨[c], rfl, by simp [SvelteRender.BindEvents.callH]⟩

theorem StopEq.of_log {E : DEnv V} {st st' : DSt V} (hl : st'.log = st.log)
    (hs : st'.stop = st.stop) : StopEq E st st' := ⟨[], by simp [hl], by simp [hs]⟩

theorem StopEq.foldl {α : Type} {E : DEnv V} (f : DSt V → α → DSt V)
    (hf : ∀ st a, StopEq E st (f st a)) : ∀ (l : List α) (st : DSt V), StopEq E st (l.foldl f st)
  | [], st => StopEq.refl E st
  | a :: l, st => (hf st a).trans (StopEq.foldl f hf l (f st a))

theorem wstep_stopEq (E : DEnv V) (b i : Nat) (st : DSt V) : StopEq E st (wstep E b i st) := by
  unfold wstep
  split
  · split
    · split
      · exact StopEq.callH E st _
      · exact StopEq.refl E st
    · exact StopEq.refl E st
  · exact StopEq.refl E st

theorem walk_stopEq (E : DEnv V) (b : Nat) :
    ∀ (is : List Nat) (st : DSt V), StopEq E st (walk E b is st)
  | [], st => StopEq.refl E st
  | i :: is, st => by
    simp only [walk]
    split
    · exact wstep_stopEq E b i st
    · exact (wstep_stopEq E b i st).trans (walk_stopEq E b is _)

theorem ddel_stopEq (E : DEnv V) (b : Nat) (st : DSt V) : StopEq E st (ddel E b st) := by
  have e0 : StopEq E st (ddelEntry st) := StopEq.of_log (ddelEntry_log st) (ddelEntry_stop st)
  have hgo : ∀ was s, StopEq E st (ddelGo E b was (ddelEntry st) s) := by
    intro was s
    unfold ddelGo
    split
    · exact e0
    · refine e0.trans ?_
      obtain ⟨n, e, hs⟩ := walk_stopEq E b (List.range' s (b - s)) (ddelEntry st)
      refine ⟨n, ?_, ?_⟩ <;> (simp only; split <;> simp [e, hs])
  unfold ddel
  split
  · exact StopEq.refl E st
  · split
    · exact hgo _ _
    · split
      · exact StopEq.of_log (ddelEntry_log st) (ddelEntry_stop st)
      · exact hgo _ _

theorem invoke_stopEq (E : DEnv V) (j : Nat) (cap : Bool) (st : DSt V) (l : Lis V) :
    StopEq E st (invoke E j cap st l) := by
  cases l with
  | native t c h =>
    simp only [invoke]; split
    · exact StopEq.callH E st _
    · exact StopEq.refl E st
  | managed t c h =>
    simp only [invoke]; split
    · have h1 : StopEq E st (managedPre E j c st) := by
        unfold managedPre; split
        · exact StopEq.refl E st
        · exact ddel_stopEq E j st
      refine h1.trans ?_
      unfold managedCall; split
      · exact StopEq.callH E _ _
      · exact StopEq.refl E _
    · exact StopEq.refl E st
  | root t =>
    simp only [invoke]; split
    · exact ddel_stopEq E j st
    · exact StopEq.refl E st

theorem invokeNode_stopEq (E : DEnv V) (cap : Bool) (st : DSt V) (j : Nat) :
    StopEq E st (invokeNode E cap st j) := by
  unfold invokeNode
  split
  · exact StopEq.refl E st
  · split
    · exact StopEq.foldl _ (fun st l => invoke_stopEq E j cap st l) _ st
    · exact StopEq.refl E st

/-- One node in one phase of the dispatch (`invokeNode`, sec-event-delegation). -/
def phaseStep (E : DEnv V) (st : DSt V) (x : Nat × Bool) : DSt V := invokeNode E x.2 st x.1

/-- The nodes of a dispatch with their phases (sec-event-delegation): the capture phase, then the
    bubble phase. -/
def phases (E : DEnv V) (bubbles : Bool) : List (Nat × Bool) :=
  (List.range E.path.length).reverse.map (·, true) ++ (bubbleNodes E bubbles).map (·, false)

theorem domDispatch_phases (E : DEnv V) (bubbles : Bool) :
    domDispatch E bubbles = (phases E bubbles).foldl (phaseStep E) DSt.init := by
  simp only [domDispatch, bubblePhase, capturePhase, phases, List.foldl_append, List.foldl_map,
    phaseStep]

theorem fold_first_stop (E : DEnv V) : ∀ (xs : List (Nat × Bool)) (st : DSt V),
    st.stop = false → ∀ (A B : List (Call V)) (c : Call V),
    (xs.foldl (phaseStep E) st).log = st.log ++ (A ++ c :: B) → E.stops c.h = true →
    (∀ d ∈ A, E.stops d.h = false) → ∀ d ∈ B, d.at_ = c.at_ ∧ d.capture = c.capture
  | [], st, _, A, B, c, h, _, _ => by simp at h
  | x :: xs, st, hst, A, B, c, h, hc, hA => by
    simp only [List.foldl_cons] at h
    obtain ⟨n1, e1, s1⟩ := invokeNode_stopEq E x.2 st x.1
    obtain ⟨n1', e1', p1⟩ := invokeNode_ext E x.2 st x.1
    have hn : n1' = n1 := by rw [e1] at e1'; exact (List.append_cancel_left e1').symm
    subst hn
    have hp1 : ∀ d ∈ n1', d.at_ = x.1 ∧ d.capture = x.2 := by
      intro d hd
      obtain ⟨q1, _, q3, q4⟩ := p1 d hd
      by_cases hk : d.kind = .delegated
      · exact ⟨(q3 hk).1, q1⟩
      · exact ⟨(q4 hk).1, q1⟩
    cases hs1 : (phaseStep E st x).stop with
    | true =>
      -- the stop propagation flag is set: the remaining nodes are skipped
      have hid : ∀ (ys : List (Nat × Bool)) (s : DSt V), s.stop = true →
          ys.foldl (phaseStep E) s = s := by
        intro ys
        induction ys with
        | nil => exact fun s _ => rfl
        | cons y ys ih =>
          intro s hs
          simp only [List.foldl_cons]
          have : phaseStep E s y = s := by simp [phaseStep, invokeNode, hs]
          rw [this]; exact ih s hs
      rw [hid xs _ hs1] at h
      simp only [phaseStep] at h
      rw [e1] at h
      have h' := List.append_cancel_left h
      intro d hd
      have hcm : c ∈ n1' := by rw [h']; simp
      have hdm : d ∈ n1' := by rw [h']; simp [hd]
      rw [(hp1 d hdm).1, (hp1 c hcm).1, (hp1 d hdm).2, (hp1 c hcm).2]
      exact ⟨rfl, rfl⟩
    | false =>
      have hno : n1'.any (fun c => E.stops c.h) = false := by
        simp only [phaseStep] at hs1
        rw [s1, hst] at hs1; simpa using hs1
      obtain ⟨n2, e2, _⟩ := StopEq.foldl (phaseStep E) (fun s y => invokeNode_stopEq E y.2 s y.1)
        xs (phaseStep E st x)
      rw [e2] at h
      simp only [phaseStep] at h
      rw [e1, List.append_assoc] at h
      have h' := List.append_cancel_left h
      have hrest : ∀ A', n2 = A' ++ c :: B → (∀ d ∈ A', E.stops d.h = false) →
          ∀ d ∈ B, d.at_ = c.at_ ∧ d.capture = c.capture := fun A' hn2 hA'' =>
        fold_first_stop E xs _ hs1 A' B c
          (by rw [e2]; simp only [phaseStep]; rw [e1, hn2, List.append_assoc]) hc hA''
      rcases List.append_eq_append_iff.mp h' with ⟨a', hA', hR⟩ | ⟨c', hA', hR⟩
      · exact hrest a' hR (fun d hd => hA d (by rw [hA']; simp [hd]))
      · cases c' with
        | nil =>
          simp only [List.append_nil] at hA'
          simp only [List.nil_append] at hR
          exact hrest [] hR.symm (by simp)
        | cons y c'' =>
          simp only [List.cons_append, List.cons.injEq] at hR
          have : c ∈ n1' := by rw [hA', hR.1]; simp
          have := List.any_eq_false.mp hno c this
          rw [hc] at this; exact absurd this (by simp)

/-- **stopPropagation confines the dispatch to the current node** (event.delegate.stop,
    event.delegate.native-stop, event.special.after-delegated, svelte-window.event.capture): after
    the first call that stops propagation, every call is a call of a listener of the same node in
    the same phase; no listener of another node runs, so neither do the delegated handlers that a
    listener further out would run, nor the listeners of `document` and `window`. -/
theorem stop_confines (E : DEnv V) (bubbles : Bool) (A B : List (Call V)) (c : Call V)
    (h : (domDispatch E bubbles).log = A ++ c :: B) (hc : E.stops c.h = true)
    (hA : ∀ d ∈ A, E.stops d.h = false) : ∀ d ∈ B, d.at_ = c.at_ ∧ d.capture = c.capture := by
  rw [domDispatch_phases] at h
  exact fold_first_stop E _ DSt.init rfl A B c (by simpa [DSt.init] using h) hc hA

/-! ## A delegated handler that stops propagation ends the delegated handlers -/

/-- Where the first call that satisfies `p` of `A ++ c :: B` lies relative to a split `n1 ++ n2`
    of the same list. -/
theorem split_mid {α : Type} {n1 n2 A B : List α} {c : α} (h : n1 ++ n2 = A ++ c :: B) :
    (∃ a', A = n1 ++ a' ∧ n2 = a' ++ c :: B) ∨ (∃ c'', n1 = A ++ c :: c'' ∧ B = c'' ++ n2) := by
  rcases List.append_eq_append_iff.mp h with ⟨a', hA, hR⟩ | ⟨c', hA, hR⟩
  · exact Or.inl ⟨a', hA, hR⟩
  · cases c' with
    | nil =>
      simp only [List.append_nil] at hA
      simp only [List.nil_append] at hR
      exact Or.inl ⟨[], by simp [hA], by simp [hR]⟩
    | cons y c'' =>
      simp only [List.cons_append, List.cons.injEq] at hR
      obtain ⟨rfl, rfl⟩ := hR
      exact Or.inr ⟨c'', hA, rfl⟩

/-- One iteration of the walk calls at most one handler. -/
theorem wstep_log (E : DEnv V) (b i : Nat) (st : DSt V) :
    (wstep E b i st).log = st.log ∨ ∃ x, (wstep E b i st).log = st.log ++ [x] := by
  unfold wstep
  split
  · split
    · split
      · exact Or.inr ⟨_, rfl⟩
      · exact Or.inl rfl
    · exact Or.inl rfl
  · exact Or.inl rfl

/-- No call of a log whose calls do not stop propagation stops propagation. -/
theorem no_stop_of_flag (E : DEnv V) {l : List (Call V)} (h : l.any (fun c => E.stops c.h) = false) :
    ∀ d ∈ l, E.stops d.h = false := by
  intro d hd
  have := List.any_eq_false.mp h d hd
  simpa using this

/-- The walk of DispatchDelegated exits right after a delegated handler that stops propagation
    (step 13.c). -/
theorem walk_fresh (E : DEnv V) (b : Nat) : ∀ (is : List Nat) (st : DSt V), st.stop = false →
    ∀ (A B : List (Call V)) (c : Call V), (walk E b is st).log = st.log ++ (A ++ c :: B) →
    E.stops c.h = true → (∀ d ∈ A, E.stops d.h = false) → B = [] ∧ (walk E b is st).stop = true
  | [], st, _, A, B, c, h, _, _ => by simp [walk] at h
  | i :: is, st, hs, A, B, c, h, hc, hA => by
    obtain ⟨n1, e1, s1⟩ := wstep_stopEq E b i st
    simp only [walk] at h ⊢
    split
    · rename_i hw
      rw [ite_eq_left hw] at h
      refine ⟨?_, hw⟩
      rcases wstep_log E b i st with hl | ⟨x, hl⟩
      · rw [hl] at h; simp at h
      · rw [hl] at h
        have h' := List.append_cancel_left h
        have := congrArg List.length h'
        simp only [List.length_append, List.length_cons, List.length_nil] at this
        exact List.eq_nil_of_length_eq_zero (by omega)
    · rename_i hw
      rw [ite_eq_right hw] at h
      have hw' : (wstep E b i st).stop = false := by simpa using hw
      have hn1 : n1.any (fun c => E.stops c.h) = false := by
        rw [s1, hs] at hw'; simpa using hw'
      obtain ⟨n2, e2, _⟩ := walk_stopEq E b is (wstep E b i st)
      rw [e2, e1, List.append_assoc] at h
      have h' := List.append_cancel_left h
      rcases split_mid h' with ⟨a', hA', hR⟩ | ⟨c'', hn, _⟩
      · exact walk_fresh E b is _ hw' a' B c (by rw [e2, hR]) hc
          (fun d hd => hA d (by rw [hA']; simp [hd]))
      · have := no_stop_of_flag E hn1 c (by rw [hn]; simp)
        rw [hc] at this; exact absurd this (by simp)

/-- When a delegated handler stops propagation during steps 8-14 of DispatchDelegated, it is the
    last call and [[DelegationStoppedAt]] is set to the boundary (step 13.c.i). -/
theorem ddelGo_fresh (E : DEnv V) (b : Nat) (st : DSt V) (s : Nat) (hs : st.stop = false)
    (A B : List (Call V)) (c : Call V) (h : (ddelGo E b false st s).log = st.log ++ (A ++ c :: B))
    (hc : E.stops c.h = true) (hA : ∀ d ∈ A, E.stops d.h = false) :
    B = [] ∧ (ddelGo E b false st s).stop = true ∧ (ddelGo E b false st s).stoppedAt = some b := by
  unfold ddelGo at h ⊢
  split at h
  · simp at h
  · rename_i hsb
    simp only [hsb, Bool.false_eq_true, ite_false]
    have hlog : (if (!false && (walk E b (List.range' s (b - s)) st).stop) = true then
        { walk E b (List.range' s (b - s)) st with stoppedAt := some b }
        else walk E b (List.range' s (b - s)) st).log = (walk E b (List.range' s (b - s)) st).log := by
      split <;> rfl
    simp only at h
    rw [hlog] at h
    obtain ⟨hB, hw⟩ := walk_fresh E b _ st hs A B c h hc hA
    refine ⟨hB, ?_, ?_⟩ <;> simp [hw]

/-- The same for DispatchDelegated (sec-dispatchdelegated) entered with the flag unset. -/
theorem ddel_fresh (E : DEnv V) (b : Nat) (st : DSt V) (hs : st.stop = false)
    (A B : List (Call V)) (c : Call V) (h : (ddel E b st).log = st.log ++ (A ++ c :: B))
    (hc : E.stops c.h = true) (hA : ∀ d ∈ A, E.stops d.h = false) :
    B = [] ∧ (ddel E b st).stop = true ∧ (ddel E b st).stoppedAt = some b := by
  have he : ddelEntry st = { st with stoppedAt := none } := by simp [ddelEntry, hs]
  unfold ddel at h ⊢
  simp only [hs, Bool.false_and, Bool.false_eq_true, ite_false] at h ⊢
  split at h
  · rw [he] at h ⊢
    exact ddelGo_fresh E b { st with stoppedAt := none } 0 hs A B c h hc hA
  · split at h
    · simp [he] at h
    · rename_i hg
      simp only [hg, Bool.false_eq_true, ite_false]
      rw [he] at h ⊢
      exact ddelGo_fresh E b { st with stoppedAt := none } _ hs A B c h hc hA

/-- The same for a listener entered with the flag unset: a managed listener does not call its
    handler after a delegated handler stopped propagation at its node (sec-addmanagedlistener
    step 1.b). -/
theorem invoke_fresh (E : DEnv V) (j : Nat) (cap : Bool) (st : DSt V) (l : Lis V)
    (hs : st.stop = false) (A B : List (Call V)) (c : Call V)
    (h : (invoke E j cap st l).log = st.log ++ (A ++ c :: B)) (hk : c.kind = .delegated)
    (hc : E.stops c.h = true) (hA : ∀ d ∈ A, E.stops d.h = false) :
    B = [] ∧ (invoke E j cap st l).stop = true ∧ (invoke E j cap st l).stoppedAt = some j := by
  have hnew : ∀ x : Call V, x.kind ≠ .delegated → ∀ s : DSt V, s.log ++ [x] = s.log ++ (A ++ c :: B) →
      False := by
    intro x hx s hl
    have h' := List.append_cancel_left hl
    have : c ∈ [x] := by rw [h']; simp
    simp only [List.mem_singleton] at this
    subst this; exact hx hk
  cases l with
  | native t c' h' =>
    simp only [invoke] at h ⊢
    split at h
    · exact (hnew _ (by simp) st h).elim
    · simp at h
  | managed t c' h' =>
    simp only [invoke] at h ⊢
    split at h
    · rename_i hcond
      rw [ite_eq_left hcond]
      cases hcc : c'
      · -- a bubble-phase managed listener: DispatchDelegated, then the handler
        simp only [hcc, managedPre, Bool.false_eq_true, ite_false] at h ⊢
        obtain ⟨n1, e1, _⟩ := ddel_stopEq E j st
        unfold managedCall at h ⊢
        simp only [Bool.false_or] at h ⊢
        split at h
        · rename_i hne
          simp only [callH] at h
          rw [e1, List.append_assoc] at h
          have h2 := List.append_cancel_left h
          rcases split_mid h2 with ⟨a', _, hR⟩ | ⟨c'', hn, hB⟩
          · have : c ∈ [(⟨h', j, j, .managed, false⟩ : Call V)] := by rw [hR]; simp
            simp only [List.mem_singleton] at this
            subst this; simp at hk
          · have := ddel_fresh E j st hs A c'' c (by rw [e1, hn]) hc hA
            rw [this.2.2] at hne; simp at hne
        · rename_i hne
          rw [ite_eq_right hne]
          rw [e1] at h
          have h2 := List.append_cancel_left h
          exact ddel_fresh E j st hs A B c (by rw [e1, h2]) hc hA
      · simp only [hcc, managedPre, managedCall, ite_true, Bool.true_or] at h ⊢
        exact (hnew _ (by simp) st h).elim
    · simp at h
  | root t =>
    simp only [invoke] at h ⊢
    split at h
    · rename_i hcond
      rw [ite_eq_left hcond]
      exact ddel_fresh E j st hs A B c h hc hA
    · simp at h

/-- Once a delegated handler stopped propagation at the boundary `j`, the listeners of `j` run no
    delegated handler (sec-dispatchdelegated step 2, sec-addmanagedlistener step 1.b). -/
theorem invoke_stopped (E : DEnv V) (j : Nat) (cap : Bool) (st : DSt V) (l : Lis V)
    (hs : st.stop = true) (ha : st.stoppedAt = some j) :
    (invoke E j cap st l).stop = true ∧ (invoke E j cap st l).stoppedAt = some j ∧
      ∃ new, (invoke E j cap st l).log = st.log ++ new ∧ ∀ d ∈ new, d.kind ≠ .delegated := by
  have hd : ddel E j st = st := by simp [ddel, hs, ha]
  have hcall : ∀ x : Call V, x.kind ≠ .delegated →
      (callH E st x).stop = true ∧ (callH E st x).stoppedAt = some j ∧
      ∃ new, (callH E st x).log = st.log ++ new ∧ ∀ d ∈ new, d.kind ≠ .delegated :=
    fun x hx => ⟨by simp [callH, hs], ha, [x], rfl, by simpa using hx⟩
  have hid : st.stop = true ∧ st.stoppedAt = some j ∧
      ∃ new, st.log = st.log ++ new ∧ ∀ d ∈ new, d.kind ≠ .delegated :=
    ⟨hs, ha, [], by simp, by simp⟩
  cases l with
  | native t c h =>
    simp only [invoke]; split
    · exact hcall _ (by simp)
    · exact hid
  | managed t c h =>
    simp only [invoke]; split
    · cases c
      · simp only [managedPre, managedCall, Bool.false_eq_true, ite_false, hd, Bool.false_or, ha]
        simp [hid]
      · simp only [managedPre, managedCall, ite_true, Bool.true_or]
        exact hcall _ (by simp)
    · exact hid
  | root t =>
    simp only [invoke]; split
    · rw [hd]; exact hid
    · exact hid

/-- The stop propagation flag of a state is set exactly when a call of its log stopped
    propagation (the flag is set by `stopPropagation()` and never cleared during a dispatch,
    [DOM, stop propagation flag](https://dom.spec.whatwg.org/#stop-propagation-flag)). -/
def StopFlag (E : DEnv V) (st : DSt V) : Prop := st.stop = st.log.any (fun c => E.stops c.h)

/-- When the first call of the log that stops propagation is a delegated handler, no delegated
    handler runs after it, the stop propagation flag is set and [[DelegationStoppedAt]] is the
    boundary of that handler (sec-dispatchdelegated steps 2 and 13.c, event.delegate.stop). -/
def Clean (E : DEnv V) (st : DSt V) : Prop :=
  ∀ (A B : List (Call V)) (c : Call V), st.log = A ++ c :: B → c.kind = .delegated →
    E.stops c.h = true → (∀ d ∈ A, E.stops d.h = false) →
    (∀ d ∈ B, d.kind ≠ .delegated) ∧ st.stop = true ∧ st.stoppedAt = some c.at_

/-- `StopEq` preserves `StopFlag`. -/
theorem StopFlag.of_stopEq {E : DEnv V} {st st' : DSt V} (hf : StopFlag E st) (h : StopEq E st st') :
    StopFlag E st' := by
  obtain ⟨n, e, s⟩ := h
  unfold StopFlag at hf ⊢
  rw [s, e, hf, List.any_append]

/-- The listeners of one node in one phase preserve `StopFlag` and `Clean`. -/
theorem invokeNode_clean (E : DEnv V) (cap : Bool) (st : DSt V) (j : Nat) (hf : StopFlag E st)
    (hc : Clean E st) : StopFlag E (invokeNode E cap st j) ∧ Clean E (invokeNode E cap st j) := by
  refine ⟨hf.of_stopEq (invokeNode_stopEq E cap st j), ?_⟩
  unfold invokeNode
  split
  · exact hc
  · rename_i hst
    have hst' : st.stop = false := by simpa using hst
    have hno : ∀ d ∈ st.log, E.stops d.h = false := by
      unfold StopFlag at hf; rw [hst'] at hf; exact no_stop_of_flag E hf.symm
    split
    · rename_i n _
      -- the invariant of the listeners of the node `j`
      let R : DSt V → Prop := fun s => StopFlag E s ∧ Clean E s ∧
        ∃ new, s.log = st.log ++ new ∧ ∀ d ∈ new, d.at_ = j
      have hR : ∀ (ls : List (Lis V)) (s : DSt V), R s → R (ls.foldl (invoke E j cap) s) := by
        intro ls
        induction ls with
        | nil => exact fun s h => h
        | cons l ls ih =>
          intro s ⟨sf, sc, new, en, pn⟩
          apply ih
          obtain ⟨n1, e1, s1⟩ := invoke_stopEq E j cap s l
          obtain ⟨n1', e1', p1⟩ := invoke_ext E j cap s l
          have hn : n1' = n1 := by rw [e1] at e1'; exact (List.append_cancel_left e1').symm
          subst hn
          have pat : ∀ d ∈ n1', d.at_ = j := by
            intro d hd
            obtain ⟨_, _, q3, q4⟩ := p1 d hd
            by_cases hk : d.kind = .delegated
            · exact (q3 hk).1
            · exact (q4 hk).1
          refine ⟨sf.of_stopEq ⟨n1', e1, s1⟩, ?_, new ++ n1', by rw [e1, en, List.append_assoc], ?_⟩
          · intro A B c h hk hcs hA
            rw [e1] at h
            cases hss : s.stop with
            | false =>
              have hsn : ∀ d ∈ s.log, E.stops d.h = false := by
                unfold StopFlag at sf; rw [hss] at sf; exact no_stop_of_flag E sf.symm
              rcases split_mid h with ⟨a', hA', hR⟩ | ⟨c'', hn, _⟩
              · obtain ⟨hB, h2, h3⟩ := invoke_fresh E j cap s l hss a' B c (by rw [e1, hR]) hk hcs
                  (fun d hd => hA d (by rw [hA']; simp [hd]))
                have : c.at_ = j := pat c (by rw [hR]; simp)
                refine ⟨by simp [hB], h2, by rw [h3, this]⟩
              · have := hsn c (by rw [hn]; simp)
                rw [hcs] at this; exact absurd this (by simp)
            | true =>
              have hex : s.log.any (fun c => E.stops c.h) = true := by
                unfold StopFlag at sf; rw [← sf, hss]
              rcases split_mid h with ⟨a', hA', _⟩ | ⟨c'', hn, hB⟩
              · obtain ⟨y, hy, hys⟩ := List.any_eq_true.mp hex
                have := hA y (by rw [hA']; simp [hy])
                simp [this] at hys
              · obtain ⟨q1, _, q3⟩ := sc A c'' c hn hk hcs hA
                have hcj : c.at_ = j := by
                  have hcm : c ∈ s.log := by rw [hn]; simp
                  rw [en] at hcm
                  rcases List.mem_append.mp hcm with hm | hm
                  · have := hno c hm; rw [hcs] at this; exact absurd this (by simp)
                  · exact pn c hm
                rw [hcj] at q3
                obtain ⟨r1, r2, new2, e2, p2⟩ := invoke_stopped E j cap s l hss q3
                rw [e1] at e2
                have := List.append_cancel_left e2
                subst this
                refine ⟨?_, r1, by rw [r2, hcj]⟩
                intro d hd
                rw [hB] at hd
                rcases List.mem_append.mp hd with hm | hm
                · exact q1 d hm
                · exact p2 d hm
          · intro d hd
            rcases List.mem_append.mp hd with hm | hm
            · exact pn d hm
            · exact pat d hm
      exact (hR n.listeners st ⟨hf, hc, [], by simp, by simp⟩).2.1
    · exact hc

/-- A dispatch satisfies `StopFlag` and `Clean`. -/
theorem domDispatch_clean (E : DEnv V) (bubbles : Bool) :
    StopFlag E (domDispatch E bubbles) ∧ Clean E (domDispatch E bubbles) := by
  rw [domDispatch_phases]
  have : ∀ (xs : List (Nat × Bool)) (st : DSt V), StopFlag E st ∧ Clean E st →
      StopFlag E (xs.foldl (phaseStep E) st) ∧ Clean E (xs.foldl (phaseStep E) st) := by
    intro xs
    induction xs with
    | nil => exact fun _ h => h
    | cons x xs ih =>
      intro st ⟨h1, h2⟩
      exact ih _ (invokeNode_clean E x.2 st x.1 h1 h2)
  apply this
  refine ⟨rfl, ?_⟩
  intro A B c h
  simp [DSt.init] at h

/-- **A delegated handler that stops propagation ends the delegated handlers** (event.delegate.stop,
    event.delegate.stop-managed): after the first call that stops propagation, when it is a
    delegated handler, no delegated handler runs for the rest of the dispatch (neither those of the
    nodes further out, nor those that another delegation listener or a managed listener would
    run); with `stop_confines`, the only calls after it are listeners of its boundary node in the
    bubble phase. -/
theorem stop_delegated (E : DEnv V) (bubbles : Bool) (A B : List (Call V)) (c : Call V)
    (h : (domDispatch E bubbles).log = A ++ c :: B) (hk : c.kind = .delegated)
    (hc : E.stops c.h = true) (hA : ∀ d ∈ A, E.stops d.h = false) :
    ∀ d ∈ B, d.kind ≠ .delegated :=
  ((domDispatch_clean E bubbles).2 A B c h hk hc hA).1

/-! ## Delegation computes the dispatch of `SvelteRender/Events.lean` -/

/-- The node of an element of a component for the event type `type`: its event attribute, if any,
    is a delegated handler (event.attach.delegated, SetDelegatedHandler), not a listener. -/
def elNode (type : String) (d : EData V) : DNode V :=
  ⟨[], ((handlersOf type d).head?.map (fun h => (type, h))).toList, false, false⟩

/-- A node without listeners or delegated handlers (the nodes between the mount target and
    `body`, sec-createdelegationroot). -/
def plainNode : DNode V := ⟨[], [], false, false⟩

/-- The mount target: a delegation root (sec-createdelegationroot). -/
def rootNode (type : String) : DNode V := ⟨[.root type], [], false, false⟩

/-- `body`, `document` or `window` with the managed listeners of the event attributes of
    `svelte:body`, `svelte:document` or `svelte:window` (sec-event-special-elements), in the order
    in which they were added, then the further listeners `extra` (the delegation listener of the
    document, added by `mount` after the component was instantiated). -/
def specialNode (type : String) (d : EData V) (global : Bool) (extra : List (Lis V)) : DNode V :=
  ⟨(handlersOf type d).map (.managed type false) ++ extra, [], false, global⟩

/-- The event path of a delegated event type dispatched on an element of a mounted component
    (sec-createdelegationroot): the elements from the target outwards, the mount target, `gap`
    nodes up to `body`, then `body`, `document` (a delegation root too) and `window`. -/
def appPath (type : String) (els : List (EData V)) (gap : Nat) (body doc win : EData V) :
    List (DNode V) :=
  els.map (elNode type) ++ rootNode type :: (List.replicate gap plainNode ++
    [specialNode type body false [], specialNode type doc true [.root type],
     specialNode type win true []])

theorem dispatch_any (stops : V → Bool) (type : String) :
    ∀ ds : List (EData V), (dispatch stops type ds).any stops = (allHandlers type ds).any stops
  | [] => rfl
  | d :: ds => by
    simp only [dispatch, allHandlers, List.flatMap_cons, List.any_append]
    cases h : (handlersOf type d).any stops
    · simp only [Bool.false_eq_true, ite_false, Bool.false_or]
      exact dispatch_any stops type ds
    · simp

/-- Invoking a node without listeners of the event type in a phase changes nothing. -/
theorem invokeNode_nil (E : DEnv V) (cap : Bool) (st : DSt V) (j : Nat) (n : DNode V)
    (hn : E.path[j]? = some n) (hl : n.listeners = []) : invokeNode E cap st j = st := by
  simp [invokeNode, hn, hl]

/-- A walk over nodes without delegated handlers changes nothing. -/
theorem walk_nil (E : DEnv V) (b : Nat) :
    ∀ (is : List Nat) (st : DSt V), (∀ i ∈ is, ∀ n, E.path[i]? = some n → n.deleg E.type = none) →
      walk E b is st = st
  | [], st, _ => rfl
  | i :: is, st, h => by
    have hw : wstep E b i st = st := by
      unfold wstep
      split
      · rename_i n hn
        rw [h i (List.mem_cons_self ..) n hn]
      · rfl
    simp only [walk, hw]
    split
    · rfl
    · exact walk_nil E b is st (fun k hk => h k (List.mem_cons_of_mem i hk))

/-- The managed listeners `hs` of the node `j`, in the bubble phase, from a state in which
    DispatchDelegated with `j` as boundary makes no call and leaves [[DelegationStoppedAt]] other
    than `j` (an invariant `I`): every handler is called, in order. -/
theorem managed_fold (E : DEnv V) (j : Nat) (I : DSt V → Prop)
    (hI : ∀ s, I s → (ddel E j s).log = s.log ∧ (ddel E j s).stop = s.stop ∧
      (ddel E j s).stoppedAt ≠ some j ∧ I (ddel E j s))
    (hc : ∀ s c, I s → I (callH E s c)) :
    ∀ (hs : List V) (s : DSt V), I s →
      ((hs.map (Lis.managed E.type false)).foldl (invoke E j false) s).log.map (·.h) =
        s.log.map (·.h) ++ hs ∧
      ((hs.map (Lis.managed E.type false)).foldl (invoke E j false) s).stop =
        (s.stop || hs.any E.stops) ∧
      I ((hs.map (Lis.managed E.type false)).foldl (invoke E j false) s)
  | [], s, h => ⟨by simp, by simp, h⟩
  | x :: hs, s, h => by
    obtain ⟨h1, h2, h3, h4⟩ := hI s h
    have hstep : invoke E j false s (.managed E.type false x) =
        callH E (ddel E j s) ⟨x, j, j, .managed, false⟩ := by
      simp only [invoke, beq_self_eq_true, Bool.and_self, ite_true, managedPre,
        Bool.false_eq_true, ite_false, managedCall, Bool.false_or]
      have h3' : ((ddel E j s).stoppedAt != some j) = true := by simpa using h3
      simp only [h3', ite_true]
    simp only [List.map_cons, List.foldl_cons, hstep]
    obtain ⟨r1, r2, r3⟩ := managed_fold E j I hI hc hs _ (hc _ _ h4)
    refine ⟨?_, ?_, r3⟩
    · rw [r1]; simp [callH, h1]
    · rw [r2]; simp [callH, h2, Bool.or_assoc]

theorem getElem?_appPath_el (type : String) (els : List (EData V)) (gap : Nat)
    (body doc win : EData V) (i : Nat) (hi : i < els.length) :
    (appPath type els gap body doc win)[i]? = some (elNode type els[i]) := by
  simp only [appPath]
  rw [List.getElem?_append_left (by simpa using hi)]
  simp [hi]

theorem getElem?_appPath_root (type : String) (els : List (EData V)) (gap : Nat)
    (body doc win : EData V) :
    (appPath type els gap body doc win)[els.length]? = some (rootNode type) := by
  simp [appPath]

theorem getElem?_appPath_gap (type : String) (els : List (EData V)) (gap : Nat)
    (body doc win : EData V) (t : Nat) (ht : t < gap) :
    (appPath type els gap body doc win)[els.length + 1 + t]? = some plainNode := by
  simp only [appPath]
  rw [List.getElem?_append_right (by simp; omega)]
  simp only [List.length_map, show els.length + 1 + t - els.length = t + 1 by omega,
    List.getElem?_cons_succ]
  rw [List.getElem?_append_left (by simpa using ht)]
  simp [ht]

theorem getElem?_appPath_special (type : String) (els : List (EData V)) (gap : Nat)
    (body doc win : EData V) (k : Nat) :
    (appPath type els gap body doc win)[els.length + 1 + gap + k]? =
      [specialNode type body false [], specialNode type doc true [.root type],
       specialNode type win true []][k]? := by
  simp only [appPath]
  rw [List.getElem?_append_right (by simp; omega)]
  simp only [List.length_map, show els.length + 1 + gap + k - els.length = (gap + k) + 1 by omega,
    List.getElem?_cons_succ]
  rw [List.getElem?_append_right (by simp)]
  simp

theorem appPath_length (type : String) (els : List (EData V)) (gap : Nat)
    (body doc win : EData V) :
    (appPath type els gap body doc win).length = els.length + 1 + gap + 3 := by
  simp [appPath]; omega

/-- The walk of the delegation root over the elements of the component is the dispatch of
    `SvelteRender/Events.lean` along them. -/
theorem walk_els (E : DEnv V) (els : List (EData V)) (gap : Nat) (body doc win : EData V)
    (hp : E.path = appPath E.type els gap body doc win)
    (h1 : ∀ d ∈ els, (handlersOf E.type d).length ≤ 1) :
    ∀ (k i : Nat) (st : DSt V), i + k = els.length → st.stop = false →
      (walk E els.length (List.range' i k) st).log.map (·.h) =
        st.log.map (·.h) ++ dispatch E.stops E.type (els.drop i) ∧
      (walk E els.length (List.range' i k) st).stop =
        (dispatch E.stops E.type (els.drop i)).any E.stops ∧
      (walk E els.length (List.range' i k) st).handledAt = st.handledAt ∧
      (walk E els.length (List.range' i k) st).stoppedAt = st.stoppedAt
  | 0, i, st, hik, hs => by
    have : els.drop i = [] := List.drop_eq_nil_of_le (by omega)
    simp [walk, this, dispatch, hs]
  | k + 1, i, st, hik, hs => by
    have hi : i < els.length := by omega
    have hdrop : els.drop i = els[i] :: els.drop (i + 1) := List.drop_eq_getElem_cons hi
    have hn : E.path[i]? = some (elNode E.type els[i]) := by
      rw [hp]; exact getElem?_appPath_el E.type els gap body doc win i hi
    have hlen := h1 els[i] (List.getElem_mem hi)
    simp only [List.range'_succ, walk]
    -- the step at the element `i`
    have hw : (wstep E els.length i st).log.map (·.h) = st.log.map (·.h) ++ handlersOf E.type els[i] ∧
        (wstep E els.length i st).stop = (handlersOf E.type els[i]).any E.stops ∧
        (wstep E els.length i st).handledAt = st.handledAt ∧
        (wstep E els.length i st).stoppedAt = st.stoppedAt := by
      unfold wstep
      rw [hn]
      simp only [elNode, DNode.deleg]
      cases hh : handlersOf E.type els[i] with
      | nil => simp [hs]
      | cons x xs =>
        cases xs with
        | nil => simp [callH, hs]
        | cons y ys => rw [hh] at hlen; simp at hlen
    rw [hdrop]
    simp only [dispatch]
    split
    · rename_i hst
      rw [hw.2.1] at hst
      simp only [hst, ite_true, List.append_nil]
      exact ⟨hw.1, by rw [hw.2.1, hst], hw.2.2⟩
    · rename_i hst
      have hst' : (handlersOf E.type els[i]).any E.stops = false := by
        rw [hw.2.1] at hst; simpa using hst
      simp only [hst', Bool.false_eq_true, ite_false]
      obtain ⟨r1, r2, r3, r4⟩ := walk_els E els gap body doc win hp h1 k (i + 1) _ (by omega)
        (by rw [hw.2.1, hst'])
      refine ⟨by rw [r1, hw.1, List.append_assoc], ?_, by rw [r3, hw.2.2.1],
        by rw [r4, hw.2.2.2]⟩
      rw [r2, List.any_append, hst', Bool.false_or]

/-- **Delegation computes the dispatch of `SvelteRender/Events.lean`** (sec-dispatchdelegated,
    sec-addmanagedlistener, event.delegate.path-order, event.delegate.stop,
    event.special.after-delegated): for a bubbling event of a delegated type without capture
    listeners, dispatched on an element of a mounted component, whose elements have at most one
    event attribute for the type (an element has at most one delegated handler per type) and no
    `disabled` property, the handlers that the DOM dispatch with the delegation root at the mount
    target, the managed listeners of `svelte:body`, `svelte:document` and `svelte:window`, and the
    delegation listener of the document calls are exactly those of `dispatch` along the path of the
    elements followed by `body`, `document` and `window`. -/
theorem delegation_eq_dispatch' (E : DEnv V) (els : List (EData V))
    (gap : Nat) (body doc win : EData V) (hp : E.path = appPath E.type els gap body doc win)
    (hne : els ≠ []) (h1 : ∀ d ∈ els, (handlersOf E.type d).length ≤ 1) :
    (domDispatch E true).log.map (·.h) = dispatch E.stops E.type (els ++ [body, doc, win]) := by
  have hm : 0 < els.length := List.length_pos_iff.mpr hne
  let m := els.length
  let b := m + 1 + gap
  have hb0 : E.path[b + 0]? = some (specialNode E.type body false []) := by
    rw [hp, show b + 0 = els.length + 1 + gap + 0 from rfl, getElem?_appPath_special]; rfl
  have hb1 : E.path[b + 1]? = some (specialNode E.type doc true [.root E.type]) := by
    rw [hp, show b + 1 = els.length + 1 + gap + 1 from rfl, getElem?_appPath_special]; rfl
  have hb2 : E.path[b + 2]? = some (specialNode E.type win true []) := by
    rw [hp, show b + 2 = els.length + 1 + gap + 2 from rfl, getElem?_appPath_special]; rfl
  -- every listener is a bubble-phase managed listener or a delegation listener
  have hcapnode : ∀ (st : DSt V) (j : Nat), invokeNode E true st j = st := by
    intro st j
    unfold invokeNode
    split
    · rfl
    · split
      · rename_i n hn
        rw [hp] at hn
        have hmem : n ∈ appPath E.type els gap body doc win := List.mem_of_getElem? hn
        have hl : ∀ l ∈ n.listeners, invoke E j true st l = st := by
          intro l hl
          simp only [appPath, List.mem_append, List.mem_map, List.mem_cons, List.mem_replicate,
            List.not_mem_nil, or_false] at hmem
          rcases hmem with ⟨d, _, rfl⟩ | rfl | ⟨_, rfl⟩ | rfl | rfl | rfl
          · simp [elNode] at hl
          · simp only [rootNode, List.mem_cons, List.not_mem_nil, or_false] at hl
            subst hl; simp [invoke]
          · simp [plainNode] at hl
          · simp only [specialNode, List.mem_append, List.mem_map, List.not_mem_nil, or_false] at hl
            obtain ⟨h, _, rfl⟩ := hl; simp [invoke]
          · simp only [specialNode, List.mem_append, List.mem_map, List.mem_cons, List.not_mem_nil,
              or_false] at hl
            rcases hl with ⟨h, _, rfl⟩ | rfl <;> simp [invoke]
          · simp only [specialNode, List.mem_append, List.mem_map, List.not_mem_nil, or_false] at hl
            obtain ⟨h, _, rfl⟩ := hl; simp [invoke]
        have : ∀ (ls : List (Lis V)) (s : DSt V), s = st → (∀ l ∈ ls, invoke E j true st l = st) →
            ls.foldl (invoke E j true) s = st := by
          intro ls
          induction ls with
          | nil => intro s hs _; exact hs
          | cons l ls ih =>
            intro s hs hall
            subst hs
            simp only [List.foldl_cons, hall l (List.mem_cons_self ..)]
            exact ih _ rfl (fun l' hl' => hall l' (List.mem_cons_of_mem l hl'))
        exact this _ _ rfl hl
      · rfl
  have hcap : capturePhase E DSt.init = DSt.init := by
    have : ∀ (js : List Nat) (st : DSt V), js.foldl (invokeNode E true) st = st := by
      intro js
      induction js with
      | nil => intro st; rfl
      | cons j js ih => intro st; simp only [List.foldl_cons, hcapnode]; exact ih st
    exact this _ _
  -- the bubble phase, node by node
  have hlen : E.path.length = m + 1 + gap + 3 := by rw [hp]; exact appPath_length E.type els gap body doc win
  have hrange : List.range E.path.length = List.range' 0 m ++ [m] ++ List.range' (m + 1) gap ++
      [b + 0, b + 1, b + 2] := by
    rw [hlen, List.range_eq_range']
    have e1 : List.range' 0 (m + 1 + gap + 3) = List.range' 0 m ++ List.range' m (1 + gap + 3) := by
      have := (List.range'_append_1 (s := 0) (m := m) (n := 1 + gap + 3)).symm
      rw [Nat.zero_add] at this
      rw [← this]; congr 1; omega
    have e2 : List.range' m (1 + gap + 3) = [m] ++ List.range' (m + 1) (gap + 3) := by
      rw [show 1 + gap + 3 = (gap + 3) + 1 by omega, List.range'_succ]; rfl
    have e3 : List.range' (m + 1) (gap + 3) = List.range' (m + 1) gap ++ List.range' b 3 :=
      (List.range'_append_1 (s := m + 1) (m := gap) (n := 3)).symm
    rw [e1, e2, e3]
    simp [List.range'_succ, b, List.append_assoc]
  have hnil : ∀ (is : List Nat) (st : DSt V), (∀ i ∈ is, ∃ n, E.path[i]? = some n ∧ n.listeners = []) →
      is.foldl (invokeNode E false) st = st := by
    intro is
    induction is with
    | nil => intro st _; rfl
    | cons i is ih =>
      intro st h
      obtain ⟨n, hn, hl⟩ := h i (List.mem_cons_self ..)
      simp only [List.foldl_cons, invokeNode_nil E false st i n hn hl]
      exact ih st (fun k hk => h k (List.mem_cons_of_mem i hk))
  have hseg1 : (List.range' 0 m).foldl (invokeNode E false) DSt.init = DSt.init :=
    hnil _ _ (fun i hi => by
      rw [List.mem_range'_1] at hi
      exact ⟨_, by rw [hp]; exact getElem?_appPath_el E.type els gap body doc win i (by omega), rfl⟩)
  have hseg3 : ∀ st : DSt V, (List.range' (m + 1) gap).foldl (invokeNode E false) st = st :=
    fun st => hnil _ _ (fun i hi => by
      rw [List.mem_range'_1] at hi
      have := getElem?_appPath_gap E.type els gap body doc win (i - (m + 1)) (by omega)
      rw [show els.length + 1 + (i - (m + 1)) = i by omega] at this
      exact ⟨_, by rw [hp]; exact this, rfl⟩)
  -- the delegation listener of the mount target
  obtain ⟨w1, w2, w3, w4⟩ := walk_els E els gap body doc win hp (fun d hd => h1 d hd) m 0
    DSt.init (by omega) rfl
  have hroot : invokeNode E false DSt.init m = ddelGo E m false DSt.init 0 := by
    have hr : E.path[m]? = some (rootNode E.type) := by
      rw [hp]; exact getElem?_appPath_root E.type els gap body doc win
    simp only [invokeNode, DSt.init, Bool.false_eq_true, ite_false, hr, rootNode,
      List.foldl_cons, List.foldl_nil, invoke, beq_self_eq_true, Bool.not_false, Bool.and_self,
      ite_true, ddel, Bool.false_and]
    rfl
  have hgo0 : (0 == m) = false := by simp; omega
  -- the rest of the dispatch once the stop propagation flag is set
  have hstopped : ∀ (is : List Nat) (st : DSt V), st.stop = true →
      is.foldl (invokeNode E false) st = st := by
    intro is
    induction is with
    | nil => intro st _; rfl
    | cons i is ih => intro st hs; simp only [List.foldl_cons, invokeNode, hs, ite_true]; exact ih st hs
  have hdisp : dispatch E.stops E.type (els ++ [body, doc, win]) =
      dispatch E.stops E.type els ++ (if (dispatch E.stops E.type els).any E.stops then [] else
        handlersOf E.type body ++ (if (handlersOf E.type body).any E.stops then [] else
          handlersOf E.type doc ++ (if (handlersOf E.type doc).any E.stops then [] else
            handlersOf E.type win ++ (if (handlersOf E.type win).any E.stops then [] else [])))) := by
    rw [dispatch_append, dispatch_any]
    rfl
  rw [hdisp]
  have hbub : (domDispatch E true) = ((List.range' 0 m ++ [m] ++ List.range' (m + 1) gap ++
      [b + 0, b + 1, b + 2]).foldl (invokeNode E false) DSt.init) := by
    simp only [domDispatch, hcap, bubblePhase, bubbleNodes, ite_true]
    rw [hrange]
  rw [hbub]
  simp only [List.foldl_append, hseg1, List.foldl_cons, List.foldl_nil, hroot]
  unfold ddelGo
  simp only [hgo0, Bool.false_eq_true, ite_false, Nat.sub_zero, Bool.not_false, Bool.true_and]
  generalize hW : walk E els.length (List.range' 0 els.length) DSt.init = W at w1 w2 w3 w4 ⊢
  simp only [List.drop_zero, DSt.init, List.map_nil, List.nil_append] at w1 w2 w3 w4
  have hW3 : W.handledAt = none := w3
  have hW4 : W.stoppedAt = none := w4
  cases hWs : W.stop with
  | true =>
    have hw2 : (dispatch E.stops E.type els).any E.stops = true := by rw [← w2, hWs]
    simp only [hw2, ite_true, List.append_nil]
    simp [hseg3, invokeNode, w1]
  | false =>
    have hw2 : (dispatch E.stops E.type els).any E.stops = false := by rw [← w2, hWs]
    simp only [hw2, Bool.false_eq_true, ite_false]
    rw [hseg3]
    -- body
    have hglob : ∀ k : Nat, ∀ n, E.path[k]? = some n → isGlobal E k = n.global := by
      intro k n hn; simp [isGlobal, hn]
    let Ib : DSt V → Prop := fun s => s.stoppedAt = none ∧ (s.handledAt = some m ∨ s.handledAt = some (b + 0))
    have hIb : ∀ s, Ib s → (ddel E (b + 0) s).log = s.log ∧ (ddel E (b + 0) s).stop = s.stop ∧
        (ddel E (b + 0) s).stoppedAt ≠ some (b + 0) ∧ Ib (ddel E (b + 0) s) := by
      intro s ⟨hs1, hs2⟩
      have hg : isGlobal E (b + 0) = false := by rw [hglob _ _ hb0]; rfl
      have hne' : (s.stop && s.stoppedAt == some (b + 0)) = false := by simp [hs1]
      have hentry : ddelEntry s = s := by
        unfold ddelEntry; split
        · rfl
        · cases s; simp_all
      rcases hs2 with hs2 | hs2
      · have hmb : m ≤ b + 0 := by omega
        have hmb' : (m == b + 0) = false := by simp; omega
        have hw : walk E (b + 0) (List.range' m (b + 0 - m)) s = s := by
          apply walk_nil
          intro i hi n hn
          rw [List.mem_range'_1] at hi
          by_cases him : i = m
          · subst him; rw [hp, getElem?_appPath_root] at hn; cases hn; rfl
          · have := getElem?_appPath_gap E.type els gap body doc win (i - (m + 1)) (by omega)
            rw [show els.length + 1 + (i - (m + 1)) = i by omega] at this
            rw [hp, this] at hn; cases hn; rfl
        simp only [ddel, hne', Bool.false_eq_true, ite_false, hs2, hg, hmb, ite_true, ddelGo,
          hmb', hentry, hw]
        cases hst : s.stop <;> simp [hs1, hst] <;> exact ⟨rfl, .inr rfl⟩
      · simp only [ddel, hne', Bool.false_eq_true, ite_false, hs2, hg, Nat.le_refl, ite_true,
          ddelGo, beq_self_eq_true, hentry]
        exact ⟨trivial, trivial, by simp [hs1], hs1, .inr hs2⟩
    have hcb : ∀ s c, Ib s → Ib (callH E s c) := fun s c h => h
    -- document and window
    let Ig : DSt V → Prop := fun s => s.stoppedAt = none ∧ s.handledAt.isSome
    have hIg : ∀ j n, E.path[j]? = some n → n.global = true → ∀ s, Ig s →
        (ddel E j s).log = s.log ∧ (ddel E j s).stop = s.stop ∧
        (ddel E j s).stoppedAt ≠ some j ∧ Ig (ddel E j s) := by
      intro j n hn hgl s ⟨hs1, hs2⟩
      have hg : isGlobal E j = true := by rw [hglob _ _ hn, hgl]
      have hne' : (s.stop && s.stoppedAt == some j) = false := by simp [hs1]
      have hentry : ddelEntry s = s := by
        unfold ddelEntry; split
        · rfl
        · cases s; simp_all
      obtain ⟨a, ha⟩ := Option.isSome_iff_exists.mp hs2
      simp only [ddel, hne', Bool.false_eq_true, ite_false, ha, hg, ite_true, hentry]
      exact ⟨trivial, trivial, by simp [hs1], hs1, rfl⟩
    have hcg : ∀ s c, Ig s → Ig (callH E s c) := fun s c h => h
    -- the state after the mount target
    generalize hS : ({ W with handledAt := some m } : DSt V) = S
    have hSl : S.log = W.log := by rw [← hS]
    have hSs : S.stop = false := by rw [← hS]; exact hWs
    have hSI : Ib S := by rw [← hS]; exact ⟨hW4, .inl rfl⟩
    have hbody : invokeNode E false S (b + 0) =
        ((handlersOf E.type body).map (Lis.managed E.type false)).foldl (invoke E (b + 0) false) S := by
      have hb0' : E.path[b]? = some (specialNode E.type body false []) := hb0
      simp [invokeNode, hSs, hb0', specialNode]
    obtain ⟨r1, r2, r3⟩ := managed_fold E (b + 0) Ib hIb hcb (handlersOf E.type body) S hSI
    rw [hbody]
    generalize hB1 : ((handlersOf E.type body).map (Lis.managed E.type false)).foldl
      (invoke E (b + 0) false) S = B1 at r1 r2 r3
    rw [hSl, w1] at r1
    rw [hSs, Bool.false_or] at r2
    cases hbs : (handlersOf E.type body).any E.stops with
    | true =>
      simp only [ite_true, List.append_nil]
      have hB1s : B1.stop = true := by rw [r2, hbs]
      simp [invokeNode, hB1s, r1]
    | false =>
      simp only [Bool.false_eq_true, ite_false]
      have hB1s : B1.stop = false := by rw [r2, hbs]
      have hB1I : Ig B1 := by
        refine ⟨r3.1, ?_⟩
        rcases r3.2 with h | h <;> simp [h]
      -- document
      have hdoc : invokeNode E false B1 (b + 1) = invoke E (b + 1) false
          (((handlersOf E.type doc).map (Lis.managed E.type false)).foldl (invoke E (b + 1) false) B1)
          (.root E.type) := by
        simp [invokeNode, hB1s, hb1, specialNode, List.foldl_append]
      obtain ⟨d1, d2, d3⟩ := managed_fold E (b + 1) Ig (hIg _ _ hb1 rfl) hcg
        (handlersOf E.type doc) B1 hB1I
      rw [hdoc]
      generalize hD1 : ((handlersOf E.type doc).map (Lis.managed E.type false)).foldl
        (invoke E (b + 1) false) B1 = D1 at d1 d2 d3
      obtain ⟨e1, e2, _, e4⟩ := hIg _ _ hb1 rfl D1 d3
      have hroot2 : invoke E (b + 1) false D1 (.root E.type) = ddel E (b + 1) D1 := by
        simp [invoke]
      rw [hroot2]
      generalize hD2 : ddel E (b + 1) D1 = D2 at e1 e2 e4
      rw [r1, List.append_assoc] at d1
      rw [hB1s, Bool.false_or] at d2
      cases hds : (handlersOf E.type doc).any E.stops with
      | true =>
        simp only [ite_true, List.append_nil]
        have hD2s : D2.stop = true := by rw [e2, d2, hds]
        simp [invokeNode, hD2s]
        rw [e1, d1]
      | false =>
        simp only [Bool.false_eq_true, ite_false]
        have hD2s : D2.stop = false := by rw [e2, d2, hds]
        -- window
        have hwin : invokeNode E false D2 (b + 2) =
            ((handlersOf E.type win).map (Lis.managed E.type false)).foldl (invoke E (b + 2) false) D2 := by
          simp [invokeNode, hD2s, hb2, specialNode]
        obtain ⟨v1, v2, _⟩ := managed_fold E (b + 2) Ig (hIg _ _ hb2 rfl) hcg
          (handlersOf E.type win) D2 e4
        rw [hwin, v1, e1, d1]
        cases hws : (handlersOf E.type win).any E.stops <;> simp
theorem delegation_eq_dispatch (stops : V → Bool) (type : String) (els : List (EData V))
    (gap : Nat) (body doc win : EData V) (hne : els ≠ [])
    (h1 : ∀ d ∈ els, (handlersOf type d).length ≤ 1) :
    (domDispatch ⟨appPath type els gap body doc win, type, stops⟩ true).log.map (·.h) =
      dispatch stops type (els ++ [body, doc, win]) :=
  delegation_eq_dispatch' ⟨appPath type els gap body doc win, type, stops⟩ els gap body doc win
    rfl hne h1

end SvelteRender.BindEvents
