/-
  Annex D.12 (SvelteElements), package "19-custom-elements-05": component events of hosted instances
  in a document (ce.event.dispatcher, ce.event.dispatcher-not-dom, sec-custom-element-events,
  sec-createeventdispatcher).

  The document has nodes with an event path each (the node, then its ancestors), any of which can be a
  host. Every node has its DOM listeners; a host has the state of `Full/Events.lean` ([[PendingListeners]],
  the registrations of its instance, its DOM listeners), here also with the destruction of an instance.
  One function, `emit`, gives the calls of a component event dispatched by the instance of a host and of
  a DOM event dispatched on a node, each with the event object that the listener gets.
-/
import SvelteElements.Full.Events
import SvelteElements.Host

namespace SvelteElements.Pkg19CustomElements05

open SvelteElements SvelteElements.CE SvelteElements.CE.Full

variable {V : Type}

/-! ## Documents -/

/-- A document: the state of each node. For a node that is not a host only `dom` is used. -/
abbrev Doc := Nat → EvHost

/-- The nodes of a program: which are hosts, and the event path of each: the node itself, then its
    ancestors (DOM, get the parent). -/
structure Tree where
  isHost : Nat → Bool
  path : Nat → List Nat

/-- A document whose nodes have no listener, and whose hosts have no instance. -/
def Doc.new : Doc := fun _ => EvHost.new

/-- An operation of a program: `node.addEventListener(type, listener)`,
    `node.removeEventListener(type, listener)`, the creation of the instance of a host, and its
    destruction. -/
inductive DocOp where
  | add (node : Nat) (type : String) (listener : Nat)
  | remove (node : Nat) (type : String) (listener : Nat)
  | create (node : Nat)
  | destroy (node : Nat)
deriving DecidableEq, Repr

/-- The destruction of an instance (sec-host-disconnected step 2.a): its registrations go with it. -/
def destroyL (h : EvHost) : EvHost := { h with inst := false, regs := [] }

/-- `addEventListener` of a node that is not a host (DOM: an identical listener is not added again). -/
def addPlain (h : EvHost) (t : String) (l : Nat) : EvHost :=
  { h with dom := if h.dom.contains (t, l) then h.dom else h.dom ++ [(t, l)] }

/-- An operation on the state of its node (sec-host-addeventlistener, sec-host-removeeventlistener,
    sec-host-connected steps 16 and 17, sec-host-disconnected). -/
def opNode (host : Bool) (h : EvHost) : DocOp → EvHost
  | .add _ t l => if host then addL h t l else addPlain h t l
  | .remove _ t l => if host then removeReq h t l else { h with dom := h.dom.erase (t, l) }
  | .create _ => if host then createE h else h
  | .destroy _ => if host then destroyL h else h

/-- The node of an operation. -/
def DocOp.node : DocOp → Nat
  | .add n _ _ | .remove n _ _ | .create n | .destroy n => n

/-- Run a program on a document. -/
def runDoc (T : Tree) : Doc → List DocOp → Doc
  | D, [] => D
  | D, o :: os => runDoc T (fun n => if n = o.node then opNode (T.isHost n) (D n) o else D n) os

/-! ## Events -/

/-- An event object, as far as a listener sees it: whether it is a CustomEvent, its type, detail,
    `bubbles` and `cancelable`. -/
structure Event (V : Type) where
  custom : Bool
  type : String
  detail : V
  bubbles : Bool
  cancelable : Bool

/-- `new CustomEvent(type, { detail, bubbles, cancelable })` (DOM; Web IDL gives the member `detail` its
    default value null when it is undefined). -/
def customEvent (O : Oracle V) (t : String) (d : V) (bubbles cancelable : Bool) : Event V :=
  ⟨true, t, if O.isUndefined d then O.null else d, bubbles, cancelable⟩

/-- What is dispatched: a component event, by a call `dispatch(type, detail)` of a dispatcher of the
    instance of the host `host` (sec-createeventdispatcher), or a DOM event, by
    `node.dispatchEvent(new CustomEvent(type, { detail, bubbles }))`. -/
inductive Emission (V : Type) where
  | component (host : Nat) (type : String) (detail : V)
  | dom (node : Nat) (type : String) (detail : V) (bubbles : Bool)

/-- A call of a listener that was added to a node, with the event. -/
structure Call (V : Type) where
  node : Nat
  listener : Nat
  event : Event V

/-- The listeners that an emission reaches, in order: for a component event the registrations of the
    instance for the type (sec-addcomponenteventlistener; none without an instance), for a DOM event
    the DOM listeners of the target and, when it bubbles, of its ancestors (DOM dispatch). -/
def reached (T : Tree) (D : Doc) : Emission V → List (Nat × Nat)
  | .component h t _ => (dispatchC (D h) t).map fun l => (h, l)
  | .dom n t _ bubbles =>
    ((T.path n).filter fun m => m == n || bubbles).flatMap fun m => (dispatchDom (D m) t).map fun l => (m, l)

/-- The event object of an emission. -/
def Emission.event (O : Oracle V) : Emission V → Event V
  | .component _ t d => customEvent O t d false false
  | .dom _ t d bubbles => customEvent O t d bubbles false

/-- The calls of listeners that an emission makes: each gets the same event object. -/
def emit (O : Oracle V) (T : Tree) (D : Doc) (e : Emission V) : List (Call V) :=
  (reached T D e).map fun p => ⟨p.1, p.2, e.event O⟩

/-! ## Which listeners a component event calls -/

/-- The state of the listener `(t, l)` of a host: registered with an instance, pending without one. -/
def Held (h : EvHost) (t : String) (l : Nat) : Prop :=
  (h.inst = true → (t, l) ∈ h.regs) ∧ (h.inst = false → (t, l) ∈ h.pending)

theorem mem_erase_ne' {a b : String × Nat} {l : List (String × Nat)} (h : a ≠ b) (ha : a ∈ l) :
    a ∈ l.erase b := (List.mem_erase_of_ne h).mpr ha

theorem held_op (h : EvHost) (t : String) (l : Nat) (o : DocOp) (hh : Held h t l)
    (h1 : ∀ n, o ≠ .remove n t l) (h2 : ∀ n, o ≠ .destroy n) : Held (opNode true h o) t l := by
  obtain ⟨a, b⟩ := hh
  cases o with
  | add n t' l' =>
    refine ⟨fun e => ?_, fun e => ?_⟩ <;> simp only [opNode, addL, ↓reduceIte] at e ⊢
    · simp [e, a e]
    · simp [b e]
  | remove n t' l' =>
    have hne : (t, l) ≠ (t', l') := by rintro ⟨⟩; exact h1 n rfl
    refine ⟨fun e => ?_, fun e => ?_⟩ <;> simp only [opNode, removeReq, removeSpec, ↓reduceIte] at e ⊢
    · simp only [e, ↓reduceIte]; exact mem_erase_ne' hne (a e)
    · exact mem_erase_ne' hne (b e)
  | create n =>
    simp only [opNode, ↓reduceIte]
    unfold createE
    split
    · exact ⟨a, b⟩
    · rename_i e
      exact ⟨fun _ => List.mem_append.mpr (.inr (b (by simpa using e))), fun e => by simp at e⟩
  | destroy n => exact absurd rfl (h2 n)

theorem held_run (T : Tree) (h : Nat) (hh : T.isHost h = true) (t : String) (l : Nat) :
    ∀ (ops : List DocOp) (D : Doc), Held (D h) t l → DocOp.remove h t l ∉ ops →
      DocOp.destroy h ∉ ops → Held (runDoc T D ops h) t l
  | [], _, hd, _, _ => hd
  | o :: ops, D, hd, h1, h2 => by
    simp only [List.mem_cons, not_or] at h1 h2
    refine held_run T h hh t l ops _ ?_ h1.2 h2.2
    split
    · rename_i hn
      rw [hh]
      refine held_op _ t l o hd (fun n e => ?_) (fun n e => ?_)
      · subst e; simp only [DocOp.node] at hn; subst hn; exact h1.1 rfl
      · subst e; simp only [DocOp.node] at hn; subst hn; exact h2.1 rfl
    · exact hd

theorem runDoc_append (T : Tree) : ∀ (a b : List DocOp) (D : Doc),
    runDoc T D (a ++ b) = runDoc T (runDoc T D a) b
  | [], _, _ => rfl
  | _ :: a, b, _ => runDoc_append T a b _

/-- ce.event.dispatcher: take any program in which `l` is added to the host `h` for the type `t`, and is
    not removed for `t` afterwards, and in which the instance of `h` that exists at the end has not
    been preceded, since that addition, by the destruction of an earlier instance. The listener may have
    been added before or after the creation of the instance (`ops` and `ops'` contain the creations).
    A component event of type `t` that this instance dispatches then calls `l`, with a CustomEvent of
    type `t` whose detail is the dispatched detail (null for undefined, the default of the member
    `detail` of CustomEventInit) and which neither bubbles nor is cancelable. -/
theorem dispatcher_calls (O : Oracle V) (T : Tree) (ops ops' : List DocOp) (h : Nat)
    (hh : T.isHost h = true) (t : String) (l : Nat) (hr : DocOp.remove h t l ∉ ops')
    (hd : DocOp.destroy h ∉ ops')
    (hi : (runDoc T Doc.new (ops ++ .add h t l :: ops') h).inst = true) (d : V) :
    ∃ ev, (⟨h, l, ev⟩ : Call V) ∈ emit O T (runDoc T Doc.new (ops ++ .add h t l :: ops')) (.component h t d) ∧
      ev.custom = true ∧ ev.type = t ∧ ev.bubbles = false ∧ ev.cancelable = false ∧
      (O.isUndefined d = false → ev.detail = d) ∧ (O.isUndefined d = true → ev.detail = O.null) := by
  refine ⟨customEvent O t d false false, ?_, rfl, rfl, rfl, rfl, fun hu => by simp [customEvent, hu],
    fun hu => by simp [customEvent, hu]⟩
  have hheld : Held (runDoc T Doc.new (ops ++ .add h t l :: ops') h) t l := by
    rw [runDoc_append]
    refine held_run T h hh t l ops' _ ?_ hr hd
    simp only [DocOp.node, ↓reduceIte, hh, opNode]
    refine ⟨fun e => ?_, fun e => ?_⟩ <;> simp only [addL] at e ⊢
    · simp [e]
    · simp
  have hm := hheld.1 hi
  unfold emit
  refine List.mem_map.mpr ⟨(h, l), ?_, rfl⟩
  simp only [reached, dispatchC, hi, ↓reduceIte, List.mem_map]
  exact ⟨l, ⟨(t, l), List.mem_filter.mpr ⟨hm, by simp⟩, rfl⟩, rfl⟩

/-- A component event that is dispatched while the host has no instance calls no listener. This is also
    what happens to a dispatch while the script of the instance runs: [[Instance]] is empty until
    sec-host-connected step 12 has created it, and the listeners are registered after that. -/
theorem dispatcher_no_instance (O : Oracle V) (T : Tree) (D : Doc) (h : Nat) (hi : (D h).inst = false)
    (t : String) (d : V) : emit O T D (.component h t d) = [] := by
  simp [emit, reached, dispatchC, hi]

/-! ## Only those listeners -/

/-- Every registration and every pending listener of a host was added to it. -/
theorem added_run (T : Tree) (h : Nat) (p : String × Nat) :
    ∀ (ops : List DocOp) (D : Doc),
      p ∈ (runDoc T D ops h).regs ∨ p ∈ (runDoc T D ops h).pending →
      (p ∈ (D h).regs ∨ p ∈ (D h).pending) ∨ DocOp.add h p.1 p.2 ∈ ops
  | [], _, hp => .inl hp
  | o :: ops, D, hp => by
    rcases added_run T h p ops _ hp with hq | hq
    · split at hq
      · rename_i hn
        have key : (p ∈ (D h).regs ∨ p ∈ (D h).pending) ∨ o = .add h p.1 p.2 := by
          cases hb : T.isHost h with
          | false =>
            rw [hb] at hq
            cases o <;> simp only [opNode, addPlain, Bool.false_eq_true, ↓reduceIte] at hq <;> exact .inl hq
          | true =>
            rw [hb] at hq
            cases o with
            | add n t l =>
              simp only [DocOp.node] at hn
              simp only [opNode, addL, ↓reduceIte] at hq
              have : p ∈ (D h).regs ∨ p ∈ (D h).pending ∨ p = (t, l) := by
                rcases hq with hq | hq
                · split at hq
                  · rcases List.mem_append.mp hq with hq | hq
                    · exact .inl hq
                    · exact .inr (.inr (by simpa using hq))
                  · exact .inl hq
                · rcases List.mem_append.mp hq with hq | hq
                  · exact .inr (.inl hq)
                  · exact .inr (.inr (by simpa using hq))
              rcases this with h1 | h1 | h1
              · exact .inl (.inl h1)
              · exact .inl (.inr h1)
              · subst h1; subst hn; exact .inr rfl
            | remove n t l =>
              simp only [opNode, removeReq, removeSpec, ↓reduceIte] at hq
              refine .inl ?_
              rcases hq with hq | hq
              · split at hq
                · exact .inl (List.mem_of_mem_erase hq)
                · exact .inl hq
              · exact .inr (List.mem_of_mem_erase hq)
            | create n =>
              simp only [opNode, createE, ↓reduceIte] at hq
              refine .inl ?_
              split at hq
              · exact hq
              · rcases hq with hq | hq
                · exact List.mem_append.mp hq
                · simp at hq
            | destroy n =>
              simp only [opNode, destroyL, ↓reduceIte] at hq
              exact .inl (hq.elim (fun h => by simp at h) .inr)
        rcases key with h1 | h1
        · exact .inl h1
        · exact .inr (by rw [h1]; exact List.mem_cons_self ..)
      · exact .inl hq
    · exact .inr (List.mem_cons_of_mem _ hq)

/-- ce.event.dispatcher-not-dom: a component event that the instance of the host `h` dispatches calls
    only listeners that a program added to `h` itself for its type, whatever listeners the ancestors of
    `h` and the other nodes have (hosts or not, for the same type or the same function) and whatever
    the event path of `h` is. -/
theorem dispatcher_not_dom (O : Oracle V) (T : Tree) (ops : List DocOp) (h : Nat) (t : String) (d : V)
    (c : Call V) (hc : c ∈ emit O T (runDoc T Doc.new ops) (.component h t d)) :
    c.node = h ∧ DocOp.add h t c.listener ∈ ops := by
  unfold emit at hc
  obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hc
  simp only [reached, dispatchC, List.mem_map] at hp
  obtain ⟨l, hl, rfl⟩ := hp
  refine ⟨rfl, ?_⟩
  split at hl
  · obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hl
    obtain ⟨hm, ht⟩ := List.mem_filter.mp hq
    simp only [beq_iff_eq] at ht
    subst ht
    rcases added_run T h q ops Doc.new (.inl hm) with h1 | h1
    · simp [Doc.new, EvHost.new] at h1
    · exact h1
  · simp at hl

/-- The operations of a program on the host `h`, as those of `Full/Events.lean`. -/
def opsOn (h : Nat) : List DocOp → List EvOp
  | [] => []
  | .add n t l :: os => if n = h then .add t l :: opsOn h os else opsOn h os
  | .remove n t l :: os => if n = h then .remove t l :: opsOn h os else opsOn h os
  | .create n :: os => if n = h then .create :: opsOn h os else opsOn h os
  | .destroy _ :: os => opsOn h os

theorem runDoc_host (T : Tree) (h : Nat) (hh : T.isHost h = true) :
    ∀ (ops : List DocOp) (D : Doc), DocOp.destroy h ∉ ops →
      runDoc T D ops h = Full.runE removeReq (D h) (opsOn h ops)
  | [], _, _ => rfl
  | o :: ops, D, hd => by
    simp only [List.mem_cons, not_or] at hd
    have ih := runDoc_host T h hh ops (fun n => if n = o.node then opNode (T.isHost n) (D n) o else D n) hd.2
    refine Eq.trans ih ?_
    cases o with
    | destroy n =>
      have : ¬ h = n := fun e => hd.1 (by rw [e])
      simp [opsOn, DocOp.node, this]
    | add n t l | remove n t l | create n =>
      by_cases e : n = h
      · subst e; simp [opsOn, DocOp.node, opNode, hh, Full.runE]
      · have e' : ¬ h = n := fun x => e x.symm
        simp [opsOn, DocOp.node, e, e']

/-- ce.event.dispatcher, ce.event.dispatcher-not-dom: in every document and for the first instance of a
    host, a component event of type `t` calls the listeners that are added to the host for `t`, and
    not removed, once each and in the order in which they were added, although each is also a DOM
    listener of the element. (A program that adds a listener again for a type for which it is already
    added is left out: the number of registrations is then implementation-defined.) -/
theorem dispatcher_once (O : Oracle V) (T : Tree) (ops : List DocOp) (h : Nat)
    (hh : T.isHost h = true) (hd : DocOp.destroy h ∉ ops) (hn : noDupAdds [] (opsOn h ops)) (t : String)
    (hi : (runDoc T Doc.new ops h).inst = true) (d : V) :
    (emit O T (runDoc T Doc.new ops) (.component h t d)).map (fun c => (c.node, c.listener)) =
      ((active [] (opsOn h ops)).filter (·.1 == t)).map fun p => (h, p.2) := by
  have hrun := runDoc_host T h hh ops Doc.new hd
  have h1 := (dispatch_req (opsOn h ops) hn t).1
  have e : Doc.new h = EvHost.new := rfl
  rw [e] at hrun
  rw [hrun] at hi
  simp only [emit, reached, List.map_map, Function.comp_def]
  rw [hrun, h1 hi]
  simp [Function.comp_def]

/-- DOM dispatch, the other branch of `emit`: a DOM event that bubbles, dispatched on a node, calls the
    listeners of its type on every node of the event path; so ce.event.dispatcher-not-dom does tell the
    two kinds of event apart. -/
theorem dom_event_reaches (O : Oracle V) (T : Tree) (D : Doc) (n m : Nat) (hm : m ∈ T.path n)
    (t : String) (l : Nat) (hl : (t, l) ∈ (D m).dom) (d : V) :
    ∃ c ∈ emit O T D (.dom n t d true), c.node = m ∧ c.listener = l := by
  refine ⟨⟨m, l, Emission.event O (.dom n t d true)⟩, List.mem_map.mpr ⟨(m, l), ?_, rfl⟩, rfl, rfl⟩
  simp only [reached, List.mem_flatMap, List.mem_map]
  exact ⟨m, List.mem_filter.mpr ⟨hm, by simp⟩, l, List.mem_map.mpr ⟨(t, l), List.mem_filter.mpr ⟨hl, by simp⟩, rfl⟩, rfl⟩

end SvelteElements.Pkg19CustomElements05
