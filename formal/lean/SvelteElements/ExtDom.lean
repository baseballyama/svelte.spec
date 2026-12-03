/-
  Annex D.12 (SvelteElements), area "ext": capture and propagation of DOM events through a host
  (ce.event.dom-listener, sec-host-addeventlistener step 3, sec-host-removeeventlistener step 1).

  A listener added to a host with `addEventListener` is also an ordinary DOM listener of the
  element, with its `capture` flag; DOM events reach it as
  [DOM dispatch](https://dom.spec.whatwg.org/#concept-event-dispatch) defines: an event dispatched
  inside the shadow tree of the host reaches the host only when it is composed, and then the host
  is a shadow-adjusted target (the event is retargeted to it), so its listeners are invoked in the
  AT_TARGET phase: its capture listeners in the capturing pass and its other listeners in the
  bubbling pass, whether or not the event bubbles. The ancestors of the host get their capture
  listeners called in the capturing pass and their other listeners only if the event bubbles.

  `dispatchDOM` is that algorithm for a path made of the ancestors of the host, the host, its
  shadow root and the nodes inside the shadow tree down to the target (stopPropagation is not
  modelled). `host_called`, `ancestor_called` and `not_composed_stays` are facts of that external
  algorithm for any listeners. The theorems `x_dom_host`, `x_dom_same_listeners` and
  `x_capture_mismatch` connect it to the composed host of `ExtCompose.lean`: the listeners of the
  host node are the `dom` field of a run of `xrunT` (`xrunT_dom`), so a DOM event dispatched on the
  host, or composed from inside its shadow tree, calls the listeners that DOM keeps for the
  program; when every removal names the `capture` flag of its listener these are the listeners
  that a component event calls; and a removal with the other `capture` flag leaves the DOM listener
  in place while it ends the component event registration (sec-host-removeeventlistener
  steps 1 and 3).
  See spec/93-annex-d-formal/12-elements.md (sec-annex-d-elements-ext).
-/
import SvelteElements.ExtComposeProofs

namespace SvelteElements.CE.Ext

open SvelteElements SvelteElements.CE SvelteElements.CE.Full

variable {V : Type}

/-- A node of an event path through a host (sec-annex-d-elements-ext): an ancestor of the host
    in the document (outermost first by number), the host, its shadow root, or a node of the
    shadow tree. -/
inductive DNode where
  | anc (k : Nat)
  | host
  | root
  | inner (k : Nat)
deriving DecidableEq, Repr

/-- Where an event is dispatched: on the host (for example `$host().dispatchEvent(...)`), or on the
    node `inner k` of the shadow tree, below the nodes `inner` of `above` (from the shadow root
    down). -/
inductive Origin where
  | atHost
  | inside (above : List Nat) (k : Nat)
deriving DecidableEq, Repr

/-- A struct of the event path ([DOM](https://dom.spec.whatwg.org/#concept-event-path-append)):
    the node and whether its shadow-adjusted target is non-null (the target itself, or a shadow
    host to which the event was retargeted). -/
structure PStruct where
  node : DNode
  atTarget : Bool
deriving DecidableEq, Repr

/-- The event path, innermost first ([DOM dispatch](https://dom.spec.whatwg.org/#concept-event-dispatch)
    step 5.9): from a node of the shadow tree, the nodes above it and the shadow root; then, only
    for a composed event (the shadow root's get the parent), the host as a shadow-adjusted target,
    then its ancestors. `ancs` lists the ancestors of the host from the outermost. -/
def evPath (ancs : List Nat) (o : Origin) (composed : Bool) : List PStruct :=
  let up := (ancs.reverse.map fun k => ⟨.anc k, false⟩)
  match o with
  | .atHost => ⟨.host, true⟩ :: up
  | .inside above k =>
    ⟨.inner k, true⟩ :: (above.reverse.map fun a => ⟨.inner a, false⟩) ++ [⟨.root, false⟩] ++
      (if composed then ⟨.host, true⟩ :: up else [])

/-- Inner invoke for one struct ([DOM inner invoke](https://dom.spec.whatwg.org/#concept-event-listener-inner-invoke)
    step 2.3, 2.4): the listeners of the node for the type `t`, in order, with `capture` true in the
    capturing pass and false in the bubbling pass. -/
def invokeAt (L : DNode → List (String × Nat × Bool)) (t : String) (capture : Bool) (s : PStruct) :
    List (DNode × Nat) :=
  ((L s.node).filter fun x => x.1 == t && x.2.2 == capture).map fun x => (s.node, x.2.1)

/-- The listeners a DOM event calls, in order ([DOM dispatch](https://dom.spec.whatwg.org/#concept-event-dispatch)
    steps 5.13 and 5.14): the capturing pass over the path from the outermost struct, then the
    bubbling pass from the innermost one, where a struct that is not a shadow-adjusted target is
    skipped when the event does not bubble. -/
def dispatchDOM (L : DNode → List (String × Nat × Bool)) (t : String) (bubbles : Bool)
    (path : List PStruct) : List (DNode × Nat) :=
  (path.reverse.flatMap (invokeAt L t true)) ++
    ((path.filter fun s => s.atTarget || bubbles).flatMap (invokeAt L t false))

/-- The calls of a list of calls at one node. -/
def callsAt (n : DNode) (cs : List (DNode × Nat)) : List Nat := (cs.filter (·.1 == n)).map (·.2)

/-- The listeners of a node for a type and a phase. -/
def lsOf (L : DNode → List (String × Nat × Bool)) (n : DNode) (t : String) (c : Bool) : List Nat :=
  ((L n).filter fun x => x.1 == t && x.2.2 == c).map (·.2.1)

theorem filter_ff {α : Type} (l : List α) : l.filter (fun _ => false) = [] := by
  induction l with
  | nil => rfl
  | cons x xs ih => simp

theorem callsAt_invoke (L : DNode → List (String × Nat × Bool)) (t : String) (c : Bool)
    (n : DNode) (s : PStruct) :
    callsAt n (invokeAt L t c s) = if s.node = n then lsOf L n t c else [] := by
  unfold callsAt invokeAt lsOf
  rw [List.filter_map, List.map_map]
  by_cases h : s.node = n
  · subst h; simp [Function.comp_def]
  · simp [Function.comp_def, h]

theorem flatMap_const {α β : Type} (X : List β) : ∀ l : List α,
    l.flatMap (fun _ => X) = (List.replicate l.length X).flatten
  | [] => rfl
  | _ :: l => by simp [flatMap_const X l, List.replicate_succ]

theorem callsAt_flatMap (L : DNode → List (String × Nat × Bool)) (t : String) (c : Bool)
    (n : DNode) : ∀ ps : List PStruct,
      callsAt n (ps.flatMap (invokeAt L t c)) =
        (ps.filter (·.node = n)).flatMap fun _ => lsOf L n t c
  | [] => rfl
  | p :: ps => by
    have e : ∀ a b : List (DNode × Nat), callsAt n (a ++ b) = callsAt n a ++ callsAt n b := by
      intro a b; simp [callsAt, List.filter_append]
    simp only [List.flatMap_cons, e, callsAt_invoke, callsAt_flatMap L t c n ps, List.filter_cons]
    by_cases h : p.node = n <;> simp [h]

/-- ce.event.dom-listener ("a `click` that bubbles out of the shadow root reaches it"), with
    [DOM dispatch](https://dom.spec.whatwg.org/#concept-event-dispatch): for an event dispatched on
    the host, or inside its shadow tree when the event is composed, the listeners of the host
    for its type are each called once, the capture listeners in the capturing pass and the others
    in the bubbling pass, whether the event bubbles or not (the host is a shadow-adjusted target). -/
theorem host_called (L : DNode → List (String × Nat × Bool)) (t : String) (bubbles : Bool)
    (ancs : List Nat) (o : Origin) (composed : Bool)
    (hreach : o = .atHost ∨ composed = true) :
    callsAt .host (dispatchDOM L t bubbles (evPath ancs o composed)) =
      lsOf L .host t true ++ lsOf L .host t false := by
  have e : ∀ a b : List (DNode × Nat), callsAt .host (a ++ b) = callsAt .host a ++ callsAt .host b := by
    intro a b; simp [callsAt, List.filter_append]
  unfold dispatchDOM
  rw [e, callsAt_flatMap, callsAt_flatMap]
  rcases hreach with rfl | hc
  · simp [evPath, List.filter_append, List.filter_map, Function.comp_def, filter_ff]
  · cases o with
    | atHost => simp [evPath, List.filter_append, List.filter_map, Function.comp_def, filter_ff]
    | inside above k =>
      simp [evPath, hc, List.filter_append, List.filter_map, Function.comp_def, List.reverse_append,
        filter_ff]

/-- ce.event.dom-listener with [DOM](https://dom.spec.whatwg.org/#concept-event-dispatch): an
    event dispatched inside the shadow tree that is not composed stops at the shadow root: no
    listener of the host or of its ancestors is called. -/
theorem not_composed_stays (L : DNode → List (String × Nat × Bool)) (t : String) (bubbles : Bool)
    (ancs above : List Nat) (k : Nat) (n : DNode) (hn : n = .host ∨ ∃ a, n = .anc a) :
    callsAt n (dispatchDOM L t bubbles (evPath ancs (.inside above k) false)) = [] := by
  have e : ∀ a b : List (DNode × Nat), callsAt n (a ++ b) = callsAt n a ++ callsAt n b := by
    intro a b; simp [callsAt, List.filter_append]
  unfold dispatchDOM
  rw [e, callsAt_flatMap, callsAt_flatMap]
  rcases hn with rfl | ⟨a, rfl⟩ <;>
    simp [evPath, List.filter_append, List.filter_map, Function.comp_def, List.reverse_append,
      filter_ff]

theorem filter_eq_one (l : List Nat) (a : Nat) (ha : a ∈ l) (hnd : l.Nodup) :
    (l.filter fun x => decide (x = a)).length = 1 := by
  induction l with
  | nil => cases ha
  | cons x xs ih =>
    rcases List.nodup_cons.mp hnd with ⟨hx, hxs⟩
    by_cases hxa : x = a
    · subst hxa
      have : (xs.filter fun y => decide (y = x)) = [] := by
        rw [List.filter_eq_nil_iff]; intro y hy; simp only [decide_eq_true_eq]
        exact fun e => hx (e ▸ hy)
      simp [this]
    · have ha' : a ∈ xs := by
        rcases List.mem_cons.mp ha with e | e
        · exact absurd e.symm hxa
        · exact e
      simp [hxa, ih ha' hxs]

/-- [DOM](https://dom.spec.whatwg.org/#concept-event-dispatch) for the ancestors of a host: an
    ancestor that the event reaches has its capture listeners called in the capturing pass, and its
    other listeners only when the event bubbles (an ancestor is never a shadow-adjusted target).
    Together with `host_called` this is the difference that ce.event.dom-listener relies on: a DOM
    event that does not bubble reaches the listeners of the host but, outside the capturing pass,
    not those of its ancestors. -/
theorem ancestor_called (L : DNode → List (String × Nat × Bool)) (t : String) (bubbles : Bool)
    (ancs : List Nat) (a : Nat) (ha : a ∈ ancs) (hnd : ancs.Nodup) (o : Origin) (composed : Bool)
    (hreach : o = .atHost ∨ composed = true) :
    callsAt (.anc a) (dispatchDOM L t bubbles (evPath ancs o composed)) =
      lsOf L (.anc a) t true ++ (if bubbles then lsOf L (.anc a) t false else []) := by
  have e : ∀ x y : List (DNode × Nat), callsAt (.anc a) (x ++ y) =
      callsAt (.anc a) x ++ callsAt (.anc a) y := by
    intro x y; simp [callsAt, List.filter_append]
  have h1 : (ancs.filter fun x => decide (x = a)).length = 1 := filter_eq_one ancs a ha hnd
  unfold dispatchDOM
  rw [e, callsAt_flatMap, callsAt_flatMap, flatMap_const, flatMap_const]
  rcases hreach with rfl | hc
  · cases bubbles <;>
      simp [evPath, List.filter_append, List.filter_map, Function.comp_def, filter_ff, h1]
  · cases o with
    | atHost => cases bubbles <;>
      simp [evPath, List.filter_append, List.filter_map, Function.comp_def, filter_ff, h1]
    | inside above k => cases bubbles <;>
      simp [evPath, hc, List.filter_append, List.filter_map, Function.comp_def, List.reverse_append,
        filter_ff, h1]

/-- sec-host-removeeventlistener steps 1 and 3 on the composed host, with DOM: after
    `addEventListener(t, l, { capture: true })` and `removeEventListener(t, l)` (capture false), the
    DOM listener is still there, because DOM removes only the listener with the same `capture`, so
    DOM events of type `t` still call `l` in the capturing pass; but the component event
    registration of (t, l) is removed, whatever the flag, so component events of type `t` no
    longer call `l` (ce.event.remove). -/
theorem xpost_listener (C : Comp V) (tpl : List SlotEl) (css : Bool) (xs : XHost V)
    (t : String) (l : Nat) (c : Bool) :
    xpost C tpl css xs xs.h (.add t l c) =
        { xs with ev := addL xs.ev t l, dom := addDom xs.dom t l c } ∧
      xpost C tpl css xs xs.h (.remove t l c) =
        { xs with ev := removeReq xs.ev t l, dom := xs.dom.erase (t, l, c) } := by
  have hc : (xs.h.inst.isNone && xs.h.inst.isSome) = false := by cases xs.h.inst <;> rfl
  have hd : (xs.h.inst.isSome && xs.h.inst.isNone) = false := by cases xs.h.inst <;> rfl
  constructor <;> simp [xpost, xfirst, xlife, xmid, hc, hd, flushes]

theorem remove_capture_mismatch (C : Comp V) (O : Oracle V) (tpl : List SlotEl) (css : Bool)
    (xs xs1 xs2 : XHost V) (t : String) (l : Nat) (hi : xs.ev.inst = true)
    (hreg : (t, l) ∉ xs.ev.regs) (hdom : ∀ c, (t, l, c) ∉ xs.dom)
    (h1 : xstep C O tpl css xs (.add t l true) = .ok xs1)
    (h2 : xstep C O tpl css xs1 (.remove t l false) = .ok xs2) :
    (t, l, true) ∈ xs2.dom ∧ l ∉ dispatchC xs2.ev t := by
  obtain ⟨h1', hh1, rfl⟩ := xstep_ok h1
  obtain ⟨h2', hh2, rfl⟩ := xstep_ok h2
  simp only [hstep, pure, Except.pure, Except.ok.injEq] at hh1 hh2
  subst hh1; rw [xpost_h] at hh2; subst hh2
  have e1 := (xpost_listener C tpl css xs t l true).1
  rw [e1]
  have e2 := (xpost_listener C tpl css { xs with ev := addL xs.ev t l, dom := addDom xs.dom t l true }
    t l false).2
  rw [e2]
  refine ⟨?_, ?_⟩
  · simp only [addDom, hdom true, List.contains_iff_mem]
    rw [List.erase_of_not_mem]
    · simp
    · simp [hdom false]
  · simp only [dispatchC, removeReq, removeSpec, addL, hi, ite_true]
    rw [List.erase_append_right _ hreg]
    simp only [List.erase_cons_head, List.append_nil]
    intro hm
    simp only [List.mem_map, List.mem_filter] at hm
    obtain ⟨⟨t', l'⟩, ⟨hm, ht⟩, rfl⟩ := hm
    simp only [beq_iff_eq] at ht
    subst ht
    exact hreg hm

/-- `remove_capture_mismatch` with DOM dispatch: after the two operations, a DOM event of type `t`
    dispatched on the host, or composed from inside its shadow tree, still calls `l` on the host,
    while a component event of type `t` does not. -/
theorem x_capture_mismatch (C : Comp V) (O : Oracle V) (tpl : List SlotEl) (css : Bool)
    (xs xs1 xs2 : XHost V) (t : String) (l : Nat) (hi : xs.ev.inst = true)
    (hreg : (t, l) ∉ xs.ev.regs) (hdom : ∀ c, (t, l, c) ∉ xs.dom)
    (h1 : xstep C O tpl css xs (.add t l true) = .ok xs1)
    (h2 : xstep C O tpl css xs1 (.remove t l false) = .ok xs2)
    (L : DNode → List (String × Nat × Bool)) (hL : L .host = xs2.dom) (bubbles : Bool)
    (ancs : List Nat) (o : Origin) (composed : Bool) (hreach : o = .atHost ∨ composed = true) :
    l ∈ callsAt .host (dispatchDOM L t bubbles (evPath ancs o composed)) ∧
      l ∉ dispatchC xs2.ev t := by
  obtain ⟨hm, hc⟩ := remove_capture_mismatch C O tpl css xs xs1 xs2 t l hi hreg hdom h1 h2
  refine ⟨?_, hc⟩
  rw [host_called L t bubbles ancs o composed hreach]
  apply List.mem_append_left
  simp only [lsOf, hL, List.mem_map, List.mem_filter]
  exact ⟨(t, l, true), ⟨hm, by simp⟩, rfl⟩

/-- ce.event.dom-listener, sec-host-addeventlistener step 3 and sec-host-removeeventlistener
    step 1, with [DOM dispatch](https://dom.spec.whatwg.org/#concept-event-dispatch), on the
    composed host: after any run of a program on a new element, a DOM event of type `t`
    dispatched on the host, or inside its shadow tree when it is composed, calls on the host the
    capture listeners and then the other listeners that DOM keeps for the program
    (`xactiveDom`), whether the event bubbles or not. -/
theorem x_dom_host (C : Comp V) (O : Oracle V) (tpl : List SlotEl) (css : Bool) (cfg : ShadowCfg)
    (s : Bool) (ops : List (XOp V)) (r : XHost V × List EvOp)
    (hr : xrunT C O tpl css (XHost.new cfg s) ops = .ok r)
    (L : DNode → List (String × Nat × Bool)) (hL : L .host = r.1.dom) (t : String)
    (bubbles : Bool) (ancs : List Nat) (o : Origin) (composed : Bool)
    (hreach : o = .atHost ∨ composed = true) :
    callsAt .host (dispatchDOM L t bubbles (evPath ancs o composed)) =
      (((xactiveDom [] ops).filter fun x => x.1 == t && x.2.2 == true).map (·.2.1)) ++
      (((xactiveDom [] ops).filter fun x => x.1 == t && x.2.2 == false).map (·.2.1)) := by
  rw [host_called L t bubbles ancs o composed hreach]
  have hd : r.1.dom = xactiveDom [] ops := xrunT_dom C O tpl css ops _ r hr
  simp only [lsOf, hL, hd]

theorem filter_split_perm {α β : Type} (A : List α) (p : α → Bool) (g : α → β) :
    ((A.filter p).map g ++ (A.filter fun x => !p x).map g).Perm (A.map g) := by
  rw [← List.map_append]
  exact (List.filter_append_perm p A).map g

/-- ce.event.dispatcher with ce.event.dom-listener on the composed host: for a program on a new
    element that destroys no instance, never adds a listener twice for a type, and whose removals
    name the `capture` flag of their listener, a DOM event of type `t` dispatched on the host (or
    composed from inside its shadow tree) calls on the host the same listeners, each once, as a
    component event of type `t` dispatched by the instance, the capture listeners first. -/
theorem x_dom_same_listeners (C : Comp V) (O : Oracle V) (tpl : List SlotEl) (css : Bool)
    (cfg : ShadowCfg) (s : Bool) (ops : List (XOp V)) (r : XHost V × List EvOp)
    (hr : xrunT C O tpl css (XHost.new cfg s) ops = .ok r)
    (hnd : ∀ g, XLog.destroyed g ∉ r.1.log) (hn : xNoDup [] ops) (hm : xCaptureMatched [] ops)
    (hi : r.1.h.inst.isSome = true)
    (L : DNode → List (String × Nat × Bool)) (hL : L .host = r.1.dom) (t : String)
    (bubbles : Bool) (ancs : List Nat) (o : Origin) (composed : Bool)
    (hreach : o = .atHost ∨ composed = true) :
    (callsAt .host (dispatchDOM L t bubbles (evPath ancs o composed))).Perm
      (dispatchC r.1.ev t) := by
  obtain ⟨h1, h2, h3⟩ := x_dispatch C O tpl css cfg s ops r hr hnd hn t
  rw [host_called L t bubbles ancs o composed hreach, h1 hi, ← h3 hm]
  have e1 : ((r.1.dom.map proj).filter (·.1 == t)).map (·.2) =
      (r.1.dom.filter (·.1 == t)).map (·.2.1) := by
    rw [List.filter_map, List.map_map]; rfl
  rw [e1]
  have e2 : ∀ c : Bool, lsOf L .host t c =
      ((r.1.dom.filter (·.1 == t)).filter (fun x => x.2.2 == c)).map (·.2.1) := by
    intro c
    simp only [lsOf, hL, List.filter_filter]
    congr 2
    funext x; exact Bool.and_comm _ _
  rw [e2, e2]
  have e3 : (fun x : String × Nat × Bool => x.2.2 == false) = fun x => !(x.2.2 == true) := by
    funext x; cases x.2.2 <;> rfl
  rw [e3]
  exact filter_split_perm _ _ _

end SvelteElements.CE.Ext
