/-
  Annex D.12 (SvelteElements), area "r19": listeners added with `once` (and `capture`) on a custom
  element host, over programs of the composed host of `ExtCompose.lean` with DOM dispatches and
  component event dispatches (sec-host-addeventlistener, sec-host-removeeventlistener,
  sec-addcomponenteventlistener, ce.event.dispatcher, ce.event.dom-listener,
  sec-annex-d-elements-r19).

  `addEventListener(type, listener, { capture, once })` performs steps 1 and 2 of
  sec-host-addeventlistener, which do not read the options, and step 3, which passes them to DOM.
  DOM keeps, for a listener added with `once`, the flag, and removes the listener from the element
  when a dispatch invokes it ([DOM inner invoke](https://dom.spec.whatwg.org/#concept-event-listener-inner-invoke)
  step 2.5: "remove an event listener", an internal algorithm that does not call the element's
  `removeEventListener`), before calling it. The run `orun` keeps the composed host (`xstep`) and the
  DOM listeners added with `once` (`OHost.once`), and adds two operations: a DOM event of a type
  that reaches the element, and a component event of a type dispatched by the instance
  (`dispatchC` of `Full/Events.lean`).

  The listeners of the element that a DOM event calls are those of the existing transcriptions of
  DOM dispatch, for every event path that reaches the element: `domFire_path` (`dispatchDOM` of
  `ExtDom.lean`: on the element, or composed from inside its shadow tree, with ancestors) and
  `domFire_nested` (`dispatchS` of `CEIntDispatch.lean` through nested shadow trees, without
  stopping listeners). A component event dispatched after any program is the one of the existing
  machine `xrunT` run on the same program without `once` and without DOM events (`comp_fire`), so
  `x_dispatch` gives its listeners.

  Main theorems, for programs from a new element: `once_sub_dom` (invariant), `once_dom_once` (a
  listener added with `once` is called by the first DOM event of its type after its addition and by
  no later one, whatever other operations, including disconnections and re-creations, lie between),
  `comp_fire` (component dispatches are those of `xrunT` and, with an instance and no destruction,
  those of `x_dispatch`), `once_comp_called` and `once_dom_comp` (the listener stays called by
  component events of its type after DOM removed it), `comp_same` (DOM events and `once` change no
  part of the host other than its DOM listeners).

  See spec/93-annex-d-formal/12-elements.md (sec-annex-d-elements-r19).
-/
import SvelteElements.ExtComposeProofs
import SvelteElements.CEIntDispatch

set_option linter.unusedSimpArgs false

namespace SvelteElements.CE.R19

open SvelteElements SvelteElements.CE SvelteElements.CE.Full SvelteElements.CE.Ext
open SvelteElements.CE.CEInt (Act GS NNode dispatchS nestPath lsG nested_host_called)

variable {V : Type}

/-- The state of a program of sec-annex-d-elements-r19: the composed host of
    sec-annex-d-elements-ext and the DOM listeners of the element that were added with `once`
    (sec-host-addeventlistener step 3 passes the options to DOM;
    [DOM add an event listener](https://dom.spec.whatwg.org/#add-an-event-listener): the flag of
    the listener as added; nothing is added, and the flag of the existing listener is kept, when a
    listener with the same type, callback and capture is there). The field `x.ev.dom` (the
    capture-less list of `Full/Events.lean`) is not the DOM listener list of the composed host,
    which is `x.dom`; no theorem of this file reads `x.ev.dom`, and a DOM dispatch does not update
    it. -/
structure OHost (V : Type) where
  x : XHost V
  once : List (String × Nat × Bool)

/-- An operation (sec-annex-d-elements-r19): an operation of the composed host
    (sec-annex-d-elements-ext), `addEventListener(type, listener, { capture, once: true })`
    (sec-host-addeventlistener), a DOM event of `type` that reaches the element
    (ce.event.dom-listener), and a component event of `type` dispatched by the instance
    (ce.event.dispatcher, sec-createeventdispatcher). -/
inductive OOp (V : Type) where
  | op (o : XOp V)
  | addOnce (t : String) (l : Nat) (c : Bool)
  | domFire (t : String)
  | compFire (t : String)

/-- The DOM listeners of the element that a DOM event of type `t` that reaches it invokes, in
    order (ce.event.dom-listener, sec-host-addeventlistener step 3): its capturing listeners of the
    type and then its other listeners of the type, each in the order of the list. `domFire_path` and
    `domFire_nested` show that these are the calls on the element of `dispatchDOM` (`ExtDom.lean`)
    and `dispatchS` (`CEIntDispatch.lean`), the transcriptions of
    [DOM dispatch](https://dom.spec.whatwg.org/#concept-event-dispatch) steps 5.13 and 5.14, for
    every event path that reaches the element. -/
def domCalls (d : List (String × Nat × Bool)) (t : String) : List (String × Nat × Bool) :=
  d.filter (fun x => x.1 == t && x.2.2) ++ d.filter (fun x => x.1 == t && !x.2.2)

/-- The listeners recorded with `once` after an operation of the composed host
    (sec-host-removeeventlistener step 1): a removal removes the DOM listener with the same type,
    callback and capture ([DOM remove an event listener](https://dom.spec.whatwg.org/#remove-an-event-listener)),
    so its `once` record goes with it. -/
def onceAfter (l : List (String × Nat × Bool)) : XOp V → List (String × Nat × Bool)
  | .remove t l' c => l.filter (· ≠ (t, l', c))
  | _ => l

/-- One operation of a program (sec-annex-d-elements-r19); returns the listeners called.

  * an operation of the composed host: `xstep` (sec-annex-d-elements-ext), and `onceAfter`;
  * `addOnce`: `xstep` of the addition (sec-host-addeventlistener steps 1 to 3 do not read the
    options), and the `once` flag is recorded unless an equal DOM listener is there;
  * `domFire t` (ce.event.dom-listener): the listeners `domCalls` are called; those of them recorded
    with `once` are removed from the DOM listeners
    ([DOM inner invoke](https://dom.spec.whatwg.org/#concept-event-listener-inner-invoke) step 2.5),
    without `removeEventListener` (sec-host-removeeventlistener is not performed), so nothing else
    changes;
  * `compFire t`: `dispatchC` (ce.event.dispatcher, sec-addcomponenteventlistener step 1). -/
def ostep (C : Comp V) (O : Oracle V) (tpl : List SlotEl) (css : Bool) (s : OHost V) :
    OOp V → Except V (OHost V × List Nat)
  | .op o => do
    let x' ← xstep C O tpl css s.x o
    pure (⟨x', onceAfter s.once o⟩, [])
  | .addOnce t l c => do
    let x' ← xstep C O tpl css s.x (.add t l c)
    pure (⟨x', if s.x.dom.contains (t, l, c) then s.once else s.once ++ [(t, l, c)]⟩, [])
  | .domFire t =>
    let cs := domCalls s.x.dom t
    let rm := cs.filter (· ∈ s.once)
    pure (⟨{ s.x with dom := s.x.dom.filter (· ∉ rm) }, s.once.filter (· ∉ rm)⟩, cs.map (·.2.1))
  | .compFire t => pure (s, dispatchC s.x.ev t)

/-- Run a program (sec-annex-d-elements-r19); returns the final state and the calls of every
    operation. An exception thrown by an operation ends the run. -/
def orun (C : Comp V) (O : Oracle V) (tpl : List SlotEl) (css : Bool) :
    OHost V → List (OOp V) → Except V (OHost V × List (List Nat))
  | s, [] => pure (s, [])
  | s, o :: os => do
    let (s', r) ← ostep C O tpl css s o
    let (sf, rs) ← orun C O tpl css s' os
    pure (sf, r :: rs)

/-- The same operation without `once` and without DOM events (sec-host-addeventlistener steps 1
    and 2 do not read the options): `addOnce` is a plain `addEventListener`, and a component
    dispatch reads the registrations. -/
def plainOp : OOp V → Option (OOp V)
  | .op o => some (.op o)
  | .addOnce t l c => some (.op (.add t l c))
  | .domFire _ => none
  | .compFire t => some (.compFire t)

/-- The program of the composed host (sec-annex-d-elements-ext) that a program performs without
    `once` and without DOM and component events (sec-host-addeventlistener steps 1 and 2). -/
def xops : List (OOp V) → List (XOp V)
  | [] => []
  | .op o :: os => o :: xops os
  | .addOnce t l c :: os => .add t l c :: xops os
  | .domFire _ :: os => xops os
  | .compFire _ :: os => xops os

/-! ## Everything but the DOM listeners -/

/-- The parts of a composed host other than its DOM listeners (sec-annex-d-elements-ext): the
    host machine, [[PendingListeners]], the component event registrations and whether an instance
    exists (sec-host-event-listeners), the child nodes, the slots record, `children`, the shadow
    root, the style flags and the log. -/
def nd (x : XHost V) :=
  (x.h, x.ev.pending, x.ev.regs, x.ev.inst, x.kids, x.slots, x.children, x.shadow, x.styled,
    x.fresh, x.log)

theorem xfirst_dom (C : Comp V) (css : Bool) (xs : XHost V) (h' : Host V) (op : XOp V) (x : XHost V) :
    (xfirst C css xs h' op x).dom = x.dom := by
  unfold xfirst; split <;> rfl

theorem xlife_dom (tpl : List SlotEl) (xs : XHost V) (h' : Host V) (x : XHost V) :
    (xlife tpl xs h' x).dom = x.dom := by
  unfold xlife; split
  · rfl
  · split <;> rfl

theorem xfirst_nd (C : Comp V) (css : Bool) (xs ys : XHost V) (h' : Host V) (op : XOp V) (x y : XHost V)
    (hh : xs.h = ys.h) (he : nd x = nd y) :
    nd (xfirst C css xs h' op x) = nd (xfirst C css ys h' op y) := by
  simp only [nd, Prod.mk.injEq] at he
  obtain ⟨e1, e2, e3, e4, e5, e6, e7, e8, e9, e10, e11⟩ := he
  unfold xfirst
  rw [hh, e10, e9]
  split <;> simp [nd, e1, e2, e3, e4, e5, e6, e7, e8, e9, e10, e11]

theorem xlife_nd (tpl : List SlotEl) (xs ys : XHost V) (h' : Host V) (x y : XHost V)
    (hh : xs.h = ys.h) (hk : xs.kids = ys.kids) (hc : xs.children = ys.children) (he : nd x = nd y) :
    nd (xlife tpl xs h' x) = nd (xlife tpl ys h' y) := by
  simp only [nd, Prod.mk.injEq] at he
  obtain ⟨e1, e2, e3, e4, e5, e6, e7, e8, e9, e10, e11⟩ := he
  unfold xlife
  rw [hh, hk, hc]
  split
  · simp only [nd, createE, e4]
    split <;> simp [e1, e2, e3, e4, e5, e6, e7, e8, e9, e10, e11]
  · split <;> simp [nd, e1, e2, e3, e4, e5, e6, e7, e8, e9, e10, e11]

/-- The steps of `xpost` other than the DOM listeners do not read them (sec-host-addeventlistener
    steps 1 and 2, sec-host-removeeventlistener steps 2 and 3, sec-host-connected,
    sec-host-disconnected, AppendStyles). -/
theorem nd_xpost (C : Comp V) (tpl : List SlotEl) (css : Bool) (x y : XHost V) (h' : Host V)
    (op : XOp V) (he : nd x = nd y) :
    nd (xpost C tpl css x h' op) = nd (xpost C tpl css y h' op) := by
  have he' := he
  simp only [nd, Prod.mk.injEq] at he'
  obtain ⟨e1, e2, e3, e4, e5, e6, e7, e8, e9, e10, e11⟩ := he'
  unfold xpost
  apply xfirst_nd C css x y h' op _ _ e1
  apply xlife_nd tpl x y h' _ _ e1 e5 e7
  cases op <;>
    simp [xmid, nd, addL, removeReq, removeSpec, e1, e2, e3, e4, e5, e6, e7, e8, e9, e10, e11]

/-- Every part of the composed host but its DOM listeners evolves independently of them
    (sec-annex-d-elements-ext; sec-host-addeventlistener steps 1 and 2 and
    sec-host-removeeventlistener steps 2 and 3 do not read the DOM listeners). -/
theorem nd_xstep (C : Comp V) (O : Oracle V) (tpl : List SlotEl) (css : Bool) (x y : XHost V)
    (op : XOp V) (he : nd x = nd y) :
    (∀ e, xstep C O tpl css x op = .error e ↔ xstep C O tpl css y op = .error e) ∧
    ∀ x', xstep C O tpl css x op = .ok x' → ∃ y', xstep C O tpl css y op = .ok y' ∧ nd x' = nd y' := by
  have hh : x.h = y.h := by simp only [nd, Prod.mk.injEq] at he; exact he.1
  refine ⟨fun e => ?_, fun x' hx => ?_⟩
  · simp only [xstep, hh]
    cases hstep C O y.h op <;> simp [bind, Except.bind, pure, Except.pure]
  · obtain ⟨h', hs, rfl⟩ := xstep_ok hx
    refine ⟨xpost C tpl css y h' op, ?_, nd_xpost C tpl css x y h' op he⟩
    simp only [xstep, ← hh, hs]; rfl

/-- Component dispatches read only the parts in `nd` (ce.event.dispatcher). -/
theorem nd_dispatchC {x y : XHost V} (h : nd x = nd y) (t : String) :
    dispatchC x.ev t = dispatchC y.ev t := by
  simp only [nd, Prod.mk.injEq] at h
  obtain ⟨_, _, e3, e4, _⟩ := h
  simp only [dispatchC, e3, e4]

/-! ## The DOM dispatch is the existing transcription -/

theorem domCalls_lsOf (d : List (String × Nat × Bool)) (t : String)
    (L : DNode → List (String × Nat × Bool)) (hL : L .host = d) :
    (domCalls d t).map (·.2.1) = lsOf L .host t true ++ lsOf L .host t false := by
  have p1 : (fun x : String × Nat × Bool => x.1 == t && x.2.2) = (fun x => x.1 == t && x.2.2 == true) := by
    funext x; cases x.2.2 <;> simp
  have p2 : (fun x : String × Nat × Bool => x.1 == t && !x.2.2) = (fun x => x.1 == t && x.2.2 == false) := by
    funext x; cases x.2.2 <;> simp
  simp only [domCalls, lsOf, hL, List.map_append, p1, p2]

/-- **A DOM dispatch is `dispatchDOM` at the element** (ce.event.dom-listener,
    sec-host-addeventlistener step 3, [DOM dispatch](https://dom.spec.whatwg.org/#concept-event-dispatch)).
    For every event path of `ExtDom.lean` that reaches the element (dispatched on it, or inside its
    shadow tree and composed; any ancestors; bubbling or not) and every listeners `L` of the other
    nodes, the listeners that the step `domFire t` calls are the calls on the element of
    `dispatchDOM`, the existing transcription of DOM dispatch. -/
theorem domFire_path (C : Comp V) (O : Oracle V) (tpl : List SlotEl) (css : Bool) (s : OHost V)
    (t : String) (L : DNode → List (String × Nat × Bool)) (hL : L .host = s.x.dom)
    (bubbles : Bool) (ancs : List Nat) (o : Origin) (composed : Bool)
    (hreach : o = .atHost ∨ composed = true) :
    ∃ s', ostep C O tpl css s (.domFire t) =
      .ok (s', callsAt .host (dispatchDOM L t bubbles (evPath ancs o composed))) := by
  rw [host_called L t bubbles ancs o composed hreach, ← domCalls_lsOf s.x.dom t L hL]
  exact ⟨_, rfl⟩

/-- **A DOM dispatch through nested shadow trees** (ce.event.dom-listener,
    [DOM dispatch](https://dom.spec.whatwg.org/#concept-event-dispatch)). When the element is the
    host `j` of a chain of nested hosts (`nestPath` of `CEIntDispatch.lean`) and no listener stops
    the event, the listeners that the step `domFire t` calls are the calls on that host of a
    composed event dispatched inside the innermost shadow tree, as `dispatchS` gives them. -/
theorem domFire_nested (C : Comp V) (O : Oracle V) (tpl : List SlotEl) (css : Bool) (s : OHost V)
    (t : String) (L : NNode → List (String × Nat × Bool)) (act : Nat → Act)
    (hact : ∀ l, act l = .none) (bubbles : Bool) (ts : List (List Nat)) (inner : List Nat) (j : Nat)
    (h1 : 1 ≤ j) (h2 : j ≤ ts.length) (hL : L (.host j) = s.x.dom) :
    ∃ s', ostep C O tpl css s (.domFire t) =
      .ok (s', ((dispatchS L act t bubbles (nestPath ts inner true)).filter (·.1 == .host j)).map (·.2)) := by
  rw [nested_host_called L act hact t bubbles ts inner j h1 h2]
  have e : (domCalls s.x.dom t).map (·.2.1) = lsG L (.host j) t true ++ lsG L (.host j) t false := by
    have p1 : (fun x : String × Nat × Bool => x.1 == t && x.2.2) = (fun x => x.1 == t && x.2.2 == true) := by
      funext x; cases x.2.2 <;> simp
    have p2 : (fun x : String × Nat × Bool => x.1 == t && !x.2.2) = (fun x => x.1 == t && x.2.2 == false) := by
      funext x; cases x.2.2 <;> simp
    simp only [domCalls, lsG, hL, List.map_append, p1, p2]
  rw [← e]
  exact ⟨_, rfl⟩

theorem mem_domCalls (d : List (String × Nat × Bool)) (t : String) (l : Nat) :
    l ∈ (domCalls d t).map (·.2.1) ↔ ∃ c, (t, l, c) ∈ d := by
  constructor
  · intro h
    simp only [domCalls, List.map_append, List.mem_append, List.mem_map, List.mem_filter,
      Bool.and_eq_true, beq_iff_eq] at h
    rcases h with ⟨⟨t', l', c'⟩, ⟨hm, rfl, _⟩, rfl⟩ | ⟨⟨t', l', c'⟩, ⟨hm, rfl, _⟩, rfl⟩
    · exact ⟨c', hm⟩
    · exact ⟨c', hm⟩
  · rintro ⟨c, hc⟩
    simp only [domCalls, List.map_append, List.mem_append, List.mem_map, List.mem_filter,
      Bool.and_eq_true, beq_iff_eq]
    cases c
    · exact Or.inr ⟨(t, l, false), ⟨hc, rfl, rfl⟩, rfl⟩
    · exact Or.inl ⟨(t, l, true), ⟨hc, rfl, rfl⟩, rfl⟩

theorem mem_domCalls_entry (d : List (String × Nat × Bool)) (t : String) (l : Nat) (c : Bool)
    (h : (t, l, c) ∈ d) : (t, l, c) ∈ domCalls d t := by
  cases c <;> simp [domCalls, h]

/-- A DOM event of type `t` (ce.event.dom-listener,
    [DOM inner invoke](https://dom.spec.whatwg.org/#concept-event-listener-inner-invoke) step 2.5):
    it calls `domCalls`, adds no DOM listener, and removes those of type `t` recorded with `once`. -/
theorem ostep_domFire (C : Comp V) (O : Oracle V) (tpl : List SlotEl) (css : Bool) (s s' : OHost V)
    (r : List Nat) (t : String) (h : ostep C O tpl css s (.domFire t) = .ok (s', r)) :
    r = (domCalls s.x.dom t).map (·.2.1) ∧ (∀ e, e ∈ s'.x.dom → e ∈ s.x.dom) ∧
      ∀ l c, (t, l, c) ∈ s.x.dom → (t, l, c) ∈ s.once → (t, l, c) ∉ s'.x.dom := by
  simp only [ostep, pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at h
  obtain ⟨rfl, rfl⟩ := h
  refine ⟨rfl, fun e he => (List.mem_filter.mp he).1, fun l c hd ho hm => ?_⟩
  simp only [List.mem_filter, decide_eq_true_eq] at hm
  exact hm.2 ⟨mem_domCalls_entry _ _ _ _ hd, ho⟩

/-! ## The DOM listeners added with `once` -/

/-- The invariant (sec-annex-d-elements-r19): every listener recorded with `once` is a DOM
    listener of the element. -/
def OInv (s : OHost V) : Prop := ∀ p ∈ s.once, p ∈ s.x.dom

theorem xstep_dom (C : Comp V) (O : Oracle V) (tpl : List SlotEl) (css : Bool) (x x' : XHost V)
    (op : XOp V) (h : xstep C O tpl css x op = .ok x') :
    x'.dom = match op with
      | .add t l c => addDom x.dom t l c
      | .remove t l c => x.dom.erase (t, l, c)
      | _ => x.dom := by
  obtain ⟨h', _, rfl⟩ := xstep_ok h
  simp only [xpost, xfirst_dom, xlife_dom]
  cases op <;> rfl

theorem mem_addDom (d : List (String × Nat × Bool)) (t : String) (l : Nat) (c : Bool) (p : String × Nat × Bool)
    (hp : p ∈ d) : p ∈ addDom d t l c := by
  unfold addDom; split
  · exact hp
  · exact List.mem_append_left _ hp

theorem mem_addDom_iff (d : List (String × Nat × Bool)) (t : String) (l : Nat) (c : Bool)
    (p : String × Nat × Bool) : p ∈ addDom d t l c ↔ p ∈ d ∨ p = (t, l, c) := by
  unfold addDom; split
  · rename_i hc
    constructor
    · exact Or.inl
    · rintro (h | rfl)
      · exact h
      · simpa using hc
  · simp

theorem ostep_inv (C : Comp V) (O : Oracle V) (tpl : List SlotEl) (css : Bool) (s s' : OHost V)
    (r : List Nat) (o : OOp V) (hi : OInv s) (h : ostep C O tpl css s o = .ok (s', r)) : OInv s' := by
  cases o with
  | op o =>
    simp only [ostep] at h
    cases hx : xstep C O tpl css s.x o with
    | error e => rw [hx] at h; cases h
    | ok x' =>
      rw [hx] at h; simp only [bind, Except.bind, pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, -⟩ := h
      have hd := xstep_dom C O tpl css s.x x' o hx
      intro p hp
      cases o with
      | add t l c => simp only [onceAfter] at hp hd ⊢; rw [hd]; exact mem_addDom _ _ _ _ _ (hi p hp)
      | remove t l c =>
        simp only [onceAfter, List.mem_filter, decide_eq_true_eq] at hp hd ⊢
        rw [hd]
        exact (List.mem_erase_of_ne hp.2).mpr (hi p hp.1)
      | _ => simp only [onceAfter] at hp hd ⊢; rw [hd]; exact hi p hp
  | addOnce t l c =>
    simp only [ostep] at h
    cases hx : xstep C O tpl css s.x (.add t l c) with
    | error e => rw [hx] at h; cases h
    | ok x' =>
      rw [hx] at h; simp only [bind, Except.bind, pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, -⟩ := h
      have hd := xstep_dom C O tpl css s.x x' _ hx
      simp only at hd
      intro p hp
      simp only at hp ⊢
      rw [hd]
      split at hp
      · exact mem_addDom _ _ _ _ _ (hi p hp)
      · next hc =>
        rcases List.mem_append.mp hp with hp | hp
        · exact mem_addDom _ _ _ _ _ (hi p hp)
        · simp at hp; subst hp
          simp only [addDom, hc, Bool.false_eq_true, ↓reduceIte]
          simp
  | domFire t =>
    simp only [ostep, pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, -⟩ := h
    intro p hp
    simp only [List.mem_filter, decide_eq_true_eq] at hp ⊢
    exact ⟨hi p hp.1, hp.2⟩
  | compFire t =>
    simp only [ostep, pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, -⟩ := h
    exact hi

theorem orun_cons_ok {C : Comp V} {O : Oracle V} {tpl : List SlotEl} {css : Bool} {s : OHost V}
    {o : OOp V} {os : List (OOp V)} {r : OHost V × List (List Nat)}
    (h : orun C O tpl css s (o :: os) = .ok r) :
    ∃ p q, ostep C O tpl css s o = .ok p ∧ orun C O tpl css p.1 os = .ok q ∧ r = (q.1, p.2 :: q.2) := by
  simp only [orun] at h
  cases h1 : ostep C O tpl css s o with
  | error e => rw [h1] at h; cases h
  | ok p =>
    rw [h1] at h
    simp only [bind, Except.bind] at h
    cases h2 : orun C O tpl css p.1 os with
    | error e => rw [h2] at h; cases h
    | ok q =>
      rw [h2] at h
      simp only [pure, Except.pure, Except.ok.injEq] at h
      exact ⟨p, q, rfl, h2, h.symm⟩

theorem orun_cons_eq {C : Comp V} {O : Oracle V} {tpl : List SlotEl} {css : Bool} {s : OHost V}
    {o : OOp V} {os : List (OOp V)} {p : OHost V × List Nat} {q : OHost V × List (List Nat)}
    (h1 : ostep C O tpl css s o = .ok p) (h2 : orun C O tpl css p.1 os = .ok q) :
    orun C O tpl css s (o :: os) = .ok (q.1, p.2 :: q.2) := by
  simp only [orun, h1, bind, Except.bind, h2, pure, Except.pure]

theorem orun_inv (C : Comp V) (O : Oracle V) (tpl : List SlotEl) (css : Bool) :
    ∀ (os : List (OOp V)) (s : OHost V) (r : OHost V × List (List Nat)), OInv s →
      orun C O tpl css s os = .ok r → OInv r.1
  | [], s, r, hi, h => by
    simp only [orun, pure, Except.pure, Except.ok.injEq] at h; subst h; exact hi
  | o :: os, s, r, hi, h => by
    obtain ⟨p, q, h1, h2, rfl⟩ := orun_cons_ok h
    exact orun_inv C O tpl css os p.1 q (ostep_inv C O tpl css s p.1 p.2 o hi h1) h2

/-- A new element (sec-createcustomelementclass): the composed host of `XHost.new`, no listener. -/
def OHost.new (cfg : ShadowCfg) (styled : Bool) : OHost V := ⟨XHost.new cfg styled, []⟩

/-- **Listeners added with `once` are DOM listeners** ([DOM add an event listener](https://dom.spec.whatwg.org/#add-an-event-listener),
    sec-host-addeventlistener step 3, sec-host-removeeventlistener step 1). In every state that a
    program reaches from a new element, every listener recorded with `once` is a DOM listener of
    the element. -/
theorem once_sub_dom (C : Comp V) (O : Oracle V) (tpl : List SlotEl) (css : Bool) (cfg : ShadowCfg)
    (st : Bool) (os : List (OOp V)) (r : OHost V × List (List Nat))
    (h : orun C O tpl css (OHost.new cfg st) os = .ok r) : OInv r.1 :=
  orun_inv C O tpl css os _ r (fun p hp => by simp [OHost.new] at hp) h

/-! ## Splitting runs -/

theorem orun_append (C : Comp V) (O : Oracle V) (tpl : List SlotEl) (css : Bool) :
    ∀ (a b : List (OOp V)) (s : OHost V) (r : OHost V × List (List Nat)),
      orun C O tpl css s (a ++ b) = .ok r →
      ∃ ra rb, orun C O tpl css s a = .ok ra ∧ orun C O tpl css ra.1 b = .ok rb ∧
        r = (rb.1, ra.2 ++ rb.2) ∧ ra.2.length = a.length
  | [], b, s, r, h => ⟨(s, []), r, rfl, h, by simp, rfl⟩
  | o :: a, b, s, r, h => by
    obtain ⟨p, q, h1, h2, rfl⟩ := orun_cons_ok h
    obtain ⟨ra, rb, ha, hb, rfl, hl⟩ := orun_append C O tpl css a b p.1 q h2
    exact ⟨(ra.1, p.2 :: ra.2), rb, orun_cons_eq h1 ha, hb, rfl, by simp [hl]⟩

/-- A run of `a ++ o :: b`: the run of `a`, the step `o`, the run of `b`, and where the calls of
    `o` and of `b` are in the result. -/
theorem orun_split (C : Comp V) (O : Oracle V) (tpl : List SlotEl) (css : Bool)
    (a b : List (OOp V)) (o : OOp V) (s : OHost V) (r : OHost V × List (List Nat))
    (h : orun C O tpl css s (a ++ o :: b) = .ok r) :
    ∃ ra p rb, orun C O tpl css s a = .ok ra ∧ ostep C O tpl css ra.1 o = .ok p ∧
      orun C O tpl css p.1 b = .ok rb ∧ r.2[a.length]? = some p.2 ∧
      (∀ i, r.2[a.length + 1 + i]? = rb.2[i]?) ∧ r.1 = rb.1 := by
  obtain ⟨ra, rc, ha, hc, rfl, hl⟩ := orun_append C O tpl css a (o :: b) s r h
  obtain ⟨p, rb, h1, h2, rfl⟩ := orun_cons_ok hc
  refine ⟨ra, p, rb, ha, h1, h2, ?_, fun i => ?_, rfl⟩
  · simp [← hl]
  · rw [List.getElem?_append_right (by omega)]
    simp [hl, show a.length + 1 + i - a.length = i + 1 by omega]

/-! ## Frames -/

/-- Whether an operation adds the DOM listener `e` (sec-host-addeventlistener step 3). -/
def addsE (e : String × Nat × Bool) : OOp V → Bool
  | .op (.add t l c) => (t, l, c) == e
  | .addOnce t l c => (t, l, c) == e
  | _ => false

/-- Whether an operation is `removeEventListener` of the listener `e` (sec-host-removeeventlistener
    step 1). -/
def removesE (e : String × Nat × Bool) : OOp V → Bool
  | .op (.remove t l c) => (t, l, c) == e
  | _ => false

/-- A DOM listener that is not there is not added by an operation that does not add it
    ([DOM add an event listener](https://dom.spec.whatwg.org/#add-an-event-listener)). -/
theorem ostep_not_add (C : Comp V) (O : Oracle V) (tpl : List SlotEl) (css : Bool) (s s' : OHost V)
    (r : List Nat) (o : OOp V) (e : String × Nat × Bool) (h : ostep C O tpl css s o = .ok (s', r))
    (hn : addsE e o = false) (he : e ∉ s.x.dom) : e ∉ s'.x.dom := by
  cases o with
  | op o =>
    simp only [ostep] at h
    cases hx : xstep C O tpl css s.x o with
    | error _ => rw [hx] at h; cases h
    | ok x' =>
      rw [hx] at h; simp only [bind, Except.bind, pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, -⟩ := h
      have hd := xstep_dom C O tpl css s.x x' o hx
      cases o with
      | add t l c =>
        simp only at hd; rw [hd, mem_addDom_iff]
        simp only [addsE, beq_eq_false_iff_ne, ne_eq] at hn
        rintro (h | h)
        · exact he h
        · exact hn h.symm
      | remove t l c => simp only at hd; rw [hd]; exact fun h => he (List.mem_of_mem_erase h)
      | _ => simp only at hd; rw [hd]; exact he
  | addOnce t l c =>
    simp only [ostep] at h
    cases hx : xstep C O tpl css s.x (.add t l c) with
    | error _ => rw [hx] at h; cases h
    | ok x' =>
      rw [hx] at h; simp only [bind, Except.bind, pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, -⟩ := h
      have hd := xstep_dom C O tpl css s.x x' _ hx
      simp only at hd; rw [hd, mem_addDom_iff]
      simp only [addsE, beq_eq_false_iff_ne, ne_eq] at hn
      rintro (h | h)
      · exact he h
      · exact hn h.symm
  | domFire t =>
    simp only [ostep, pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, -⟩ := h
    exact fun h => he (List.mem_filter.mp h).1
  | compFire t =>
    simp only [ostep, pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, -⟩ := h
    exact he

theorem orun_not_add (C : Comp V) (O : Oracle V) (tpl : List SlotEl) (css : Bool)
    (e : String × Nat × Bool) :
    ∀ (os : List (OOp V)) (s : OHost V) (r : OHost V × List (List Nat)), e ∉ s.x.dom →
      (∀ o ∈ os, addsE e o = false) → orun C O tpl css s os = .ok r → e ∉ r.1.x.dom
  | [], s, r, he, _, h => by
    simp only [orun, pure, Except.pure, Except.ok.injEq] at h; subst h; exact he
  | o :: os, s, r, he, hn, h => by
    obtain ⟨p, q, h1, h2, rfl⟩ := orun_cons_ok h
    exact orun_not_add C O tpl css e os p.1 q
      (ostep_not_add C O tpl css s p.1 p.2 o e h1 (hn o (by simp)) he)
      (fun o' ho => hn o' (by simp [ho])) h2

/-- A DOM listener recorded with `once` stays, with its record, through an operation that neither
    removes it with `removeEventListener` (sec-host-removeeventlistener step 1) nor dispatches a DOM
    event of its type ([DOM inner invoke](https://dom.spec.whatwg.org/#concept-event-listener-inner-invoke)
    step 2.5): additions, connections, disconnections, microtasks (creations and destructions of
    the instance), attribute and property writes, child node changes and component events keep
    it. -/
theorem ostep_keep (C : Comp V) (O : Oracle V) (tpl : List SlotEl) (css : Bool) (s s' : OHost V)
    (r : List Nat) (o : OOp V) (e : String × Nat × Bool) (h : ostep C O tpl css s o = .ok (s', r))
    (hr : removesE e o = false) (hf : ∀ t, o = .domFire t → t ≠ e.1)
    (hd : e ∈ s.x.dom) (ho : e ∈ s.once) : e ∈ s'.x.dom ∧ e ∈ s'.once := by
  cases o with
  | op o =>
    simp only [ostep] at h
    cases hx : xstep C O tpl css s.x o with
    | error _ => rw [hx] at h; cases h
    | ok x' =>
      rw [hx] at h; simp only [bind, Except.bind, pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, -⟩ := h
      have hdd := xstep_dom C O tpl css s.x x' o hx
      cases o with
      | add t l c => simp only at hdd; rw [hdd]; exact ⟨mem_addDom _ _ _ _ _ hd, ho⟩
      | remove t l c =>
        simp only [removesE, beq_eq_false_iff_ne, ne_eq] at hr
        have hne : e ≠ (t, l, c) := fun h' => hr h'.symm
        simp only at hdd; rw [hdd]
        refine ⟨(List.mem_erase_of_ne hne).mpr hd, ?_⟩
        simp only [onceAfter, List.mem_filter, decide_eq_true_eq]
        exact ⟨ho, hne⟩
      | _ => simp only at hdd; rw [hdd]; exact ⟨hd, ho⟩
  | addOnce t l c =>
    simp only [ostep] at h
    cases hx : xstep C O tpl css s.x (.add t l c) with
    | error _ => rw [hx] at h; cases h
    | ok x' =>
      rw [hx] at h; simp only [bind, Except.bind, pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, -⟩ := h
      have hdd := xstep_dom C O tpl css s.x x' _ hx
      simp only at hdd ⊢; rw [hdd]
      refine ⟨mem_addDom _ _ _ _ _ hd, ?_⟩
      split
      · exact ho
      · exact List.mem_append_left _ ho
  | domFire t =>
    simp only [ostep, pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, -⟩ := h
    have ht : t ≠ e.1 := hf t rfl
    have hnot : ¬(e ∈ domCalls s.x.dom t ∧ e ∈ s.once) := by
      intro hm
      have hm := hm.1
      simp only [domCalls, List.mem_append, List.mem_filter, Bool.and_eq_true, beq_iff_eq] at hm
      rcases hm with ⟨_, h1, _⟩ | ⟨_, h1, _⟩ <;> exact ht h1.symm
    simp only [List.mem_filter, decide_eq_true_eq]
    exact ⟨⟨hd, hnot⟩, ⟨ho, hnot⟩⟩
  | compFire t =>
    simp only [ostep, pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, -⟩ := h
    exact ⟨hd, ho⟩

theorem orun_keep (C : Comp V) (O : Oracle V) (tpl : List SlotEl) (css : Bool)
    (e : String × Nat × Bool) :
    ∀ (os : List (OOp V)) (s : OHost V) (r : OHost V × List (List Nat)),
      (∀ o ∈ os, removesE e o = false ∧ ∀ t, o = .domFire t → t ≠ e.1) →
      e ∈ s.x.dom → e ∈ s.once → orun C O tpl css s os = .ok r → e ∈ r.1.x.dom ∧ e ∈ r.1.once
  | [], s, r, _, hd, ho, h => by
    simp only [orun, pure, Except.pure, Except.ok.injEq] at h; subst h; exact ⟨hd, ho⟩
  | o :: os, s, r, hn, hd, ho, h => by
    obtain ⟨p, q, h1, h2, rfl⟩ := orun_cons_ok h
    have ho' := hn o (by simp)
    obtain ⟨hd', ho''⟩ := ostep_keep C O tpl css s p.1 p.2 o e h1 ho'.1 ho'.2 hd ho
    exact orun_keep C O tpl css e os p.1 q (fun o' hm => hn o' (by simp [hm])) hd' ho'' h2

/-! ## DOM events and `once` -/

/-- **A listener added with `once` is called by one DOM event of its type**
    (ce.event.dom-listener, sec-host-addeventlistener step 3,
    [DOM inner invoke](https://dom.spec.whatwg.org/#concept-event-listener-inner-invoke) step 2.5).
    For every program from a new element of the shape

      `pre`, `addEventListener(t, l, { capture: c, once: true })`, `mid`, a DOM event of type `t`,
      `mid2`, a DOM event of type `t`, `suf`,

    where `pre`, `mid` and `mid2` never add `l` for `t` (with either `capture` flag) and `mid`
    neither removes it with `removeEventListener` nor dispatches a DOM event of type `t` (any other
    operation is allowed: attribute and property writes, connections and disconnections, the
    creation and destruction of instances, component events, DOM events of other types), the first
    of the two DOM events calls `l` and the second does not. -/
theorem once_dom_once (C : Comp V) (O : Oracle V) (tpl : List SlotEl) (css : Bool) (cfg : ShadowCfg)
    (st : Bool) (pre mid mid2 suf : List (OOp V)) (t : String) (l : Nat) (c : Bool)
    (r : OHost V × List (List Nat))
    (h : orun C O tpl css (OHost.new cfg st)
      (pre ++ .addOnce t l c :: mid ++ .domFire t :: mid2 ++ .domFire t :: suf) = .ok r)
    (hpre : ∀ o ∈ pre, ∀ c', addsE (t, l, c') o = false)
    (hmid : ∀ o ∈ mid, (∀ c', addsE (t, l, c') o = false ∧ removesE (t, l, c') o = false) ∧
      ∀ t', o = .domFire t' → t' ≠ t)
    (hmid2 : ∀ o ∈ mid2, ∀ c', addsE (t, l, c') o = false) :
    ∃ r1 r2, r.2[pre.length + 1 + mid.length]? = some r1 ∧ l ∈ r1 ∧
      r.2[pre.length + 1 + mid.length + 1 + mid2.length]? = some r2 ∧ l ∉ r2 := by
  have e : pre ++ .addOnce t l c :: mid ++ .domFire t :: mid2 ++ .domFire t :: suf =
      (pre ++ .addOnce t l c :: mid) ++ .domFire t :: (mid2 ++ .domFire t :: suf) := by simp
  rw [e] at h
  obtain ⟨ra, p1, rb, ha, hs1, hb, hr1, hrest, -⟩ := orun_split C O tpl css _ _ _ _ r h
  obtain ⟨rm, p2, rc, hm, hs2, hc, hr2, hrest2, -⟩ := orun_split C O tpl css _ _ _ _ rb hb
  obtain ⟨rp, p0, rq, hp, hs0, hq, -, -, hq1⟩ := orun_split C O tpl css pre mid _ _ ra ha
  -- after `pre`: `l` is no DOM listener of `t`
  have h0 : ∀ c', (t, l, c') ∉ rp.1.x.dom := fun c' =>
    orun_not_add C O tpl css _ pre _ rp (by simp [OHost.new, XHost.new]) (fun o ho => hpre o ho c') hp
  -- the addition with `once`
  simp only [ostep] at hs0
  cases hx : xstep C O tpl css rp.1.x (.add t l c) with
  | error _ => rw [hx] at hs0; cases hs0
  | ok x' =>
    rw [hx] at hs0
    simp only [bind, Except.bind, pure, Except.pure, Except.ok.injEq] at hs0
    subst hs0
    have hdx := xstep_dom C O tpl css rp.1.x x' _ hx
    simp only at hdx
    have hnc : rp.1.x.dom.contains (t, l, c) = false := by simpa using h0 c
    have hd1 : (t, l, c) ∈ x'.dom := by rw [hdx, mem_addDom_iff]; exact Or.inr rfl
    have ho1 : (t, l, c) ∈ (if rp.1.x.dom.contains (t, l, c) then rp.1.once else rp.1.once ++ [(t, l, c)]) := by
      rw [hnc]; simp
    have hother1 : ∀ c', c' ≠ c → (t, l, c') ∉ x'.dom := by
      intro c' hc' hm
      rw [hdx, mem_addDom_iff] at hm
      rcases hm with hm | hm
      · exact h0 c' hm
      · simp only [Prod.mk.injEq, true_and] at hm; exact hc' hm
    -- through `mid`
    have hk := orun_keep C O tpl css (t, l, c) mid _ rq
      (fun o ho => ⟨((hmid o ho).1 c).2, fun t' e' => (hmid o ho).2 t' e'⟩) hd1 ho1 hq
    have hother2 : ∀ c', c' ≠ c → (t, l, c') ∉ rq.1.x.dom := fun c' hc' =>
      orun_not_add C O tpl css _ mid _ rq (hother1 c' hc') (fun o ho => ((hmid o ho).1 c').1) hq
    rw [← hq1] at hk hother2
    -- the first DOM event
    obtain ⟨e1, hsub1, hrm1⟩ := ostep_domFire C O tpl css _ _ _ t hs1
    have hgone : ∀ c', (t, l, c') ∉ p1.1.x.dom := by
      intro c' hm
      by_cases hc' : c' = c
      · subst hc'; exact hrm1 l c' hk.1 hk.2 hm
      · exact hother2 c' hc' (hsub1 _ hm)
    -- through `mid2`
    have hgone2 : ∀ c', (t, l, c') ∉ rm.1.x.dom := fun c' =>
      orun_not_add C O tpl css _ mid2 _ rm (hgone c') (fun o ho => hmid2 o ho c') hm
    -- the second DOM event
    obtain ⟨e2, -, -⟩ := ostep_domFire C O tpl css _ _ _ t hs2
    refine ⟨p1.2, p2.2, ?_, ?_, ?_, ?_⟩
    · rw [show pre.length + 1 + mid.length = (pre ++ OOp.addOnce t l c :: mid).length by simp; omega]
      exact hr1
    · rw [e1]; exact (mem_domCalls _ _ _).mpr ⟨c, hk.1⟩
    · rw [show pre.length + 1 + mid.length + 1 + mid2.length =
          (pre ++ OOp.addOnce t l c :: mid).length + 1 + mid2.length by simp; omega, hrest, hr2]
    · rw [e2]
      intro hm
      obtain ⟨c', hc'⟩ := (mem_domCalls _ _ _).mp hm
      exact hgone2 c' hc'

/-! ## Component events -/

theorem xrunT_cons_eq {C : Comp V} {O : Oracle V} {tpl : List SlotEl} {css : Bool} {xs xs' : XHost V}
    {op : XOp V} {ops : List (XOp V)} {q : XHost V × List EvOp}
    (h1 : xstep C O tpl css xs op = .ok xs') (h2 : xrunT C O tpl css xs' ops = .ok q) :
    xrunT C O tpl css xs (op :: ops) = .ok (q.1, evOps xs xs'.h op ++ q.2) := by
  simp only [xrunT, h1, bind, Except.bind, h2, pure, Except.pure]

/-- A run of a program and the run of the existing machine `xrunT` (sec-annex-d-elements-ext) on
    the operations it performs without `once` and without events, from states with the same parts
    other than the DOM listeners, end in states with the same parts other than the DOM listeners. -/
theorem orun_xrun (C : Comp V) (O : Oracle V) (tpl : List SlotEl) (css : Bool) :
    ∀ (os : List (OOp V)) (s : OHost V) (y : XHost V) (r : OHost V × List (List Nat)),
      nd s.x = nd y → orun C O tpl css s os = .ok r →
      ∃ xr, xrunT C O tpl css y (xops os) = .ok xr ∧ nd r.1.x = nd xr.1
  | [], s, y, r, he, h => by
    simp only [orun, pure, Except.pure, Except.ok.injEq] at h; subst h
    exact ⟨(y, []), rfl, he⟩
  | o :: os, s, y, r, he, h => by
    obtain ⟨p, q, h1, h2, rfl⟩ := orun_cons_ok h
    cases o with
    | op o =>
      simp only [ostep] at h1
      cases hx : xstep C O tpl css s.x o with
      | error _ => rw [hx] at h1; cases h1
      | ok x' =>
        rw [hx] at h1; simp only [bind, Except.bind, pure, Except.pure, Except.ok.injEq] at h1; subst h1
        obtain ⟨y', hy, hn⟩ := (nd_xstep C O tpl css s.x y o he).2 x' hx
        obtain ⟨xr, hxr, hn2⟩ := orun_xrun C O tpl css os _ y' q hn h2
        exact ⟨_, xrunT_cons_eq hy hxr, hn2⟩
    | addOnce t l c =>
      simp only [ostep] at h1
      cases hx : xstep C O tpl css s.x (.add t l c) with
      | error _ => rw [hx] at h1; cases h1
      | ok x' =>
        rw [hx] at h1; simp only [bind, Except.bind, pure, Except.pure, Except.ok.injEq] at h1; subst h1
        obtain ⟨y', hy, hn⟩ := (nd_xstep C O tpl css s.x y _ he).2 x' hx
        obtain ⟨xr, hxr, hn2⟩ := orun_xrun C O tpl css os _ y' q hn h2
        exact ⟨_, xrunT_cons_eq hy hxr, hn2⟩
    | domFire t =>
      simp only [ostep, pure, Except.pure, Except.ok.injEq] at h1; subst h1
      exact orun_xrun C O tpl css os _ y q (by simpa [nd] using he) h2
    | compFire t =>
      simp only [ostep, pure, Except.pure, Except.ok.injEq] at h1; subst h1
      exact orun_xrun C O tpl css os _ y q he h2

/-- **Component events after any program** (ce.event.dispatcher, legacy.dispatcher.dispatch,
    sec-host-addeventlistener steps 1 and 2, sec-host-removeeventlistener steps 2 and 3,
    sec-host-connected steps 16 and 17). For every program from a new element, a component event of
    type `t` dispatched after its prefix `pre` calls the listeners that a component event calls in
    the existing machine `xrunT` run on `pre` without `once` and without DOM events (`once` and DOM
    events are invisible to it, whatever connections, disconnections and re-creations `pre`
    contains). When that run leaves an instance, destroys none and never adds a listener for a type
    it is already added for, these are, by `x_dispatch`, exactly the listeners added for `t` (with
    or without `once`, before or after the creation) and not removed for `t` by
    `removeEventListener` since, in the order they were added. -/
theorem comp_fire (C : Comp V) (O : Oracle V) (tpl : List SlotEl) (css : Bool) (cfg : ShadowCfg)
    (st : Bool) (pre suf : List (OOp V)) (t : String) (r : OHost V × List (List Nat))
    (h : orun C O tpl css (OHost.new cfg st) (pre ++ .compFire t :: suf) = .ok r) :
    ∃ xr, xrunT C O tpl css (XHost.new cfg st) (xops pre) = .ok xr ∧
      r.2[pre.length]? = some (dispatchC xr.1.ev t) ∧
      (xr.1.h.inst.isSome = true → (∀ g, XLog.destroyed g ∉ xr.1.log) → xNoDup [] (xops pre) →
        r.2[pre.length]? = some (((xactive [] (xops pre)).filter (·.1 == t)).map (·.2))) := by
  obtain ⟨ra, p, rb, ha, hs, -, hr, -, -⟩ := orun_split C O tpl css pre suf _ _ r h
  simp only [ostep, pure, Except.pure, Except.ok.injEq] at hs
  subst hs
  obtain ⟨xr, hxr, hn⟩ := orun_xrun C O tpl css pre _ (XHost.new cfg st) ra rfl ha
  have e : r.2[pre.length]? = some (dispatchC xr.1.ev t) := by rw [hr, nd_dispatchC hn]
  refine ⟨xr, hxr, e, fun hi hnd hnodup => ?_⟩
  rw [e, (x_dispatch C O tpl css cfg st (xops pre) xr hxr hnd hnodup t).1 hi]

theorem xops_append : ∀ (a b : List (OOp V)), xops (a ++ b) = xops a ++ xops b
  | [], _ => rfl
  | .op _ :: a, b => by simp [xops, xops_append a b]
  | .addOnce _ _ _ :: a, b => by simp [xops, xops_append a b]
  | .domFire _ :: a, b => by simp [xops, xops_append a b]
  | .compFire _ :: a, b => by simp [xops, xops_append a b]

theorem xactive_append : ∀ (a : List (String × Nat)) (x y : List (XOp V)),
    xactive a (x ++ y) = xactive (xactive a x) y
  | _, [], _ => rfl
  | _, .add _ _ _ :: x, y => xactive_append _ x y
  | _, .remove _ _ _ :: x, y => xactive_append _ x y
  | a, .setAttribute _ _ :: x, y => xactive_append a x y
  | a, .removeAttribute _ :: x, y => xactive_append a x y
  | a, .setProp _ _ :: x, y => xactive_append a x y
  | a, .selfAssign _ _ :: x, y => xactive_append a x y
  | a, .connect :: x, y => xactive_append a x y
  | a, .disconnect :: x, y => xactive_append a x y
  | a, .microtask :: x, y => xactive_append a x y
  | a, .flushSync :: x, y => xactive_append a x y
  | a, .append _ :: x, y => xactive_append a x y
  | a, .removeChild _ :: x, y => xactive_append a x y

theorem xactive_keep (t : String) (l : Nat) :
    ∀ (xs : List (XOp V)) (a : List (String × Nat)), (t, l) ∈ a →
      (∀ c, XOp.remove t l c ∉ xs) → (t, l) ∈ xactive a xs
  | [], _, ha, _ => ha
  | .add t' l' c' :: xs, a, ha, hn => by
    apply xactive_keep t l xs _ _ (fun c hc => hn c (by simp [hc]))
    split
    · exact ha
    · exact List.mem_append_left _ ha
  | .remove t' l' c' :: xs, a, ha, hn => by
    apply xactive_keep t l xs _ _ (fun c hc => hn c (by simp [hc]))
    have hne : (t, l) ≠ (t', l') := by
      intro e; simp only [Prod.mk.injEq] at e; obtain ⟨rfl, rfl⟩ := e
      exact hn c' (by simp)
    exact (List.mem_erase_of_ne hne).mpr ha
  | .setAttribute _ _ :: xs, a, ha, hn => xactive_keep t l xs a ha (fun c hc => hn c (by simp [hc]))
  | .removeAttribute _ :: xs, a, ha, hn => xactive_keep t l xs a ha (fun c hc => hn c (by simp [hc]))
  | .setProp _ _ :: xs, a, ha, hn => xactive_keep t l xs a ha (fun c hc => hn c (by simp [hc]))
  | .selfAssign _ _ :: xs, a, ha, hn => xactive_keep t l xs a ha (fun c hc => hn c (by simp [hc]))
  | .connect :: xs, a, ha, hn => xactive_keep t l xs a ha (fun c hc => hn c (by simp [hc]))
  | .disconnect :: xs, a, ha, hn => xactive_keep t l xs a ha (fun c hc => hn c (by simp [hc]))
  | .microtask :: xs, a, ha, hn => xactive_keep t l xs a ha (fun c hc => hn c (by simp [hc]))
  | .flushSync :: xs, a, ha, hn => xactive_keep t l xs a ha (fun c hc => hn c (by simp [hc]))
  | .append _ :: xs, a, ha, hn => xactive_keep t l xs a ha (fun c hc => hn c (by simp [hc]))
  | .removeChild _ :: xs, a, ha, hn => xactive_keep t l xs a ha (fun c hc => hn c (by simp [hc]))

theorem xops_no_remove (t : String) (l : Nat) :
    ∀ (os : List (OOp V)), (∀ o ∈ os, ∀ c, removesE (t, l, c) o = false) →
      ∀ c, XOp.remove t l c ∉ xops os
  | [], _, _ => by simp [xops]
  | .op o :: os, hn, c => by
    intro hm
    simp only [xops, List.mem_cons] at hm
    rcases hm with e | hm
    · subst e
      have := hn (.op (.remove t l c)) (by simp) c
      simp [removesE] at this
    · exact xops_no_remove t l os (fun o' ho c' => hn o' (by simp [ho]) c') c hm
  | .addOnce _ _ _ :: os, hn, c => by
    intro hm
    simp only [xops, List.mem_cons] at hm
    rcases hm with e | hm
    · cases e
    · exact xops_no_remove t l os (fun o' ho c' => hn o' (by simp [ho]) c') c hm
  | .domFire _ :: os, hn, c => by
    simp only [xops]
    exact xops_no_remove t l os (fun o' ho c' => hn o' (by simp [ho]) c') c
  | .compFire _ :: os, hn, c => by
    simp only [xops]
    exact xops_no_remove t l os (fun o' ho c' => hn o' (by simp [ho]) c') c

/-- **A listener added with `once` stays a component event listener** (ce.event.dispatcher,
    sec-host-addeventlistener steps 1 and 2, sec-addcomponenteventlistener; DOM removes a `once`
    listener without calling `removeEventListener`). For every program from a new element of the
    shape `pre`, `addEventListener(t, l, { capture: c, once: true })`, `mid`, a component event of
    type `t`, `suf`, where `mid` does not remove `l` for `t` with `removeEventListener` (it may
    dispatch any DOM events, which remove `l` from the DOM listeners), the component event calls `l`
    when the run of `xrunT` on the operations before it leaves an instance, destroys none and never
    adds a listener for a type it is already added for. -/
theorem once_comp_called (C : Comp V) (O : Oracle V) (tpl : List SlotEl) (css : Bool)
    (cfg : ShadowCfg) (st : Bool) (pre mid suf : List (OOp V)) (t : String) (l : Nat) (c : Bool)
    (r : OHost V × List (List Nat))
    (h : orun C O tpl css (OHost.new cfg st) (pre ++ .addOnce t l c :: mid ++ .compFire t :: suf) = .ok r)
    (hmid : ∀ o ∈ mid, ∀ c', removesE (t, l, c') o = false) :
    ∃ xr, xrunT C O tpl css (XHost.new cfg st) (xops (pre ++ .addOnce t l c :: mid)) = .ok xr ∧
      (xr.1.h.inst.isSome = true → (∀ g, XLog.destroyed g ∉ xr.1.log) →
        xNoDup [] (xops (pre ++ .addOnce t l c :: mid)) →
        ∃ r1, r.2[pre.length + 1 + mid.length]? = some r1 ∧ l ∈ r1) := by
  obtain ⟨xr, hxr, -, hact⟩ := comp_fire C O tpl css cfg st _ suf t r h
  refine ⟨xr, hxr, fun hi hnd hn => ?_⟩
  have hr := hact hi hnd hn
  simp only [List.length_append, List.length_cons] at hr
  refine ⟨_, by rw [show pre.length + 1 + mid.length = pre.length + (mid.length + 1) by omega]; exact hr, ?_⟩
  · have hm : (t, l) ∈ xactive [] (xops (pre ++ .addOnce t l c :: mid)) := by
      rw [xops_append, xactive_append]
      simp only [xops, xactive]
      apply xactive_keep t l _ _ _ (xops_no_remove t l mid hmid)
      split
      · rename_i hc; simpa using hc
      · simp
    simp only [List.mem_map, List.mem_filter, beq_iff_eq]
    exact ⟨(t, l), ⟨hm, rfl⟩, rfl⟩

/-- **One DOM call, every component call** (ce.event.dispatcher, ce.event.dom-listener,
    sec-host-addeventlistener, [DOM inner invoke](https://dom.spec.whatwg.org/#concept-event-listener-inner-invoke)
    step 2.5). For every program from a new element of the shape

      `pre`, `addEventListener(t, l, { capture: c, once: true })`, `mid`, a DOM event of type `t`,
      `mid2`, a DOM event of type `t`, `mid3`, a component event of type `t`, `suf`,

    with the hypotheses of `once_dom_once` and no `removeEventListener` of `l` for `t` in `mid2` and
    `mid3`, the first DOM event calls `l`, the second does not, and the component event calls `l`
    when the instance exists then (the run of `xrunT` on the operations before it leaves an
    instance, destroys none, and never adds a listener for a type it is already added for). -/
theorem once_dom_comp (C : Comp V) (O : Oracle V) (tpl : List SlotEl) (css : Bool) (cfg : ShadowCfg)
    (st : Bool) (pre mid mid2 mid3 suf : List (OOp V)) (t : String) (l : Nat) (c : Bool)
    (r : OHost V × List (List Nat))
    (h : orun C O tpl css (OHost.new cfg st)
      (pre ++ .addOnce t l c :: mid ++ .domFire t :: mid2 ++ .domFire t :: mid3 ++ .compFire t :: suf) = .ok r)
    (hpre : ∀ o ∈ pre, ∀ c', addsE (t, l, c') o = false)
    (hmid : ∀ o ∈ mid, (∀ c', addsE (t, l, c') o = false ∧ removesE (t, l, c') o = false) ∧
      ∀ t', o = .domFire t' → t' ≠ t)
    (hmid2 : ∀ o ∈ mid2, ∀ c', addsE (t, l, c') o = false ∧ removesE (t, l, c') o = false)
    (hmid3 : ∀ o ∈ mid3, ∀ c', removesE (t, l, c') o = false) :
    (∃ r1 r2, r.2[pre.length + 1 + mid.length]? = some r1 ∧ l ∈ r1 ∧
      r.2[pre.length + 1 + mid.length + 1 + mid2.length]? = some r2 ∧ l ∉ r2) ∧
    ∃ xr, xrunT C O tpl css (XHost.new cfg st)
        (xops (pre ++ .addOnce t l c :: mid ++ .domFire t :: mid2 ++ .domFire t :: mid3)) = .ok xr ∧
      (xr.1.h.inst.isSome = true → (∀ g, XLog.destroyed g ∉ xr.1.log) →
        xNoDup [] (xops (pre ++ .addOnce t l c :: mid ++ .domFire t :: mid2 ++ .domFire t :: mid3)) →
        ∃ r3, r.2[pre.length + 1 + mid.length + 1 + mid2.length + 1 + mid3.length]? = some r3 ∧ l ∈ r3) := by
  refine ⟨once_dom_once C O tpl css cfg st pre mid mid2 (mid3 ++ .compFire t :: suf) t l c r
    (by simpa using h) hpre hmid (fun o ho c' => (hmid2 o ho c').1), ?_⟩
  have e1 : pre ++ .addOnce t l c :: mid ++ .domFire t :: mid2 ++ .domFire t :: mid3 =
      pre ++ .addOnce t l c :: (mid ++ .domFire t :: mid2 ++ .domFire t :: mid3) := by simp
  have h' : orun C O tpl css (OHost.new cfg st)
      (pre ++ .addOnce t l c :: (mid ++ .domFire t :: mid2 ++ .domFire t :: mid3) ++ .compFire t :: suf) = .ok r := by
    simpa using h
  have hm : ∀ o ∈ mid ++ .domFire t :: mid2 ++ .domFire t :: mid3, ∀ c', removesE (t, l, c') o = false := by
    intro o ho c'
    simp only [List.mem_append, List.mem_cons] at ho
    rcases ho with (ho | rfl | ho) | rfl | ho
    · exact ((hmid o ho).1 c').2
    · rfl
    · exact (hmid2 o ho c').2
    · rfl
    · exact hmid3 o ho c'
  obtain ⟨xr, hxr, hc⟩ := once_comp_called C O tpl css cfg st pre _ suf t l c r h' hm
  rw [e1]
  refine ⟨xr, hxr, fun hi hnd hn => ?_⟩
  obtain ⟨r3, hr3, hl⟩ := hc hi hnd hn
  refine ⟨r3, ?_, hl⟩
  rw [← hr3]
  congr 1
  simp; omega

/-! ## The rest of the host -/

/-- The results of the component dispatches of a program, in order (ce.event.dispatcher). -/
def compResults : List (OOp V) → List (List Nat) → List (List Nat)
  | .compFire _ :: os, r :: rs => r :: compResults os rs
  | _ :: os, _ :: rs => compResults os rs
  | _, _ => []

/-- The simulation: a run of a program from `s` and a run of its plain program from a state with
    the same parts other than the DOM listeners. -/
theorem comp_sim (C : Comp V) (O : Oracle V) (tpl : List SlotEl) (css : Bool) :
    ∀ (os : List (OOp V)) (s s2 : OHost V) (r : OHost V × List (List Nat)), nd s.x = nd s2.x →
      orun C O tpl css s os = .ok r →
      ∃ r2, orun C O tpl css s2 (os.filterMap plainOp) = .ok r2 ∧ nd r.1.x = nd r2.1.x ∧
        compResults os r.2 = compResults (os.filterMap plainOp) r2.2
  | [], s, s2, r, he, h => by
    simp only [orun, pure, Except.pure, Except.ok.injEq] at h; subst h
    exact ⟨(s2, []), rfl, he, rfl⟩
  | o :: os, s, s2, r, he, h => by
    obtain ⟨p, q, h1, h2, rfl⟩ := orun_cons_ok h
    cases o with
    | op o =>
      simp only [ostep] at h1
      cases hx : xstep C O tpl css s.x o with
      | error e => rw [hx] at h1; cases h1
      | ok x' =>
        rw [hx] at h1; simp only [bind, Except.bind, pure, Except.pure, Except.ok.injEq] at h1; subst h1
        obtain ⟨y', hy, hn⟩ := (nd_xstep C O tpl css s.x s2.x o he).2 x' hx
        have hs2 : ostep C O tpl css s2 (.op o) = .ok (⟨y', onceAfter s2.once o⟩, []) := by
          simp only [ostep, hy]; rfl
        obtain ⟨r2, hr2, hn2, hc⟩ := comp_sim C O tpl css os _ ⟨y', onceAfter s2.once o⟩ q hn h2
        refine ⟨((r2.1, [] :: r2.2)), ?_, hn2, ?_⟩
        · simp only [List.filterMap_cons, plainOp]; exact orun_cons_eq hs2 hr2
        · simp only [List.filterMap_cons, plainOp, compResults]; exact hc
    | addOnce t l c =>
      simp only [ostep] at h1
      cases hx : xstep C O tpl css s.x (.add t l c) with
      | error e => rw [hx] at h1; cases h1
      | ok x' =>
        rw [hx] at h1; simp only [bind, Except.bind, pure, Except.pure, Except.ok.injEq] at h1; subst h1
        obtain ⟨y', hy, hn⟩ := (nd_xstep C O tpl css s.x s2.x _ he).2 x' hx
        have hs2 : ostep C O tpl css s2 (.op (.add t l c)) = .ok (⟨y', s2.once⟩, []) := by
          simp only [ostep, hy]; rfl
        obtain ⟨r2, hr2, hn2, hc⟩ := comp_sim C O tpl css os _ ⟨y', s2.once⟩ q hn h2
        refine ⟨((r2.1, [] :: r2.2)), ?_, hn2, ?_⟩
        · simp only [List.filterMap_cons, plainOp]; exact orun_cons_eq hs2 hr2
        · simp only [List.filterMap_cons, plainOp, compResults]; exact hc
    | domFire t =>
      simp only [ostep, pure, Except.pure, Except.ok.injEq] at h1; subst h1
      obtain ⟨r2, hr2, hn2, hc⟩ := comp_sim C O tpl css os _ s2 q (by simpa [nd] using he) h2
      refine ⟨r2, ?_, hn2, ?_⟩
      · simp only [List.filterMap_cons, plainOp]; exact hr2
      · simp only [List.filterMap_cons, plainOp, compResults]; exact hc
    | compFire t =>
      simp only [ostep, pure, Except.pure, Except.ok.injEq] at h1; subst h1
      obtain ⟨r2, hr2, hn2, hc⟩ := comp_sim C O tpl css os _ s2 q he h2
      refine ⟨((r2.1, dispatchC s2.x.ev t :: r2.2)), ?_, hn2, ?_⟩
      · simp only [List.filterMap_cons, plainOp]
        exact orun_cons_eq (p := (s2, dispatchC s2.x.ev t)) rfl hr2
      · simp only [List.filterMap_cons, plainOp, compResults, nd_dispatchC he, hc]

/-- **`once` and DOM events change nothing but the DOM listeners** (ce.event.dispatcher,
    sec-host-addeventlistener steps 1 and 2, sec-addcomponenteventlistener; DOM removes a `once`
    listener without calling `removeEventListener`). For every program from a new element, every
    part of the host other than its DOM listeners (`nd`: the host machine, [[PendingListeners]], the
    component event registrations, the instance, the slots, the shadow root, the style and the log)
    and the listeners called by every component dispatch are those of the same program in which
    every listener is added without `once` and no DOM event is dispatched. -/
theorem comp_same (C : Comp V) (O : Oracle V) (tpl : List SlotEl) (css : Bool) (cfg : ShadowCfg)
    (st : Bool) (os : List (OOp V)) (r : OHost V × List (List Nat))
    (h : orun C O tpl css (OHost.new cfg st) os = .ok r) :
    ∃ r2, orun C O tpl css (OHost.new cfg st) (os.filterMap plainOp) = .ok r2 ∧
      nd r.1.x = nd r2.1.x ∧ compResults os r.2 = compResults (os.filterMap plainOp) r2.2 :=
  comp_sim C O tpl css os _ _ r rfl h

end SvelteElements.CE.R19
