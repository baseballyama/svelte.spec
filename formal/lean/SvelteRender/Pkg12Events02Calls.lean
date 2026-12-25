/-
  Annex D.6 (SvelteRender), work package 12-events-02: the calls of functions of user code in one
  dispatch (`xdispatch`).

  * `xdispatch_base`: the calls of handler functions, the flags and the slots of `xdispatch` are those of
    `dispatch` of `Pkg12Events01`, so its theorems hold for `xdispatch`.
  * `calls_eq`: the functions of user code called are exactly those that these handler functions call,
    each with the node of the call as the this value and with the event as its only argument.
  * `calls_from`: the listener that runs each call, and its options.
  * `canceled_eq`: `preventDefault()` cancels the event exactly in the listeners that are not passive.
-/
import SvelteRender.Pkg12Events02Page

namespace SvelteRender.Pkg12Events02

open SvelteRender.BindEvents (Lis Call CallKind)
open SvelteRender.Pkg12Events01

variable {U : Type}

/-- The `passive` options do not change the listeners (sec-addmanagedlistener). -/
def Sync (X : XEnv U) : Prop := ∀ y, (X.ls y).map (·.lis) = (X.E.nd y).listeners

/-- A handler function passes its this value and its arguments to the function that it calls
    (sec-createhandlerfunction step 5.e, sec-applyspreadeventhandler step 5), and which function it calls
    does not depend on them. -/
theorem callFn_called {m : Nat → String → Val U} {r : Nat → Val U} {f : HFn U} {this t : JV}
    {args a : List JV} {u : U} (h : callFn m r f this args = .called u t a) :
    t = this ∧ a = args ∧ ∀ this' args', callFn m r f this' args' = .called u this' args' := by
  have hv : ∀ v : Val U, callVal v this args = .called u t a →
      t = this ∧ a = args ∧ ∀ this' args', callVal v this' args' = .called u this' args' := by
    intro v h
    cases v <;> simp only [callVal] at h <;> cases h
    exact ⟨rfl, rfl, fun _ _ => rfl⟩
  cases f with
  | value v => exact hv v h
  | current x k => exact hv _ h
  | reread e =>
    simp only [callFn] at h ⊢
    split at h
    · cases h
    · rename_i hn
      obtain ⟨a, b, c⟩ := hv _ h
      exact ⟨a, b, fun t' a' => by rw [ite_eq_right hn]; exact c t' a'⟩

/-- The function of user code that the call of a handler function on the node `c.node` calls: its this
    value is the node and its only argument the event (event.handler.this-and-arguments). -/
def view (X : XEnv U) (c : Call (H U)) : Option (Src × U × JV × List JV × CallKind × Nat × Bool) :=
  match callFn X.merged X.read c.h.fn .undef [] with
  | .called u _ _ => some (c.h.src, u, .node c.node, [.event], c.kind, c.at_, c.capture)
  | _ => none

/-- The parts of a call of a function of user code that `view` gives. -/
def UCall.key (o : UCall U) : Src × U × JV × List JV × CallKind × Nat × Bool :=
  (o.src, o.fn, o.this, o.args, o.kind, o.at_, o.capture)

/-- A call comes from a listener of its node `at_`, under the options of that listener: it is the call of
    that listener's own handler, or the call of the delegated handler of a node `x` made by a listener
    that performs DispatchDelegated (sec-dispatchdelegated, sec-addmanagedlistener). -/
def From (X : XEnv U) (o : UCall U) : Prop :=
  o.at_ ∈ nodesOf X.E.path ∧ ∃ l ∈ X.ls o.at_, o.passive = l.passive ∧ o.root = isRootAny l.lis ∧
    ∃ h x, o.src = h.src ∧ o.this = .node x ∧ o.args = [.event] ∧
      callFn X.merged X.read h.fn (.node x) [.event] = .called o.fn (.node x) [.event] ∧
      ((x = o.at_ ∧ ((o.kind = .native ∧ l.lis = .native X.E.type o.capture h) ∨
          (o.kind = .managed ∧ l.lis = .managed X.E.type o.capture h))) ∨
        (o.kind = .delegated ∧ o.capture = false ∧ isBoundary X.E.type l.lis ∧
          X.E.deleg x = some h))

/-- Whether the call cancels the event: the event is cancelable, the function calls `preventDefault()`,
    and the listener that runs the call is not passive (event.attach.passive). -/
def cancels (X : XEnv U) (o : UCall U) : Bool :=
  X.cancelable && X.prevents o.fn && !X.isPassive o.passive o.at_

/-- The invariant of a dispatch. -/
structure CallsOK (X : XEnv U) (st : XSt U) : Prop where
  keys : st.calls.map UCall.key = st.base.log.filterMap (view X)
  src : ∀ o ∈ st.calls, From X o
  canceled : st.canceled = st.calls.any (cancels X)

/-- `CallsOK` is about the log of the base state only. -/
theorem CallsOK.congr {X : XEnv U} {st : XSt U} (h : CallsOK X st) {b : St (H U)}
    (hb : b.log = st.base.log) : CallsOK X { st with base := b } :=
  ⟨by rw [hb]; exact h.keys, h.src, h.canceled⟩

theorem xcall_ok (X : XEnv U) {p : Option Bool} {r : Bool} {st : XSt U} {c : Call (H U)}
    (h : CallsOK X st)
    (hc : ∀ u, callFn X.merged X.read c.h.fn (.node c.node) [.event] = .called u (.node c.node) [.event] →
      From X ⟨c.h.src, u, .node c.node, [.event], c.kind, c.at_, c.capture, p, r⟩) :
    CallsOK X (xcall X p r (.node c.node) [.event] st c) ∧
      (xcall X p r (.node c.node) [.event] st c).base = call X.E st.base c := by
  unfold xcall
  split
  · rename_i u t a e
    obtain ⟨rfl, rfl, e'⟩ := callFn_called e
    refine ⟨⟨?_, ?_, ?_⟩, rfl⟩
    · simp [call, h.keys, UCall.key, view, e']
    · intro o ho
      rcases List.mem_append.mp ho with ho | ho
      · exact h.src o ho
      · simp only [List.mem_singleton] at ho; subst ho; exact hc u e
    · simp [h.canceled, cancels]
  · rename_i hn
    refine ⟨⟨?_, h.src, h.canceled⟩, rfl⟩
    have : view X c = none := by
      unfold view; split
      · rename_i u t a e
        exact absurd ((callFn_called e).2.2 _ _) (hn u _ _)
      · rfl
    simp [call, h.keys, this]

/-- The listener `l` of the node `b` of the path performs DispatchDelegated. -/
structure Runner (X : XEnv U) (b : Nat) (l : PLis U) : Prop where
  path : b ∈ nodesOf X.E.path
  mem : l ∈ X.ls b
  bound : isBoundary X.E.type l.lis

theorem xdstep_ok (X : XEnv U) (tgt : Option Nat) {b x : Nat} {l : PLis U} (hl : Runner X b l)
    {st : XSt U} (h : CallsOK X st) :
    CallsOK X (xdstep X l.passive (isRootAny l.lis) tgt b x st) ∧
      (xdstep X l.passive (isRootAny l.lis) tgt b x st).base = dstep X.E tgt b x st.base := by
  unfold xdstep dstep
  cases hd : X.E.deleg x with
  | none => exact ⟨h, rfl⟩
  | some g =>
    simp only
    split
    · exact xcall_ok X (c := ⟨g, x, b, .delegated, false⟩) h (fun u hu =>
        ⟨hl.path, l, hl.mem, rfl, rfl, g, x, rfl, rfl, rfl, hu, .inr ⟨rfl, rfl, hl.bound, hd⟩⟩)
    · exact ⟨h, rfl⟩

theorem xwalk_ok (X : XEnv U) (tgt : Option Nat) {b : Nat} {l : PLis U} (hl : Runner X b l) :
    ∀ (xs : List Nat) {st : XSt U}, CallsOK X st →
      CallsOK X (xwalk X l.passive (isRootAny l.lis) tgt b xs st) ∧
        (xwalk X l.passive (isRootAny l.lis) tgt b xs st).base = walk X.E tgt b xs st.base
  | [], _, h => ⟨h, rfl⟩
  | x :: xs, st, h => by
    obtain ⟨h1, h2⟩ := xdstep_ok X tgt (x := x) hl h
    simp only [xwalk, walk]
    split
    · exact ⟨h, rfl⟩
    · rw [← h2]
      split
      · exact ⟨h1, rfl⟩
      · exact xwalk_ok X tgt hl xs h1

theorem xdgo_ok (X : XEnv U) (tgt : Option Nat) (cp : List Nat) {b : Nat} (was : Bool) (s : Nat)
    {l : PLis U} (hl : Runner X b l) {st : XSt U} (h : CallsOK X st) :
    CallsOK X (xdgo X l.passive (isRootAny l.lis) tgt cp b was st s) ∧
      (xdgo X l.passive (isRootAny l.lis) tgt cp b was st s).base = dgo X.E tgt cp b was st.base s := by
  unfold xdgo dgo
  split
  · exact ⟨h, rfl⟩
  · obtain ⟨h1, h2⟩ := xwalk_ok X tgt hl (cp.drop s) h
    simp only [← h2]
    exact ⟨h1.congr rfl, trivial⟩

theorem xddel_ok (X : XEnv U) (j : Nat) {b : Nat} {l : PLis U} (hl : Runner X b l) {st : XSt U}
    (h : CallsOK X st) : CallsOK X (xddel X l.passive (isRootAny l.lis) j b st) ∧
      (xddel X l.passive (isRootAny l.lis) j b st).base = ddel X.E j b st.base := by
  unfold xddel ddel
  split
  · exact ⟨h, rfl⟩
  · have h0 : CallsOK X (if st.base.stop then st else { st with base := { st.base with stoppedAt := none } }) ∧
        (if st.base.stop then st else { st with base := { st.base with stoppedAt := none } }).base =
          if st.base.stop then st.base else { st.base with stoppedAt := none } := by
      split
      · exact ⟨h, rfl⟩
      · exact ⟨h.congr rfl, rfl⟩
    obtain ⟨a1, a2⟩ := h0
    simp only [← a2]
    generalize (if st.base.stop = true then st
      else { st with base := { st.base with stoppedAt := none } } : XSt U) = st0 at a1
    cases st.base.handledAt with
    | none => exact xdgo_ok X _ _ _ _ hl a1
    | some a =>
      simp only
      split
      · exact ⟨a1.congr rfl, rfl⟩
      · split
        · exact ⟨a1, rfl⟩
        · exact xdgo_ok X _ _ _ _ hl a1

theorem xinvoke_ok (X : XEnv U) (j : Nat) {b : Nat} (cap : Bool) (hb : b ∈ nodesOf X.E.path) {l : PLis U}
    (hl : l ∈ X.ls b) {st : XSt U} (h : CallsOK X st) : CallsOK X (xinvoke X j b cap st l) ∧
      (xinvoke X j b cap st l).base = invokeI X.E j b cap st.base l.lis := by
  obtain ⟨lis, p⟩ := l
  unfold xinvoke invokeI
  split
  · exact ⟨h, rfl⟩
  · cases lis with
    | native t c g =>
      simp only [matchesL, invoke, Bool.and_eq_true, beq_iff_eq, callback]
      split
      · rename_i hc
        obtain ⟨rfl, rfl⟩ := hc
        exact xcall_ok X (c := ⟨g, b, b, .native, c⟩) h (fun u hu =>
          ⟨hb, _, hl, rfl, rfl, g, b, rfl, rfl, rfl, hu, .inl ⟨rfl, .inl ⟨rfl, rfl⟩⟩⟩)
      · exact ⟨h, rfl⟩
    | root t =>
      simp only [matchesL, invoke, Bool.and_eq_true, beq_iff_eq, callback, Bool.not_eq_true']
      split
      · rename_i hc
        exact xddel_ok X j (l := ⟨.root t, p⟩) ⟨hb, hl, hc.1⟩ h
      · exact ⟨h, rfl⟩
    | managed t c g =>
      simp only [matchesL, invoke, Bool.and_eq_true, beq_iff_eq, callback]
      split
      · rename_i hc
        obtain ⟨rfl, rfl⟩ := hc
        have hm : ∀ {st' : XSt U}, CallsOK X st' →
            CallsOK X (xcall X p false (.node b) [.event] st' ⟨g, b, b, .managed, c⟩) ∧
              (xcall X p false (.node b) [.event] st' ⟨g, b, b, .managed, c⟩).base =
                call X.E st'.base ⟨g, b, b, .managed, c⟩ := fun h' =>
          xcall_ok X (c := ⟨g, b, b, .managed, c⟩) h' (fun u hu =>
            ⟨hb, _, hl, rfl, rfl, g, b, rfl, rfl, rfl, hu, .inl ⟨rfl, .inr ⟨rfl, rfl⟩⟩⟩)
        split
        · exact hm h
        · rename_i hcf
          have hcf : c = false := by simpa using hcf
          obtain ⟨a1, a2⟩ := xddel_ok X j (l := ⟨.managed X.E.type c g, p⟩) ⟨hb, hl, rfl, hcf⟩
            (h.congr (b := { st.base with threw := false }) rfl)
          simp only [isRootAny] at a1 a2
          simp only [← a2]
          split
          · exact ⟨a1, rfl⟩
          · exact hm a1
      · exact ⟨h, rfl⟩

theorem xfold_ok (X : XEnv U) (j : Nat) {b : Nat} (cap : Bool) (hb : b ∈ nodesOf X.E.path) :
    ∀ (ls : List (PLis U)), (∀ l ∈ ls, l ∈ X.ls b) → ∀ {st : XSt U}, CallsOK X st →
      CallsOK X (ls.foldl (xinvoke X j b cap) st) ∧
        (ls.foldl (xinvoke X j b cap) st).base = (ls.map (·.lis)).foldl (invokeI X.E j b cap) st.base
  | [], _, _, h => ⟨h, rfl⟩
  | l :: ls, hl, st, h => by
    obtain ⟨a1, a2⟩ := xinvoke_ok X j cap hb (hl l (by simp)) h
    obtain ⟨b1, b2⟩ := xfold_ok X j cap hb ls (fun x hx => hl x (List.mem_cons_of_mem _ hx)) a1
    exact ⟨b1, by rw [List.map_cons, List.foldl_cons, List.foldl_cons, b2, a2]⟩

theorem xinvokeNode_ok (X : XEnv U) (hs : Sync X) (cap : Bool) (j : Nat) {st : XSt U}
    (h : CallsOK X st) : CallsOK X (xinvokeNode X cap st j) ∧
      (xinvokeNode X cap st j).base = invokeNode X.E cap st.base j := by
  unfold xinvokeNode invokeNode
  split
  · exact ⟨h, rfl⟩
  · cases he : X.E.path[j]? with
    | none => exact ⟨h, rfl⟩
    | some e =>
      simp only [← hs e.node]
      exact xfold_ok X j cap (List.mem_of_getElem? (node_at he)) _ (fun _ x => x) h

theorem xnodes_ok (X : XEnv U) (hs : Sync X) (cap : Bool) : ∀ (js : List Nat) {st : XSt U},
    CallsOK X st → CallsOK X (js.foldl (xinvokeNode X cap) st) ∧
      (js.foldl (xinvokeNode X cap) st).base = js.foldl (invokeNode X.E cap) st.base
  | [], _, h => ⟨h, rfl⟩
  | j :: js, st, h => by
    obtain ⟨a1, a2⟩ := xinvokeNode_ok X hs cap j h
    obtain ⟨b1, b2⟩ := xnodes_ok X hs cap js a1
    exact ⟨b1, by rw [List.foldl_cons, List.foldl_cons, b2, a2]⟩

theorem xdispatch_ok (X : XEnv U) (hs : Sync X) (bubbles : Bool) (s : Slots) :
    CallsOK X (xdispatch X bubbles s) ∧ (xdispatch X bubbles s).base = Pkg12Events01.dispatch X.E bubbles s := by
  obtain ⟨a1, a2⟩ := xnodes_ok X hs true (List.range X.E.path.length).reverse
    (st := ⟨St.start s, [], false⟩) ⟨rfl, by simp, rfl⟩
  obtain ⟨b1, b2⟩ := xnodes_ok X hs false (bubbleEntries X.E.path bubbles) a1
  exact ⟨b1, by unfold xdispatch Pkg12Events01.dispatch; rw [b2, a2]⟩

/-- **`xdispatch` calls the handler functions that `dispatch` calls** (sec-dispatchdelegated,
    sec-addmanagedlistener): the state that both have is the same, so the theorems about `dispatch` hold
    for `xdispatch`. -/
theorem xdispatch_base (X : XEnv U) (hs : Sync X) (bubbles : Bool) (s : Slots) :
    (xdispatch X bubbles s).base = Pkg12Events01.dispatch X.E bubbles s := (xdispatch_ok X hs bubbles s).2

/-! ## The dispatch of an event on a page -/

/-- The state after the dispatch of an event of type `ty` on the node `t` of a page
    (sec-event-delegation). -/
def Page.run (D : Page U) (F : Fns U) (top : List Nat) (ty : String)
    (composed bubbles cancelable : Bool) (t : Nat) (s : Slots) : XSt U :=
  xdispatch (D.env F top ty composed cancelable t) bubbles s

theorem page_sync {D : Page U} (h : PReach D) (F : Fns U) (top : List Nat) (ty : String)
    (composed cancelable : Bool) (t : Nat) : Sync (D.env F top ty composed cancelable t) :=
  (preach_inv h).sync

/-- The dispatch on a page is the dispatch of `Pkg12Events01` in its document, whose event path satisfies
    `PathOK`. -/
theorem page_dispatch {D : Page U} (h : PReach D) (F : Fns U) (top : List Nat) (ty : String)
    (composed bubbles cancelable : Bool) (t : Nat) (s : Slots) :
    (D.run F top ty composed bubbles cancelable t s).base =
        Pkg12Events01.dispatch (D.doc.env (effOf D.merged F) ty composed t) bubbles s ∧
      PathOK (Pkg12Events01.eventPath D.doc composed t) :=
  ⟨xdispatch_base _ (page_sync h F top ty composed cancelable t) bubbles s,
    eventPath_ok (preach_inv h).doc composed t⟩

/-- **The functions of user code that a dispatch calls** (event.handler.this-and-arguments,
    event.delegate.this, event.spread.this-and-arguments): one for each call of a handler function whose
    handler expression, or whose key of the merged object, has a function as its value, in the same order;
    the function is called with the node of the call as the this value and with the event as its only
    argument. -/
theorem calls_eq {D : Page U} (h : PReach D) (F : Fns U) (top : List Nat) (ty : String)
    (composed bubbles cancelable : Bool) (t : Nat) (s : Slots) :
    (D.run F top ty composed bubbles cancelable t s).calls.map UCall.key =
      (Pkg12Events01.dispatch (D.doc.env (effOf D.merged F) ty composed t) bubbles s).log.filterMap
        (view (D.env F top ty composed cancelable t)) := by
  have := xdispatch_ok _ (page_sync h F top ty composed cancelable t) bubbles s
  rw [← show _ = Pkg12Events01.dispatch (D.doc.env (effOf D.merged F) ty composed t) bubbles s from this.2]
  exact this.1.keys

/-- **The listener that runs each call** (`From`). -/
theorem calls_from {D : Page U} (h : PReach D) (F : Fns U) (top : List Nat) (ty : String)
    (composed bubbles cancelable : Bool) (t : Nat) (s : Slots) :
    ∀ o ∈ (D.run F top ty composed bubbles cancelable t s).calls,
      From (D.env F top ty composed cancelable t) o :=
  (xdispatch_ok _ (page_sync h F top ty composed cancelable t) bubbles s).1.src

/-- **`event.defaultPrevented` after a dispatch**: some function that called `preventDefault()` ran in a
    listener that is not passive. -/
theorem canceled_eq {D : Page U} (h : PReach D) (F : Fns U) (top : List Nat) (ty : String)
    (composed bubbles cancelable : Bool) (t : Nat) (s : Slots) :
    (D.run F top ty composed bubbles cancelable t s).canceled =
      (D.run F top ty composed bubbles cancelable t s).calls.any
        (cancels (D.env F top ty composed cancelable t)) :=
  (xdispatch_ok _ (page_sync h F top ty composed cancelable t) bubbles s).1.canceled

end SvelteRender.Pkg12Events02
