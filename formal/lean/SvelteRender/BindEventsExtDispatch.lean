/-
  Annex D.6 (SvelteRender), bindings and events, extended: the dispatch of one DOM event with
  `stopImmediatePropagation()`, exceptions thrown by handlers and `event.currentTarget`
  (chapter 12, sec-event-delegation), on top of the machine `domDispatch` of
  `SvelteRender/BindEventsDispatch.lean`.

  `xDispatch` is `domDispatch` with three more observations of a handler:

  * whether it calls `stopImmediatePropagation()` (`XEnv.imm`), which sets the stop propagation
    flag and the stop immediate propagation flag
    ([DOM, inner invoke](https://dom.spec.whatwg.org/#concept-event-listener-inner-invoke)): the
    remaining listeners of the node are skipped;
  * whether it throws (`XEnv.throws`): a native or managed handler's exception is reported by the
    host ([DOM, inner invoke](https://dom.spec.whatwg.org/#concept-event-listener-inner-invoke),
    "report the exception") and the dispatch continues; a delegated handler's exception is
    collected by step 13.b.ii of DispatchDelegated, the walk continues, and step 15 throws the
    first one from the listener that ran DispatchDelegated and queues a microtask for each other
    one; a managed listener whose DispatchDelegated throws does not call its handler (the `?` of
    step 1.a of AddManagedListener);
  * the value of `event.currentTarget` while it runs (step 11 and 14 of DispatchDelegated).

  Theorems: `xDispatch_refines` (without `stopImmediatePropagation()`, and without exceptions or
  without bubble-phase managed listeners of the type, the calls are those of `domDispatch`),
  `imm_last` (nothing runs after a handler that stops immediate propagation), `errors_reported`
  (every exception is reported exactly once, by a listener or in a microtask), `ddel_errors` (the
  first exception of the handlers of one DispatchDelegated is thrown from its listener, the others
  in microtasks, in order), `current_target` (the value of `event.currentTarget` in each handler,
  and its restoration after the dispatch), and `nostop_eq_plan`, which removes the stop branches of
  `domDispatch` when no handler stops propagation (`pdispatch`; the delegated handlers that it runs
  are characterized in `SvelteRender/BindEventsExtPlan.lean`).
  See spec/93-annex-d-formal/06-render.md, sec-annex-d-render-bindings-events-ext.
-/
import SvelteRender.BindEventsDispatch

namespace SvelteRender.BindEventsExt

open SvelteRender.BindEvents

variable {V : Type}

/-! ## The extended dispatch -/

/-- The environment of one dispatch with the further observations of a handler
    (sec-event-delegation): whether calling it calls `stopImmediatePropagation()`, and whether it
    throws (event.delegate.errors). JavaScript is not formalized: both are parameters. -/
structure XEnv (V : Type) where
  E : DEnv V
  imm : V → Bool
  throws : V → Bool

/-- Whether calling a handler sets the stop propagation flag: `stopPropagation()` or
    `stopImmediatePropagation()`, which also sets it ([DOM](https://dom.spec.whatwg.org/#dom-event-stopimmediatepropagation),
    event.delegate.stop). -/
def XEnv.stopsOf (X : XEnv V) (h : V) : Bool := X.E.stops h || X.imm h

/-- The state of one extended dispatch: the state of `domDispatch`; the stop immediate propagation
    flag; the exceptions reported synchronously, as thrown by a listener (`errs`), and those thrown
    in queued microtasks (`micro`, step 15.a of DispatchDelegated); the List errors of step 12 of
    the DispatchDelegated that runs (`pend`); the value that `event.currentTarget` returns instead
    of the host's while DispatchDelegated runs (`ct`, step 11); and the value of
    `event.currentTarget` at each call, in the order of the calls (`cts`). -/
structure XSt (V : Type) where
  base : DSt V
  imm : Bool
  errs : List V
  micro : List V
  pend : List V
  ct : Option Nat
  cts : List Nat

/-- The initial state (sec-event-delegation). -/
def XSt.init : XSt V := ⟨DSt.init, false, [], [], [], none, []⟩

/-- Calls a native or managed handler (inner invoke of the DOM; step 1.b.ii of the listener of
    AddManagedListener, sec-addmanagedlistener): records the call and the value of
    `event.currentTarget` (the host's, the node of the listener, unless step 11 of
    DispatchDelegated overrides it), sets the flags, and reports an exception. -/
def xcallL (X : XEnv V) (st : XSt V) (c : Call V) : XSt V :=
  { st with base := { st.base with log := st.base.log ++ [c], stop := st.base.stop || X.stopsOf c.h },
            imm := st.imm || X.imm c.h,
            errs := if X.throws c.h then st.errs ++ [c.h] else st.errs,
            cts := st.cts ++ [st.ct.getD c.at_] }

/-- Calls a delegated handler at the node `i` (step 13.b.i of DispatchDelegated,
    sec-dispatchdelegated): `event.currentTarget` returns the node (step 11,
    event.delegate.current-target); an exception is appended to the List errors (step 13.b.ii). -/
def xcallD (X : XEnv V) (st : XSt V) (c : Call V) : XSt V :=
  { st with base := { st.base with log := st.base.log ++ [c], stop := st.base.stop || X.stopsOf c.h },
            imm := st.imm || X.imm c.h,
            pend := if X.throws c.h then st.pend ++ [c.h] else st.pend,
            ct := some c.node,
            cts := st.cts ++ [c.node] }

/-- One iteration of the loop of step 13 of DispatchDelegated (`wstep`). -/
def xwstep (X : XEnv V) (b i : Nat) (st : XSt V) : XSt V :=
  match X.E.path[i]? with
  | some n => match n.deleg X.E.type with
    | some h => if i == 0 || !n.disabled then xcallD X st ⟨h, i, b, .delegated, false⟩ else st
    | none => st
  | none => st

/-- The loop of step 13 of DispatchDelegated (`walk`): it exits once the stop propagation flag is
    set (step 13.c), and continues after an exception (step 13.b.ii). -/
def xwalk (X : XEnv V) (b : Nat) : List Nat → XSt V → XSt V
  | [], st => st
  | i :: is, st => if (xwstep X b i st).base.stop then xwstep X b i st else xwalk X b is (xwstep X b i st)

/-- Steps 14 and 15 of DispatchDelegated: the override of `event.currentTarget` ends; the first
    exception of the walk is thrown from the listener (reported by the host), the others are
    thrown in queued microtasks. The Boolean is whether DispatchDelegated threw. -/
def xfinish (st : XSt V) : XSt V × Bool :=
  match st.pend with
  | [] => ({ st with ct := none }, false)
  | e :: es => ({ st with ct := none, errs := st.errs ++ [e], micro := st.micro ++ es, pend := [] }, true)

/-- Steps 8-15 of DispatchDelegated (`ddelGo`). -/
def xddelGo (X : XEnv V) (b : Nat) (was : Bool) (st : XSt V) (s : Nat) : XSt V × Bool :=
  if s == b then (st, false) else
  let st1 := xwalk X b (List.range' s (b - s)) st
  let st2 := if !was && st1.base.stop then { st1 with base := { st1.base with stoppedAt := some b } } else st1
  xfinish { st2 with base := { st2.base with handledAt := some b } }

/-- Step 3 of DispatchDelegated (`ddelEntry`). -/
def xentry (st : XSt V) : XSt V := { st with base := ddelEntry st.base }

/-- DispatchDelegated(boundary, event) (sec-dispatchdelegated), as `ddel`, returning whether it
    threw. -/
def xddel (X : XEnv V) (b : Nat) (st : XSt V) : XSt V × Bool :=
  if st.base.stop && st.base.stoppedAt == some b then (st, false) else
  match st.base.handledAt with
  | none => xddelGo X b st.base.stop (xentry st) 0
  | some a => if isGlobal X.E b then ({ xentry st with base := { (xentry st).base with handledAt := some b } }, false)
    else xddelGo X b st.base.stop (xentry st) (if a ≤ b then a else 0)

/-- The listener of AddManagedListener (sec-addmanagedlistener step 1) in the bubble phase: step
    1.a, and, unless it threw, step 1.b. -/
def xmanagedBubble (X : XEnv V) (j : Nat) (h : V) (st : XSt V) : XSt V :=
  let r := xddel X j st
  if r.2 then r.1 else
  if r.1.base.stoppedAt != some j then xcallL X r.1 ⟨h, j, j, .managed, false⟩ else r.1

/-- Invokes one listener of the node `j` in the phase `cap` (`invoke`). -/
def xinvoke (X : XEnv V) (j : Nat) (cap : Bool) (st : XSt V) : Lis V → XSt V
  | .native t c h => if t == X.E.type && c == cap then xcallL X st ⟨h, j, j, .native, c⟩ else st
  | .managed t c h =>
    if t == X.E.type && c == cap then
      (if c then xcallL X st ⟨h, j, j, .managed, true⟩ else xmanagedBubble X j h st)
    else st
  | .root t => if t == X.E.type && !cap then (xddel X j st).1 else st

/-- The inner invoke of the DOM over the listeners of a node, which stops once the stop immediate
    propagation flag is set ([DOM, inner invoke](https://dom.spec.whatwg.org/#concept-event-listener-inner-invoke)). -/
def xlisteners (X : XEnv V) (j : Nat) (cap : Bool) : List (Lis V) → XSt V → XSt V
  | [], st => st
  | l :: ls, st => if st.imm then st else xlisteners X j cap ls (xinvoke X j cap st l)

/-- Invokes the listeners of the node `j` in a phase unless the stop propagation flag is set
    (`invokeNode`). -/
def xinvokeNode (X : XEnv V) (cap : Bool) (st : XSt V) (j : Nat) : XSt V :=
  if st.base.stop then st else
  match X.E.path[j]? with
  | some n => xlisteners X j cap n.listeners st
  | none => st

/-- One extended dispatch (`domDispatch`): the capture phase, then the target and bubble phases. -/
def xDispatch (X : XEnv V) (bubbles : Bool) : XSt V :=
  (bubbleNodes X.E bubbles).foldl (xinvokeNode X false)
    ((List.range X.E.path.length).reverse.foldl (xinvokeNode X true) XSt.init)

/-! ## Refinement of `domDispatch` -/

/-- No handler calls `stopImmediatePropagation()`. -/
def NoImm (X : XEnv V) : Prop := ∀ h, X.imm h = false

/-- No handler throws. -/
def NoThrow (X : XEnv V) : Prop := ∀ h, X.throws h = false

/-- No node of the path has a bubble-phase managed listener of the event type
    (sec-addmanagedlistener). -/
def NoManagedBubble (X : XEnv V) : Prop :=
  ∀ n ∈ X.E.path, ∀ h, Lis.managed X.E.type false h ∉ n.listeners

theorem stopsOf_noImm (X : XEnv V) (hI : NoImm X) (h : V) : X.stopsOf h = X.E.stops h := by
  simp [XEnv.stopsOf, hI h]

theorem xcallL_base (X : XEnv V) (hI : NoImm X) (st : XSt V) (c : Call V) (hi : st.imm = false) :
    (xcallL X st c).base = callH X.E st.base c ∧ (xcallL X st c).imm = false := by
  simp [xcallL, callH, stopsOf_noImm X hI, hi, hI c.h]

theorem xcallD_base (X : XEnv V) (hI : NoImm X) (st : XSt V) (c : Call V) (hi : st.imm = false) :
    (xcallD X st c).base = callH X.E st.base c ∧ (xcallD X st c).imm = false := by
  simp [xcallD, callH, stopsOf_noImm X hI, hi, hI c.h]

theorem xwstep_base (X : XEnv V) (hI : NoImm X) (b i : Nat) (st : XSt V) (hi : st.imm = false) :
    (xwstep X b i st).base = wstep X.E b i st.base ∧ (xwstep X b i st).imm = false := by
  unfold xwstep wstep
  cases X.E.path[i]? with
  | none => exact ⟨rfl, hi⟩
  | some n =>
    simp only
    cases n.deleg X.E.type with
    | none => exact ⟨rfl, hi⟩
    | some h =>
      simp only
      split
      · exact xcallD_base X hI st _ hi
      · exact ⟨rfl, hi⟩

theorem xwalk_base (X : XEnv V) (hI : NoImm X) (b : Nat) :
    ∀ (is : List Nat) (st : XSt V), st.imm = false →
      (xwalk X b is st).base = walk X.E b is st.base ∧ (xwalk X b is st).imm = false
  | [], st, hi => ⟨rfl, hi⟩
  | i :: is, st, hi => by
    obtain ⟨h1, h2⟩ := xwstep_base X hI b i st hi
    simp only [xwalk, walk, h1]
    split
    · exact ⟨h1, h2⟩
    · rw [← h1]; exact xwalk_base X hI b is _ h2

theorem xfinish_base (st : XSt V) : (xfinish st).1.base = st.base ∧ (xfinish st).1.imm = st.imm := by
  unfold xfinish; split <;> exact ⟨rfl, rfl⟩

@[simp] theorem xfinish_fst_base (st : XSt V) : (xfinish st).1.base = st.base := (xfinish_base st).1

@[simp] theorem xfinish_fst_imm (st : XSt V) : (xfinish st).1.imm = st.imm := (xfinish_base st).2

theorem xddelGo_base (X : XEnv V) (hI : NoImm X) (b : Nat) (was : Bool) (st : XSt V) (s : Nat)
    (hi : st.imm = false) :
    (xddelGo X b was st s).1.base = ddelGo X.E b was st.base s ∧ (xddelGo X b was st s).1.imm = false := by
  unfold xddelGo ddelGo
  split
  · exact ⟨rfl, hi⟩
  · have w := xwalk_base X hI b (List.range' s (b - s)) st hi
    generalize xwalk X b (List.range' s (b - s)) st = x at w ⊢
    obtain ⟨w1, w2⟩ := w
    refine ⟨?_, ?_⟩
    · rw [(xfinish_base _).1]; split <;> cases was <;> simp_all
    · rw [(xfinish_base _).2]; split <;> cases was <;> simp_all

theorem xddel_base (X : XEnv V) (hI : NoImm X) (b : Nat) (st : XSt V) (hi : st.imm = false) :
    (xddel X b st).1.base = ddel X.E b st.base ∧ (xddel X b st).1.imm = false := by
  unfold xddel ddel
  split
  · exact ⟨rfl, hi⟩
  · split
    · rename_i h; rw [h]
      exact xddelGo_base X hI b _ (xentry st) 0 hi
    · rename_i a h
      rw [h]
      simp only
      split
      · exact ⟨rfl, hi⟩
      · exact xddelGo_base X hI b _ (xentry st) _ hi

/-- Without exceptions, `pend` stays empty and DispatchDelegated does not throw. -/
theorem xwalk_pend (X : XEnv V) (hT : NoThrow X) (b : Nat) :
    ∀ (is : List Nat) (st : XSt V), st.pend = [] → (xwalk X b is st).pend = []
  | [], st, h => h
  | i :: is, st, h => by
    have hw : (xwstep X b i st).pend = [] := by
      unfold xwstep
      split
      · split
        · split
          · simp [xcallD, hT _, h]
          · exact h
        · exact h
      · exact h
    simp only [xwalk]
    split
    · exact hw
    · exact xwalk_pend X hT b is _ hw

theorem xddel_nothrow (X : XEnv V) (hT : NoThrow X) (b : Nat) (st : XSt V) (hp : st.pend = []) :
    (xddel X b st).2 = false ∧ (xddel X b st).1.pend = [] := by
  have hgo : ∀ was s (st : XSt V), st.pend = [] →
      (xddelGo X b was st s).2 = false ∧ (xddelGo X b was st s).1.pend = [] := by
    intro was s st hp
    unfold xddelGo
    split
    · exact ⟨rfl, hp⟩
    · have hw := xwalk_pend X hT b (List.range' s (b - s)) st hp
      simp only
      unfold xfinish
      split
      · exact ⟨rfl, by assumption⟩
      · rename_i e es heq
        exfalso
        revert heq
        split <;> simp [hw]
  unfold xddel
  split
  · exact ⟨rfl, hp⟩
  · split
    · exact hgo _ _ _ hp
    · split
      · exact ⟨rfl, hp⟩
      · exact hgo _ _ _ hp

/-- The hypotheses of the refinement: no `stopImmediatePropagation()`, and either no exception or
    no bubble-phase managed listener of the type, so that no managed listener skips its handler
    because DispatchDelegated threw. -/
structure Refines (X : XEnv V) : Prop where
  noImm : NoImm X
  noSkip : NoThrow X ∨ NoManagedBubble X

/-- The invariant of the refinement between listeners: the stop immediate propagation flag is
    unset and, without exceptions, the List errors is empty. -/
def RInv (X : XEnv V) (st : XSt V) : Prop := st.imm = false ∧ (NoThrow X → st.pend = [])

theorem xinvoke_base (X : XEnv V) (hR : Refines X) (j : Nat) (cap : Bool) (st : XSt V) (n : DNode V)
    (hn : n ∈ X.E.path) (l : Lis V) (hl : l ∈ n.listeners) (hi : RInv X st) :
    (xinvoke X j cap st l).base = invoke X.E j cap st.base l ∧ RInv X (xinvoke X j cap st l) := by
  obtain ⟨hI, hS⟩ := hR
  obtain ⟨hi1, hi2⟩ := hi
  have callL : ∀ c, (xcallL X st c).base = callH X.E st.base c ∧ RInv X (xcallL X st c) := by
    intro c
    obtain ⟨a, b⟩ := xcallL_base X hI st c hi1
    exact ⟨a, b, fun hT => by simp [xcallL, hi2 hT]⟩
  cases l with
  | native t c h =>
    simp only [xinvoke, invoke]
    split
    · exact callL _
    · exact ⟨rfl, hi1, hi2⟩
  | managed t c h =>
    simp only [xinvoke, invoke]
    split
    · rename_i htc
      cases c with
      | true =>
        simp only [ite_true, managedPre, managedCall, Bool.true_or]
        exact callL _
      | false =>
        simp only [Bool.false_eq_true, ite_false, managedPre, managedCall, Bool.false_or,
          xmanagedBubble]
        obtain ⟨d1, d2⟩ := xddel_base X hI j st hi1
        have hthrow : (xddel X j st).2 = false ∧ (NoThrow X → (xddel X j st).1.pend = []) := by
          rcases hS with hT | hM
          · have := xddel_nothrow X hT j st (hi2 hT)
            exact ⟨this.1, fun _ => this.2⟩
          · exfalso
            have ht : t = X.E.type := by
              simp only [Bool.and_eq_true, beq_iff_eq] at htc; exact htc.1
            subst ht
            exact hM n hn h hl
        simp only [hthrow.1, Bool.false_eq_true, ite_false, ← d1]
        split
        · obtain ⟨a, b⟩ := xcallL_base X hI (xddel X j st).1 ⟨h, j, j, .managed, false⟩ d2
          exact ⟨a, b, fun hT => by simp [xcallL, hthrow.2 hT]⟩
        · exact ⟨rfl, d2, hthrow.2⟩
    · exact ⟨rfl, hi1, hi2⟩
  | root t =>
    simp only [xinvoke, invoke]
    split
    · obtain ⟨d1, d2⟩ := xddel_base X hI j st hi1
      refine ⟨d1, d2, fun hT => (xddel_nothrow X hT j st (hi2 hT)).2⟩
    · exact ⟨rfl, hi1, hi2⟩

theorem xlisteners_base (X : XEnv V) (hR : Refines X) (j : Nat) (cap : Bool) (n : DNode V)
    (hn : n ∈ X.E.path) :
    ∀ (ls : List (Lis V)), (∀ l ∈ ls, l ∈ n.listeners) → ∀ (st : XSt V), RInv X st →
      (xlisteners X j cap ls st).base = ls.foldl (invoke X.E j cap) st.base ∧
        RInv X (xlisteners X j cap ls st)
  | [], _, st, hi => ⟨rfl, hi⟩
  | l :: ls, hls, st, hi => by
    simp only [xlisteners, hi.1, Bool.false_eq_true, ite_false, List.foldl_cons]
    obtain ⟨a, b⟩ := xinvoke_base X hR j cap st n hn l (hls l (List.mem_cons_self ..)) hi
    rw [← a]
    exact xlisteners_base X hR j cap n hn ls (fun l hl => hls l (List.mem_cons_of_mem _ hl)) _ b

theorem xinvokeNode_base (X : XEnv V) (hR : Refines X) (cap : Bool) (st : XSt V) (j : Nat)
    (hi : RInv X st) :
    (xinvokeNode X cap st j).base = invokeNode X.E cap st.base j ∧ RInv X (xinvokeNode X cap st j) := by
  unfold xinvokeNode invokeNode
  split
  · exact ⟨rfl, hi⟩
  · cases hn : X.E.path[j]? with
    | none => exact ⟨rfl, hi⟩
    | some n =>
      exact xlisteners_base X hR j cap n (List.mem_of_getElem? hn) n.listeners (fun _ h => h) st hi

theorem xfold_base (X : XEnv V) (hR : Refines X) (cap : Bool) :
    ∀ (js : List Nat) (st : XSt V), RInv X st →
      (js.foldl (xinvokeNode X cap) st).base = js.foldl (invokeNode X.E cap) st.base ∧
        RInv X (js.foldl (xinvokeNode X cap) st)
  | [], st, hi => ⟨rfl, hi⟩
  | j :: js, st, hi => by
    simp only [List.foldl_cons]
    obtain ⟨a, b⟩ := xinvokeNode_base X hR cap st j hi
    rw [← a]
    exact xfold_base X hR cap js _ b

/-- **The extended dispatch refines `domDispatch`** (sec-event-delegation): when no handler calls
    `stopImmediatePropagation()`, and either no handler throws or no node has a bubble-phase managed
    listener of the type, the calls of the extended dispatch, its flags and its slots are those of
    `domDispatch`. With exceptions, this is event.delegate.errors: "the delegated handlers of the
    nodes further out on the path MUST still run": an exception changes no call. -/
theorem xDispatch_refines (X : XEnv V) (hR : Refines X) (bubbles : Bool) :
    (xDispatch X bubbles).base = domDispatch X.E bubbles := by
  have h0 : RInv X (XSt.init : XSt V) := ⟨rfl, fun _ => rfl⟩
  obtain ⟨c1, c2⟩ := xfold_base X hR true (List.range X.E.path.length).reverse XSt.init h0
  obtain ⟨b1, _⟩ := xfold_base X hR false (bubbleNodes X.E bubbles) _ c2
  simp only [xDispatch, domDispatch, bubblePhase, capturePhase]
  rw [b1, c1]; rfl

/-! ## Flags follow the calls -/

/-- `st'` extends the calls of `st`, and the stop propagation and stop immediate propagation flags
    are set exactly by the new calls that set them (the flags are never cleared during a dispatch,
    [DOM](https://dom.spec.whatwg.org/#stop-propagation-flag)). -/
def XExt (X : XEnv V) (st st' : XSt V) : Prop :=
  ∃ N, st'.base.log = st.base.log ++ N ∧ st'.base.stop = (st.base.stop || N.any (fun c => X.stopsOf c.h)) ∧
    st'.imm = (st.imm || N.any (fun c => X.imm c.h))

theorem XExt.refl' (X : XEnv V) {st st' : XSt V} (h1 : st'.base.log = st.base.log)
    (h2 : st'.base.stop = st.base.stop) (h3 : st'.imm = st.imm) : XExt X st st' :=
  ⟨[], by simp [h1], by simp [h2], by simp [h3]⟩

theorem XExt.trans {X : XEnv V} {a b c : XSt V} (h1 : XExt X a b) (h2 : XExt X b c) : XExt X a c := by
  obtain ⟨n1, e1, s1, i1⟩ := h1
  obtain ⟨n2, e2, s2, i2⟩ := h2
  exact ⟨n1 ++ n2, by rw [e2, e1, List.append_assoc], by rw [s2, s1, List.any_append, Bool.or_assoc],
    by rw [i2, i1, List.any_append, Bool.or_assoc]⟩

theorem xcallL_ext (X : XEnv V) (st : XSt V) (c : Call V) : XExt X st (xcallL X st c) :=
  ⟨[c], rfl, by simp [xcallL], by simp [xcallL]⟩

theorem xcallD_ext (X : XEnv V) (st : XSt V) (c : Call V) : XExt X st (xcallD X st c) :=
  ⟨[c], rfl, by simp [xcallD], by simp [xcallD]⟩

theorem xwstep_ext (X : XEnv V) (b i : Nat) (st : XSt V) : XExt X st (xwstep X b i st) := by
  unfold xwstep
  cases X.E.path[i]? with
  | none => exact XExt.refl' X rfl rfl rfl
  | some n =>
    simp only
    cases n.deleg X.E.type with
    | none => exact XExt.refl' X rfl rfl rfl
    | some h =>
      simp only
      split
      · exact xcallD_ext X st _
      · exact XExt.refl' X rfl rfl rfl

theorem xwalk_ext (X : XEnv V) (b : Nat) :
    ∀ (is : List Nat) (st : XSt V), XExt X st (xwalk X b is st)
  | [], st => XExt.refl' X rfl rfl rfl
  | i :: is, st => by
    simp only [xwalk]
    split
    · exact xwstep_ext X b i st
    · exact (xwstep_ext X b i st).trans (xwalk_ext X b is _)

theorem xfinish_ext (X : XEnv V) (st : XSt V) : XExt X st (xfinish st).1 :=
  XExt.refl' X (by rw [(xfinish_base st).1]) (by rw [(xfinish_base st).1]) (xfinish_base st).2

theorem xddelGo_ext (X : XEnv V) (b : Nat) (was : Bool) (st : XSt V) (s : Nat) :
    XExt X st (xddelGo X b was st s).1 := by
  unfold xddelGo
  split
  · exact XExt.refl' X rfl rfl rfl
  · have hw := xwalk_ext X b (List.range' s (b - s)) st
    generalize xwalk X b (List.range' s (b - s)) st = x at hw ⊢
    refine hw.trans (XExt.trans ?_ (xfinish_ext X _))
    split <;> exact XExt.refl' X rfl rfl rfl

theorem xddel_ext (X : XEnv V) (b : Nat) (st : XSt V) : XExt X st (xddel X b st).1 := by
  have he : XExt X st (xentry st) :=
    XExt.refl' X (ddelEntry_log st.base) (ddelEntry_stop st.base) rfl
  unfold xddel
  split
  · exact XExt.refl' X rfl rfl rfl
  · split
    · exact he.trans (xddelGo_ext X b _ _ 0)
    · split
      · exact he.trans (XExt.refl' X rfl rfl rfl)
      · exact he.trans (xddelGo_ext X b _ _ _)

theorem xinvoke_ext (X : XEnv V) (j : Nat) (cap : Bool) (st : XSt V) (l : Lis V) :
    XExt X st (xinvoke X j cap st l) := by
  cases l with
  | native t c h =>
    simp only [xinvoke]; split
    · exact xcallL_ext X st _
    · exact XExt.refl' X rfl rfl rfl
  | managed t c h =>
    simp only [xinvoke]; split
    · split
      · exact xcallL_ext X st _
      · simp only [xmanagedBubble]
        split
        · exact xddel_ext X j st
        · split
          · exact (xddel_ext X j st).trans (xcallL_ext X _ _)
          · exact xddel_ext X j st
    · exact XExt.refl' X rfl rfl rfl
  | root t =>
    simp only [xinvoke]; split
    · exact xddel_ext X j st
    · exact XExt.refl' X rfl rfl rfl

theorem xlisteners_ext (X : XEnv V) (j : Nat) (cap : Bool) :
    ∀ (ls : List (Lis V)) (st : XSt V), XExt X st (xlisteners X j cap ls st)
  | [], st => XExt.refl' X rfl rfl rfl
  | l :: ls, st => by
    simp only [xlisteners]; split
    · exact XExt.refl' X rfl rfl rfl
    · exact (xinvoke_ext X j cap st l).trans (xlisteners_ext X j cap ls _)

theorem xinvokeNode_ext (X : XEnv V) (cap : Bool) (st : XSt V) (j : Nat) :
    XExt X st (xinvokeNode X cap st j) := by
  unfold xinvokeNode; split
  · exact XExt.refl' X rfl rfl rfl
  · split
    · exact xlisteners_ext X j cap _ st
    · exact XExt.refl' X rfl rfl rfl

theorem xfold_ext (X : XEnv V) (cap : Bool) :
    ∀ (js : List Nat) (st : XSt V), XExt X st (js.foldl (xinvokeNode X cap) st)
  | [], _ => XExt.refl' X rfl rfl rfl
  | j :: js, st => (xinvokeNode_ext X cap st j).trans (xfold_ext X cap js _)

/-! ## stopImmediatePropagation -/

/-- A handler that calls `stopImmediatePropagation()` sets the stop propagation flag. -/
theorem stopsOf_of_imm (X : XEnv V) (h : V) (hi : X.imm h = true) : X.stopsOf h = true := by
  simp [XEnv.stopsOf, hi]

/-- `st'` makes no call after the first call of its new calls that calls
    `stopImmediatePropagation()` and is not preceded by a call that sets the stop propagation
    flag, and both flags are then set. -/
def ILast (X : XEnv V) (st st' : XSt V) : Prop :=
  ∀ (A B : List (Call V)) (c : Call V), st'.base.log = st.base.log ++ (A ++ c :: B) →
    X.imm c.h = true → (∀ d ∈ A, X.stopsOf d.h = false) → B = [] ∧ st'.imm = true ∧ st'.base.stop = true

/-- A state whose flags are both set: no listener is invoked any more. -/
def Done (st : XSt V) : Prop := st.imm = true ∧ st.base.stop = true

theorem ILast.of_log {X : XEnv V} {st st' : XSt V} (h : st'.base.log = st.base.log) : ILast X st st' := by
  intro A B c hl
  rw [h] at hl
  have := congrArg List.length hl
  simp at this

theorem ILast.single {X : XEnv V} {st st' : XSt V} (x : Call V) (hl : st'.base.log = st.base.log ++ [x])
    (hs : st'.base.stop = (st.base.stop || X.stopsOf x.h)) (hi : st'.imm = (st.imm || X.imm x.h)) :
    ILast X st st' := by
  intro A B c h hc _
  rw [hl] at h
  have h' := List.append_cancel_left h
  cases A with
  | nil =>
    simp only [List.nil_append, List.cons.injEq] at h'
    obtain ⟨rfl, rfl⟩ := h'
    exact ⟨rfl, by simp [hi, hc], by simp [hs, stopsOf_of_imm X _ hc]⟩
  | cons a A => simp at h'

/-- No new call sets the stop propagation flag, so neither flag changes. -/
theorem XExt.quiet {X : XEnv V} {a b : XSt V} {N : List (Call V)}
    (s : b.base.stop = (a.base.stop || N.any (fun c => X.stopsOf c.h)))
    (i : b.imm = (a.imm || N.any (fun c => X.imm c.h))) (hN : ∀ d ∈ N, X.stopsOf d.h = false) :
    b.base.stop = a.base.stop ∧ b.imm = a.imm := by
  have h1 : N.any (fun c => X.stopsOf c.h) = false := List.any_eq_false.mpr (fun d hd => by simp [hN d hd])
  have h2 : N.any (fun c => X.imm c.h) = false := List.any_eq_false.mpr (fun d hd => by
    have := hN d hd
    cases hi : X.imm d.h
    · simp
    · rw [stopsOf_of_imm X _ hi] at this; exact absurd this (by simp))
  rw [s, i, h1, h2]; simp

/-- Sequencing (ILast): the first function either ends with the call that stops immediately, so
    that both flags are set and the second one does nothing, or none of its calls sets the stop
    propagation flag. -/
theorem ILast.trans {X : XEnv V} {a b c : XSt V} (h1 : ILast X a b) (e1 : XExt X a b) (e2 : XExt X b c)
    (frozen : (∃ A x B, b.base.log = a.base.log ++ (A ++ x :: B) ∧ X.imm x.h = true ∧
      ∀ d ∈ A, X.stopsOf d.h = false) → c = b)
    (h2 : b.base.stop = false → b.imm = false → ILast X b c) (ha : a.base.stop = false)
    (hai : a.imm = false) : ILast X a c := by
  intro A B x hl hx hA
  obtain ⟨N1, n1, s1, i1⟩ := e1
  obtain ⟨N2, n2, s2, i2⟩ := e2
  rw [n2, n1, List.append_assoc] at hl
  have hl' := List.append_cancel_left hl
  rcases split_mid hl' with ⟨a', rfl, hN2⟩ | ⟨c'', hN1, rfl⟩
  · have hq := XExt.quiet s1 i1 (fun d hd => hA d (List.mem_append_left _ hd))
    have := h2 (by rw [hq.1, ha]) (by rw [hq.2, hai]) a' B x (by rw [n2, hN2]) hx
      (fun d hd => hA d (List.mem_append_right _ hd))
    exact this
  · have := h1 A c'' x (by rw [n1, hN1]) hx hA
    obtain ⟨rfl, hbi, hbs⟩ := this
    have hcb := frozen ⟨A, x, [], by rw [n1, hN1], hx, hA⟩
    subst hcb
    have : N2 = [] := by simpa using n2
    subst this
    exact ⟨by simp, hbi, hbs⟩


/-- The frozen hypothesis of `ILast.trans` from `Done`. -/
theorem ILast.frozen_of {X : XEnv V} {a b c : XSt V} (h1 : ILast X a b) (h : Done b → c = b) :
    (∃ A x B, b.base.log = a.base.log ++ (A ++ x :: B) ∧ X.imm x.h = true ∧
      ∀ d ∈ A, X.stopsOf d.h = false) → c = b := by
  rintro ⟨A, x, B, hl, hx, hA⟩
  obtain ⟨_, hi, hs⟩ := h1 A B x hl hx hA
  exact h ⟨hi, hs⟩

theorem xcallL_il (X : XEnv V) (st : XSt V) (c : Call V) : ILast X st (xcallL X st c) :=
  ILast.single c rfl (by simp [xcallL]) (by simp [xcallL])

theorem xwstep_il (X : XEnv V) (b i : Nat) (st : XSt V) : ILast X st (xwstep X b i st) := by
  unfold xwstep
  cases X.E.path[i]? with
  | none => exact ILast.of_log rfl
  | some n =>
    simp only
    cases n.deleg X.E.type with
    | none => exact ILast.of_log rfl
    | some h =>
      simp only
      split
      · exact ILast.single _ rfl (by simp [xcallD]) (by simp [xcallD])
      · exact ILast.of_log rfl

theorem xwalk_il (X : XEnv V) (b : Nat) :
    ∀ (is : List Nat) (st : XSt V), st.base.stop = false → st.imm = false → ILast X st (xwalk X b is st)
  | [], _, _, _ => ILast.of_log rfl
  | i :: is, st, hs, hi => by
    simp only [xwalk]
    split
    · exact xwstep_il X b i st
    · rename_i hw
      refine ILast.trans (xwstep_il X b i st) (xwstep_ext X b i st) (xwalk_ext X b is _) ?_
        (fun h1 h2 => xwalk_il X b is _ h1 h2) hs hi
      exact ILast.frozen_of (xwstep_il X b i st) (fun hd => absurd hd.2 hw)

/-- ILast for DispatchDelegated, with [[DelegationStoppedAt]] set to the boundary (step 13.c.i). -/
def ILastD (X : XEnv V) (b : Nat) (st st' : XSt V) : Prop :=
  ILast X st st' ∧ ∀ (A B : List (Call V)) (c : Call V), st'.base.log = st.base.log ++ (A ++ c :: B) →
    X.imm c.h = true → (∀ d ∈ A, X.stopsOf d.h = false) → st'.base.stoppedAt = some b

theorem xddelGo_il (X : XEnv V) (b : Nat) (st : XSt V) (s : Nat) (hs : st.base.stop = false)
    (hi : st.imm = false) : ILastD X b st (xddelGo X b false st s).1 := by
  unfold xddelGo
  split
  · exact ⟨ILast.of_log rfl, fun A B c h => by have := congrArg List.length h; simp at this⟩
  · have hw := xwalk_il X b (List.range' s (b - s)) st hs hi
    generalize xwalk X b (List.range' s (b - s)) st = x at hw ⊢
    constructor
    · intro A B c hl hc hA
      simp only [xfinish_fst_base, xfinish_fst_imm] at hl ⊢
      have := hw A B c (by split at hl <;> simpa using hl) hc hA
      split <;> simp_all
    · intro A B c hl hc hA
      simp only [xfinish_fst_base] at hl ⊢
      have := hw A B c (by split at hl <;> simpa using hl) hc hA
      split <;> simp_all

theorem xddel_il (X : XEnv V) (b : Nat) (st : XSt V) (hs : st.base.stop = false)
    (hi : st.imm = false) : ILastD X b st (xddel X b st).1 := by
  have he : (xentry st).base.stop = false := by simp [xentry, ddelEntry_stop, hs]
  have hl : (xentry st).base.log = st.base.log := ddelEntry_log st.base
  have conv : ∀ st', ILastD X b (xentry st) st' → ILastD X b st st' := by
    intro st' ⟨h1, h2⟩
    exact ⟨fun A B c h => h1 A B c (by rw [hl]; exact h), fun A B c h => h2 A B c (by rw [hl]; exact h)⟩
  unfold xddel
  split
  · exact ⟨ILast.of_log rfl, fun A B c h => by have := congrArg List.length h; simp at this⟩
  · split
    · rw [hs]; exact conv _ (xddelGo_il X b _ 0 he hi)
    · split
      · refine ⟨ILast.of_log hl, fun A B c h => ?_⟩
        rw [show ({ xentry st with base := { (xentry st).base with handledAt := some b } } : XSt V).base.log
          = st.base.log from hl] at h
        have := congrArg List.length h; simp at this
      · rw [hs]; exact conv _ (xddelGo_il X b _ _ he hi)

theorem xinvoke_il (X : XEnv V) (j : Nat) (cap : Bool) (st : XSt V) (l : Lis V)
    (hs : st.base.stop = false) (hi : st.imm = false) : ILast X st (xinvoke X j cap st l) := by
  cases l with
  | native t c h =>
    simp only [xinvoke]; split
    · exact xcallL_il X st _
    · exact ILast.of_log rfl
  | managed t c h =>
    simp only [xinvoke]; split
    · split
      · exact xcallL_il X st _
      · simp only [xmanagedBubble]
        have hd := xddel_il X j st hs hi
        split
        · exact hd.1
        · split
          · rename_i hne
            refine ILast.trans hd.1 (xddel_ext X j st) (xcallL_ext X _ _) ?_
              (fun _ _ => xcallL_il X _ _) hs hi
            rintro ⟨A, x, B, hl, hx, hA⟩
            have := hd.2 A B x hl hx hA
            simp [this] at hne
          · exact hd.1
    · exact ILast.of_log rfl
  | root t =>
    simp only [xinvoke]; split
    · exact (xddel_il X j st hs hi).1
    · exact ILast.of_log rfl

theorem xlisteners_done (X : XEnv V) (j : Nat) (cap : Bool) (ls : List (Lis V)) (st : XSt V)
    (hd : Done st) : xlisteners X j cap ls st = st := by
  cases ls with
  | nil => rfl
  | cons l ls => simp [xlisteners, hd.1]

theorem xlisteners_il (X : XEnv V) (j : Nat) (cap : Bool) :
    ∀ (ls : List (Lis V)) (st : XSt V), st.base.stop = false → st.imm = false →
      ILast X st (xlisteners X j cap ls st)
  | [], _, _, _ => ILast.of_log rfl
  | l :: ls, st, hs, hi => by
    simp only [xlisteners, hi, Bool.false_eq_true, ite_false]
    exact ILast.trans (xinvoke_il X j cap st l hs hi) (xinvoke_ext X j cap st l)
      (xlisteners_ext X j cap ls _)
      (ILast.frozen_of (xinvoke_il X j cap st l hs hi) (xlisteners_done X j cap ls _))
      (fun h1 h2 => xlisteners_il X j cap ls _ h1 h2) hs hi

theorem xinvokeNode_il (X : XEnv V) (cap : Bool) (st : XSt V) (j : Nat)
    (hs : st.base.stop = false) (hi : st.imm = false) : ILast X st (xinvokeNode X cap st j) := by
  unfold xinvokeNode
  simp only [hs, Bool.false_eq_true, ite_false]
  split
  · exact xlisteners_il X j cap _ st hs hi
  · exact ILast.of_log rfl

theorem xfold_done (X : XEnv V) (cap : Bool) :
    ∀ (js : List Nat) (st : XSt V), Done st → js.foldl (xinvokeNode X cap) st = st
  | [], _, _ => rfl
  | j :: js, st, hd => by
    simp only [List.foldl_cons, xinvokeNode, hd.2, ite_true]
    exact xfold_done X cap js st hd

theorem xfold_il (X : XEnv V) (cap : Bool) :
    ∀ (js : List Nat) (st : XSt V), st.base.stop = false → st.imm = false →
      ILast X st (js.foldl (xinvokeNode X cap) st)
  | [], _, _, _ => ILast.of_log rfl
  | j :: js, st, hs, hi => by
    simp only [List.foldl_cons]
    exact ILast.trans (xinvokeNode_il X cap st j hs hi) (xinvokeNode_ext X cap st j)
      (xfold_ext X cap js _)
      (ILast.frozen_of (xinvokeNode_il X cap st j hs hi) (xfold_done X cap js _))
      (fun h1 h2 => xfold_il X cap js _ h1 h2) hs hi

/-- **stopImmediatePropagation() ends the dispatch** (event.delegate.stop,
    [DOM](https://dom.spec.whatwg.org/#dom-event-stopimmediatepropagation)): when a handler calls
    `stopImmediatePropagation()` and no handler called before it stopped propagation, no handler
    is called after it: not the other listeners of its node, not the delegated handlers further
    out (step 13.c of DispatchDelegated), not the handler of a managed listener whose
    DispatchDelegated ran it (step 1.b of AddManagedListener, [[DelegationStoppedAt]]), and not the
    listeners of the nodes further out. -/
theorem imm_last (X : XEnv V) (bubbles : Bool) (A B : List (Call V)) (c : Call V)
    (h : (xDispatch X bubbles).base.log = A ++ c :: B) (hc : X.imm c.h = true)
    (hA : ∀ d ∈ A, X.stopsOf d.h = false) : B = [] := by
  have hc0 := xfold_il X true (List.range X.E.path.length).reverse XSt.init rfl rfl
  have hil : ILast X XSt.init (xDispatch X bubbles) := by
    unfold xDispatch
    exact ILast.trans hc0 (xfold_ext X true _ _) (xfold_ext X false _ _)
      (ILast.frozen_of hc0 (xfold_done X false _ _)) (fun h1 h2 => xfold_il X false _ _ h1 h2) rfl rfl
  exact (hil A B c (by simpa [XSt.init, DSt.init] using h) hc hA).1


/-! ## Exceptions and currentTarget -/

/-- The values thrown by the calls of a log, in the order of the calls (event.delegate.errors). -/
def thrown (X : XEnv V) (log : List (Call V)) : List V :=
  (log.filter (fun c => X.throws c.h)).map (·.h)

theorem thrown_append (X : XEnv V) (a b : List (Call V)) :
    thrown X (a ++ b) = thrown X a ++ thrown X b := by
  simp [thrown, List.filter_append]

/-- The invariant inside a walk of DispatchDelegated: the value of `event.currentTarget` recorded at
    each call is the node of the call, and the exceptions reported, queued and collected so far are
    those thrown by the calls. -/
def WInv (X : XEnv V) (st : XSt V) : Prop :=
  st.cts = st.base.log.map (·.node) ∧ (st.errs ++ st.micro ++ st.pend).Perm (thrown X st.base.log)

/-- The invariant between listeners: moreover `event.currentTarget` returns the host's value
    (step 14 of DispatchDelegated) and the List errors of step 12 is empty. -/
def GInv (X : XEnv V) (st : XSt V) : Prop := WInv X st ∧ st.ct = none ∧ st.pend = []

theorem xcallD_winv (X : XEnv V) (st : XSt V) (c : Call V) (h : WInv X st) : WInv X (xcallD X st c) := by
  obtain ⟨h1, h2⟩ := h
  refine ⟨by simp [xcallD, h1], ?_⟩
  simp only [xcallD, thrown_append]
  have : thrown X [c] = if X.throws c.h then [c.h] else [] := by
    simp only [thrown]; split <;> simp_all
  rw [this]
  split
  · rw [← List.append_assoc]; exact h2.append_right _
  · simpa using h2

theorem xwstep_winv (X : XEnv V) (b i : Nat) (st : XSt V) (h : WInv X st) : WInv X (xwstep X b i st) := by
  unfold xwstep
  cases X.E.path[i]? with
  | none => exact h
  | some n =>
    simp only
    cases n.deleg X.E.type with
    | none => exact h
    | some h' =>
      simp only
      split
      · exact xcallD_winv X st _ h
      · exact h

theorem xwalk_winv (X : XEnv V) (b : Nat) :
    ∀ (is : List Nat) (st : XSt V), WInv X st → WInv X (xwalk X b is st)
  | [], _, h => h
  | i :: is, st, h => by
    simp only [xwalk]
    split
    · exact xwstep_winv X b i st h
    · exact xwalk_winv X b is _ (xwstep_winv X b i st h)

theorem xfinish_ginv (X : XEnv V) (st : XSt V) (h : WInv X st) : GInv X (xfinish st).1 := by
  obtain ⟨h1, h2⟩ := h
  unfold xfinish
  split
  · rename_i hp
    exact ⟨⟨h1, by simpa [hp] using h2⟩, rfl, hp⟩
  · rename_i e es hp
    refine ⟨⟨h1, ?_⟩, rfl, rfl⟩
    rw [hp] at h2
    refine List.Perm.trans ?_ h2
    simp only [List.append_assoc, List.append_nil, List.cons_append, List.nil_append]
    refine List.Perm.append_left _ ?_
    exact List.perm_middle.symm.trans (by simp)

theorem xddelGo_ginv (X : XEnv V) (b : Nat) (was : Bool) (st : XSt V) (s : Nat) (h : GInv X st) :
    GInv X (xddelGo X b was st s).1 := by
  unfold xddelGo
  split
  · exact h
  · have hw := xwalk_winv X b (List.range' s (b - s)) st h.1
    generalize xwalk X b (List.range' s (b - s)) st = x at hw ⊢
    apply xfinish_ginv
    split <;> exact hw

theorem xddel_ginv (X : XEnv V) (b : Nat) (st : XSt V) (h : GInv X st) : GInv X (xddel X b st).1 := by
  have he : GInv X (xentry st) := by
    obtain ⟨⟨h1, h2⟩, h3, h4⟩ := h
    exact ⟨⟨by simp [xentry, ddelEntry_log, h1], by simpa [xentry, ddelEntry_log] using h2⟩, h3, h4⟩
  unfold xddel
  split
  · exact h
  · split
    · exact xddelGo_ginv X b _ _ 0 he
    · split
      · exact he
      · exact xddelGo_ginv X b _ _ _ he

theorem xcallL_ginv (X : XEnv V) (st : XSt V) (c : Call V) (hc : c.node = c.at_) (h : GInv X st) :
    GInv X (xcallL X st c) := by
  obtain ⟨⟨h1, h2⟩, h3, h4⟩ := h
  refine ⟨⟨by simp [xcallL, h1, h3, hc], ?_⟩, by simp [xcallL, h3], by simp [xcallL, h4]⟩
  simp only [xcallL, thrown_append, h4, List.append_nil] at h2 ⊢
  have : thrown X [c] = if X.throws c.h then [c.h] else [] := by
    simp only [thrown]; split <;> simp_all
  rw [this]
  split
  · refine List.Perm.trans ?_ (h2.append_right [c.h])
    simp only [List.append_assoc]
    exact List.Perm.append_left _ List.perm_append_comm
  · simpa using h2

theorem xinvoke_ginv (X : XEnv V) (j : Nat) (cap : Bool) (st : XSt V) (l : Lis V) (h : GInv X st) :
    GInv X (xinvoke X j cap st l) := by
  cases l with
  | native t c h' =>
    simp only [xinvoke]; split
    · exact xcallL_ginv X st _ rfl h
    · exact h
  | managed t c h' =>
    simp only [xinvoke]; split
    · split
      · exact xcallL_ginv X st _ rfl h
      · simp only [xmanagedBubble]
        have hd := xddel_ginv X j st h
        split
        · exact hd
        · split
          · exact xcallL_ginv X _ _ rfl hd
          · exact hd
    · exact h
  | root t =>
    simp only [xinvoke]; split
    · exact xddel_ginv X j st h
    · exact h

theorem xlisteners_ginv (X : XEnv V) (j : Nat) (cap : Bool) :
    ∀ (ls : List (Lis V)) (st : XSt V), GInv X st → GInv X (xlisteners X j cap ls st)
  | [], _, h => h
  | l :: ls, st, h => by
    simp only [xlisteners]; split
    · exact h
    · exact xlisteners_ginv X j cap ls _ (xinvoke_ginv X j cap st l h)

theorem xfold_ginv (X : XEnv V) (cap : Bool) :
    ∀ (js : List Nat) (st : XSt V), GInv X st → GInv X (js.foldl (xinvokeNode X cap) st)
  | [], _, h => h
  | j :: js, st, h => by
    simp only [List.foldl_cons]
    apply xfold_ginv X cap js
    unfold xinvokeNode; split
    · exact h
    · split
      · exact xlisteners_ginv X j cap _ st h
      · exact h

theorem xDispatch_ginv (X : XEnv V) (bubbles : Bool) : GInv X (xDispatch X bubbles) :=
  xfold_ginv X false _ _ (xfold_ginv X true _ _ ⟨⟨rfl, by simp [XSt.init, DSt.init, thrown]⟩, rfl, rfl⟩)

/-- **Every exception is reported** (event.delegate.errors, step 15 of DispatchDelegated): the
    values thrown by the handlers of one dispatch, whatever they are (falsy values included), are
    exactly the exceptions reported as thrown by a listener and those thrown in queued microtasks:
    each once. -/
theorem errors_reported (X : XEnv V) (bubbles : Bool) :
    ((xDispatch X bubbles).errs ++ (xDispatch X bubbles).micro).Perm
      (thrown X (xDispatch X bubbles).base.log) := by
  obtain ⟨⟨_, h2⟩, _, h4⟩ := xDispatch_ginv X bubbles
  simpa [h4] using h2

theorem xfinish_errs (st : XSt V) : (xfinish st).1.errs = st.errs ++ st.pend.take 1 := by
  unfold xfinish; split <;> simp_all

theorem xfinish_micro (st : XSt V) : (xfinish st).1.micro = st.micro ++ st.pend.drop 1 := by
  unfold xfinish; split <;> simp_all

theorem xfinish_snd (st : XSt V) : (xfinish st).2 = !st.pend.isEmpty := by
  unfold xfinish; split <;> simp_all

theorem xwalk_errs (X : XEnv V) (b : Nat) :
    ∀ (is : List Nat) (st : XSt V), ∃ new, (xwalk X b is st).base.log = st.base.log ++ new ∧
      (xwalk X b is st).pend = st.pend ++ thrown X new ∧ (xwalk X b is st).errs = st.errs ∧
      (xwalk X b is st).micro = st.micro
  | [], st => ⟨[], by simp [xwalk, thrown]⟩
  | i :: is, st => by
    have hw : ∃ n1, (xwstep X b i st).base.log = st.base.log ++ n1 ∧
        (xwstep X b i st).pend = st.pend ++ thrown X n1 ∧ (xwstep X b i st).errs = st.errs ∧
        (xwstep X b i st).micro = st.micro := by
      unfold xwstep
      cases X.E.path[i]? with
      | none => exact ⟨[], by simp [thrown]⟩
      | some n =>
        simp only
        cases n.deleg X.E.type with
        | none => exact ⟨[], by simp [thrown]⟩
        | some h =>
          simp only
          split
          · refine ⟨[⟨h, i, b, .delegated, false⟩], rfl, ?_, rfl, rfl⟩
            simp only [xcallD, thrown]
            split <;> simp_all
          · exact ⟨[], by simp [thrown]⟩
    obtain ⟨n1, a1, a2, a3, a4⟩ := hw
    simp only [xwalk]
    split
    · exact ⟨n1, a1, a2, a3, a4⟩
    · obtain ⟨n2, b1, b2, b3, b4⟩ := xwalk_errs X b is (xwstep X b i st)
      refine ⟨n1 ++ n2, by rw [b1, a1, List.append_assoc], ?_, by rw [b3, a3], by rw [b4, a4]⟩
      rw [b2, a2, thrown_append, List.append_assoc]

/-- **The exceptions of one DispatchDelegated** (event.delegate.errors, steps 13.b.ii and 15 of
    DispatchDelegated): each run of DispatchDelegated calls delegated handlers (`new`); the first
    value they throw, if any, is thrown from the listener that ran it (reported synchronously, and
    the run reports that it threw), and every further one is thrown in its own microtask, in the
    order of the calls; nothing else is reported by the run. -/
theorem ddel_errors (X : XEnv V) (b : Nat) (st : XSt V) (hp : st.pend = []) :
    ∃ new, (xddel X b st).1.base.log = st.base.log ++ new ∧
      (xddel X b st).1.errs = st.errs ++ (thrown X new).take 1 ∧
      (xddel X b st).1.micro = st.micro ++ (thrown X new).drop 1 ∧
      (xddel X b st).2 = !(thrown X new).isEmpty := by
  have go : ∀ (was : Bool) (s : Nat) (st : XSt V), st.pend = [] →
      ∃ new, (xddelGo X b was st s).1.base.log = st.base.log ++ new ∧
        (xddelGo X b was st s).1.errs = st.errs ++ (thrown X new).take 1 ∧
        (xddelGo X b was st s).1.micro = st.micro ++ (thrown X new).drop 1 ∧
        (xddelGo X b was st s).2 = !(thrown X new).isEmpty := by
    intro was s st hp
    unfold xddelGo
    split
    · exact ⟨[], by simp [thrown]⟩
    · obtain ⟨new, w1, w2, w3, w4⟩ := xwalk_errs X b (List.range' s (b - s)) st
      rw [hp, List.nil_append] at w2
      generalize xwalk X b (List.range' s (b - s)) st = x at w1 w2 w3 w4
      refine ⟨new, ?_⟩
      simp only [xfinish_fst_base, xfinish_errs, xfinish_micro, xfinish_snd]
      split <;> simp_all
  unfold xddel
  split
  · exact ⟨[], by simp [thrown]⟩
  · split
    · simpa [xentry, ddelEntry_log] using go st.base.stop 0 (xentry st) (by simp [xentry, hp])
    · split
      · exact ⟨[], by simp [xentry, ddelEntry_log, thrown]⟩
      · simpa [xentry, ddelEntry_log] using go st.base.stop _ (xentry st) (by simp [xentry, hp])

/-- **currentTarget** (event.delegate.current-target, step 11 of DispatchDelegated): while a
    handler runs, `event.currentTarget` is the node of the call: for a delegated handler the element
    whose handler runs, for a native or managed listener the node of the listener; and after the
    delegated handlers have run, it returns the host's value again (step 14). -/
theorem current_target (X : XEnv V) (bubbles : Bool) :
    (xDispatch X bubbles).cts = (xDispatch X bubbles).base.log.map (·.node) ∧
      (xDispatch X bubbles).ct = none :=
  ⟨(xDispatch_ginv X bubbles).1.1, (xDispatch_ginv X bubbles).2.1⟩


/-! ## Dispatch without stopPropagation -/

/-- The delegated call of the node `i` in a walk for the boundary `b`: its delegated handler,
    unless it is disabled and not the target (step 13.b of DispatchDelegated). -/
def dcall (E : DEnv V) (b i : Nat) : Option (Call V) :=
  match E.path[i]? with
  | some n => match n.deleg E.type with
    | some h => if i == 0 || !n.disabled then some ⟨h, i, b, .delegated, false⟩ else none
    | none => none
  | none => none

/-- Which nodes DispatchDelegated with the boundary `j` walks, and the new [[DelegationHandledAt]],
    when the stop propagation flag is not set (steps 6-9, 13 and 14 of DispatchDelegated). -/
def bstep (E : DEnv V) (j : Nat) : Option Nat → Option Nat × List Nat
  | none => if 0 == j then (none, []) else (some j, List.range' 0 (j - 0))
  | some a => if isGlobal E j then (some j, []) else
      let s := if a ≤ j then a else 0
      if s == j then (some a, []) else (some j, List.range' s (j - s))

/-- One listener of the node `j` in the phase `cap`, when no handler stops propagation: a native
    or capture listener calls its handler, a bubble-phase managed listener walks with its node as
    boundary and then calls its handler, a delegation listener walks. -/
def pinvoke (E : DEnv V) (j : Nat) (cap : Bool) (p : Option Nat × List (Call V)) :
    Lis V → Option Nat × List (Call V)
  | .native t c h => if t == E.type && c == cap then (p.1, p.2 ++ [⟨h, j, j, .native, c⟩]) else p
  | .managed t c h =>
    if t == E.type && c == cap then
      (if c then (p.1, p.2 ++ [⟨h, j, j, .managed, true⟩]) else
        ((bstep E j p.1).1, p.2 ++ (bstep E j p.1).2.filterMap (dcall E j) ++ [⟨h, j, j, .managed, false⟩]))
    else p
  | .root t => if t == E.type && !cap then
      ((bstep E j p.1).1, p.2 ++ (bstep E j p.1).2.filterMap (dcall E j)) else p

/-- The listeners of a node in a phase. -/
def pnode (E : DEnv V) (cap : Bool) (p : Option Nat × List (Call V)) (j : Nat) :
    Option Nat × List (Call V) :=
  match E.path[j]? with
  | some n => n.listeners.foldl (pinvoke E j cap) p
  | none => p

/-- The dispatch without `stopPropagation()`: [[DelegationHandledAt]] and the calls. -/
def pdispatch (E : DEnv V) (bubbles : Bool) : Option Nat × List (Call V) :=
  (bubbleNodes E bubbles).foldl (pnode E false)
    ((List.range E.path.length).reverse.foldl (pnode E true) (none, []))

/-- The invariant of the simulation: no stop propagation flag, no [[DelegationStoppedAt]], the same
    [[DelegationHandledAt]] and the same calls. -/
def PSim (st : DSt V) (p : Option Nat × List (Call V)) : Prop :=
  st.stop = false ∧ st.stoppedAt = none ∧ st.handledAt = p.1 ∧ st.log = p.2

theorem walk_nostop (E : DEnv V) (hs : ∀ h, E.stops h = false) (b : Nat) :
    ∀ (is : List Nat) (st : DSt V), st.stop = false →
      walk E b is st = { st with log := st.log ++ is.filterMap (dcall E b) }
  | [], st, _ => by simp [walk]
  | i :: is, ⟨log, stop, ha, sa⟩, h0 => by
    simp only at h0; subst h0
    have hw : wstep E b i ⟨log, false, ha, sa⟩ = ⟨log ++ (dcall E b i).toList, false, ha, sa⟩ := by
      unfold wstep dcall
      cases E.path[i]? with
      | none => simp
      | some n =>
        simp only
        cases n.deleg E.type with
        | none => simp
        | some h =>
          simp only
          split <;> simp [callH, hs]
    simp only [walk, hw, Bool.false_eq_true, ite_false]
    rw [walk_nostop E hs b is _ rfl]
    cases hd : dcall E b i <;> simp [hd]

theorem ddel_nostop (E : DEnv V) (hs : ∀ h, E.stops h = false) (j : Nat) (st : DSt V)
    (p : Option Nat × List (Call V)) (hp : PSim st p) :
    PSim (ddel E j st) ((bstep E j p.1).1, p.2 ++ (bstep E j p.1).2.filterMap (dcall E j)) := by
  obtain ⟨h1, h2, h3, h4⟩ := hp
  obtain ⟨log, stop, ha, sa⟩ := st
  simp only at h1 h2 h3 h4; subst h1 h2 h3 h4
  have he : ddelEntry (⟨p.2, false, p.1, none⟩ : DSt V) = ⟨p.2, false, p.1, none⟩ := by simp [ddelEntry]
  unfold ddel
  simp only [Bool.false_and, Bool.false_eq_true, ite_false]
  obtain ⟨p1, p2⟩ := p
  cases p1 with
  | none =>
    simp only [ddelGo, he, bstep]
    split
    · simp_all [PSim]
    · rw [walk_nostop E hs j _ _ rfl]
      simp_all [PSim]
  | some a =>
    simp only [bstep, he]
    split
    · simp_all [PSim]
    · simp only [ddelGo]
      simp (disch := simp) only [walk_nostop E hs j]
      by_cases hle : a ≤ j
      · by_cases heq : a = j <;> simp_all [PSim]
      · have h0 : (if a ≤ j then a else 0) = 0 := by simp [hle]
        rw [h0]; by_cases h0j : 0 = j <;> simp_all [PSim]

theorem invoke_nostop (E : DEnv V) (hs : ∀ h, E.stops h = false) (j : Nat) (cap : Bool)
    (st : DSt V) (p : Option Nat × List (Call V)) (hp : PSim st p) (l : Lis V) :
    PSim (invoke E j cap st l) (pinvoke E j cap p l) := by
  obtain ⟨h1, h2, h3, h4⟩ := hp
  cases l with
  | native t c h =>
    simp only [invoke, pinvoke]
    split
    · simp [PSim, callH, hs, h1, h2, h3, h4]
    · exact ⟨h1, h2, h3, h4⟩
  | managed t c h =>
    simp only [invoke, pinvoke]
    split
    · cases c with
      | true => simp [managedPre, managedCall, PSim, callH, hs, h1, h2, h3, h4]
      | false =>
        simp only [managedPre, managedCall, Bool.false_eq_true, ite_false, Bool.false_or]
        obtain ⟨d1, d2, d3, d4⟩ := ddel_nostop E hs j st p ⟨h1, h2, h3, h4⟩
        simp [d2, PSim, callH, hs, d1, d3, d4]
    · exact ⟨h1, h2, h3, h4⟩
  | root t =>
    simp only [invoke, pinvoke]
    split
    · exact ddel_nostop E hs j st p ⟨h1, h2, h3, h4⟩
    · exact ⟨h1, h2, h3, h4⟩

theorem invokeNode_nostop (E : DEnv V) (hs : ∀ h, E.stops h = false) (cap : Bool) (st : DSt V)
    (p : Option Nat × List (Call V)) (hp : PSim st p) (j : Nat) :
    PSim (invokeNode E cap st j) (pnode E cap p j) := by
  unfold invokeNode pnode
  simp only [hp.1, Bool.false_eq_true, ite_false]
  cases E.path[j]? with
  | none => exact hp
  | some n =>
    simp only
    induction n.listeners generalizing st p with
    | nil => exact hp
    | cons l ls ih => exact ih _ _ (invoke_nostop E hs j cap st p hp l)

theorem fold_nostop (E : DEnv V) (hs : ∀ h, E.stops h = false) (cap : Bool) :
    ∀ (js : List Nat) (st : DSt V) (p : Option Nat × List (Call V)), PSim st p →
      PSim (js.foldl (invokeNode E cap) st) (js.foldl (pnode E cap) p)
  | [], _, _, hp => hp
  | j :: js, st, p, hp => fold_nostop E hs cap js _ _ (invokeNode_nostop E hs cap st p hp j)

/-- **Without stopPropagation, the stop branches never run** (sec-event-delegation,
    sec-dispatchdelegated, sec-addmanagedlistener): when no handler stops propagation, the calls of
    `domDispatch` on any path are those of `pdispatch`, which is `domDispatch` with the branches of
    the stop propagation flag removed (each listener in order calls its handler and each delegation
    root and bubble-phase managed listener runs the walk of steps 6 to 9 of DispatchDelegated,
    `bstep`). It restates the definitions; what the dispatch then runs, in the terms of the
    requirements, is `nostop_delegs` and `nostop_managed_boundary`. -/
theorem nostop_eq_plan (E : DEnv V) (hs : ∀ h, E.stops h = false) (bubbles : Bool) :
    (domDispatch E bubbles).log = (pdispatch E bubbles).2 ∧
      (domDispatch E bubbles).handledAt = (pdispatch E bubbles).1 := by
  have h0 : PSim (DSt.init : DSt V) (none, []) := ⟨rfl, rfl, rfl, rfl⟩
  have := fold_nostop E hs false (bubbleNodes E bubbles) _ _
    (fold_nostop E hs true (List.range E.path.length).reverse _ _ h0)
  exact ⟨this.2.2.2, this.2.2.1⟩

end SvelteRender.BindEventsExt
