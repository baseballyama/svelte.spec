/-
  Annex D.6 (SvelteRender), events: spread and forwarded event handlers with `stopPropagation()`
  (chapter 12: sec-applyspreadeventhandler, sec-event-delegation; requirements
  event.spread.handler, event.spread.update, event.component.forward).

  `spread_dispatch` and `forward_called` (`SvelteRender/Rows1112AllForward.lean`) assume that no
  handler stops propagation. Their first part, that every call on the element other than a native
  listener's is of the current value of the key, rests on `log_src`, which is proved through the
  log without stops. Here `log_src_any` proves it of every dispatch, whatever handlers stop
  propagation: every managed call is of a managed listener of the type on its node, and every
  delegated call is of the delegated handler of the type of its node. So:

  * `spread_calls_current`: for any handlers (stopping or not), every call on an element with
    spread event handlers other than a native listener's is of the current value of the key, which
    is not nullish: a previous value is never called, and none is called while the key is nullish
    or absent;
  * `forward_only_current`: the same for a handler forwarded by a component that spreads its rest
    props (`forward_handler`).

  See spec/93-annex-d-formal/06-render.md, sec-annex-d-render-rows-1112-thr.
-/
import SvelteRender.Rows1112AllForward

namespace SvelteRender.Rows1112Thr

open SvelteRender.BindEventsExt.Markup SvelteRender.Unify.Spread
open SvelteRender.BindEvents SvelteRender.BindEventsExt SvelteRender.Rows1112All

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

variable {V : Type}

/-- Where a call comes from (sec-event-delegation): a managed call is of a managed listener of
    the type on its node (sec-addmanagedlistener), a delegated call of the delegated handler of the
    type of its node (sec-setdelegatedhandler, step 13.b of sec-dispatchdelegated). -/
def CallSrc (E : DEnv V) (c : Call V) : Prop :=
  (c.kind = .managed → ∃ cp, Lis.managed E.type cp c.h ∈ nodeLis E c.node) ∧
    (c.kind = .delegated → ∃ n, E.path[c.node]? = some n ∧ n.deleg E.type = some c.h)

theorem wstep_src (E : DEnv V) (b i : Nat) (st : DSt V) : Ext (CallSrc E) st (wstep E b i st) := by
  unfold wstep
  cases hn : E.path[i]? with
  | none => exact Ext.refl _ st
  | some n =>
    simp only
    cases hd : n.deleg E.type with
    | none => exact Ext.refl _ st
    | some h =>
      simp only
      split
      · exact Ext.callH E st _ ⟨(fun hk => by cases hk), (fun _ => ⟨n, hn, hd⟩)⟩
      · exact Ext.refl _ st

theorem walk_src (E : DEnv V) (b : Nat) :
    ∀ (is : List Nat) (st : DSt V), Ext (CallSrc E) st (BindEvents.walk E b is st)
  | [], st => Ext.refl _ st
  | i :: is, st => by
    simp only [BindEvents.walk]
    split
    · exact wstep_src E b i st
    · exact (wstep_src E b i st).trans (walk_src E b is _)

theorem ddelGo_src (E : DEnv V) (b : Nat) (was : Bool) (st : DSt V) (s : Nat) :
    Ext (CallSrc E) st (ddelGo E b was st s) := by
  unfold ddelGo
  split
  · exact Ext.refl _ st
  · obtain ⟨n, e, p⟩ := walk_src E b (List.range' s (b - s)) st
    refine ⟨n, ?_, p⟩
    simp only
    split <;> exact e

theorem ddel_src (E : DEnv V) (b : Nat) (st : DSt V) : Ext (CallSrc E) st (ddel E b st) := by
  have e0 : Ext (CallSrc E) st (ddelEntry st) := ⟨[], by simp [ddelEntry_log], by simp⟩
  unfold ddel
  split
  · exact Ext.refl _ st
  · split
    · exact e0.trans (ddelGo_src E b _ _ 0)
    · split
      · exact e0.trans ⟨[], by simp [ddelEntry_log], by simp⟩
      · exact e0.trans (ddelGo_src E b _ _ _)

theorem invoke_src (E : DEnv V) (j : Nat) (cap : Bool) (st : DSt V) (l : Lis V)
    (hl : l ∈ nodeLis E j) : Ext (CallSrc E) st (invoke E j cap st l) := by
  cases l with
  | native t c h =>
    simp only [invoke]
    split
    · exact Ext.callH E st _ ⟨(fun hk => by cases hk), (fun hk => by cases hk)⟩
    · exact Ext.refl _ st
  | managed t c h =>
    simp only [invoke]
    split
    · rename_i htc
      have ht : t = E.type := by simp only [Bool.and_eq_true, beq_iff_eq] at htc; exact htc.1
      subst ht
      have hsrc : CallSrc E ⟨h, j, j, .managed, c⟩ := ⟨(fun _ => ⟨c, hl⟩), (fun hk => by cases hk)⟩
      unfold managedPre managedCall
      cases c with
      | true => simpa using Ext.callH E st _ hsrc
      | false =>
        simp only [Bool.false_eq_true, ite_false, Bool.false_or]
        split
        · exact (ddel_src E j st).trans (Ext.callH E _ _ hsrc)
        · exact ddel_src E j st
    · exact Ext.refl _ st
  | root t =>
    simp only [invoke]
    split
    · exact ddel_src E j st
    · exact Ext.refl _ st

theorem invokeNode_src (E : DEnv V) (cap : Bool) (st : DSt V) (j : Nat) :
    Ext (CallSrc E) st (invokeNode E cap st j) := by
  unfold invokeNode
  split
  · exact Ext.refl _ st
  · cases hn : E.path[j]? with
    | none => exact Ext.refl _ st
    | some n =>
      simp only
      refine Ext.foldl' _ n.listeners (fun s l hl => invoke_src E j cap s l ?_) st
      simp [nodeLis, hn, hl]

/-- **Every call of every dispatch has its handler on its node** (sec-event-delegation,
    sec-addmanagedlistener, sec-dispatchdelegated): `log_src` without the hypothesis that no handler
    stops propagation. -/
theorem log_src_any (E : DEnv V) (bubbles : Bool) (c : Call V) (hc : c ∈ (domDispatch E bubbles).log) :
    CallSrc E c := by
  have h1 := Ext.foldl (P := CallSrc E) (invokeNode E true) (fun s j => invokeNode_src E true s j)
    (List.range E.path.length).reverse DSt.init
  have h2 := Ext.foldl (P := CallSrc E) (invokeNode E false) (fun s j => invokeNode_src E false s j)
    (bubbleNodes E bubbles) (capturePhase E DSt.init)
  obtain ⟨n, e, p⟩ := h1.trans h2
  have : (domDispatch E bubbles).log = n := by
    rw [show domDispatch E bubbles = (bubbleNodes E bubbles).foldl (invokeNode E false)
      (capturePhase E DSt.init) from rfl]
    simpa [DSt.init] using e
  rw [this] at hc
  exact p c hc

/-- **Only the current spread handler is called, whatever handlers stop propagation**
    (event.spread.handler, event.spread.update, sec-applyspreadeventhandler,
    sec-event-delegation): for a bubbling event of the type `t` on a path whose first node is the
    element that the spread left as `spreadNode`, with any handlers that stop propagation, when the
    other listeners and delegated handlers of the element are not of the type `t`, every call on the
    element other than a native listener's is of the current value of the key, which is not
    nullish. -/
theorem spread_calls_current (O : SO V) (HL : Lawful O) (isDel : String → Bool) (t : String)
    (cap : Bool) (s : ElS V) (k : String) (base : DNode V) (rest : List (DNode V)) (stops : V → Bool)
    (hb1 : base.deleg t = none) (hb2 : ∀ c h, Lis.managed t c h ∉ base.listeners) (bubbles : Bool) :
    ∀ c ∈ (domDispatch ⟨spreadNode O isDel t cap s k base :: rest, t, stops⟩ bubbles).log,
      c.node = 0 → c.kind ≠ .native → handlerOf s k = some c.h ∧ O.nullish c.h = false := by
  intro c hc h0 hk
  obtain ⟨sd, sm, _⟩ := spreadNode_spec O HL isDel t cap s k base hb1 hb2
  obtain ⟨m1, m2⟩ := log_src_any _ bubbles c hc
  cases hck : c.kind with
  | native => exact absurd hck hk
  | managed =>
    obtain ⟨cp, hm⟩ := m1 hck
    unfold nodeLis at hm
    rw [h0] at hm
    simp only [List.getElem?_cons_zero] at hm
    obtain ⟨a, b, _⟩ := sm cp c.h hm
    exact ⟨a, b⟩
  | delegated =>
    obtain ⟨n, hn1, hn2⟩ := m2 hck
    rw [h0] at hn1
    simp only [List.getElem?_cons_zero, Option.some.injEq] at hn1
    subst hn1
    rcases sd with sd | ⟨h, h1, h2, h3, _⟩
    · rw [sd] at hn2; cases hn2
    · rw [h1] at hn2; cases hn2; exact ⟨h2, h3⟩

/-- **A forwarded handler is the only one of its type called on the element, whatever handlers
    stop propagation** (event.component.forward, event.spread.handler, event.spread.update): when a
    component spreads its rest props onto an element and the parent's last props end with the event
    key `k` with a value `f` (`forward_handler`), every call on that element other than a native
    listener's, in a dispatch with any handlers that stop propagation, is of `f`. -/
theorem forward_only_current (O : SO V) (HL : Lawful O) (E : EK) (k : String) (hk : EvKey k)
    (seq : List (List (String × V))) (before props after : List (String × V))
    (declared : List String) (f : V)
    (hother : ∀ k' ∈ seqKeys (seq ++ [before ++ restOf (props ++ [(k, f)]) declared ++ after]),
      k' ≠ k → E.norm k' ≠ k)
    (hd : declared.contains k = false) (ha : ∀ p ∈ after, p.1 ≠ k) (hfn : O.nullish f = false)
    (isDel : String → Bool) (t : String) (cap : Bool) (base : DNode V) (rest : List (DNode V))
    (stops : V → Bool) (hb1 : base.deleg t = none)
    (hb2 : ∀ c h, Lis.managed t c h ∉ base.listeners) (bubbles : Bool) :
    let s := (runs O E (seq ++ [before ++ restOf (props ++ [(k, f)]) declared ++ after])).1
    ∀ c ∈ (domDispatch ⟨spreadNode O isDel t cap s k base :: rest, t, stops⟩ bubbles).log,
      c.node = 0 → c.kind ≠ .native → c.h = f := by
  intro s c hc h0 hkn
  have hf := forward_handler O HL E k hk seq before props after declared f hother hd ha hfn
  obtain ⟨h1, _⟩ := spread_calls_current O HL isDel t cap s k base rest stops hb1 hb2 bubbles c hc h0 hkn
  rw [show handlerOf s k = some f from hf] at h1
  exact (Option.some.inj h1).symm

end SvelteRender.Rows1112Thr
