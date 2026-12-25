/-
  Annex D.6 (SvelteRender), work package 12-events-02: the requirements about what a handler receives
  and under which `passive` option it runs, for every page that operations can produce, every event and
  every target, and whatever the handlers do (`Page.run`, which `svelte-model event-page` runs):

  * `handler_this` (event.handler.this-and-arguments), `delegate_this` (event.delegate.this),
    `spread_this` (event.spread.this-and-arguments), and `every_call`: no call has other arguments;
  * `attach_passive`, `root_listens`, `touch_not_canceled` (event.attach.passive);
  * `spread_passive`, `spread_touch_delegated` (event.spread.passive);
  * the order theorems of `SvelteRender/Pkg12Events02Boundary.lean` on a page: `page_managed_first`,
    `page_managed_later`, `page_stop_managed_none`, `page_stop_managed_others`, `page_after_native`.
-/
import SvelteRender.Pkg12Events02Calls
import SvelteRender.Pkg12Events02Boundary

namespace SvelteRender.Pkg12Events02

open SvelteRender.BindEvents (Lis Call CallKind)
open SvelteRender.Pkg12Events01

variable {U : Type}

theorem mem_of_lookup {W : Type} {t : String} {h : W} : ∀ {l : List (String × W)}, l.lookup t = some h →
    (t, h) ∈ l
  | [], e => by cases e
  | (k, v) :: l, e => by
    simp only [List.lookup] at e
    split at e
    · rename_i hk
      cases e; rw [beq_iff_eq.mp hk]; exact List.mem_cons_self ..
    · exact List.mem_cons_of_mem _ (mem_of_lookup e)

/-! ## Where a call comes from -/

/-- The handler comes from an event attribute of the element or special element `x`
    (sec-attacheventattribute). -/
def OfAttribute (o : UCall U) (x : Nat) (name : String) : Prop :=
  o.src = .attr x name ∨ o.src = .special x name

/-- The call is that of a delegated handler that a managed listener added by user code with `on`
    (sec-svelte-events) runs first (event.delegate.managed-boundary); the call runs under the options of
    that listener. -/
def RanByOn (D : Page U) (ty : String) (o : UCall U) : Prop := o.kind = .delegated ∧
  ∃ l ∈ D.ls o.at_, ∃ g, l.lis = .managed ty false g ∧ g.src = .user ∧ o.passive = l.passive

/-- What the source of a call says about it: the element that is the this value, the type and the phase,
    and the listener. -/
theorem call_site {D : Page U} (h : PInv D) {F : Fns U} {top : List Nat} {ty : String}
    {composed cancelable : Bool} {t : Nat} {o : UCall U} (hf : From (D.env F top ty composed cancelable t) o) :
    (∀ x n, o.src = .attr x n → o.this = .node x ∧ eventAttributeTarget n = ⟨ty, o.capture⟩ ∧
      ((o.kind = .managed ∧ o.at_ = x ∧ o.passive = passiveOption ty ∧
          (o.capture = true ∨ isDelegatedEventType ty = false)) ∨
        (o.kind = .delegated ∧ isDelegatedEventType ty = true))) ∧
    (∀ x n, o.src = .special x n → o.this = .node x ∧ eventAttributeTarget n = ⟨ty, o.capture⟩ ∧
      o.kind = .managed ∧ o.at_ = x ∧ o.passive = passiveOption ty) ∧
    (∀ x k, o.src = .spread x k → o.this = .node x ∧ eventAttributeTarget k = ⟨ty, o.capture⟩ ∧
      ((o.kind = .managed ∧ o.at_ = x ∧ o.passive = none ∧
          (o.capture = true ∨ isDelegatedEventType ty = false)) ∨
        (o.kind = .delegated ∧ isDelegatedEventType ty = true))) ∧
    (o.src = .user → o.this = .node o.at_ ∧ o.kind ≠ .delegated) ∧
    (o.kind = .delegated → isDelegatedEventType ty = true ∧
      (o.passive = some (isPassiveEventType ty) ∧ (⟨.root ty, o.passive⟩ : PLis U) ∈ D.ls o.at_ ∨
        o.passive = passiveOption ty ∨ RanByOn D ty o)) := by
  obtain ⟨_, l, hl, hp, _, g, x, hsrc, hthis, _, _, hor⟩ := hf
  have hlo := h.lis o.at_ l hl
  have hty : (D.env F top ty composed cancelable t).E.type = ty := rfl
  rw [hty] at hor
  rcases hor with ⟨rfl, ⟨hk, hlis⟩ | ⟨hk, hlis⟩⟩ | ⟨hk, hc, hb, hd⟩
  · -- a native listener
    simp only [LisOK, hlis] at hlo
    refine ⟨?_, ?_, ?_, fun _ => ⟨hthis, by rw [hk]; simp⟩, fun k => by rw [hk] at k; cases k⟩ <;>
      · intro x n e; rw [hsrc, hlo] at e; cases e
  · -- a managed listener
    simp only [LisOK, hlis] at hlo
    refine ⟨fun x n e => ?_, fun x n e => ?_, fun x n e => ?_, fun _ => ⟨hthis, by rw [hk]; simp⟩,
      fun k => by rw [hk] at k; cases k⟩ <;> rw [hsrc] at e <;> rw [e] at hlo <;> simp only at hlo
    · obtain ⟨rfl, a, b, c⟩ := hlo
      exact ⟨hthis, a, .inl ⟨hk, rfl, by rw [hp, c], b⟩⟩
    · obtain ⟨rfl, a, c⟩ := hlo
      exact ⟨hthis, a, hk, rfl, by rw [hp, c]⟩
    · obtain ⟨rfl, a, b, c⟩ := hlo
      exact ⟨hthis, a, .inl ⟨hk, rfl, by rw [hp, c], b⟩⟩
  · -- a delegated handler
    have hdo := h.del x (ty, g) (mem_of_lookup hd)
    simp only [DelOK] at hdo
    have hdel : isDelegatedEventType ty = true := by
      split at hdo
      · exact hdo.2.2
      · exact hdo.2.2
      · cases hdo
      · cases hdo
    refine ⟨fun y n e => ?_, fun y n e => ?_, fun y n e => ?_, fun e => ?_, fun _ => ⟨hdel, ?_⟩⟩
    · rw [hsrc] at e; rw [e] at hdo
      obtain ⟨rfl, a, _⟩ := hdo
      exact ⟨hthis, by rw [hc]; exact a, .inr ⟨hk, hdel⟩⟩
    · rw [hsrc] at e; rw [e] at hdo; cases hdo
    · rw [hsrc] at e; rw [e] at hdo
      obtain ⟨rfl, a, _⟩ := hdo
      exact ⟨hthis, by rw [hc]; exact a, .inr ⟨hk, hdel⟩⟩
    · rw [hsrc] at e; rw [e] at hdo; cases hdo
    · obtain ⟨lis, pas⟩ := l
      cases lis with
      | native => exact absurd hb id
      | root u =>
        have hu : u = ty := hb
        subst hu
        simp only [LisOK] at hlo
        exact .inl ⟨by rw [hp]; exact hlo, by rw [hp]; exact hl⟩
      | managed u c g' =>
        obtain ⟨rfl, rfl⟩ : u = ty ∧ c = false := hb
        simp only [LisOK] at hlo
        split at hlo
        · rcases hlo.2.2.1 with e | e
          · cases e
          · rw [hdel] at e; cases e
        · exact .inr (.inl (by rw [hp]; exact hlo.2.2))
        · rcases hlo.2.2.1 with e | e
          · cases e
          · rw [hdel] at e; cases e
        · rename_i hu
          exact .inr (.inr ⟨hk, _, hl, g', rfl, hu, hp⟩)

/-- A type that is delegated and not passive is not passive by default
    ([DOM, default passive value](https://dom.spec.whatwg.org/#default-passive-value)). -/
theorem default_delegated {top : List Nat} {b : Nat} {ty : String} (h1 : isDelegatedEventType ty = true)
    (h2 : isPassiveEventType ty = false) : defaultPassive top b ty = false := by
  unfold defaultPassive
  cases hc : ["touchstart", "touchmove", "wheel", "mousewheel"].contains ty with
  | false => rfl
  | true =>
    exfalso
    simp only [List.contains_iff_mem, List.mem_cons, List.not_mem_nil, or_false] at hc
    rcases hc with rfl | rfl | rfl | rfl
    · simp [isPassiveEventType] at h2
    · simp [isPassiveEventType] at h2
    · simp [isDelegatedEventType, delegatedEventTypes] at h1
    · simp [isDelegatedEventType, delegatedEventTypes] at h1

section

variable {D : Page U} (h : PReach D) (F : Fns U) (top : List Nat) (ty : String)
  (composed bubbles cancelable : Bool) (t : Nat) (s : Slots)
include h

/-! ## The this value and the arguments -/

/-- **Every function of user code that a dispatch calls receives a node as its this value and the event as
    its only argument** (event.handler.this-and-arguments, event.delegate.this,
    event.spread.this-and-arguments), whatever added it. -/
theorem every_call : ∀ o ∈ (D.run F top ty composed bubbles cancelable t s).calls,
    (∃ x, o.this = .node x) ∧ o.args = [.event] := by
  intro o ho
  obtain ⟨_, _, _, _, _, _, x, _, a, b, _⟩ := calls_from h F top ty composed bubbles cancelable t s o ho
  exact ⟨⟨x, a⟩, b⟩

/-- **The handler value of an event attribute is called with the element that has the attribute as the this
    value and with the event as its only argument** (event.handler.this-and-arguments): for the attribute
    `name` of the element `x`, or of `svelte:window`, `svelte:document` or `svelte:body` on the node `x`,
    in the capture, target and bubble phases, delegated or not, whichever listener runs it. By
    `calls_eq`, the function called is the value of the handler expression, once for each call of the
    handler function when that value is a function. -/
theorem handler_this : ∀ o ∈ (D.run F top ty composed bubbles cancelable t s).calls, ∀ x name,
    OfAttribute o x name → o.this = .node x ∧ o.args = [.event] ∧
      eventAttributeTarget name = ⟨ty, o.capture⟩ := by
  intro o ho x name hsrc
  obtain ⟨h1, h2, _⟩ := call_site (preach_inv h) (calls_from h F top ty composed bubbles cancelable t s o ho)
  have ha := (every_call h F top ty composed bubbles cancelable t s o ho).2
  rcases hsrc with hsrc | hsrc
  · exact ⟨(h1 x name hsrc).1, ha, (h1 x name hsrc).2.1⟩
  · exact ⟨(h2 x name hsrc).1, ha, (h2 x name hsrc).2.1⟩

/-- **A spread event handler is called with the element as the this value and the event as its only
    argument** (event.spread.this-and-arguments): for the key `key` of the merged object of the element `x`,
    delegated or run by a managed listener. -/
theorem spread_this : ∀ o ∈ (D.run F top ty composed bubbles cancelable t s).calls, ∀ x key,
    o.src = .spread x key → o.this = .node x ∧ o.args = [.event] ∧
      eventAttributeTarget key = ⟨ty, o.capture⟩ := by
  intro o ho x key hsrc
  obtain ⟨_, _, h3, _⟩ := call_site (preach_inv h) (calls_from h F top ty composed bubbles cancelable t s o ho)
  exact ⟨(h3 x key hsrc).1, (every_call h F top ty composed bubbles cancelable t s o ho).2,
    (h3 x key hsrc).2.1⟩

/-- **A delegated handler is called with its element as the this value and the event as its only argument**
    (event.delegate.this): the call is that of the delegated handler `g` that SetDelegatedHandler recorded
    for the node `x` and the type; the function called is the one that `g` calls, and `x` is not the node
    whose listener runs DispatchDelegated. -/
theorem delegate_this : ∀ o ∈ (D.run F top ty composed bubbles cancelable t s).calls,
    o.kind = .delegated → ∃ x g, o.this = .node x ∧ o.args = [.event] ∧
      (D.doc.nd x).dels.lookup ty = some g ∧ o.src = g.src ∧
      callFn D.merged F.read g.fn (.node x) [.event] = .called o.fn (.node x) [.event] ∧ x ≠ o.at_ := by
  intro o ho hk
  have hX := calls_eq h F top ty composed bubbles cancelable t s
  obtain ⟨_, l, _, _, _, g, x, a1, a2, a3, a4, hor⟩ :=
    calls_from h F top ty composed bubbles cancelable t s o ho
  rcases hor with ⟨_, ⟨e, _⟩ | ⟨e, _⟩⟩ | ⟨_, _, _, hd⟩
  · rw [hk] at e; cases e
  · rw [hk] at e; cases e
  · refine ⟨x, g, a2, a3, hd, a1, a4, fun hx => ?_⟩
    -- the call is one of `dispatch`, made by a node further out
    have hm : o.key ∈ (Pkg12Events01.dispatch (D.doc.env (effOf D.merged F) ty composed t) bubbles s).log.filterMap
        (view (D.env F top ty composed cancelable t)) := by
      rw [← hX]; exact List.mem_map_of_mem ho
    obtain ⟨c, hc, hv⟩ := List.mem_filterMap.mp hm
    have hpath : PathOK (D.doc.env (effOf D.merged F) ty composed t).path :=
      eventPath_ok (preach_inv h).doc composed t
    unfold view at hv
    split at hv
    · simp only [UCall.key, Option.some.injEq, Prod.mk.injEq] at hv
      obtain ⟨_, _, v3, _, v5, v6, _⟩ := hv
      rw [a2] at v3
      cases v3
      obtain ⟨p, q, hpq⟩ := List.append_of_mem hc
      obtain ⟨k, _, _, _, k1, _, _, ⟨i, hi, k2⟩, _⟩ := after_native _ hpath bubbles s hpq (v5.trans hk)
      rw [v6, ← hx] at k1
      have := inj_of hpath.nodup k1 k2
      omega
    · cases hv

/-! ## The passive option -/

/-- **The listener that runs the handler of an event attribute is passive for `touchstart` and
    `touchmove`, and has the host's default for the other types** (event.attach.passive), for elements
    without spread attributes and for `svelte:window`, `svelte:document` and `svelte:body`, in both phases:
    `passive: true` is requested for the two types; for the other types, a managed listener of the attribute
    is added without a `passive` option, and the listener is passive exactly when the host's default says
    so. Excepted is a delegated handler that is run by a managed listener that user code added with `on`,
    whose options are those that user code gave (`RanByOn`). -/
theorem attach_passive : ∀ o ∈ (D.run F top ty composed bubbles cancelable t s).calls, ∀ x name,
    OfAttribute o x name → ¬ RanByOn D ty o →
      (isPassiveEventType ty = true → o.passive = some true) ∧
      (isPassiveEventType ty = false → (o.kind = .managed → o.passive = none) ∧
        (D.env F top ty composed cancelable t).isPassive o.passive o.at_ = defaultPassive top o.at_ ty) := by
  intro o ho x name hsrc hon
  obtain ⟨h1, h2, _, _, h5⟩ :=
    call_site (preach_inv h) (calls_from h F top ty composed bubbles cancelable t s o ho)
  have key : o.passive = passiveOption ty ∨ (o.passive = some (isPassiveEventType ty) ∧
      isDelegatedEventType ty = true ∧ o.kind = .delegated) := by
    have hd : o.kind = .delegated → o.passive = passiveOption ty ∨
        (o.passive = some (isPassiveEventType ty) ∧ isDelegatedEventType ty = true ∧ o.kind = .delegated) := by
      intro hk
      obtain ⟨a, b⟩ := h5 hk
      rcases b with ⟨b, _⟩ | b | b
      · exact .inr ⟨b, a, hk⟩
      · exact .inl b
      · exact absurd b hon
    rcases hsrc with hsrc | hsrc
    · rcases (h1 x name hsrc).2.2 with ⟨_, _, a, _⟩ | ⟨a, _⟩
      · exact .inl a
      · exact hd a
    · exact .inl (h2 x name hsrc).2.2.2.2
  refine ⟨fun hp => ?_, fun hp => ⟨fun hk => ?_, ?_⟩⟩
  · rcases key with e | ⟨e, _⟩ <;> rw [e]
    · simp [passiveOption, hp]
    · rw [hp]
  · rcases key with e | ⟨_, _, e⟩
    · rw [e]; simp [passiveOption, hp]
    · rw [hk] at e; cases e
  · rcases key with e | ⟨e, hd, _⟩ <;> rw [e]
    · simp [passiveOption, hp, XEnv.isPassive, Page.env, Doc.env]
    · rw [hp, default_delegated hd hp]; rfl

/-- **A managed listener of a spread event handler never requests `passive: true`** (event.spread.passive):
    for every type and phase it is added without a `passive` option, so it is passive exactly when the
    host's default says so. A delegated spread event handler runs under the options of the delegation
    listener of the root, passive for `touchstart` and `touchmove`, unless a managed listener added with
    `on`, or one of `svelte:window` or `svelte:document`, runs it first. -/
theorem spread_passive : ∀ o ∈ (D.run F top ty composed bubbles cancelable t s).calls, ∀ x key,
    o.src = .spread x key →
      (o.kind = .managed → o.passive = none ∧
        (D.env F top ty composed cancelable t).isPassive o.passive o.at_ = defaultPassive top o.at_ ty) ∧
      (o.kind ≠ .managed → o.kind = .delegated ∧ (¬ RanByOn D ty o → isPassiveEventType ty = true →
        o.passive = some true)) := by
  intro o ho x key hsrc
  obtain ⟨_, _, h3, _, h5⟩ :=
    call_site (preach_inv h) (calls_from h F top ty composed bubbles cancelable t s o ho)
  rcases (h3 x key hsrc).2.2 with ⟨hk, _, a, _⟩ | ⟨hk, _⟩
  · exact ⟨fun _ => ⟨a, by rw [a]; rfl⟩, fun k => absurd hk k⟩
  · refine ⟨fun k => (by rw [hk] at k; cases k), fun _ => ⟨hk, fun hon hp => ?_⟩⟩
    rcases (h5 hk).2 with ⟨b, _⟩ | b | b
    · rw [b, hp]
    · rw [b]; simp [passiveOption, hp]
    · exact absurd b hon

/-- **A spread event handler for `touchstart` or `touchmove` without the `capture` suffix is delegated**
    (event.spread.passive): every call of it is made by DispatchDelegated, and no listener is added for the
    key. -/
theorem spread_touch_delegated {x : Nat} {key : String}
    (hty : eventAttributeTarget key = ⟨ty, false⟩) (hp : isPassiveEventType ty = true) :
    (∀ o ∈ (D.run F top ty composed bubbles cancelable t s).calls, o.src = .spread x key →
      o.kind = .delegated) ∧
    ∀ y, ∀ l ∈ D.ls y, ∀ u c g, l.lis = .managed u c g → g.src ≠ .spread x key := by
  have hd : isDelegatedEventType ty = true := by
    simp only [isPassiveEventType, Bool.or_eq_true, beq_iff_eq] at hp
    rcases hp with rfl | rfl <;> simp [isDelegatedEventType, delegatedEventTypes]
  refine ⟨fun o ho hsrc => ?_, fun y l hl u c g hg hs => ?_⟩
  · obtain ⟨_, _, h3, _⟩ :=
      call_site (preach_inv h) (calls_from h F top ty composed bubbles cancelable t s o ho)
    obtain ⟨_, b, c⟩ := h3 x key hsrc
    rcases c with ⟨_, _, _, c⟩ | ⟨c, _⟩
    · rw [hty] at b
      cases hcap : o.capture with
      | false => rw [hcap, hd] at c; simp at c
      | true => rw [hcap] at b; cases b
    · exact c
  · have := (preach_inv h).lis y l hl
    simp only [LisOK, hg, hs] at this
    obtain ⟨_, a, b, _⟩ := this
    rw [hty] at a
    cases a
    rw [hd] at b; simp at b

/-- **Handlers of event attributes cannot cancel a `touchstart` or `touchmove` event**
    (event.attach.passive, event.spread.passive): when `event.defaultPrevented` is true after the dispatch,
    a function that called `preventDefault()` was a listener of user code, a capture-phase handler of a
    merged object, or a delegated handler that a managed listener added with `on` ran. -/
theorem touch_not_canceled (hp : isPassiveEventType ty = true)
    (hc : (D.run F top ty composed bubbles cancelable t s).canceled = true) :
    ∃ o ∈ (D.run F top ty composed bubbles cancelable t s).calls, F.prevents o.fn = true ∧
      (o.src = .user ∨ (∃ x key, o.src = .spread x key ∧ o.kind = .managed ∧ o.capture = true) ∨
        RanByOn D ty o) := by
  rw [canceled_eq h] at hc
  obtain ⟨o, ho, hx⟩ := List.any_eq_true.mp hc
  simp only [cancels, Bool.and_eq_true, Bool.not_eq_true'] at hx
  obtain ⟨⟨_, hpr⟩, hpas⟩ := hx
  have hnt : o.passive ≠ some true := fun e => by rw [e] at hpas; cases hpas
  refine ⟨o, ho, hpr, ?_⟩
  by_cases hon : RanByOn D ty o
  · exact .inr (.inr hon)
  · cases hsrc : o.src with
    | user => exact .inl rfl
    | attr x n =>
      exact absurd ((attach_passive h F top ty composed bubbles cancelable t s o ho x n (.inl hsrc) hon).1 hp) hnt
    | special x n =>
      exact absurd ((attach_passive h F top ty composed bubbles cancelable t s o ho x n (.inr hsrc) hon).1 hp) hnt
    | spread x k =>
      by_cases hk : o.kind = .managed
      · refine .inr (.inl ⟨x, k, rfl, hk, ?_⟩)
        cases hcap : o.capture with
        | true => rfl
        | false =>
          have h1 := (spread_this h F top ty composed bubbles cancelable t s o ho x k hsrc).2.2
          rw [hcap] at h1
          have := (spread_touch_delegated h F top ty composed bubbles cancelable t s h1 hp).1 o ho hsrc
          rw [hk] at this; cases this
      · exact absurd (((spread_passive h F top ty composed bubbles cancelable t s o ho x k hsrc).2 hk).2 hon hp) hnt

/-! ## The order of handlers on a page -/

/-- `managed_first` on a page (event.delegate.managed-boundary). -/
theorem page_managed_first {j b : Nat} {l1 l2 : List (Lis (H U))} {g : H U}
    (hi : Invoked (D.doc.env (effOf D.merged F) ty composed t) bubbles {} j b l1 (.managed ty false g) l2)
    (hf : ∀ l ∈ l1, ¬ isBoundary ty l) :
    let E := D.doc.env (effOf D.merged F) ty composed t
    ∃ k post, cstart E.path j ≤ k ∧ k ≤ j ∧
      (let S := reached E bubbles {} j b l1
       let R := walkCalls E (tgtAt E.path j) b S.stop (seg E.path k j)
       (D.run F top ty composed bubbles cancelable t {}).base.log = S.log ++ (R ++
         if R.any (throwsB E.fx) || (!S.stop && R.any (stopsB E.fx)) then []
         else [⟨g, b, b, .managed, false⟩]) ++ post) ∧
      (∀ i x, k ≤ i → i < j → (nodesOf E.path)[i]? = some x →
        ¬ Called (reached E bubbles {} j b l1).log x) ∧
      (isGlobal b = false → ∀ i x, cstart E.path j ≤ i → i < k → (nodesOf E.path)[i]? = some x →
        Runs E x → Called (reached E bubbles {} j b l1).log x) ∧
      (isGlobal b = true → k = cstart E.path j ∨
        k = j ∧ Skips E j b (reached E bubbles {} j b l1)) := by
  obtain ⟨e, hp⟩ := page_dispatch h F top ty composed bubbles cancelable t {}
  simp only [e]
  exact managed_first _ hp hi hf

/-- `managed_later` on a page (event.delegate.managed-boundary, event.delegate.stop-managed). -/
theorem page_managed_later {j b : Nat} {l1 l2 : List (Lis (H U))} {g : H U}
    (hi : Invoked (D.doc.env (effOf D.merged F) ty composed t) bubbles {} j b l1 (.managed ty false g) l2)
    (hf : ∃ l ∈ l1, isBoundary ty l) :
    let E := D.doc.env (effOf D.merged F) ty composed t
    let S := reached E bubbles {} j b l1
    (StoppedFor E S.log b ∧ (invokeI E j b false S (.managed ty false g)).log = S.log) ∨
    (¬ StoppedFor E S.log b ∧ ∃ post, (D.run F top ty composed bubbles cancelable t {}).base.log =
      S.log ++ ⟨g, b, b, .managed, false⟩ :: post) := by
  obtain ⟨e, hp⟩ := page_dispatch h F top ty composed bubbles cancelable t {}
  simp only [e]
  exact managed_later (D.doc.env (effOf D.merged F) ty composed t) hp hi hf

/-- `stop_managed_none` on a page (event.delegate.stop-managed, first sentence). -/
theorem page_stop_managed_none {d : Call (H U)}
    (hd : (D.run F top ty composed bubbles cancelable t s).base.log.find?
      (stopsB (effOf D.merged F)) = some d) (hk : d.kind = .delegated) :
    ∀ c ∈ (D.run F top ty composed bubbles cancelable t s).base.log, c.kind = .managed →
      c.capture = false → c.at_ ≠ d.at_ := by
  obtain ⟨e, hp⟩ := page_dispatch h F top ty composed bubbles cancelable t s
  rw [e] at hd ⊢
  exact stop_managed_none (D.doc.env (effOf D.merged F) ty composed t) hp bubbles s hd hk

/-- `stop_managed_others` on a page (event.delegate.stop-managed, second sentence). -/
theorem page_stop_managed_others {p q : List (Call (H U))} {c : Call (H U)}
    (hlog : (D.run F top ty composed bubbles cancelable t s).base.log = p ++ c :: q)
    (hk : c.kind = .managed) (hs : stopsB (effOf D.merged F) c = true) :
    let E := D.doc.env (effOf D.merged F) ty composed t
    ∃ l1 l2, (D.doc.nd c.at_).listeners = l1 ++ .managed ty c.capture c.h :: l2 ∧
      q = if (p ++ [c]).any (immB E.fx) then [] else
        upTo (immB E.fx) (l2.flatMap (ownCall E c.at_ c.capture)) := by
  obtain ⟨e, hp⟩ := page_dispatch h F top ty composed bubbles cancelable t s
  rw [e] at hlog
  exact stop_managed_others (D.doc.env (effOf D.merged F) ty composed t) hp bubbles s hlog hk hs

/-- `after_native` on a page (event.delegate.after-native). -/
theorem page_after_native {p q : List (Call (H U))} {d : Call (H U)}
    (hlog : (D.run F top ty composed bubbles cancelable t s).base.log = p ++ d :: q)
    (hk : d.kind = .delegated) :
    let N := nodesOf (Pkg12Events01.eventPath D.doc composed t)
    ∃ (k : Nat) (l1 : List (Lis (H U))) (l : Lis (H U)) (l2 : List (Lis (H U))), N[k]? = some d.at_ ∧
      (D.doc.nd d.at_).listeners = l1 ++ l :: l2 ∧ isBoundary ty l ∧
      (∃ i < k, N[i]? = some d.node) ∧
      (∀ n ∈ p, n.kind = .native → n.capture = true ∨ (∃ i < k, N[i]? = some n.node) ∨
        (n.node = d.at_ ∧ .native ty false n.h ∈ l1)) ∧
      (∀ n ∈ q, n.kind = .native → n.capture = false ∧ ((∃ i : Nat, k < i ∧ N[i]? = some n.node) ∨
        (n.node = d.at_ ∧ .native ty false n.h ∈ l2))) := by
  obtain ⟨e, hp⟩ := page_dispatch h F top ty composed bubbles cancelable t s
  rw [e] at hlog
  exact after_native (D.doc.env (effOf D.merged F) ty composed t) hp bubbles s hlog hk

end

/-- **Every delegation root listens for every registered type, with `passive: true` exactly for
    `touchstart` and `touchmove`** (event.attach.passive, event.spread.passive,
    sec-createdelegationroot): the target of each live root, and the global document. -/
theorem root_listens {D : Page U} (h : PReach D) {r : Nat} (hr : r ∈ D.doc.roots) {ty : String}
    (ht : ty ∈ D.doc.registered) :
    (⟨.root ty, some (isPassiveEventType ty)⟩ : PLis U) ∈ D.ls r ∧
      (⟨.root ty, some (isPassiveEventType ty)⟩ : PLis U) ∈ D.ls 0 := by
  have hi := preach_inv h
  have key : ∀ y, listening D.doc.roots y = true →
      (⟨.root ty, some (isPassiveEventType ty)⟩ : PLis U) ∈ D.ls y := by
    intro y hy
    have h1 := hi.doc.listens hy ht
    rw [← hi.sync y] at h1
    obtain ⟨⟨lis, p⟩, hl, e⟩ := List.mem_map.mp h1
    simp only at e; subst e
    have := hi.lis y _ hl
    simp only [LisOK] at this
    subst this; exact hl
  refine ⟨key r ?_, key 0 ?_⟩
  · simp [listening, hr]
  · cases hrs : D.doc.roots with
    | nil => rw [hrs] at hr; cases hr
    | cons a b => simp [listening]

end SvelteRender.Pkg12Events02
