/-
  Annex D.6 (SvelteRender), work package 12-events-03: the requirements, on the pages of elements that the
  executable runs (`estep`, `ES.run`), for every sequence of operations and every event.

  * `attribute_called` (event.attr.type, event.attr.capture, event.attach.delegated, event.attach.direct)
    and its cases `attribute_capture`, `pointer_capture`, `empty_type`, `custom_event`;
    `phases`: the capture phase precedes the target and bubble phases.
  * `special_called`: the same types and phases for `svelte:window`, `svelte:document` and `svelte:body`.
  * `key_called`, `key_sets_nothing`, `other_case`, `two_key` (event.spread.handler, event.spread.delegated,
    event.spread.other-case).
  * `event_sets_nothing`, `kind_page` (event.custom-element).
-/
import SvelteRender.Pkg12Events03Dispatch
import SvelteRender.Pkg12Events03Dom

namespace SvelteRender.Pkg12Events03

open SvelteRender.BindEvents (Lis Call CallKind)
open SvelteRender.Pkg12Events01 SvelteRender.Pkg12Events02
open SvelteRender.Unify.Spread (evKey otherOnKey)

variable {U : Type}

/-! ## Events -/

/-- An event that is dispatched: what the functions of user code do with it, the document element and the
    body (`top`), its type, its flags, and its target. -/
structure Ev (U : Type) where
  fx : Effects U
  top : List Nat
  type : String
  composed : Bool
  bubbles : Bool
  cancelable : Bool
  target : Nat

/-- What a call of a function of user code consists of: the attribute or key, the function, the this value,
    the arguments, how it is made, the node whose listener makes it, and whether in the capture phase. -/
abbrev Key (U : Type) := Src × U × JV × List JV × CallKind × Nat × Bool

variable [DecidableEq U] (S : ES U) (ev : Ev U)

/-- The dispatch of the event (`ES.run`). -/
def ES.fire : XSt U := S.run ev.fx ev.top ev.type ev.composed ev.bubbles ev.cancelable ev.target

/-- The calls of functions of user code that come from the attribute or key `s`, in order. -/
def ES.callsOf (s : Src) : List (Key U) := ((S.fire ev).calls.map UCall.key).filter fun k => k.1 == s

/-- The event path (DOM, dispatch). -/
def ES.path : List PEntry := Pkg12Events01.eventPath S.page.doc ev.composed ev.target

/-- The effect of a handler function on the dispatch. -/
def ES.eff : H U → Eff := effOf S.page.merged (S.fns ev.fx)

/-- The calls of handler functions of the dispatch, in order. -/
def ES.log : List (Call (H U)) :=
  (Pkg12Events01.dispatch (S.page.doc.env (S.eff ev) ev.type ev.composed ev.target) ev.bubbles {}).log

/-- The phase `capture` of the event includes the node `x`: it is on the event path, and for the target and
    bubble phases the event bubbles or `x` is a target. -/
def ES.Reaches (x : Nat) (capture : Bool) : Prop := ∃ j, (nodesOf (S.path ev))[j]? = some x ∧
  (capture = true ∨ j ∈ bubbleEntries (S.path ev) ev.bubbles)

/-- A handler that is called before the listener of `x` in that phase stopped propagation, or a delegated
    handler that a listener of `x` ran threw. -/
def ES.StoppedAt (x : Nat) (capture : Bool) : Prop := ∃ j, (nodesOf (S.path ev))[j]? = some x ∧
  Prevented (S.eff ev) (S.path ev) capture j (S.log ev)

/-- A handler that is called before the listener of the mount target `r` has run the delegated handler of `x`
    stopped propagation (`PreventedAt`). -/
def ES.StoppedUpTo (x r : Nat) : Prop := ∃ m, (nodesOf (S.path ev))[m]? = some r ∧
  PreventedAt (S.eff ev) (S.path ev) m (S.log ev) x

/-- Event delegation reaches the element `x`: a bubbling event on the element or below it, in the mount
    target `r` of a component other than the global document, and `x` is the target or not disabled
    (sec-dispatchdelegated). -/
def ES.Delegates (x r : Nat) : Prop := ev.bubbles = true ∧ ev.target < S.page.doc.size ∧
  x ∈ nodesOf (S.path ev) ∧ (r ≠ 0 ∧ InTarget S.page.doc x r) ∧
  ((S.page.doc.nd x).disabled = false ∨ ∀ j < (S.path ev).length, tgtAt (S.path ev) j = some x)

/-- Every call that comes from `s`, the event attribute or the key `n` of `x`, is a call of the function `v`
    for an event whose type is exactly the [[Type]] of EventAttributeTarget, with `x` on the event path. When
    the type is delegated and the name has no `capture` suffix, a listener of another node makes it by event
    delegation; otherwise a managed listener on `x` itself makes it, in the phase of the name. -/
def ES.OnlyCalls (s : Src) (x : Nat) (n : String) (v : Option U) : Prop := ∀ k ∈ S.callsOf ev s,
  ∃ u, v = some u ∧ ev.type = (eventAttributeTarget n).type ∧ x ∈ nodesOf (S.path ev) ∧
    (delegates n = true → ∃ b, b ≠ x ∧ k = (s, u, .node x, [.event], .delegated, b, false)) ∧
    (delegates n = false → S.Reaches ev x (eventAttributeTarget n).capture ∧
      k = (s, u, .node x, [.event], .managed, x, (eventAttributeTarget n).capture))

variable {S}

omit [DecidableEq U] in
theorem filterMap_filter_key {X : XEnv U} (s : Src) : ∀ log : List (Call (H U)),
    (log.filterMap (view X)).filter (fun k => k.1 == s) =
      (sel (fun h => h.src == s) log).filterMap (view X)
  | [] => rfl
  | c :: log => by
    have ih := filterMap_filter_key (X := X) s log
    have hv : ∀ k, view X c = some k → k.1 = c.h.src := by
      intro k hk; unfold view at hk; split at hk <;> cases hk; rfl
    unfold sel at ih ⊢
    cases h : view X c with
    | none =>
      rw [List.filterMap_cons_none h, ih]
      by_cases e : c.h.src = s
      · rw [List.filter_cons_of_pos (by simp [e]), List.filterMap_cons_none h]
      · rw [List.filter_cons_of_neg (by simp [e])]
    | some k =>
      rw [List.filterMap_cons_some h]
      by_cases e : c.h.src = s
      · rw [List.filter_cons_of_pos (by simp [hv k h, e]), List.filter_cons_of_pos (by simp [e]),
          List.filterMap_cons_some h, ih]
      · rw [List.filter_cons_of_neg (by simp [hv k h, e]), List.filter_cons_of_neg (by simp [e]), ih]

omit [DecidableEq U] in
theorem callsOf_eq (hD : PReach S.page) (s : Src) :
    S.callsOf ev s = (sel (fun h => h.src == s) (S.log ev)).filterMap
      (view (S.page.env (S.fns ev.fx) ev.top ev.type ev.composed ev.cancelable ev.target)) := by
  unfold ES.callsOf ES.fire ES.run
  rw [calls_eq hD, filterMap_filter_key]; rfl

/-! ## One attribute or key -/

/-- The function that a handler function calls, if any. -/
def HFn.calls (merged : Nat → String → Val U) (read : Nat → Val U) (f : HFn U) : Option U :=
  match callFn merged read f .undef [] with
  | .called u _ _ => some u
  | _ => none

omit [DecidableEq U] in
/-- **What one attribute or key does in every dispatch**, from what it attached (`Att`). -/
theorem att_calls (hD : PReach S.page) {x : Nat} {s : Src} {n : String} (hs : Of s x n)
    {g : Option (H U)} (ha : Att S.page x s n g) (v : Option U)
    (hv : (g.bind fun h => HFn.calls S.page.merged (S.fns ev.fx).read h.fn) = v) :
    S.OnlyCalls ev s x n v ∧
    (∀ u, v = some u → ev.type = (eventAttributeTarget n).type →
      (delegates n = false → S.Reaches ev x (eventAttributeTarget n).capture →
        S.callsOf ev s = [(s, u, .node x, [.event], .managed, x, (eventAttributeTarget n).capture)] ∨
          (S.callsOf ev s = [] ∧ S.StoppedAt ev x (eventAttributeTarget n).capture)) ∧
      (delegates n = true → ∀ r, S.Delegates ev x r →
        (∃ b, b ≠ x ∧ S.callsOf ev s = [(s, u, .node x, [.event], .delegated, b, false)]) ∨
          (S.callsOf ev s = [] ∧ S.StoppedUpTo ev x r))) := by
  unfold ES.OnlyCalls
  rw [callsOf_eq ev hD]
  have hview : ∀ c : Call (H U), ∀ u, HFn.calls S.page.merged (S.fns ev.fx).read c.h.fn = some u →
      view (S.page.env (S.fns ev.fx) ev.top ev.type ev.composed ev.cancelable ev.target) c =
        some (c.h.src, u, .node c.node, [.event], c.kind, c.at_, c.capture) := by
    intro c u hu
    unfold HFn.calls at hu
    unfold view
    show (match callFn S.page.merged (S.fns ev.fx).read c.h.fn .undef [] with
      | .called u _ _ => some (c.h.src, u, JV.node c.node, [JV.event], c.kind, c.at_, c.capture)
      | _ => none) = _
    split at hu
    · cases hu; rfl
    · cases hu
  constructor
  · intro k hk
    obtain ⟨c, hc, hvc⟩ := List.mem_filterMap.mp hk
    obtain ⟨hc1, hc2⟩ := List.mem_filter.mp hc
    obtain ⟨a1, a2, a3, a4, a5⟩ := log_site hD (S.eff ev) ev.type ev.composed ev.bubbles ev.target {} hs ha
      c hc1 (by simpa using hc2)
    have hc2' : c.h.src = s := by simpa using hc2
    have hu : ∃ u, HFn.calls S.page.merged (S.fns ev.fx).read c.h.fn = some u := by
      unfold view at hvc
      have hvc' : (match callFn S.page.merged (S.fns ev.fx).read c.h.fn .undef [] with
        | .called u _ _ => some (c.h.src, u, JV.node c.node, [JV.event], c.kind, c.at_, c.capture)
        | _ => none) = some k := hvc
      unfold HFn.calls
      split at hvc'
      · exact ⟨_, rfl⟩
      · cases hvc'
    obtain ⟨u, hu⟩ := hu
    rw [hview c u hu, hc2', a2] at hvc
    refine ⟨u, by rw [← hv, a1]; exact hu, by rw [a4], a3, fun hd => ?_, fun hd => ?_⟩
    · rcases a5 with ⟨_, b1, b2⟩ | ⟨b, _⟩
      · have hcap : c.capture = false := by
          unfold delegates at hd; rw [a4] at hd
          cases hcc : c.capture with
          | false => rfl
          | true => rw [hcc] at hd; cases hd
        rw [b1, hcap] at hvc
        exact ⟨c.at_, b2, (Option.some.inj hvc).symm⟩
      · rw [hd] at b; cases b
    · rcases a5 with ⟨b, _⟩ | ⟨_, b0, b3, j, b1, b2⟩
      · rw [hd] at b; cases b
      · rw [b0, b3] at hvc
        rw [a4]
        exact ⟨⟨j, b1, b2⟩, (Option.some.inj hvc).symm⟩
  · intro u hu hty
    cases g with
    | none => rw [hu] at hv; cases hv
    | some h =>
      rw [hu] at hv
      have hcall : HFn.calls S.page.merged (S.fns ev.fx).read h.fn = some u := hv
      have hsrc := ha.1 h rfl
      refine ⟨fun hd ⟨j, hj, hph⟩ => ?_, fun hd r ⟨h1, h2, h3, ⟨h4, h5⟩, h6⟩ => ?_⟩
      · rcases att_managed (S.eff ev) ev.type ev.composed ev.bubbles ev.target {} ha hd hD hs hty.symm hj hph
          with e | ⟨e, hp⟩
        · refine .inl ?_
          have e' : sel (fun h => h.src == s) (S.log ev) = _ := e
          rw [e', List.filterMap_cons_some (hview _ u hcall), hsrc]; rfl
        · refine .inr ⟨?_, j, hj, hp⟩
          have e' : sel (fun h => h.src == s) (S.log ev) = _ := e
          rw [e']; rfl
      · have hdel : (S.page.doc.env (S.eff ev) ev.type ev.composed ev.target).deleg x = some h := by
          have := ha.2; rw [ite_eq_left hd, ← hty] at this; exact this.1
        have hlog : S.log ev = (Pkg12Events01.dispatch
            (S.page.doc.env (S.eff ev) ev.type ev.composed ev.target) true {}).log := by
          unfold ES.log; rw [h1]
        rcases att_delegated (S.eff ev) ev.type ev.composed ev.target ha hd hD hs hty.symm h2 h3 h5 h4
          ⟨by rw [hdel]; rfl, h6⟩ with ⟨b, hb, e⟩ | ⟨e, hp⟩
        · refine .inl ⟨b, hb, ?_⟩
          rw [hlog, e, List.filterMap_cons_some (hview _ u hcall), hsrc]; rfl
        · obtain ⟨m, hm, hp⟩ := hp
          refine .inr ⟨by rw [hlog, e]; rfl, m, hm, by rw [hlog]; exact hp⟩

/-! ## Event attributes -/

/-- The function that a value is, if it is one. -/
def AV.fn? : AV U → Option U
  | .fn u => some u
  | _ => none

omit [DecidableEq U] in
theorem calls_value (m : Nat → String → Val U) (r : Nat → Val U) (v : AV U) :
    HFn.calls m r (.value v.toVal) = v.fn? := by
  cases v <;> rfl

omit [DecidableEq U] in
theorem calls_expr (m : Nat → String → Val U) (S : ES U) (A : Effects U) (e : HExpr U) :
    HFn.calls m (S.fns A).read (createHandlerFunction e) = (evalE S.vals e).fn? := by
  cases e with
  | func u => rfl
  | expr k =>
    have hr : (S.fns A).read k = (S.vals k).toVal := rfl
    unfold HFn.calls createHandlerFunction evalE callFn
    simp only [hr]
    cases S.vals k <;> rfl

omit [DecidableEq U] in
theorem AttrOK.att {D : Page U} {x : Nat} {n : String} {e : HExpr U} (h : AttrOK D x n e) :
    Att D x (.attr x n) n (some (attrH x n e)) := by
  refine ⟨fun g hg => (by cases hg; rfl), ?_⟩
  unfold AttrOK at h
  split
  · rename_i hd; rw [ite_eq_left hd] at h; exact h
  · rename_i hd; rw [ite_eq_right hd] at h; exact ⟨_, h⟩

/-- **An event attribute of an element without spread attributes** (event.attr.type, event.attr.capture,
    event.attach.delegated, event.attach.direct), whatever the name of the element: its handler is called
    only by an event whose type is exactly the [[Type]] of EventAttributeTarget, with its element on the
    event path, by event delegation if the type is delegated and the name has no `capture` suffix and
    otherwise by a managed listener on the element itself in the phase of the name (`OnlyCalls`); and such an
    event calls it exactly once. A handler called earlier may stop the event. -/
theorem attribute_called (h : EReach S) {x : Nat} {el : El U} (hx : S.els x = some el)
    (hm : el.decl.merges = false) {n : String} {e : HExpr U} (hn : (n, e) ∈ el.decl.events) :
    let T := eventAttributeTarget n
    let calls := S.callsOf ev (.attr x n)
    S.OnlyCalls ev (.attr x n) x n (evalE S.vals e).fn? ∧
    (∀ u, evalE S.vals e = .fn u → ev.type = T.type →
      (delegates n = false → S.Reaches ev x T.capture →
        calls = [(.attr x n, u, .node x, [.event], .managed, x, T.capture)] ∨
          (calls = [] ∧ S.StoppedAt ev x T.capture)) ∧
      (delegates n = true → ∀ r, S.Delegates ev x r →
        (∃ b, b ≠ x ∧ calls = [(.attr x n, u, .node x, [.event], .delegated, b, false)]) ∨
          (calls = [] ∧ S.StoppedUpTo ev x r))) := by
  have hi := ereach_inv h
  obtain ⟨h1, h2⟩ := att_calls ev hi.page (.inl rfl) (((hi.els x el hx).plain hm).2 _ hn).att _
    (calls_expr S.page.merged S ev.fx e)
  exact ⟨h1, fun u hu => h2 u (by rw [hu]; rfl)⟩

/-- **The phases** (event.attr.capture): in every dispatch, all calls of the capture phase, which are those
    of the listeners with `capture: true`, precede all calls of the target and bubble phases. -/
theorem phases (h : EReach S) : ∃ A B, (S.fire ev).calls = A ++ B ∧
    (∀ o ∈ A, o.capture = true) ∧ (∀ o ∈ B, o.capture = false) ∧
    A.map UCall.key = (afterCapture (S.page.doc.env (S.eff ev) ev.type ev.composed ev.target) {}).log.filterMap
      (view (S.page.env (S.fns ev.fx) ev.top ev.type ev.composed ev.cancelable ev.target)) := by
  have hi := ereach_inv h
  have hp := eventPath_ok (preach_inv hi.page).doc ev.composed ev.target
  let E := S.page.doc.env (S.eff ev) ev.type ev.composed ev.target
  let X := S.page.env (S.fns ev.fx) ev.top ev.type ev.composed ev.cancelable ev.target
  have he : (S.fire ev).calls.map UCall.key = (S.log ev).filterMap (view X) := calls_eq hi.page ..
  obtain ⟨cs, e2, p2⟩ := foldN_calls E hp false (bubbleEntries E.path ev.bubbles) (afterCapture E {})
  have hl : S.log ev = (afterCapture E {}).log ++ cs := e2
  rw [hl, List.filterMap_append] at he
  obtain ⟨A, B, a1, a2, a3⟩ := List.map_eq_append_iff.mp he
  have hv : ∀ (o : UCall U) (l : List (Call (H U))), o.key ∈ l.filterMap (view X) →
      ∃ c ∈ l, o.capture = c.capture := by
    intro o l ho
    obtain ⟨c, hc, hvc⟩ := List.mem_filterMap.mp ho
    refine ⟨c, hc, ?_⟩
    unfold view at hvc
    split at hvc
    · simp only [Option.some.injEq, UCall.key, Prod.mk.injEq] at hvc
      exact hvc.2.2.2.2.2.2.symm
    · cases hvc
  refine ⟨A, B, a1, fun o ho => ?_, fun o ho => ?_, a2⟩
  · obtain ⟨c, hc, e⟩ := hv o _ (by rw [← a2]; exact List.mem_map.mpr ⟨o, ho, rfl⟩)
    rw [e]; exact (afterCapture_calls E hp {} c hc).1
  · obtain ⟨c, hc, e⟩ := hv o _ (by rw [← a3]; exact List.mem_map.mpr ⟨o, ho, rfl⟩)
    rw [e]; exact (p2 c hc).2.1

/-- What the event attribute `n` of `x` does: it is called for the type `ty` in the phase `capture` only,
    and there once by a managed listener on `x`, unless the event was stopped before. -/
def ListensTo (S : ES U) (x : Nat) (n : String) (e : HExpr U) (ty : String) (capture : Bool) : Prop :=
  ∀ ev : Ev U, (∀ k ∈ S.callsOf ev (.attr x n), ev.type = ty ∧ S.Reaches ev x capture ∧
      ∃ u, evalE S.vals e = .fn u ∧ k = (.attr x n, u, .node x, [.event], .managed, x, capture)) ∧
    ∀ u, evalE S.vals e = .fn u → ev.type = ty → S.Reaches ev x capture →
      S.callsOf ev (.attr x n) = [(.attr x n, u, .node x, [.event], .managed, x, capture)] ∨
        (S.callsOf ev (.attr x n) = [] ∧ S.StoppedAt ev x capture)

theorem listensTo_of (h : EReach S) {x : Nat} {el : El U} (hx : S.els x = some el)
    (hm : el.decl.merges = false) {n : String} {e : HExpr U} (hn : (n, e) ∈ el.decl.events)
    {ty : String} {c : Bool} (ht : eventAttributeTarget n = ⟨ty, c⟩)
    (hd : c = true ∨ isDelegatedEventType ty = false) : ListensTo S x n e ty c := by
  intro ev
  have hd' : delegates n = false := by
    unfold delegates; rw [ht]; rcases hd with hd | hd <;> simp [hd]
  have := attribute_called ev h hx hm hn
  simp only [ht] at this
  refine ⟨fun k hk => ?_, fun u hu hty => (this.2 u hu hty).1 hd'⟩
  obtain ⟨u, h1, h2, _, _, h3⟩ := this.1 k hk
  rw [ht] at h2 h3
  obtain ⟨h4, h5⟩ := h3 hd'
  refine ⟨h2, h4, u, ?_, h5⟩
  cases hv : evalE S.vals e <;> rw [hv] at h1 <;> cases h1
  rfl

/-- **An attribute `on` + `t` listens to the type `t`, for every String `t`** that does not end with
    `capture` (event.attach.custom-event, event.attr.type): also a type that no host knows, such as
    `myevent` or `foo-bar`; nothing depends on the type but whether it is a delegated event type. -/
theorem custom_event (h : EReach S) {x : Nat} {el : El U} (hx : S.els x = some el)
    (hm : el.decl.merges = false) {t : String} {e : HExpr U} (hn : ("on" ++ t, e) ∈ el.decl.events)
    (hc : ¬ EndsCapture t) (hd : isDelegatedEventType t = false) : ListensTo S x ("on" ++ t) e t false :=
  listensTo_of h hx hm hn (target_plain t hc) (.inr hd)

/-- **A `capture` suffix** (event.attr.capture, event.attach.direct): the attribute `on` + `t` + `capture`
    listens to the type `t` in the capture phase, on the element itself, also when `t` is delegated. -/
theorem attribute_capture (h : EReach S) {x : Nat} {el : El U} (hx : S.els x = some el)
    (hm : el.decl.merges = false) {t : String} {e : HExpr U}
    (hn : ("on" ++ (t ++ "capture"), e) ∈ el.decl.events) (h1 : t ≠ "gotpointer") (h2 : t ≠ "lostpointer") :
    ListensTo S x ("on" ++ (t ++ "capture")) e t true :=
  listensTo_of h hx hm hn (target_capture t h1 h2) (.inl rfl)

/-- **The pointer capture events** (event.attr.pointer-capture). -/
theorem pointer_capture (h : EReach S) {x : Nat} {el : El U} (hx : S.els x = some el)
    (hm : el.decl.merges = false) {e : HExpr U} :
    (("ongotpointercapture", e) ∈ el.decl.events →
      ListensTo S x "ongotpointercapture" e "gotpointercapture" false) ∧
    (("onlostpointercapture", e) ∈ el.decl.events →
      ListensTo S x "onlostpointercapture" e "lostpointercapture" false) ∧
    (("ongotpointercapturecapture", e) ∈ el.decl.events →
      ListensTo S x "ongotpointercapturecapture" e "gotpointercapture" true) ∧
    (("onlostpointercapturecapture", e) ∈ el.decl.events →
      ListensTo S x "onlostpointercapturecapture" e "lostpointercapture" true) :=
  ⟨fun hn => listensTo_of h hx hm hn target_pointer.1 (.inr (by decide)),
    fun hn => listensTo_of h hx hm hn target_pointer.2.1 (.inr (by decide)),
    fun hn => listensTo_of h hx hm hn target_pointer.2.2.1 (.inl rfl),
    fun hn => listensTo_of h hx hm hn target_pointer.2.2.2 (.inl rfl)⟩

/-- **The attributes `on` and `oncapture`** listen to the type that is the empty String
    (event.attr.empty-type). -/
theorem empty_type (h : EReach S) {x : Nat} {el : El U} (hx : S.els x = some el)
    (hm : el.decl.merges = false) {e : HExpr U} :
    (("on", e) ∈ el.decl.events → ListensTo S x "on" e "" false) ∧
    (("oncapture", e) ∈ el.decl.events → ListensTo S x "oncapture" e "" true) :=
  ⟨fun hn => listensTo_of h hx hm hn target_empty.1 (.inr (by decide)),
    fun hn => listensTo_of h hx hm hn target_empty.2 (.inl rfl)⟩

/-! ## Event attributes of `svelte:window`, `svelte:document` and `svelte:body` -/

omit [DecidableEq U] in
/-- No operation removes the listener of an event attribute of a special element. -/
theorem special_keep {D : Page U} (hD : PReach D) (o : POp U) {y : Nat} {l : PLis U}
    (hl : l ∈ D.ls y) (h1 : isRootAny l.lis = false) (h2 : ∀ x k, isSpreadLis x k l.lis = false) :
    l ∈ (pstep D o).ls y := by
  have hi := preach_inv hD
  have hne : y ≠ D.doc.size := by
    rintro rfl
    have := hi.sync D.doc.size
    rw [hi.doc.fresh (Nat.le_refl _)] at this
    rw [List.map_eq_nil_iff.mp this] at hl; cases hl
  have hadd : ∀ (D : Page U), l ∈ D.ls y → ∀ (m : Bool) (z : Nat) (t : String) (c : Bool)
      (p : Option Bool) (g : H U), l ∈ (D.addListener m z t c p g).ls y := by
    intro D hl m z t c p g
    unfold Page.addListener
    split
    · simp only [updLs]; split
      · rename_i e; subst e; exact List.mem_append_left _ hl
      · exact hl
    · exact hl
  have hroots : ∀ (ts : List String) (ls : List (PLis U)), l ∈ ls → l ∈ ts.foldl addRootP ls := by
    intro ts
    induction ts with
    | nil => exact fun _ h => h
    | cons t ts ih =>
      refine fun ls h => ih _ ?_
      unfold addRootP; split
      · exact h
      · exact List.mem_append_left _ h
  have hlisten : ∀ (D : Page U), l ∈ D.ls y → ∀ roots ts, l ∈ listenLs roots D.ls ts y := by
    intro D hl roots ts; unfold listenLs; split
    · exact hroots _ _ hl
    · exact hl
  have hreg : ∀ (D : Page U), l ∈ D.ls y → ∀ t, l ∈ (D.register t).ls y := by
    intro D hl t; unfold Page.register; simp only; split
    · exact hl
    · exact hlisten D hl _ _
  have hdel : ∀ (D : Page U), l ∈ D.ls y → ∀ (z : Nat) (t : String) (g : Option (H U)),
      l ∈ (D.setDelegated z t g).ls y := by
    intro D hl z t g; unfold Page.setDelegated; split
    · exact hreg D hl t
    · exact hl
  cases o with
  | create => simp only [pstep, updLs, hne, ite_false]; exact hl
  | attachShadow a c =>
    simp only [pstep]; split
    · simp only [updLs, hne, ite_false]; exact hl
    · exact hl
  | insert => exact hl
  | remove => exact hl
  | disable => exact hl
  | register t => exact hreg D hl t
  | mount r =>
    simp only [pstep]; split
    · exact hlisten D hl _ _
    · exact hl
  | unmount r =>
    simp only [pstep]; split
    · simp only [unlistenLs]; split
      · exact hl
      · exact List.mem_filter.mpr ⟨hl, by simp [h1]⟩
    · exact hl
  | attr z n e =>
    simp only [pstep]
    unfold Page.attach; split
    · exact hl
    · simp only; split
      · exact hdel D hl _ _ _
      · exact hadd D hl _ _ _ _ _ _
  | special z n e =>
    simp only [pstep]
    unfold Page.attach; split
    · exact hl
    · simp only; split
      · exact hdel D hl _ _ _
      · exact hadd D hl _ _ _ _ _ _
  | spread z k v =>
    simp only [pstep]
    unfold Page.applySpread; split
    · exact hl
    · simp only
      split
      · exact hdel ⟨D.doc, D.ls, fun y' k' => if y' = z ∧ k' = k then v else D.merged y' k'⟩ hl _ _ _
      · split
        · split
          · exact hl
          · unfold Page.removeSpread; split
            · simp only [updLs]; split
              · rename_i e; subst e
                exact List.mem_filter.mpr ⟨hl, by simp [h2]⟩
              · exact hl
            · exact hl
        · split
          · exact hl
          · exact hadd ⟨D.doc, D.ls, fun y' k' => if y' = z ∧ k' = k then v else D.merged y' k'⟩ hl
              _ _ _ _ _ _
  | on z t c p u => exact hadd D hl _ _ _ _ _ _
  | listen z t c p u => exact hadd D hl _ _ _ _ _ _

/-- The operations on the page that an operation on a page of elements performs. -/
theorem estep_page (S : ES U) (o : EOp U) : ∃ os : List (POp U), (estep S o).page = os.foldl pstep S.page := by
  have ha : ∀ (x : Nat) (D : Page U) (evs : List (String × HExpr U)),
      attachAll x D evs = (evs.map fun p => POp.attr x p.1 p.2).foldl pstep D := by
    intro x D evs; unfold attachAll; rw [List.foldl_map]
  have hsp : ∀ (x : Nat) (D : Page U) (evs : List (String × AV U)),
      spreadAll x D evs = (evs.map fun p => POp.spread x p.1 p.2.toVal).foldl pstep D := by
    intro x D evs; unfold spreadAll; rw [List.foldl_map]
  cases o with
  | set n v => exact ⟨[], rfl⟩
  | other o =>
    simp only [estep]; split
    · exact ⟨[o], rfl⟩
    · exact ⟨[], rfl⟩
  | update x =>
    simp only [estep]; split
    · split
      · exact ⟨_, hsp ..⟩
      · exact ⟨[], rfl⟩
    · exact ⟨[], rfl⟩
  | element d =>
    simp only [estep, ES.element]; split
    · exact ⟨.create :: _, by rw [List.foldl_cons]; exact hsp ..⟩
    · split
      · exact ⟨.create :: _, by rw [List.foldl_cons]; exact ha ..⟩
      · exact ⟨[], rfl⟩

/-- **An event attribute of `svelte:window`, `svelte:document` or `svelte:body`** on the node `y`
    (event.attr.type, event.attr.capture, event.attr.pointer-capture, event.attr.empty-type), once it was
    attached and whatever happened later (`os`): its handler is called only by an event whose type is the
    [[Type]] of EventAttributeTarget, on the path of the event, in the phase of the name; and it is called
    by an event of that type whose phase includes the node, unless the event was stopped before. -/
theorem special_called {S1 : ES U} (h1 : EReach S1) {y : Nat} (hy : y < S1.page.doc.size) {n : String}
    (hn : startsWithOn n = true) (e : HExpr U) (os : List (EOp U)) (ev : Ev U) :
    let S := os.foldl estep (estep S1 (.other (.special y n e)))
    let T := eventAttributeTarget n
    (∀ o ∈ (S.fire ev).calls, o.src = .special y n → o.this = .node y ∧ ev.type = T.type ∧
      o.capture = T.capture ∧ y ∈ nodesOf (S.path ev)) ∧
    (∀ u, evalE S.vals e = .fn u → ev.type = T.type → S.Reaches ev y T.capture →
      (.special y n, u, .node y, [.event], .managed, y, T.capture) ∈ (S.fire ev).calls.map UCall.key ∨
        S.StoppedAt ev y T.capture) := by
  intro S T
  have hreach : ∀ os : List (EOp U), EReach (os.foldl estep (estep S1 (.other (.special y n e)))) := by
    intro os
    obtain ⟨os1, rfl⟩ := h1
    exact ⟨os1 ++ .other (.special y n e) :: os, by rw [List.foldl_append, List.foldl_cons]⟩
  let l : PLis U := ⟨.managed T.type T.capture ⟨.special y n, createHandlerFunction e⟩, passiveOption T.type⟩
  have hl : l ∈ S.page.ls y := by
    have hfold : ∀ (ps : List (POp U)) (D : Page U), PReach D → l ∈ D.ls y → l ∈ (ps.foldl pstep D).ls y := by
      intro ps
      induction ps with
      | nil => exact fun _ _ h => h
      | cons p ps ih =>
        exact fun D hD h => ih _ (reach_step hD p) (special_keep hD p h rfl (fun x k => rfl))
    have h0 : l ∈ (estep S1 (.other (.special y n e))).page.ls y := by
      simp only [estep, isOther, ite_true, pstep]
      unfold Page.attach
      simp only [hn, Bool.not_true, Bool.false_eq_true, ite_false, Bool.false_and]
      unfold Page.addListener
      rw [ite_eq_left hy]
      simp only [updLs, ite_true]
      exact List.mem_append_right _ (by simp [l, T])
    have hall : ∀ (os : List (EOp U)) (S0 : ES U), EReach S0 → l ∈ S0.page.ls y →
        l ∈ (os.foldl estep S0).page.ls y := by
      intro os
      induction os with
      | nil => exact fun _ _ h => h
      | cons o os ih =>
        intro S0 hS0 h
        refine ih _ ?_ ?_
        · obtain ⟨os0, rfl⟩ := hS0; exact ⟨os0 ++ [o], by simp⟩
        · obtain ⟨ps, hps⟩ := estep_page S0 o
          rw [hps]; exact hfold ps _ (ereach_inv hS0).page h
    exact hall os _ (hreach []) h0
  have hD := (ereach_inv (hreach os)).page
  have hi := preach_inv hD
  have hp := eventPath_ok hi.doc ev.composed ev.target
  constructor
  · intro o ho hsrc
    have hf := calls_from hD (S.fns ev.fx) ev.top ev.type ev.composed ev.bubbles ev.cancelable ev.target {} o ho
    obtain ⟨a1, a2, _, a4, _⟩ := (call_site hi hf).2.1 y n hsrc
    exact ⟨a1, by simp only [T, a2], by simp only [T, a2], a4 ▸ hf.1⟩
  · intro u hu hty ⟨j, hj, hph⟩
    have hm : Lis.managed ev.type T.capture ⟨.special y n, createHandlerFunction e⟩ ∈
        (S.page.doc.nd y).listeners := by
      rw [← hi.sync y, hty]; exact List.mem_map.mpr ⟨l, hl, rfl⟩
    rcases managed_or_prevented (S.page.doc.env (S.eff ev) ev.type ev.composed ev.target) hp ev.bubbles {}
      hj hm hph with hc | hc
    · refine .inl ?_
      have he : (S.fire ev).calls.map UCall.key = _ :=
        calls_eq hD (S.fns ev.fx) ev.top ev.type ev.composed ev.bubbles ev.cancelable ev.target {}
      rw [he]
      refine List.mem_filterMap.mpr ⟨_, hc, ?_⟩
      have hcall := calls_expr S.page.merged S ev.fx e
      rw [hu] at hcall
      unfold HFn.calls at hcall
      unfold view
      show (match callFn S.page.merged (S.fns ev.fx).read (createHandlerFunction e) .undef [] with
        | .called u _ _ => _
        | _ => none) = _
      split at hcall
      · cases hcall; rfl
      · cases hcall
    · exact .inr ⟨j, hj, hc⟩

/-! ## Spread event handlers -/

/-- The handler that a key with the value `v` attaches, if any (sec-applyspreadeventhandler). -/
def keyH (x : Nat) (k : String) (v : Val U) : Option (H U) :=
  if v.isNullish then none
  else some ⟨.spread x k, if delegates k then .value v else .current x k⟩

omit [DecidableEq U] in
theorem KeyOK.att {D : Page U} {x : Nat} {k : String} {v : Val U} (h : KeyOK D x k v) :
    Att D x (.spread x k) k (keyH x k v) := by
  refine ⟨fun g hg => ?_, ?_⟩
  · unfold keyH at hg; split at hg <;> cases hg; rfl
  · unfold KeyOK at h
    unfold keyH
    split
    · rename_i hd; rw [ite_eq_left hd] at h; simpa [hd] using h
    · rename_i hd; rw [ite_eq_right hd] at h
      refine ⟨none, ?_⟩
      rw [h]
      cases v.isNullish <;> simp [keyLis]

/-- **A spread event handler** (event.spread.handler, event.spread.delegated), whatever the name of the
    element: the value of a key that starts with `on`, in the merged object of the last update, is called
    only by an event whose type is exactly the [[Type]] of EventAttributeTarget, with its element on the
    event path, by event delegation if the type is delegated and the key has no `capture` suffix and
    otherwise by a managed listener on the element itself in the phase of the key (`OnlyCalls`); and such an
    event calls it exactly once. A handler called earlier may stop the event. -/
theorem key_called (h : EReach S) {x : Nat} {el : El U} (hx : S.els x = some el)
    (hm : el.decl.merges = true) {k : String} (hk : startsWithOn k = true) :
    let T := eventAttributeTarget k
    let calls := S.callsOf ev (.spread x k)
    S.OnlyCalls ev (.spread x k) x k (cur el.prev k).fn? ∧
    (∀ u, cur el.prev k = .fn u → ev.type = T.type →
      (delegates k = false → S.Reaches ev x T.capture →
        calls = [(.spread x k, u, .node x, [.event], .managed, x, T.capture)] ∨
          (calls = [] ∧ S.StoppedAt ev x T.capture)) ∧
      (delegates k = true → ∀ r, S.Delegates ev x r →
        (∃ b, b ≠ x ∧ calls = [(.spread x k, u, .node x, [.event], .delegated, b, false)]) ∨
          (calls = [] ∧ S.StoppedUpTo ev x r))) := by
  have hi := ereach_inv h
  obtain ⟨hks, hc⟩ := (hi.els x el hx).spread hm
  have ha := (hks.1 k hk).att
  obtain ⟨h1, h2⟩ := att_calls ev hi.page (.inr rfl) ha (cur el.prev k).fn? (by
    rw [hc k hk]
    unfold keyH
    have hmk : HFn.calls S.page.merged (S.fns ev.fx).read (.current x k) = (cur el.prev k).fn? := by
      have := calls_value S.page.merged (S.fns ev.fx).read (cur el.prev k)
      rw [← hc k hk] at this
      exact this
    cases hn : (cur el.prev k).toVal.isNullish with
    | true =>
      cases hv : cur el.prev k <;> rw [hv] at hn <;> first | rfl | cases hn
    | false =>
      simp only [Bool.false_eq_true, ite_false, Option.bind_some]
      split
      · exact calls_value ..
      · exact hmk)
  exact ⟨h1, fun u hu => h2 u (by rw [hu]; rfl)⟩

open SvelteRender.BindEventsExt.Markup (Obj merge withRemoved oget ohas lastOf merge_last) in
/-- **The value of a key in the merged object** after an update (sec-applyspreadattributes steps 2 to 4,
    event.spread.handler): that of the last property or attribute of that name, and null or undefined when
    there is none. -/
theorem key_value (prev : Obj (AV U)) (items : List (String × AV U)) {k : String}
    (hk : startsWithOn k = true) :
    (∀ v, lastOf items k = some v → cur (nextObj prev items) k = v) ∧
    (lastOf items k = none → (cur (nextObj prev items) k).nullish = true) := by
  rw [← evKey_iff] at hk
  have h1 := ne_of_evKey hk "class" (a := 'c') (b := 'l') (r := ['a', 's', 's']) rfl (by decide)
  have h2 : oget (nextObj prev items) k = if ohas (merge items) k then lastOf items k
      else if ohas prev k && !k.startsWith "$$" then some .null else none := by
    unfold nextObj
    rw [Unify.Spread.oget_step4 _ _ _ h1, Unify.Spread.oget_withRemoved, merge_last]
  have h3 : ohas (merge items) k = (lastOf items k).isSome := by
    rw [← merge_last]
    cases ho : ohas (merge items) k with
    | true =>
      have := Unify.Spread.oget_ne_none_of_has _ _ ho
      cases hg : oget (merge items) k with
      | none => exact absurd hg this
      | some => rfl
    | false => rw [Unify.Spread.oget_none_of_not_has _ _ ho]; rfl
  refine ⟨fun v hv => ?_, fun hv => ?_⟩
  · unfold cur; rw [h2, h3, hv]; rfl
  · unfold cur; rw [h2, h3, hv]
    simp only [Option.isSome_none, Bool.false_eq_true, ite_false]
    split <;> rfl

/-- The merged object of an element after an update. -/
theorem prev_update {x : Nat} {el : El U} (hx : S.els x = some el) (hm : el.decl.merges = true) :
    ∃ el', (estep S (.update x)).els x = some el' ∧ el'.decl = el.decl ∧
      el'.prev = nextObj el.prev (evalItems S.vals el.decl.items) := by
  let r := Dom.applySpread el.decl.kind { el.dom with trace := [] } el.prev (evalItems S.vals el.decl.items)
  refine ⟨⟨el.decl, { r.1 with trace := el.dom.trace ++ r.1.trace },
    nextObj el.prev (evalItems S.vals el.decl.items)⟩, ?_, rfl, rfl⟩
  simp only [estep, hx, hm, ite_true, ES.spread, ES.put]; rfl

/-- The merged object of a new element with a spread attribute, or of a new `svelte:element`. -/
theorem prev_create (S : ES U) (d : Decl U) (hm : d.merges = true) :
    ∃ el', (estep S (.element d)).els S.page.doc.size = some el' ∧ el'.decl = d ∧
      el'.prev = nextObj [] (evalItems S.vals d.items) := by
  let r := Dom.applySpread d.kind ({} : Dom U) [] (evalItems S.vals d.items)
  refine ⟨⟨d, { r.1 with trace := r.1.trace }, nextObj [] (evalItems S.vals d.items)⟩, ?_, rfl, rfl⟩
  simp only [estep, ES.element, hm, ite_true, ES.spread, ES.put]; rfl

/-- **A key that starts with `on` is not set as an attribute or property** (event.spread.handler), nor is a
    longer key that starts with `On`, `ON` or `oN` (event.spread.other-case), on any element: each operation
    for a key that starts with `on` is its event handler, there is none for the others, and each content
    attribute and each property was set for a key that is neither. -/
theorem key_sets_nothing (h : EReach S) {x : Nat} {el : El U} (hx : S.els x = some el)
    (hm : el.decl.merges = true) :
    (∀ o ∈ el.dom.trace, startsWithOn o.key = true → ∃ v, o.act = .event v) ∧
    (∀ o ∈ el.dom.trace, otherOnKey o.key = false) ∧
    (∀ m v, el.dom.attrs m = some v → ∃ k, m = el.decl.kind.lc (el.decl.kind.norm k) ∧
      startsWithOn k = false ∧ otherOnKey k = false) ∧
    (∀ m v, el.dom.props m = some v → ∃ o ∈ el.dom.trace, o.act = .setProp m v ∧
      startsWithOn o.key = false ∧ otherOnKey o.key = false) := by
  have hd := ereach_dom h x el hx
  have hops := hd.ops hm
  have hoff : ∀ o ∈ el.dom.trace, (∀ v, o.act ≠ .event v) → startsWithOn o.key = false := by
    intro o ho hne
    cases hk : startsWithOn o.key with
    | false => rfl
    | true =>
      obtain ⟨v, hv⟩ := (hops o ho).ev.mp (by rw [evKey_iff]; exact hk)
      exact absurd hv (hne v)
  refine ⟨fun o ho hk => (hops o ho).ev.mp (by rw [evKey_iff]; exact hk), fun o ho => (hops o ho).other,
    fun m v hv => ?_, fun m v hv => ?_⟩
  · obtain ⟨o, ho, n, ha, hn⟩ := (hd.set hm).1 m v hv
    exact ⟨o.key, by rw [← hn, (hops o ho).set n v ha], hoff o ho (fun w e => by rw [ha] at e; cases e),
      (hops o ho).other⟩
  · obtain ⟨o, ho, ha⟩ := (hd.set hm).2 m v hv
    exact ⟨o, ho, ha, hoff o ho (fun w e => by rw [ha] at e; cases e), (hops o ho).other⟩

/-- **A key that does not start with exactly `on` is not an event handler** (event.spread.other-case), such
    as `OnClick`, `ONCLICK`, `oNclick`, `On`, `ON` or `oN`: no event calls its value. -/
theorem other_case (h : EReach S) {x : Nat} {el : El U} (hx : S.els x = some el)
    (hm : el.decl.merges = true) {k : String} (hk : startsWithOn k = false) :
    S.callsOf ev (.spread x k) = [] := by
  have hD := (ereach_inv h).page
  have hi := preach_inv hD
  obtain ⟨h1, h2⟩ := (((ereach_inv h).els x el hx).spread hm).1.2 k hk
  rw [callsOf_eq ev hD]
  have : sel (fun h => h.src == .spread x k) (S.log ev) = [] := by
    refine sel_none fun c hc => ?_
    rw [beq_eq_false_iff_ne]
    intro hcs
    rcases dispatch_own _ (eventPath_ok hi.doc ev.composed ev.target) ev.bubbles {} c hc with
      ⟨_, _, h3, _⟩ | ho
    · have h3' : (S.page.doc.nd c.node).dels.lookup ev.type = some c.h := h3
      obtain ⟨rfl, _⟩ := of_del (hi.del c.node (ev.type, c.h) (mem_of_lookup h3')) (n := k) (x := x) (.inr hcs)
      exact h2 _ _ h3' hcs
    · have key : ∀ (js : List Nat) (cap : Bool),
          c ∈ own (S.page.doc.env (S.eff ev) ev.type ev.composed ev.target) js cap → False := by
        intro js cap hc
        unfold own at hc
        obtain ⟨j, _, hc⟩ := List.mem_flatMap.mp hc
        split at hc
        · rename_i b hb
          obtain ⟨l, hl, hc⟩ := List.mem_flatMap.mp hc
          have hl' : l ∈ (S.page.doc.nd b).listeners := hl
          rw [← hi.sync b] at hl'
          obtain ⟨pl, hpl, rfl⟩ := List.mem_map.mp hl'
          have hlo := hi.lis b pl hpl
          cases e : pl.lis with
          | root t => rw [e] at hc; cases hc
          | native t' c' g' =>
            rw [e] at hc
            simp only [ownCall] at hc
            split at hc
            · simp only [List.mem_singleton] at hc; subst hc
              unfold LisOK at hlo; rw [e] at hlo
              have := hcs.symm.trans hlo
              cases this
            · cases hc
          | managed t' c' g' =>
            rw [e] at hc
            simp only [ownCall] at hc
            split at hc
            · simp only [List.mem_singleton] at hc; subst hc
              obtain ⟨rfl, _⟩ := of_lis hlo e (n := k) (x := x) (.inr hcs)
              have hm : pl ∈ slot S.page x (.spread x k) :=
                List.mem_filter.mpr ⟨hpl, by
                  have : g'.src = .spread x k := hcs
                  simp [isFrom, e, this]⟩
              rw [h1] at hm; cases hm
            · cases hc
        · cases hc
      rcases List.mem_append.mp ho with ho | ho <;> exact key _ _ ho
  rw [this]; rfl

/-- **The keys `On`, `ON` and `oN` are set as attributes** (event.spread.other-case): after any updates the
    content attribute of the name (`on` on an HTML element) is absent when the value of the key is undefined
    or null, and otherwise the value of the key, unless it is a function; provided that the element has no
    property setter of that name, and that no other of these three keys was applied to it (they are one
    attribute of an HTML element). -/
theorem two_key (h : EReach S) {x : Nat} {el : El U} (hx : S.els x = some el)
    (hm : el.decl.merges = true) {k : String} (hk : twoKey k)
    (hs : el.decl.kind.setters.contains (el.decl.kind.norm k) = false)
    (ho : ∀ o ∈ el.dom.trace, twoKey o.key → o.key = k) :
    (∀ ev : Ev U, S.callsOf ev (.spread x k) = []) ∧
    ((cur el.prev k).nullish = true → el.dom.attrs (el.decl.kind.lc k) = none) ∧
    ((cur el.prev k).nullish = false → (∀ u, cur el.prev k ≠ .fn u) →
      el.dom.attrs (el.decl.kind.lc k) = some (cur el.prev k)) :=
  ⟨fun ev => other_case ev h hx hm (by rcases hk with rfl | rfl | rfl <;> decide),
    (ereach_dom h x el hx).two hm k hk hs fun o hm' hne ht =>
      hne (ho o hm' (touches_two ((ereach_dom h x el hx).ops hm o hm') hk ht))⟩

/-! ## Custom elements -/

/-- **An event attribute sets nothing on its element** (event.custom-element), whatever the element is and
    whatever property setters it has, also one with the name of the event attribute, when it is created and at
    every update: what is set on it are the operations of its attributes that are not event attributes, so
    nothing when it has no other. -/
theorem event_sets_nothing (h : EReach S) {x : Nat} {el : El U} (hx : S.els x = some el)
    (hm : el.decl.merges = false) :
    (∃ vals updates, el.dom =
      plainDom el.decl.kind (el.decl.items.filter fun i => i.event.isNone) vals updates) ∧
    ((∀ i ∈ el.decl.items, i.event.isSome = true) →
      (∀ m, el.dom.attrs m = none) ∧ (∀ m, el.dom.props m = none) ∧ el.dom.trace = []) := by
  obtain ⟨vals, vs, hv⟩ := (ereach_dom h x el hx).plain hm
  refine ⟨⟨vals, vs, hv⟩, fun hall => ?_⟩
  have : (el.decl.items.filter fun i => i.event.isNone) = [] := by
    rw [List.filter_eq_nil_iff]
    intro i hi
    have := hall i hi
    cases h : i.event with
    | none => rw [h] at this; cases this
    | some => simp
  rw [this, plainDom_nil] at hv
  rw [hv]
  exact ⟨fun _ => rfl, fun _ => rfl, rfl⟩

/-- **An event attribute of a custom element is handled like that of any other regular element**
    (event.custom-element): creating an element without spread attributes changes the listeners and the
    delegated handlers of the page in the same way whatever the name, the namespace and the property setters
    of the element are. With `attribute_called`, which holds for every element, it adds a listener or a
    delegated handler. -/
theorem kind_page (S : ES U) (d : Decl U) (K : Kind) (hm : d.merges = false) :
    (estep S (.element { d with kind := K })).page = (estep S (.element d)).page := by
  have hm' : ({ d with kind := K } : Decl U).merges = false := hm
  have he : ({ d with kind := K } : Decl U).events = d.events := rfl
  simp only [estep, ES.element, hm, hm', he, Bool.false_eq_true, ite_false]
  split <;> rfl

end SvelteRender.Pkg12Events03
