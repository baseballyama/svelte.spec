/-
  Annex D.6 (SvelteRender), events on components: props spread onto an element and forwarded as
  event handlers (chapter 12: sec-event-spread, sec-applyspreadeventhandler,
  sec-applyspreadattributes; chapter 15: rest props).

  `comp_unused_prop_no_listener` (`SvelteRender/Rows1112CompScope.lean`) shows that a function
  passed to a component only through props that it does not use is the listener of no element. The
  other half of event.component.no-listener and event.component.forward is the case in which the
  component spreads its props, or its rest props, onto an element. The core language has no spread
  attributes on regular elements; here the spread is modelled directly on ApplySpreadAttributes of
  `SvelteRender/UnifySpread.lean` (steps 1 to 7 of sec-applyspreadattributes, over any sequence of
  applications, `runs`), with the operations of step 6.e (`.event v`, ApplySpreadEventHandler)
  recorded in the trace of the element:

  * `restOf`: the rest props of a component, the props whose names it does not declare
    (props.rest.contents);
  * `handlerOf`: the value that the last ApplySpreadEventHandler of the key `k` gave to the element
    (SetDelegatedHandler for a delegated type, the current value of the key for a managed listener);
  * `spread_handler_reach` (event.spread.handler, event.spread.update, event.spread.precedence): an
    invariant of the reachable states of the element: after any sequence of applications, the
    handler of an event key is the value of the key in the last merged object, or undefined when the
    key is in no merged object; a key that disappeared is null (step 3);
  * `forward_handler` (event.component.forward): when a component spreads its rest props, between
    attributes `before` and `after`, onto an element, and the last props object of the parent has
    the key `k` (starting with `on`) with a function `f`, the component does not declare `k`, and
    no attribute after the spread is named `k`, the handler of `k` on the element is `f`;
  * `spreadNode`: the element on the dispatch model of `SvelteRender/BindEventsDispatch.lean`, from
    the trace of the spread: the calls of ApplySpreadEventHandler for the key (steps 2 to 7 of
    sec-applyspreadeventhandler, `hrun`) give its delegated handler (SetDelegatedHandler) for a
    delegated type without `capture`, or its managed listener otherwise, which calls the current
    value of the key;
  * `spread_dispatch` (event.spread.handler, event.spread.delegated, event.spread.update): for a
    bubbling event of the type of the key whose target is that element, without
    `stopPropagation()`, every call on the element other than a native listener's is of the current
    value of the key, which is not nullish (a previous value is no longer called, and none is called
    while the key is nullish or absent), and that value is called, by the delegation of the
    boundary that reaches the element or by the managed listener (`log_src`: every call of the log
    has its handler on its node);
  * `forward_called` (event.component.forward): the two together: the forwarded `f` is called, and
    it is the only handler of the type called on the element apart from native listeners.

  The rest props are `restOf`, a filter of the parent's props; the component model of
  `SvelteRender/Rows1112Comp.lean` has no rest props, so `forward_called` is not stated on it.

  See spec/93-annex-d-formal/06-render.md, sec-annex-d-render-rows-1112-all-forward.
-/
import SvelteRender.UnifySpread
import SvelteRender.Rows1112AllLog

namespace SvelteRender.Rows1112All

open SvelteRender.BindEventsExt.Markup SvelteRender.Unify.Spread
open SvelteRender.BindEvents SvelteRender.BindEventsExt

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

variable {V : Type}

/-! ## The handler of an event key -/

/-- The value given by an operation of step 6.e (ApplySpreadEventHandler,
    sec-applyspreadeventhandler) for the key `k`. -/
def evOf (k : String) (o : Op V) : Option V :=
  if o.key = k then (match o.act with | .event v => some v | _ => none) else none

/-- The value of the last ApplySpreadEventHandler of the key `k` on the element: its delegated
    handler (SetDelegatedHandler) for a delegated type without `capture`, the value that its managed
    listener calls otherwise (step 5 of sec-applyspreadeventhandler). -/
def handlerOf (s : ElS V) (k : String) : Option V := (s.trace.filterMap (evOf k)).getLast?

/-- An event key of a spread (sec-event-spread, event.spread.handler): it starts with exactly `on`,
    so it is none of the keys that step 6 treats before step 6.e. -/
structure EvKey (k : String) : Prop where
  on : evKey k = true
  notClass : k ≠ "class"
  notStyle : k ≠ "style"
  notValue : k ≠ "value"
  notType : k ≠ "type"
  notDollar : k.startsWith "$$" = false

theorem handlerOf_performAll (s : ElS V) (os : List (Op V)) (k : String)
    (h : ∀ o ∈ os, evOf k o = none) : handlerOf (performAll s os) k = handlerOf s k := by
  unfold handlerOf
  rw [performAll_trace, List.filterMap_append]
  rw [List.filterMap_eq_nil_iff.mpr (fun o ho => h o ho), List.append_nil]

theorem evOf_other (k k' : String) (a : Act V) (h : k' ≠ k) : evOf k (⟨k', a⟩ : Op V) = none := by
  simp [evOf, h]

theorem step6_ev (O : SO V) (E : EK) (s : ElS V) (prev : Obj V) (k : String) (v : V)
    (hk : EvKey k) :
    step6 O E s prev k v =
      if O.sameValue v ((oget prev k).getD O.undef) && !(O.isUndef v && (s.attrs k).isSome) then []
      else [.event v] := by
  unfold step6
  have e1 : (k == "class" || k == "style") = false := by simp [hk.notClass, hk.notStyle]
  have e2 : (E.option && k == "value" && O.nullish v) = false := by simp [hk.notValue]
  simp only [e1, e2, hk.notDollar, hk.on, Bool.false_eq_true, ↓reduceIte]

/-- The handler of `k` after the step for one entry (steps 6.c then 6.e of
    sec-applyspreadattributes). -/
def fH (O : SO V) (prev : Obj V) (k : String) (a : Option V) (attr : Option V) (v : V) : Option V :=
  if O.sameValue v ((oget prev k).getD O.undef) && !(O.isUndef v && attr.isSome) then a else some v

theorem doKey_ev (O : SO V) (E : EK) (prev : Obj V) (t : ElS V) (k : String) (v : V)
    (hk : EvKey k) :
    handlerOf (doKey O E prev t (k, v)) k = fH O prev k (handlerOf t k) (t.attrs k) v ∧
      (doKey O E prev t (k, v)).attrs k = t.attrs k := by
  unfold doKey fH
  simp only
  rw [step6_ev O E t prev k v hk]
  split
  · simp [performAll]
  · constructor
    · unfold handlerOf
      rw [performAll_trace, List.filterMap_append]
      simp [evOf]
    · apply performAll_attrs
      intro o ho
      simp only [List.map_cons, List.map_nil, List.mem_singleton] at ho
      subst ho; rfl

theorem doKey_other (O : SO V) (E : EK) (prev : Obj V) (t : ElS V) (k : String) (p : String × V)
    (h1 : p.1 ≠ k) (h2 : E.norm p.1 ≠ k) :
    handlerOf (doKey O E prev t p) k = handlerOf t k ∧ (doKey O E prev t p).attrs k = t.attrs k := by
  unfold doKey
  constructor
  · apply handlerOf_performAll
    intro o ho
    obtain ⟨a, _, rfl⟩ := List.mem_map.mp ho
    exact evOf_other k p.1 a h1
  · apply performAll_attrs
    intro o ho
    obtain ⟨a, ha, rfl⟩ := List.mem_map.mp ho
    exact step6_touch O E t prev p.1 p.2 k (Ne.symm h1) (Ne.symm h2) a ha

theorem fold_ev (O : SO V) (E : EK) (prev : Obj V) (k : String) (hk : EvKey k) :
    ∀ (es : List (String × V)) (t : ElS V), Keyed es →
      (∀ p ∈ es, p.1 ≠ k → E.norm p.1 ≠ k) →
      (es.foldl (doKey O E prev) t).attrs k = t.attrs k ∧
      handlerOf (es.foldl (doKey O E prev) t) k =
        match es.find? (fun p => p.1 == k) with
        | none => handlerOf t k
        | some p => fH O prev k (handlerOf t k) (t.attrs k) p.2 := by
  intro es
  induction es with
  | nil => intro t _ _; exact ⟨rfl, rfl⟩
  | cons p es ih =>
    intro t hkd hother
    have hother' : ∀ q ∈ es, q.1 ≠ k → E.norm q.1 ≠ k :=
      fun q hq => hother q (List.mem_cons_of_mem _ hq)
    simp only [Keyed, List.map_cons, List.nodup_cons] at hkd
    simp only [List.foldl_cons, List.find?_cons]
    by_cases hpk : p.1 = k
    · have hb : (p.1 == k) = true := by simp [hpk]
      simp only [hb]
      obtain ⟨ia, ih2⟩ := ih (doKey O E prev t p) hkd.2 hother'
      have hnone : es.find? (fun p => p.1 == k) = none := by
        rw [List.find?_eq_none]
        intro q hq hqk
        simp only [beq_iff_eq] at hqk
        exact hkd.1 (List.mem_map.mpr ⟨q, hq, by rw [hqk, hpk]⟩)
      rw [hnone] at ih2
      obtain ⟨k0, v0⟩ := p
      simp only at hpk
      subst hpk
      obtain ⟨d1, d2⟩ := doKey_ev O E prev t k0 v0 hk
      exact ⟨ia.trans d2, ih2.trans d1⟩
    · have hb : (p.1 == k) = false := by simpa using hpk
      simp only [hb]
      obtain ⟨d1, d2⟩ := doKey_other O E prev t k p hpk (hother p (List.mem_cons_self ..) hpk)
      obtain ⟨ia, ih2⟩ := ih (doKey O E prev t p) hkd.2 hother'
      rw [d1, d2] at ih2
      exact ⟨ia.trans d2, ih2⟩

/-- The invariant of an event key `k`: the handler is the value of `k` in the merged object (or
    undefined when it has none), and the element has no content attribute `k`
    (event.spread.handler). -/
def HOK (O : SO V) (s : ElS V) (o : Obj V) (k : String) : Prop :=
  (handlerOf s k).getD O.undef = (oget o k).getD O.undef ∧ s.attrs k = none

theorem apply_HOK (O : SO V) (HL : Lawful O) (E : EK) (s : ElS V) (prev : Obj V)
    (items : List (String × V)) (k : String) (hk : EvKey k)
    (hother : ∀ k', ohas (step4 O (withRemoved O.null prev (merge items))) k' = true →
      k' ≠ k → E.norm k' ≠ k)
    (hinv : HOK O s prev k) : HOK O (apply O E s prev items).1 (apply O E s prev items).2 k := by
  have hkd := keyed_step4 O _ (keyed_withRemoved O.null prev _ (keyed_merge items))
  have hnx : oget (step4 O (withRemoved O.null prev (merge items))) k =
      oget (withRemoved O.null prev (merge items)) k := oget_step4 O _ k hk.notClass
  have hprev : oget prev k ≠ none → ohas (withRemoved O.null prev (merge items)) k = true := by
    intro hp
    cases hh : ohas (withRemoved O.null prev (merge items)) k
    · have := oget_none_of_not_has _ k hh
      rw [oget_withRemoved] at this
      have hp' : ohas prev k = true := by
        cases hq : ohas prev k
        · exact absurd (oget_none_of_not_has prev k hq) hp
        · rfl
      split at this
      · rename_i hm
        exact absurd (oget_ne_none_of_has _ k hm) (by rw [this]; simp)
      · simp [hp', hk.notDollar] at this
    · rfl
  generalize hnext : step4 O (withRemoved O.null prev (merge items)) = next at hkd hnx hother
  have hst : ohas next k = ohas (withRemoved O.null prev (merge items)) k := by
    rw [← hnext, ohas_step4]
  -- step 5 touches only the key `type`
  have h5 : handlerOf (SvelteRender.Unify.Spread.step5 O E s prev next).1 k = handlerOf s k ∧
      (SvelteRender.Unify.Spread.step5 O E s prev next).1.attrs k = s.attrs k := by
    unfold SvelteRender.Unify.Spread.step5
    dsimp only
    by_cases hc : (E.input && ohas next "type" && ohas next "value") = true
    · have hty : ohas next "type" = true := by
        simp only [Bool.and_eq_true] at hc; exact hc.1.2
      simp only [hc, ↓reduceIte]
      split
      · split
        · constructor
          · apply handlerOf_performAll
            intro o ho
            obtain ⟨a, _, rfl⟩ := List.mem_map.mp ho
            exact evOf_other k "type" a (Ne.symm hk.notType)
          · apply performAll_attrs
            intro o ho
            obtain ⟨a, ha, rfl⟩ := List.mem_map.mp ho
            exact stepKM_touch O E s "type" _ _ k hk.notType
              (Ne.symm (hother "type" hty (Ne.symm hk.notType))) a ha
        · exact ⟨rfl, rfl⟩
      · exact ⟨rfl, rfl⟩
    · simp only [Bool.not_eq_true] at hc
      simp [hc]
  unfold apply
  rw [hnext]
  dsimp only
  generalize hs5 : SvelteRender.Unify.Spread.step5 O E s prev next = r5 at h5
  obtain ⟨s5, skip⟩ := r5
  simp only at h5 ⊢
  have hent : ∀ (es : List (String × V)), Keyed es →
      (∀ p ∈ es, p.1 ≠ k → E.norm p.1 ≠ k) →
      es.find? (fun p => p.1 == k) = next.find? (fun p => p.1 == k) →
      HOK O (es.foldl (doKey O E prev) s5) next k := by
    intro es hes hoth hfind
    obtain ⟨ha, hh⟩ := fold_ev O E prev k hk es s5 hes hoth
    refine ⟨?_, by rw [ha, h5.2]; exact hinv.2⟩
    rw [hh, hfind]
    cases hf : next.find? (fun p => p.1 == k) with
    | none =>
      have hn : ohas next k = false := by
        cases hh2 : ohas next k
        · rfl
        · simp only [ohas, List.any_eq_true, beq_iff_eq] at hh2
          obtain ⟨q, hq, hqk⟩ := hh2
          rw [List.find?_eq_none] at hf
          exact absurd (by simp [hqk]) (hf q hq)
      have hpn : oget prev k = none := by
        cases hq : oget prev k with
        | none => rfl
        | some x =>
          have := hprev (by simp [hq])
          rw [← hst, hn] at this
          cases this
      rw [oget_none_of_not_has next k hn]
      simp only
      rw [h5.1, hinv.1, hpn]
    | some p =>
      obtain ⟨hp1, hp2⟩ := List.find?_eq_some_iff_append.mp hf
      simp only [beq_iff_eq] at hp1
      have hmem : p ∈ next := by
        obtain ⟨as, bs, he, _⟩ := hp2
        rw [he]; simp
      have hget : oget next k = some p.2 := by
        have := keyed_lookup next hkd p.1 p.2 (by simpa using hmem)
        rw [hp1] at this; exact this
      rw [hget, h5.1, h5.2, hinv.2]
      unfold fH
      simp only [Option.isSome_none, Bool.and_false, Bool.not_false, Bool.and_true, Option.getD_some]
      split
      · rename_i hsv
        rw [hinv.1]
        exact (HL.same_eq _ _ hsv).symm
      · rfl
  split
  · apply hent
    · simp only [Keyed]
      have := hkd
      unfold Keyed at this
      exact (List.Nodup.sublist (List.Sublist.map _ (List.filter_sublist)) this)
    · intro p hp h1
      exact hother p.1 (ohas_of_mem next p (List.mem_filter.mp hp).1) h1
    · rw [List.find?_filter]
      congr 1
      funext p
      by_cases hpk : p.1 = k
      · simp [hpk]; exact hk.notType
      · simp [hpk]
  · exact hent next hkd (fun p hp h1 => hother p.1 (ohas_of_mem next p hp) h1) rfl

/-- **The handler of a spread event key, on reachable states** (event.spread.handler,
    event.spread.update, event.spread.precedence, sec-applyspreadeventhandler): after any sequence
    of applications of ApplySpreadAttributes, for an event key `k` such that no other key of the
    sequence normalizes to `k`, the handler of `k` on the element is the value of `k` in the last
    merged object, undefined when no merged object has `k`, and null once it disappeared from the
    spread objects; the element has no content attribute `k`. -/
theorem spread_handler_reach (O : SO V) (HL : Lawful O) (E : EK) (k : String) (hk : EvKey k)
    (seq : List (List (String × V))) (hother : ∀ k' ∈ seqKeys seq, k' ≠ k → E.norm k' ≠ k) :
    HOK O (runs O E seq).1 (runs O E seq).2 k := by
  unfold runs
  suffices ∀ (sp : ElS V × Obj V), HOK O sp.1 sp.2 k →
      (∀ k', ohas sp.2 k' = true → k' ≠ k → E.norm k' ≠ k) →
      HOK O (seq.foldl (fun (sp : ElS V × Obj V) items => apply O E sp.1 sp.2 items) sp).1
        (seq.foldl (fun (sp : ElS V × Obj V) items => apply O E sp.1 sp.2 items) sp).2 k from
    this _ ⟨by simp [handlerOf, ElS.init, oget], rfl⟩ (by intro k' h; simp [ohas] at h)
  revert hother
  induction seq with
  | nil => intro _ sp h _; exact h
  | cons items seq ih =>
    intro hother sp h hk'
    rw [seqKeys_cons] at hother
    have hn : ∀ k', ohas (step4 O (withRemoved O.null sp.2 (merge items))) k' = true →
        k' ≠ k → E.norm k' ≠ k := by
      intro k' h'
      rcases ohas_next O sp.2 items k' h' with h1 | h1
      · exact hother k' (List.mem_append_left _ h1)
      · exact hk' k' h1
    refine ih (fun k' hk'' => hother k' (List.mem_append_right _ hk'')) _
      (apply_HOK O HL E sp.1 sp.2 items k hk hn h) ?_
    rw [apply_snd]
    exact hn

/-! ## Rest props spread onto an element -/

/-- The rest props of a component (props.rest.contents): the props of the parent whose names the
    component does not declare, in order. -/
def restOf (props : List (String × V)) (declared : List String) : List (String × V) :=
  props.filter (fun p => !declared.contains p.1)

theorem oget_merge_append (a b : List (String × V)) (k : String) (hb : ∀ p ∈ b, p.1 ≠ k) :
    oget (merge (a ++ b)) k = oget (merge a) k := by
  unfold merge
  rw [List.foldl_append]
  generalize a.foldl (fun o p => oset o p.1 p.2) [] = o
  induction b generalizing o with
  | nil => rfl
  | cons p b ih =>
    rw [List.foldl_cons, ih (fun q hq => hb q (List.mem_cons_of_mem _ hq)), oget_oset]
    have : (p.1 == k) = false := by simpa using hb p (List.mem_cons_self ..)
    rw [this]; rfl

theorem oget_merge_last (a : List (String × V)) (k : String) (v : V) :
    oget (merge (a ++ [(k, v)])) k = some v := by
  unfold merge
  rw [List.foldl_append]
  simp [oget_oset]

/-- **A component that spreads its rest props forwards an `on`-prefixed prop**
    (event.component.forward, event.spread.handler, event.spread.precedence, props.rest.contents):
    for any sequence of applications of the spread of `before ++ restOf props declared ++ after`
    (the parent's props over time), when in the last one the props end with the key `k`, an event
    key, with a value `f` that is not undefined, the component does not declare `k`, and no
    attribute of `after` is named `k`, the handler of `k` on the element is `f`. -/
theorem forward_handler (O : SO V) (HL : Lawful O) (E : EK) (k : String) (hk : EvKey k)
    (seq : List (List (String × V))) (before props after : List (String × V))
    (declared : List String) (f : V)
    (hother : ∀ k' ∈ seqKeys (seq ++ [before ++ restOf (props ++ [(k, f)]) declared ++ after]),
      k' ≠ k → E.norm k' ≠ k)
    (hd : declared.contains k = false) (ha : ∀ p ∈ after, p.1 ≠ k) (hf : O.nullish f = false) :
    handlerOf (runs O E (seq ++ [before ++ restOf (props ++ [(k, f)]) declared ++ after])).1 k =
      some f := by
  have h := (spread_handler_reach O HL E k hk _ hother).1
  have h2 : (runs O E (seq ++ [before ++ restOf (props ++ [(k, f)]) declared ++ after])).2 =
      step4 O (withRemoved O.null (runs O E seq).2
        (merge (before ++ restOf (props ++ [(k, f)]) declared ++ after))) := by
    unfold runs
    rw [List.foldl_append]
    simp only [List.foldl_cons, List.foldl_nil]
    exact apply_snd O E _ _ _
  rw [h2, oget_step4 O _ k hk.notClass, oget_withRemoved] at h
  have hr : restOf (props ++ [(k, f)]) declared = restOf props declared ++ [(k, f)] := by
    have hd' : k ∉ declared := by simpa using hd
    simp [restOf, List.filter_append, hd']
  have hm : oget (merge (before ++ restOf (props ++ [(k, f)]) declared ++ after)) k = some f := by
    rw [oget_merge_append _ _ k ha, hr, ← List.append_assoc, oget_merge_last]
  have hh : ohas (merge (before ++ restOf (props ++ [(k, f)]) declared ++ after)) k = true :=
    has_of_oget _ k f hm
  rw [ite_eq_left hh, hm] at h
  simp only [Option.getD_some] at h
  cases hx : handlerOf (runs O E (seq ++ [before ++ restOf (props ++ [(k, f)]) declared ++ after])).1 k with
  | none =>
    rw [hx] at h
    simp only [Option.getD_none] at h
    have := HL.undef_nullish
    rw [h] at this
    rw [hf] at this; cases this
  | some g => rw [hx] at h; simp only [Option.getD_some] at h; rw [h]

/-! ## The element that the spread gives, on the dispatch model -/

/-- What the calls of ApplySpreadEventHandler for one key (sec-applyspreadeventhandler) leave on
    the element: the value of the previous call (`previous` of the next call; undefined before the
    first), the delegated handler that SetDelegatedHandler recorded (step 2), and whether a managed
    listener of the key is added (steps 3 to 7). -/
structure HSt (V : Type) where
  prev : V
  dh : Option V
  lis : Bool

/-- One call ApplySpreadEventHandler(el, key, value, previous) (sec-applyspreadeventhandler) for a
    key whose type is delegated
    and has no `capture` suffix (`deleg`, step 2: SetDelegatedHandler, an undefined or null handler
    being absent) or not (step 3: with a previous value that is not nullish, the listener stays for
    a value that is not nullish and is removed otherwise; step 4: nothing for a nullish value;
    steps 5 to 7: a managed listener is added). -/
def hstep (O : SO V) (deleg : Bool) (st : HSt V) (v : V) : HSt V :=
  if deleg then { st with prev := v, dh := if O.nullish v then none else some v }
  else if O.nullish st.prev then { st with prev := v, lis := if O.nullish v then st.lis else true }
  else { st with prev := v, lis := if O.nullish v then false else st.lis }

/-- The calls of ApplySpreadEventHandler for one key (sec-applyspreadeventhandler), with the values
    `vs` in order. -/
def hrun (O : SO V) (deleg : Bool) (vs : List V) : HSt V := vs.foldl (hstep O deleg) ⟨O.undef, none, false⟩

/-- The invariant of `hstep` (sec-applyspreadeventhandler): the delegated handler is the previous value unless it is nullish,
    and a managed listener is present exactly when the previous value is not nullish. -/
def HInv (O : SO V) (deleg : Bool) (st : HSt V) : Prop :=
  (deleg = true → st.dh = if O.nullish st.prev then none else some st.prev) ∧
    (deleg = false → st.lis = !O.nullish st.prev)

theorem hrun_spec (O : SO V) (HL : Lawful O) (deleg : Bool) (vs : List V) :
    (hrun O deleg vs).prev = vs.getLast?.getD O.undef ∧ HInv O deleg (hrun O deleg vs) := by
  have key : ∀ (vs : List V) (st : HSt V), HInv O deleg st →
      (vs.foldl (hstep O deleg) st).prev = (vs.getLast?).getD st.prev ∧
        HInv O deleg (vs.foldl (hstep O deleg) st) := by
    intro vs
    induction vs with
    | nil => intro st h; exact ⟨rfl, h⟩
    | cons v vs ih =>
      intro st h
      have h1 : HInv O deleg (hstep O deleg st v) := by
        unfold hstep HInv
        cases deleg with
        | true => simp
        | false =>
          have hl := h.2 rfl
          by_cases hp : O.nullish st.prev = true
          · by_cases hv : O.nullish v = true
            · simp [hp, hv, hl]
            · simp [hp, hv]
          · by_cases hv : O.nullish v = true
            · simp [hp, hv]
            · simp [hp, hv, hl]
      obtain ⟨ihp, ihi⟩ := ih (hstep O deleg st v) h1
      refine ⟨?_, ihi⟩
      rw [List.foldl_cons, ihp]
      cases vs with
      | nil => unfold hstep; split <;> (try split) <;> rfl
      | cons w ws =>
        simp only [List.getLast?_cons_cons]
        cases h : (w :: ws).getLast? with
        | none => simp at h
        | some x => rfl
  have h0 : HInv O deleg (⟨O.undef, none, false⟩ : HSt V) := by
    refine ⟨fun _ => by simp [HL.undef_nullish], fun _ => by simp [HL.undef_nullish]⟩
  exact key vs _ h0

/-- **The element on the dispatch model** (sec-applyspreadeventhandler, sec-setdelegatedhandler,
    sec-addmanagedlistener): the node `base` with what the calls of ApplySpreadEventHandler for the
    key `k` recorded in the trace of `s` left on it, for the event type `t` and the `capture` flag
    `cap` that EventAttributeTarget(k) gives (`isDel` is IsDelegatedEventType): the delegated
    handler of `t` (step 2), or the managed listener of `t`, added after the other listeners of
    `base`, which calls the current value of the key (step 5: `handlerOf`, the value of the key in
    the merged object by `spread_handler_reach`). -/
def spreadNode (O : SO V) (isDel : String → Bool) (t : String) (cap : Bool) (s : ElS V) (k : String)
    (base : DNode V) : DNode V :=
  let st := hrun O (!cap && isDel t) (s.trace.filterMap (evOf k))
  if !cap && isDel t then
    { base with dels := match st.dh with | some h => (t, h) :: base.dels | none => base.dels }
  else
    { base with listeners := if st.lis then base.listeners ++ [.managed t cap ((handlerOf s k).getD O.undef)]
                             else base.listeners }

theorem spreadNode_spec (O : SO V) (HL : Lawful O) (isDel : String → Bool) (t : String) (cap : Bool)
    (s : ElS V) (k : String) (base : DNode V) (hb1 : base.deleg t = none)
    (hb2 : ∀ c h, Lis.managed t c h ∉ base.listeners) :
    ((spreadNode O isDel t cap s k base).deleg t = none ∨
      ∃ h, (spreadNode O isDel t cap s k base).deleg t = some h ∧ handlerOf s k = some h ∧
        O.nullish h = false ∧ (!cap && isDel t) = true) ∧
    (∀ c h, Lis.managed t c h ∈ (spreadNode O isDel t cap s k base).listeners →
      handlerOf s k = some h ∧ O.nullish h = false ∧ c = cap ∧ (!cap && isDel t) = false) ∧
    (∀ f, handlerOf s k = some f → O.nullish f = false →
      ((!cap && isDel t) = true → (spreadNode O isDel t cap s k base).deleg t = some f) ∧
      ((!cap && isDel t) = false → Lis.managed t cap f ∈ (spreadNode O isDel t cap s k base).listeners)) := by
  obtain ⟨hp, hi1, hi2⟩ := hrun_spec O HL (!cap && isDel t) (s.trace.filterMap (evOf k))
  have hh : handlerOf s k = (s.trace.filterMap (evOf k)).getLast? := rfl
  generalize hst : hrun O (!cap && isDel t) (s.trace.filterMap (evOf k)) = st at hp hi1 hi2
  rw [← hh] at hp
  unfold spreadNode
  simp only [hst]
  cases hd : (!cap && isDel t)
  · -- a managed listener
    have hl := hi2 hd
    simp only [Bool.false_eq_true, ite_false]
    refine ⟨.inl hb1, fun c h hm => ?_, fun f hf hn => ⟨(fun h => by cases h), fun _ => ?_⟩⟩
    · split at hm
      · rename_i hlis
        rcases List.mem_append.mp hm with hm | hm
        · exact absurd hm (hb2 c h)
        · simp only [List.mem_singleton, Lis.managed.injEq] at hm
          obtain ⟨_, rfl, rfl⟩ := hm
          rw [hl] at hlis
          cases hx : handlerOf s k with
          | none =>
            rw [hx] at hp; rw [hp] at hlis; simp [HL.undef_nullish] at hlis
          | some g =>
            rw [hx] at hp
            simp only [Option.getD_some] at hp ⊢
            rw [hp] at hlis
            simpa using hlis
      · exact absurd hm (hb2 c h)
    · rw [hf] at hp
      simp only [Option.getD_some] at hp
      have : st.lis = true := by rw [hl, hp, hn]; rfl
      simp [this, hf]
  · -- a delegated handler
    have hdh := hi1 hd
    simp only [ite_true]
    refine ⟨?_, fun c h hm => absurd hm (hb2 c h), fun f hf hn => ⟨fun _ => ?_, (fun h => by cases h)⟩⟩
    · cases hx : st.dh with
      | none => exact .inl hb1
      | some g =>
        right
        refine ⟨g, by simp [DNode.deleg, List.lookup], ?_, ?_, by simp⟩
        · rw [hdh] at hx
          split at hx
          · cases hx
          · cases hx
            cases hy : handlerOf s k with
            | none => rw [hy] at hp; rename_i hnn; rw [hp] at hnn; simp [HL.undef_nullish] at hnn
            | some g' => rw [hy] at hp; simp only [Option.getD_some] at hp; rw [hp]
        · rw [hdh] at hx
          split at hx
          · cases hx
          · cases hx; rename_i hnn; simpa using hnn
    · rw [hf] at hp
      simp only [Option.getD_some] at hp
      rw [hdh, hp, hn]
      simp [DNode.deleg]

/-! ## The calls of a dispatch on the node -/

theorem mem_capLis_managed (E : DEnv V) (j : Nat) (h : V) :
    ∀ ls : List (Lis V), Lis.managed E.type true h ∈ ls →
      (⟨h, j, j, .managed, true⟩ : Call V) ∈ capLis E j ls
  | [], hm => by simp at hm
  | l :: ls, hm => by
    rcases List.mem_cons.mp hm with he | hm
    · subst he; simp [capLis]
    · have := mem_capLis_managed E j h ls hm
      cases l <;> simp only [capLis] <;> simp [this]

theorem mem_lisLog_managed (E : DEnv V) (j : Nat) (D : List (Call V)) (h : V) :
    ∀ (w : Bool) (ls : List (Lis V)), Lis.managed E.type false h ∈ ls →
      (⟨h, j, j, .managed, false⟩ : Call V) ∈ lisLog E j D w ls
  | _, [], hm => by simp at hm
  | w, l :: ls, hm => by
    rcases List.mem_cons.mp hm with he | hm
    · subst he; simp [lisLog]
    · have ih := fun w' => mem_lisLog_managed E j D h w' ls hm
      cases l with
      | native t c h' => simp only [lisLog]; simp [ih w]
      | managed t c h' =>
        simp only [lisLog]
        split
        · simp [ih true]
        · exact ih w
      | root t =>
        simp only [lisLog]
        split
        · simp [ih true]
        · exact ih w

/-- Where a call of the log comes from: a capture listener of its node. -/
theorem capLis_src (E : DEnv V) (j : Nat) :
    ∀ (ls : List (Lis V)) (c : Call V), c ∈ capLis E j ls →
      c.node = j ∧ c.kind ≠ .delegated ∧ (c.kind = .managed → ∃ cp, Lis.managed E.type cp c.h ∈ ls)
  | [], c, hc => by simp [capLis] at hc
  | l :: ls, c, hc => by
    have ih := capLis_src E j ls c
    cases l with
    | native t cp h =>
      simp only [capLis, List.mem_append] at hc
      rcases hc with hc | hc
      · split at hc
        · simp only [List.mem_singleton] at hc; subst hc; simp
        · simp at hc
      · obtain ⟨a, b, d⟩ := ih hc
        exact ⟨a, b, fun hk => by obtain ⟨cp', hm⟩ := d hk; exact ⟨cp', by simp [hm]⟩⟩
    | managed t cp h =>
      simp only [capLis, List.mem_append] at hc
      rcases hc with hc | hc
      · split at hc
        · rename_i ht
          simp only [List.mem_singleton] at hc; subst hc
          simp only [Bool.and_eq_true, beq_iff_eq] at ht
          refine ⟨rfl, by simp, fun _ => ⟨cp, by simp [ht.1]⟩⟩
        · simp at hc
      · obtain ⟨a, b, d⟩ := ih hc
        exact ⟨a, b, fun hk => by obtain ⟨cp', hm⟩ := d hk; exact ⟨cp', by simp [hm]⟩⟩
    | root t =>
      simp only [capLis] at hc
      obtain ⟨a, b, d⟩ := ih hc
      exact ⟨a, b, fun hk => by obtain ⟨cp', hm⟩ := d hk; exact ⟨cp', by simp [hm]⟩⟩

/-- Where a call of the log comes from: a bubble-phase listener of its node, or the delegated
    calls `D`. -/
theorem lisLog_src (E : DEnv V) (j : Nat) (D : List (Call V)) :
    ∀ (w : Bool) (ls : List (Lis V)) (c : Call V), c ∈ lisLog E j D w ls →
      c ∈ D ∨ (c.node = j ∧ c.kind ≠ .delegated ∧
        (c.kind = .managed → ∃ cp, Lis.managed E.type cp c.h ∈ ls))
  | _, [], c, hc => by simp [lisLog] at hc
  | w, l :: ls, c, hc => by
    have lift : (c ∈ D ∨ (c.node = j ∧ c.kind ≠ .delegated ∧
        (c.kind = .managed → ∃ cp, Lis.managed E.type cp c.h ∈ ls))) →
        c ∈ D ∨ (c.node = j ∧ c.kind ≠ .delegated ∧
        (c.kind = .managed → ∃ cp, Lis.managed E.type cp c.h ∈ l :: ls)) := by
      intro hx
      rcases hx with hx | ⟨a, b, d⟩
      · exact .inl hx
      · exact .inr ⟨a, b, fun hk => by obtain ⟨cp', hm⟩ := d hk; exact ⟨cp', by simp [hm]⟩⟩
    cases l with
    | native t cp h =>
      simp only [lisLog, List.mem_append] at hc
      rcases hc with hc | hc
      · split at hc
        · simp only [List.mem_singleton] at hc; subst hc; right; simp
        · simp at hc
      · exact lift (lisLog_src E j D w ls c hc)
    | managed t cp h =>
      simp only [lisLog] at hc
      split at hc
      · rename_i ht
        simp only [List.mem_append] at hc
        rcases hc with (hc | hc) | hc
        · split at hc
          · simp at hc
          · exact .inl hc
        · simp only [List.mem_singleton] at hc; subst hc
          simp only [Bool.and_eq_true, beq_iff_eq] at ht
          right; refine ⟨rfl, by simp, fun _ => ⟨cp, by simp [ht.1]⟩⟩
        · exact lift (lisLog_src E j D true ls c hc)
      · exact lift (lisLog_src E j D w ls c hc)
    | root t =>
      simp only [lisLog] at hc
      split at hc
      · simp only [List.mem_append] at hc
        rcases hc with hc | hc
        · split at hc
          · simp at hc
          · exact .inl hc
        · exact lift (lisLog_src E j D true ls c hc)
      · exact lift (lisLog_src E j D w ls c hc)

theorem dAt_src (E : DEnv V) (j : Nat) (c : Call V) (hc : c ∈ dAt E j) :
    c.kind = .delegated ∧ ∃ n, E.path[c.node]? = some n ∧ n.deleg E.type = some c.h := by
  unfold dAt at hc
  obtain ⟨i, _, hi⟩ := List.mem_filterMap.mp hc
  split at hi
  · refine ⟨(dcall_spec E hi).1, ?_⟩
    rw [dcall_node E hi]
    unfold dcall at hi
    cases hn : E.path[i]? with
    | none => rw [hn] at hi; cases hi
    | some n =>
      rw [hn] at hi
      simp only at hi
      cases hd : n.deleg E.type with
      | none => rw [hd] at hi; cases hi
      | some h =>
        rw [hd] at hi
        simp only at hi
        split at hi
        · cases hi; exact ⟨n, rfl, hd⟩
        · cases hi
  · cases hi

/-- **Every call of the dispatch has its handler on its node** (sec-event-delegation): when no
    handler stops propagation, a managed listener's call is of a managed listener of the type on its
    node, and a delegated call is of the delegated handler of the type of its node. -/
theorem log_src (E : DEnv V) (hs : ∀ h, E.stops h = false) (bubbles : Bool) (c : Call V)
    (hc : c ∈ (domDispatch E bubbles).log) :
    (c.kind = .managed → ∃ cp, Lis.managed E.type cp c.h ∈ nodeLis E c.node) ∧
      (c.kind = .delegated → ∃ n, E.path[c.node]? = some n ∧ n.deleg E.type = some c.h) := by
  rw [algo_log E hs] at hc
  unfold logWith at hc
  rcases List.mem_append.mp hc with hc | hc
  · obtain ⟨j, _, hj⟩ := List.mem_flatMap.mp hc
    obtain ⟨a, b, d⟩ := capLis_src E j _ c hj
    subst a
    exact ⟨d, fun h => absurd h b⟩
  · obtain ⟨j, _, hj⟩ := List.mem_flatMap.mp hc
    rcases lisLog_src E j _ false _ c hj with hd | ⟨a, b, d⟩
    · obtain ⟨hk, hn⟩ := dAt_src E j c hd
      exact ⟨(fun h => by rw [hk] at h; cases h), fun _ => hn⟩
    · subst a
      exact ⟨d, fun h => absurd h b⟩

theorem innerWalker_zero (E : DEnv V) : innerWalker E 0 = false := rfl

/-- **The calls of a dispatch on an element with spread event handlers** (event.spread.handler,
    event.spread.delegated, event.spread.update, sec-applyspreadeventhandler,
    sec-event-delegation): for a bubbling event of the type `t` whose target is the element that
    the spread left as `spreadNode`, when no handler stops propagation and the other listeners and
    delegated handlers of the element are not of the type `t`: every call on the element other
    than a native listener's is of the current handler of the key, which is not nullish (so a
    previous value is no longer called, and none is called while the key is nullish or absent); and
    the current handler, when it is not nullish, is called: by the delegation of the boundary that
    reaches the element for a delegated type without `capture`, by the managed listener of the
    element otherwise. -/
theorem spread_dispatch (O : SO V) (HL : Lawful O) (isDel : String → Bool) (t : String) (cap : Bool)
    (s : ElS V) (k : String) (base : DNode V) (rest : List (DNode V)) (stops : V → Bool)
    (hs : ∀ h, stops h = false) (hb1 : base.deleg t = none)
    (hb2 : ∀ c h, Lis.managed t c h ∉ base.listeners) :
    (∀ c ∈ (domDispatch ⟨spreadNode O isDel t cap s k base :: rest, t, stops⟩ true).log,
      c.node = 0 → c.kind ≠ .native → handlerOf s k = some c.h ∧ O.nullish c.h = false) ∧
    ∀ f, handlerOf s k = some f → O.nullish f = false →
      ((!cap && isDel t) = true → ∀ j,
        bnd ⟨spreadNode O isDel t cap s k base :: rest, t, stops⟩ 0 = some j →
        (⟨f, 0, j, .delegated, false⟩ : Call V) ∈
          (domDispatch ⟨spreadNode O isDel t cap s k base :: rest, t, stops⟩ true).log) ∧
      ((!cap && isDel t) = false → (⟨f, 0, 0, .managed, cap⟩ : Call V) ∈
          (domDispatch ⟨spreadNode O isDel t cap s k base :: rest, t, stops⟩ true).log) := by
  generalize hE : (⟨spreadNode O isDel t cap s k base :: rest, t, stops⟩ : DEnv V) = Ev
  have hEp : Ev.path = spreadNode O isDel t cap s k base :: rest := by rw [← hE]
  have hEt : Ev.type = t := by rw [← hE]
  have hEs : ∀ h, Ev.stops h = false := by rw [← hE]; exact hs
  obtain ⟨sd, sm, sf⟩ := spreadNode_spec O HL isDel t cap s k base hb1 hb2
  refine ⟨fun c hc h0 hk => ?_, fun f hf hn => ⟨fun hd j hj => ?_, fun hd => ?_⟩⟩
  · obtain ⟨m1, m2⟩ := log_src Ev hEs true c hc
    cases hck : c.kind with
    | native => exact absurd hck hk
    | managed =>
      obtain ⟨cp, hm⟩ := m1 hck
      unfold nodeLis at hm
      rw [h0, hEp, hEt] at hm
      simp only [List.getElem?_cons_zero] at hm
      obtain ⟨a, b, _⟩ := sm cp c.h hm
      exact ⟨a, b⟩
    | delegated =>
      obtain ⟨n, hn1, hn2⟩ := m2 hck
      rw [h0, hEp] at hn1
      simp only [List.getElem?_cons_zero, Option.some.injEq] at hn1
      subst hn1
      rw [hEt] at hn2
      rcases sd with sd | ⟨h, h1, h2, h3, _⟩
      · rw [sd] at hn2; cases hn2
      · rw [h1] at hn2; cases hn2; exact ⟨h2, h3⟩
  · have hdel := (sf f hf hn).1 hd
    have hw : walkedBy Ev 0 = some j := by
      unfold walkedBy; rw [hj, innerWalker_zero]; simp
    have hdp := nostop_delegs Ev hEs
    have hmem : (⟨f, 0, j, .delegated, false⟩ : Call V) ∈ dplan Ev := by
      unfold dplan
      rw [List.mem_filterMap]
      refine ⟨0, by simp [hEp], ?_⟩
      rw [hw]
      simp [dcall, hEp, hEt, hdel]
    rw [← hdp] at hmem
    exact (List.mem_filter.mp hmem).1
  · have hlis := (sf f hf hn).2 hd
    rw [algo_log Ev hEs]
    unfold logWith
    cases cap with
    | true =>
      apply List.mem_append_left
      rw [List.mem_flatMap]
      refine ⟨0, by simp [hEp], ?_⟩
      apply mem_capLis_managed
      unfold nodeLis; rw [hEp, hEt]; simpa using hlis
    | false =>
      apply List.mem_append_right
      rw [List.mem_flatMap]
      refine ⟨0, by simp [bubbleNodes, hEp], ?_⟩
      apply mem_lisLog_managed
      unfold nodeLis; rw [hEp, hEt]; simpa using hlis

/-- **A forwarded handler is called, and only it** (event.component.forward, event.spread.handler,
    event.spread.update, event.delegate.path-order): when a component spreads its rest props onto
    an element (`forward_handler`) and the parent's last props end with the event key `k` with a
    value `f` that is not nullish, a bubbling event of the type of `k` on that element, without
    `stopPropagation()`, calls `f` (by delegation when a boundary reaches the element, for a
    delegated type without `capture`; by the managed listener of the element otherwise), and every
    call on the element other than a native listener's is of `f`. -/
theorem forward_called (O : SO V) (HL : Lawful O) (E : EK) (k : String) (hk : EvKey k)
    (seq : List (List (String × V))) (before props after : List (String × V))
    (declared : List String) (f : V)
    (hother : ∀ k' ∈ seqKeys (seq ++ [before ++ restOf (props ++ [(k, f)]) declared ++ after]),
      k' ≠ k → E.norm k' ≠ k)
    (hd : declared.contains k = false) (ha : ∀ p ∈ after, p.1 ≠ k) (hf : O.nullish f = false)
    (isDel : String → Bool) (t : String) (cap : Bool) (base : DNode V) (rest : List (DNode V))
    (stops : V → Bool) (hs : ∀ h, stops h = false) (hb1 : base.deleg t = none)
    (hb2 : ∀ c h, Lis.managed t c h ∉ base.listeners) :
    let s := (runs O E (seq ++ [before ++ restOf (props ++ [(k, f)]) declared ++ after])).1
    let Ev : DEnv V := ⟨spreadNode O isDel t cap s k base :: rest, t, stops⟩
    ((!cap && isDel t) = true → ∀ j, bnd Ev 0 = some j →
        (⟨f, 0, j, .delegated, false⟩ : Call V) ∈ (domDispatch Ev true).log) ∧
      ((!cap && isDel t) = false → (⟨f, 0, 0, .managed, cap⟩ : Call V) ∈ (domDispatch Ev true).log) ∧
      ∀ c ∈ (domDispatch Ev true).log, c.node = 0 → c.kind ≠ .native → c.h = f := by
  intro s Ev
  have hh := forward_handler O HL E k hk seq before props after declared f hother hd ha hf
  obtain ⟨h1, h2⟩ := spread_dispatch O HL isDel t cap s k base rest stops hs hb1 hb2
  obtain ⟨d1, d2⟩ := h2 f hh hf
  refine ⟨d1, d2, fun c hc h0 hk' => ?_⟩
  have := (h1 c hc h0 hk').1
  rw [hh] at this
  cases this; rfl

end SvelteRender.Rows1112All
