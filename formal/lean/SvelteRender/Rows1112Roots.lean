/-
  Annex D.6 (SvelteRender), events: the whole log of a dispatch with several delegation roots
  (chapter 12: sec-event-delegation, sec-createdelegationroot, sec-dispatchdelegated,
  sec-addmanagedlistener, sec-event-special-elements).

  `delegation_eq_dispatch` (`SvelteRender/BindEventsDispatch.lean`) compares the whole log of
  `domDispatch` (delegated handlers and the managed listeners of `svelte:body`, `svelte:document` and
  `svelte:window`) with `dispatch` of `SvelteRender/Events.lean` for one delegation root, the mount
  target. Here the elements of the event path may themselves be delegation roots: the mount targets
  of nested applications (an application mounted into an element of another), each of whose
  elements belongs to the innermost application that contains it. `nestPath` is that path: the
  elements from the target outwards, each flagged when it is the mount target of an application
  mounted inside it, then the mount target of the outermost application, the nodes up to `body`,
  and `body`, `document` (a delegation root too) and `window`.

  `nested_eq_dispatch` (event.delegate.path-order, event.delegate.nested-roots,
  event.delegate.stop, event.special.after-delegated): for a bubbling event of a delegated type
  without capture listeners, whose elements have at most one event attribute for the type and no
  `disabled` property, the handlers that the DOM dispatch calls, with every delegation root and the
  managed listeners of the special elements, are exactly those of `dispatch` along the elements
  followed by `body`, `document` and `window`, `stopPropagation()` included.

  See spec/93-annex-d-formal/06-render.md, sec-annex-d-render-rows-1112-events.
-/
import SvelteRender.BindEventsDispatch

namespace SvelteRender.Rows1112

open SvelteRender SvelteRender.BindEvents

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

variable {V : Type}

/-- The node of an element of an application for the event type `type`: its event attribute, if
    any, is a delegated handler (event.attach.delegated); when it is the mount target of an
    application mounted inside it (`p.2`), it also has the delegation listener of that application
    (sec-createdelegationroot). -/
def segNode (type : String) (p : EData V × Bool) : DNode V :=
  ⟨if p.2 then [.root type] else [], ((handlersOf type p.1).head?.map (fun h => (type, h))).toList,
    false, false⟩

/-- The event path of a delegated event type dispatched on an element of nested applications
    (sec-createdelegationroot, event.delegate.nested-roots): the elements from the target outwards
    (`els`, each flagged when it is the mount target of an inner application), the mount target of
    the outermost application, `gap` nodes up to `body`, then `body`, `document` (a delegation root)
    and `window`. With no flag set it is `appPath`. -/
def nestPath (type : String) (els : List (EData V × Bool)) (gap : Nat) (body doc win : EData V) :
    List (DNode V) :=
  els.map (segNode type) ++ rootNode type :: (List.replicate gap plainNode ++
    [specialNode type body false [], specialNode type doc true [.root type],
     specialNode type win true []])

theorem nestPath_app (type : String) (els : List (EData V)) (gap : Nat) (body doc win : EData V) :
    nestPath type (els.map (fun d => (d, false))) gap body doc win = appPath type els gap body doc win := by
  simp [nestPath, appPath, segNode, elNode, Function.comp_def]

theorem getElem?_nest_el (type : String) (els : List (EData V × Bool)) (gap : Nat)
    (body doc win : EData V) (i : Nat) (hi : i < els.length) :
    (nestPath type els gap body doc win)[i]? = some (segNode type els[i]) := by
  simp only [nestPath]
  rw [List.getElem?_append_left (by simpa using hi)]
  simp [hi]

theorem getElem?_nest_root (type : String) (els : List (EData V × Bool)) (gap : Nat)
    (body doc win : EData V) :
    (nestPath type els gap body doc win)[els.length]? = some (rootNode type) := by
  simp [nestPath]

theorem getElem?_nest_gap (type : String) (els : List (EData V × Bool)) (gap : Nat)
    (body doc win : EData V) (t : Nat) (ht : t < gap) :
    (nestPath type els gap body doc win)[els.length + 1 + t]? = some plainNode := by
  simp only [nestPath]
  rw [List.getElem?_append_right (by simp; omega)]
  simp only [List.length_map, show els.length + 1 + t - els.length = t + 1 by omega,
    List.getElem?_cons_succ]
  rw [List.getElem?_append_left (by simpa using ht)]
  simp [ht]

theorem getElem?_nest_special (type : String) (els : List (EData V × Bool)) (gap : Nat)
    (body doc win : EData V) (k : Nat) :
    (nestPath type els gap body doc win)[els.length + 1 + gap + k]? =
      [specialNode type body false [], specialNode type doc true [.root type],
       specialNode type win true []][k]? := by
  simp only [nestPath]
  rw [List.getElem?_append_right (by simp; omega)]
  simp only [List.length_map, show els.length + 1 + gap + k - els.length = (gap + k) + 1 by omega,
    List.getElem?_cons_succ]
  rw [List.getElem?_append_right (by simp)]
  simp

theorem nestPath_length (type : String) (els : List (EData V × Bool)) (gap : Nat)
    (body doc win : EData V) :
    (nestPath type els gap body doc win).length = els.length + 1 + gap + 3 := by
  simp [nestPath]; omega

/-- When a prefix of the path stops propagation, the dispatch along the path is that along the
    prefix (event.delegate.stop). -/
theorem dispatch_of_stop (stops : V → Bool) (type : String) (a b : List (EData V))
    (h : (dispatch stops type a).any stops = true) :
    dispatch stops type (a ++ b) = dispatch stops type a := by
  rw [dispatch_append, ← dispatch_any, h]; simp

/-- When a prefix of the path does not stop propagation, the dispatch along the path is that along
    the prefix followed by that along the rest (event.delegate.path-order). -/
theorem dispatch_append_ok (stops : V → Bool) (type : String) (a b : List (EData V))
    (h : (dispatch stops type a).any stops = false) :
    dispatch stops type (a ++ b) = dispatch stops type a ++ dispatch stops type b := by
  rw [dispatch_append, ← dispatch_any, h]; simp

theorem take_drop_succ {α : Type} (l : List α) (r k : Nat) (hr : r ≤ k) (hk : k < l.length) :
    (l.take (k + 1)).drop r = (l.take k).drop r ++ [l[k]] := by
  rw [List.take_add_one, List.drop_append_of_le_length (by simp; omega)]
  simp [hk]

section walk
variable (E : DEnv V) (els : List (EData V × Bool)) (gap : Nat) (body doc win : EData V)
  (hp : E.path = nestPath E.type els gap body doc win)
  (h1 : ∀ d ∈ els, (handlersOf E.type d.1).length ≤ 1)
include hp h1

/-- The walk of a delegation root at the index `b` over the elements `i, …, b - 1` is the dispatch
    of `SvelteRender/Events.lean` along them (step 13 of sec-dispatchdelegated). -/
theorem walk_seg (b : Nat) (hb : b ≤ els.length) :
    ∀ (k i : Nat) (st : DSt V), i + k = b → st.stop = false →
      (walk E b (List.range' i k) st).log.map (·.h) =
        st.log.map (·.h) ++ dispatch E.stops E.type (((els.map (·.1)).take b).drop i) ∧
      (walk E b (List.range' i k) st).stop =
        (dispatch E.stops E.type (((els.map (·.1)).take b).drop i)).any E.stops ∧
      (walk E b (List.range' i k) st).handledAt = st.handledAt ∧
      (walk E b (List.range' i k) st).stoppedAt = st.stoppedAt
  | 0, i, st, hik, hs => by
    have : ((els.map (·.1)).take b).drop i = [] := List.drop_eq_nil_of_le (by simp; omega)
    simp [walk, this, dispatch, hs]
  | k + 1, i, st, hik, hs => by
    have hi : i < els.length := by omega
    have hdrop : ((els.map (·.1)).take b).drop i = (els[i]).1 :: ((els.map (·.1)).take b).drop (i + 1) := by
      rw [List.drop_eq_getElem_cons (by simp; omega)]
      simp
    have hn : E.path[i]? = some (segNode E.type els[i]) := by
      rw [hp]; exact getElem?_nest_el E.type els gap body doc win i hi
    have hlen := h1 els[i] (List.getElem_mem hi)
    simp only [List.range'_succ, walk]
    have hw : (wstep E b i st).log.map (·.h) = st.log.map (·.h) ++ handlersOf E.type (els[i]).1 ∧
        (wstep E b i st).stop = (handlersOf E.type (els[i]).1).any E.stops ∧
        (wstep E b i st).handledAt = st.handledAt ∧
        (wstep E b i st).stoppedAt = st.stoppedAt := by
      unfold wstep
      rw [hn]
      simp only [segNode, DNode.deleg]
      cases hh : handlersOf E.type (els[i]).1 with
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
      have hst' : (handlersOf E.type (els[i]).1).any E.stops = false := by
        rw [hw.2.1] at hst; simpa using hst
      simp only [hst', Bool.false_eq_true, ite_false]
      obtain ⟨r1, r2, r3, r4⟩ := walk_seg b hb k (i + 1) _ (by omega) (by rw [hw.2.1, hst'])
      refine ⟨by rw [r1, hw.1, List.append_assoc], ?_, by rw [r3, hw.2.2.1],
        by rw [r4, hw.2.2.2]⟩
      rw [r2, List.any_append, hst', Bool.false_or]

/-- The state of the bubble phase after the nodes `0, …, k - 1` of the elements (and the mount
    target of the outermost application at `k = els.length`): either a handler has stopped
    propagation, and the calls are those of `dispatch` along all the elements; or the walks so far
    have covered the elements before some `r ≤ k`, from which the next delegation root walks. -/
def SegInv (k : Nat) (st : DSt V) : Prop :=
  (st.stop = true ∧ st.log.map (·.h) = dispatch E.stops E.type (els.map (·.1)) ∧
    (dispatch E.stops E.type (els.map (·.1))).any E.stops = true) ∨
  (st.stop = false ∧ st.stoppedAt = none ∧ ∃ r ≤ k, (st.handledAt = some r ∨ (st.handledAt = none ∧ r = 0)) ∧
    st.log.map (·.h) = dispatch E.stops E.type ((els.map (·.1)).take r) ∧
    (dispatch E.stops E.type ((els.map (·.1)).take r)).any E.stops = false)

omit hp h1 in
theorem segInv_init : SegInv E els 0 (DSt.init : DSt V) :=
  .inr ⟨rfl, rfl, 0, Nat.le_refl _, .inr ⟨rfl, rfl⟩, by simp [DSt.init, dispatch], by simp [dispatch]⟩

/-- A delegation root at the index `k ≤ els.length` (sec-createdelegationroot, step 7 of
    sec-dispatchdelegated): after it, either propagation is stopped, or the elements before `k`
    have been walked. -/
theorem segInv_root (k : Nat) (hk : k ≤ els.length) (st : DSt V) (h : SegInv E els k st)
    (n : DNode V) (hn : E.path[k]? = some n) (hl : n.listeners = [.root E.type])
    (hg : n.global = false) :
    (invokeNode E false st k).stop = true ∧
      (invokeNode E false st k).log.map (·.h) = dispatch E.stops E.type (els.map (·.1)) ∧
      (dispatch E.stops E.type (els.map (·.1))).any E.stops = true ∨
    ((invokeNode E false st k).stop = false ∧ (invokeNode E false st k).stoppedAt = none ∧
      ((invokeNode E false st k).handledAt = some k ∨
        ((invokeNode E false st k).handledAt = none ∧ k = 0)) ∧
      (invokeNode E false st k).log.map (·.h) = dispatch E.stops E.type ((els.map (·.1)).take k) ∧
      (dispatch E.stops E.type ((els.map (·.1)).take k)).any E.stops = false) := by
  rcases h with ⟨hs, hlog, hany⟩ | ⟨hs, hsa, r, hr, hha, hlog, hany⟩
  · left
    simp [invokeNode, hs, hlog, hany]
  · have hglob : isGlobal E k = false := by simp [isGlobal, hn, hg]
    have hentry : ddelEntry st = st := by
      unfold ddelEntry; split
      · rfl
      · cases st; simp_all
    have hstart : invokeNode E false st k = ddelGo E k false st r := by
      simp only [invokeNode, hs, Bool.false_eq_true, ite_false, hn, hl, List.foldl_cons,
        List.foldl_nil, invoke, beq_self_eq_true, Bool.not_false, Bool.and_self, ite_true]
      unfold ddel
      simp only [hs, Bool.false_and, Bool.false_eq_true, ite_false]
      rcases hha with hha | ⟨hha, rfl⟩
      · simp only [hha, hglob, Bool.false_eq_true, ite_false, hr, ite_true, hentry]
      · simp only [hha, hentry]
    rw [hstart]
    unfold ddelGo
    by_cases hrk : r = k
    · subst hrk
      simp only [beq_self_eq_true, ite_true]
      right
      refine ⟨hs, hsa, ?_, hlog, hany⟩
      rcases hha with hha | ⟨hha, h0⟩
      · exact .inl hha
      · exact .inr ⟨hha, h0⟩
    · have hrk' : (r == k) = false := by simpa using hrk
      simp only [hrk', Bool.false_eq_true, ite_false, Bool.not_false, Bool.true_and]
      obtain ⟨w1, w2, w3, w4⟩ := walk_seg E els gap body doc win hp h1 k hk (k - r) r st (by omega) hs
      have hsplit : dispatch E.stops E.type ((els.map (·.1)).take k) =
          dispatch E.stops E.type ((els.map (·.1)).take r) ++
            dispatch E.stops E.type (((els.map (·.1)).take k).drop r) := by
        have : (els.map (·.1)).take k = (els.map (·.1)).take r ++ ((els.map (·.1)).take k).drop r := by
          have h := (List.take_append_drop r ((els.map (·.1)).take k)).symm
          simpa only [List.take_take, Nat.min_eq_left hr] using h
        rw [← dispatch_append_ok _ _ _ _ hany, ← this]
      generalize hW : walk E k (List.range' r (k - r)) st = W at w1 w2 w3 w4
      cases hWs : W.stop with
      | true =>
        left
        have hstk : (dispatch E.stops E.type ((els.map (·.1)).take k)).any E.stops = true := by
          rw [hsplit, List.any_append, hany, Bool.false_or, ← w2, hWs]
        have hall : dispatch E.stops E.type (els.map (·.1)) =
            dispatch E.stops E.type ((els.map (·.1)).take k) := by
          have := dispatch_of_stop E.stops E.type _ ((els.map (·.1)).drop k) hstk
          rwa [List.take_append_drop] at this
        simp only [ite_true]
        refine ⟨by first | rfl | trivial | exact hWs, ?_, by rw [hall]; exact hstk⟩
        rw [hall, hsplit, w1, hlog]
      | false =>
        right
        simp only [hWs, Bool.false_eq_true, ite_false]
        refine ⟨by first | rfl | trivial | exact hWs, by rw [w4]; exact hsa,
          by first | exact .inl rfl | exact .inl trivial | simp, ?_, ?_⟩
        · rw [w1, hlog, hsplit]
        · rw [hsplit, List.any_append, hany, Bool.false_or, ← w2, hWs]

/-- The bubble phase over the elements keeps `SegInv`. -/
theorem segInv_els : ∀ (k : Nat), k ≤ els.length →
    SegInv E els k ((List.range' 0 k).foldl (invokeNode E false) DSt.init)
  | 0, _ => segInv_init E els
  | k + 1, hk => by
    have ih := segInv_els k (by omega)
    rw [List.range'_1_concat, List.foldl_append, List.foldl_cons, List.foldl_nil, Nat.zero_add]
    generalize hS : (List.range' 0 k).foldl (invokeNode E false) DSt.init = S at ih
    have hkl : k < els.length := by omega
    have hn : E.path[k]? = some (segNode E.type els[k]) := by
      rw [hp]; exact getElem?_nest_el E.type els gap body doc win k hkl
    cases hf : (els[k]).2 with
    | false =>
      have hnil : invokeNode E false S k = S := by
        apply invokeNode_nil E false S k _ hn
        simp [segNode, hf]
      rw [hnil]
      rcases ih with h | ⟨a, b, r, hr, c, d, e⟩
      · exact .inl h
      · exact .inr ⟨a, b, r, by omega, c, d, e⟩
    | true =>
      have := segInv_root E els gap body doc win hp h1 k (by omega) S ih _ hn
        (by simp [segNode, hf]) rfl
      rcases this with h | ⟨a, b, c, d, e⟩
      · exact .inl h
      · refine .inr ⟨a, b, k, by omega, ?_, d, e⟩
        rcases c with c | ⟨c1, c2⟩
        · exact .inl c
        · exact .inr ⟨c1, c2⟩

end walk

/-- **With nested applications, delegation computes the dispatch of `SvelteRender/Events.lean`**
    (sec-dispatchdelegated, sec-createdelegationroot, sec-addmanagedlistener,
    event.delegate.path-order, event.delegate.nested-roots, event.delegate.stop,
    event.special.after-delegated): for a bubbling event of a delegated type without capture
    listeners, dispatched on an element of nested applications whose elements have at most one
    event attribute for the type and no `disabled` property, the handlers that the DOM dispatch
    calls, with the delegation roots of every application and of the document and the managed
    listeners of `svelte:body`, `svelte:document` and `svelte:window`, are exactly those of
    `dispatch` along the elements followed by `body`, `document` and `window`. -/
theorem nested_eq_dispatch' (E : DEnv V) (els : List (EData V × Bool))
    (gap : Nat) (body doc win : EData V) (hp : E.path = nestPath E.type els gap body doc win)
    (hne : els ≠ []) (h1 : ∀ d ∈ els, (handlersOf E.type d.1).length ≤ 1) :
    (domDispatch E true).log.map (·.h) =
      dispatch E.stops E.type (els.map (·.1) ++ [body, doc, win]) := by
  have hm : 0 < els.length := List.length_pos_iff.mpr hne
  let m := els.length
  let b := m + 1 + gap
  have hb0 : E.path[b + 0]? = some (specialNode E.type body false []) := by
    rw [hp, show b + 0 = els.length + 1 + gap + 0 from rfl, getElem?_nest_special]; rfl
  have hb1 : E.path[b + 1]? = some (specialNode E.type doc true [.root E.type]) := by
    rw [hp, show b + 1 = els.length + 1 + gap + 1 from rfl, getElem?_nest_special]; rfl
  have hb2 : E.path[b + 2]? = some (specialNode E.type win true []) := by
    rw [hp, show b + 2 = els.length + 1 + gap + 2 from rfl, getElem?_nest_special]; rfl
  -- the capture phase calls nothing
  have hcapnode : ∀ (st : DSt V) (j : Nat), invokeNode E true st j = st := by
    intro st j
    unfold invokeNode
    split
    · rfl
    · split
      · rename_i n hn
        rw [hp] at hn
        have hmem : n ∈ nestPath E.type els gap body doc win := List.mem_of_getElem? hn
        have hl : ∀ l ∈ n.listeners, invoke E j true st l = st := by
          intro l hl
          simp only [nestPath, List.mem_append, List.mem_map, List.mem_cons, List.mem_replicate,
            List.not_mem_nil, or_false] at hmem
          rcases hmem with ⟨d, _, rfl⟩ | rfl | ⟨_, rfl⟩ | rfl | rfl | rfl
          · simp only [segNode] at hl
            split at hl
            · simp only [List.mem_cons, List.not_mem_nil, or_false] at hl; subst hl; simp [invoke]
            · simp at hl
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
  have hlen : E.path.length = m + 1 + gap + 3 := by
    rw [hp]; exact nestPath_length E.type els gap body doc win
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
  have hseg3 : ∀ st : DSt V, (List.range' (m + 1) gap).foldl (invokeNode E false) st = st :=
    fun st => hnil _ _ (fun i hi => by
      rw [List.mem_range'_1] at hi
      have := getElem?_nest_gap E.type els gap body doc win (i - (m + 1)) (by omega)
      rw [show els.length + 1 + (i - (m + 1)) = i by omega] at this
      exact ⟨_, by rw [hp]; exact this, rfl⟩)
  have hstopped : ∀ (is : List Nat) (st : DSt V), st.stop = true →
      is.foldl (invokeNode E false) st = st := by
    intro is
    induction is with
    | nil => intro st _; rfl
    | cons i is ih => intro st hs; simp only [List.foldl_cons, invokeNode, hs, ite_true]; exact ih st hs
  -- the elements and the mount target of the outermost application
  have hels := segInv_els E els gap body doc win hp h1 m (Nat.le_refl _)
  have hrootn : E.path[m]? = some (rootNode E.type) := by
    rw [hp]; exact getElem?_nest_root E.type els gap body doc win
  have hroot := segInv_root E els gap body doc win hp h1 m (Nat.le_refl _) _ hels _ hrootn rfl rfl
  have hbub : (domDispatch E true) = ((List.range' 0 m ++ [m] ++ List.range' (m + 1) gap ++
      [b + 0, b + 1, b + 2]).foldl (invokeNode E false) DSt.init) := by
    simp only [domDispatch, hcap, bubblePhase, bubbleNodes, ite_true]
    rw [hrange]
  rw [hbub]
  simp only [List.foldl_append, List.foldl_cons, List.foldl_nil]
  generalize hS0 : (List.range' 0 m).foldl (invokeNode E false) DSt.init = S0 at hroot
  generalize hW : invokeNode E false S0 m = W at hroot
  have htake : (els.map (·.1)).take m = els.map (·.1) := List.take_of_length_le (by simp [m])
  rcases hroot with ⟨hWs, hWl, hany⟩ | ⟨hWs, hW4, hW3, w1, w2⟩
  · rw [hseg3]
    have hst1 : ∀ i, invokeNode E false W i = W := fun i => by simp [invokeNode, hWs]
    rw [hst1, hst1, hst1, hWl, dispatch_of_stop _ _ _ _ hany]
  · rw [htake] at w1 w2
    have hW3' : W.handledAt = some m := by
      rcases hW3 with h | ⟨_, h0⟩
      · exact h
      · omega
    have hdisp : dispatch E.stops E.type (els.map (·.1) ++ [body, doc, win]) =
        dispatch E.stops E.type (els.map (·.1)) ++ (if (dispatch E.stops E.type (els.map (·.1))).any E.stops then [] else
          handlersOf E.type body ++ (if (handlersOf E.type body).any E.stops then [] else
            handlersOf E.type doc ++ (if (handlersOf E.type doc).any E.stops then [] else
              handlersOf E.type win ++ (if (handlersOf E.type win).any E.stops then [] else [])))) := by
      rw [dispatch_append, dispatch_any]
      rfl
    rw [hdisp, w2]
    simp only [Bool.false_eq_true, ite_false]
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
          · subst him; rw [hrootn] at hn; cases hn; rfl
          · have := getElem?_nest_gap E.type els gap body doc win (i - (m + 1)) (by omega)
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
    have hSI : Ib W := ⟨hW4, .inl hW3'⟩
    have hbody : invokeNode E false W (b + 0) =
        ((handlersOf E.type body).map (Lis.managed E.type false)).foldl (invoke E (b + 0) false) W := by
      have hb0' : E.path[b]? = some (specialNode E.type body false []) := hb0
      simp [invokeNode, hWs, hb0', specialNode]
    obtain ⟨r1, r2, r3⟩ := managed_fold E (b + 0) Ib hIb hcb (handlersOf E.type body) W hSI
    rw [hbody]
    generalize hB1 : ((handlersOf E.type body).map (Lis.managed E.type false)).foldl
      (invoke E (b + 0) false) W = B1 at r1 r2 r3
    rw [w1] at r1
    rw [hWs, Bool.false_or] at r2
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

/-- **With nested applications, delegation computes the dispatch** (see `nested_eq_dispatch'`), for
    the environment of the path. -/
theorem nested_eq_dispatch (stops : V → Bool) (type : String) (els : List (EData V × Bool))
    (gap : Nat) (body doc win : EData V) (hne : els ≠ [])
    (h1 : ∀ d ∈ els, (handlersOf type d.1).length ≤ 1) :
    (domDispatch ⟨nestPath type els gap body doc win, type, stops⟩ true).log.map (·.h) =
      dispatch stops type (els.map (·.1) ++ [body, doc, win]) :=
  nested_eq_dispatch' ⟨nestPath type els gap body doc win, type, stops⟩ els gap body doc win
    rfl hne h1

end SvelteRender.Rows1112
