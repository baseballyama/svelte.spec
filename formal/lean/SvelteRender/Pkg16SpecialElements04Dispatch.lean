/-
  Annex D.6 (SvelteRender), work package 16-special-elements-04: what the listeners of `svelte:window`,
  `svelte:document` and `svelte:body` do in the dispatch of an event (sec-event-delegation), in every state
  that satisfies the invariant `WOK` of `Pkg16SpecialElements04Listeners.lean`.

  * `fire_calls`: the calls of functions of user code of a dispatch, from its calls of handler functions.
  * `hlog_only`: a call of the handler function of a cell is that of a listener of an instance, on its
    target, managed, for its type and in its phase.
  * `listener_calls`: a listener calls the current value of its handler expression exactly once for each
    event of its type that reaches its target in its phase, unless the event was stopped before.
  * `special_calls`: every call that comes from an event attribute of these elements is one of a listener of
    an instance that is not destroyed.
-/
import SvelteRender.Pkg16SpecialElements04Listeners

namespace SvelteRender.Pkg16SpecialElements04

open SvelteRender.BindEvents (Lis Call CallKind)
open SvelteRender.Pkg12Events01 SvelteRender.Pkg12Events02 SvelteRender.Pkg12Events03

variable {U : Type}

/-! ## From handler functions to functions of user code -/

/-- What `view` takes from the environment of a dispatch: the values of the handler expressions. -/
def World.view (W : World U) (ev : Ev U) : Call (H U) → Option (Key U) :=
  Pkg12Events02.view (W.page.env (W.es.fns ev.fx) ev.top ev.type ev.composed ev.cancelable ev.target)

/-- The calls of functions of user code of a dispatch are those that its calls of handler functions make, in
    the same order (sec-createhandlerfunction). -/
theorem fire_calls {W : World U} (h : WOK W) (ev : Ev U) :
    (W.fire ev).calls.map UCall.key = (W.hlog ev).filterMap (W.view ev) := by
  let X := W.page.env (W.es.fns ev.fx) ev.top ev.type ev.composed ev.cancelable ev.target
  have := xdispatch_ok X h.ok.page.sync ev.bubbles {}
  have h2 := this.1.keys
  rw [this.2] at h2
  exact h2

/-- The function of user code that a value is, if it is one. -/
def JS.fn? : JS U → Option U
  | .fn u => some u
  | _ => none

/-- What the handler function of a cell calls (sec-createhandlerfunction steps 5.a to 5.e): the current value
    of its expression, with the node as the this value and the event as the only argument. -/
theorem view_cell (W : World U) (ev : Ev U) {c : Call (H U)} {k : Nat} (hc : c.h.fn = .reread k) :
    W.view ev c = (W.value k).fn?.map fun u =>
      (c.h.src, u, .node c.node, [.event], c.kind, c.at_, c.capture) := by
  have hr : (W.page.env (W.es.fns ev.fx) ev.top ev.type ev.composed ev.cancelable ev.target).read k =
      (W.value k).toAV.toVal := rfl
  unfold World.view Pkg12Events02.view
  rw [hc]
  unfold callFn
  simp only [hr]
  cases W.value k <;> rfl

/-- The effect of the handler function of a cell on the dispatch: none when the value of its expression is
    undefined or null, so it neither stops the event nor throws (event.handler.nullish). -/
theorem eff_nullish (W : World U) (ev : Ev U) {g : H U} {k : Nat} (hg : g.fn = .reread k)
    (hv : W.value k = .undef ∨ W.value k = .null) : W.es.eff ev g = {} := by
  have hr : (W.es.fns ev.fx).read k = (W.value k).toAV.toVal := rfl
  unfold ES.eff effOf
  rw [hg]
  unfold callFn
  rcases hv with hv | hv <;> simp only [hr, hv] <;> rfl

/-! ## The listeners of a cell -/

theorem isCellH_iff {k : Nat} {g : H U} : isCellH k g = true ↔ ∃ y n, g = ⟨.special y n, .reread k⟩ := by
  obtain ⟨s, f⟩ := g
  constructor
  · intro h
    unfold isCellH at h
    split at h
    · rename_i y n m e1 e2
      simp only at e1 e2
      rw [beq_iff_eq] at h
      exact ⟨y, n, by rw [e1, e2, h]⟩
    · cases h
  · rintro ⟨y, n, h⟩
    rw [h]; simp [isCellH]

variable {W : World U} (h : WOK W)
include h

/-- A listener on a node that calls the handler function of a cell is that of a handler of the state. -/
theorem lis_of_cell {b : Nat} {l : PLis U} (hl : l ∈ W.page.ls b) {t : String} {c : Bool} {g : H U}
    (hg : l.lis = .managed t c g) {k : Nat} (hk : isCellH k g = true) :
    ∃ a ∈ W.handlers, a.cell = k ∧ a.node = b ∧ l = a.lis := by
  obtain ⟨y, n, rfl⟩ := isCellH_iff.mp hk
  have hs : l ∈ specials W.page b := List.mem_filter.mpr ⟨hl, by simp [isSpecial, hg]⟩
  rw [h.ok.spec b] at hs
  obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hs
  obtain ⟨ha, hb⟩ := List.mem_filter.mp ha
  simp only [Handler.lis, Lis.managed.injEq] at hg
  obtain ⟨-, -, hg⟩ := hg
  cases hg
  exact ⟨a, ha, rfl, by simpa using hb, rfl⟩

theorem lis_mem {a : Handler} (ha : a ∈ W.handlers) : (a.lis : PLis U) ∈ W.page.ls a.node := by
  have : (a.lis : PLis U) ∈ specials W.page a.node := by
    rw [h.ok.spec]
    exact List.mem_map.mpr ⟨a, List.mem_filter.mpr ⟨ha, by simp⟩, rfl⟩
  exact (List.mem_filter.mp this).1

theorem cell_inj {a b : Handler} (ha : a ∈ W.handlers) (hb : b ∈ W.handlers) (e : a.cell = b.cell) : a = b := by
  have hn := h.ok.nodup
  clear h
  revert ha hb hn
  generalize W.handlers = l
  induction l with
  | nil => intro ha; cases ha
  | cons c l ih =>
    intro ha hb hn
    rw [List.map_cons, List.nodup_cons] at hn
    rcases List.mem_cons.mp ha with h1 | h1 <;> rcases List.mem_cons.mp hb with h2 | h2
    · rw [h1, h2]
    · exact absurd (List.mem_map.mpr ⟨b, h2, by rw [← e, h1]⟩) hn.1
    · exact absurd (List.mem_map.mpr ⟨a, h1, by rw [e, h2]⟩) hn.1
    · exact ih h1 h2 hn.2

/-- No delegated handler is a handler of a special element: their event attributes are never delegated
    (sec-event-special-elements). -/
theorem deleg_cell {x : Nat} {t : String} {g : H U} (hg : (W.page.doc.nd x).dels.lookup t = some g) (k : Nat) :
    isCellH k g = false := by
  have hd := h.ok.page.del x (t, g) (mem_of_lookup hg)
  cases e : isCellH k g with
  | false => rfl
  | true =>
    obtain ⟨y, n, rfl⟩ := isCellH_iff.mp e
    exact hd.elim

/-- The call of the handler function of a handler. -/
def Handler.call (a : Handler) : Call (H U) :=
  ⟨⟨.special a.node a.name, .reread a.cell⟩, a.node, a.node, .managed, (eventAttributeTarget a.name).capture⟩

/-- **Every call of the handler function of a cell** is that of the listener of an instance: on its target
    itself, managed and never delegated, for an event of its type that reaches the target in its phase
    (svelte-window.event, svelte-document.event, svelte-body.event). -/
theorem hlog_only (ev : Ev U) {c : Call (H U)} (hc : c ∈ W.hlog ev) {k : Nat} (hk : isCellH k c.h = true) :
    ∃ a ∈ W.handlers, a.cell = k ∧ c = a.call ∧ ev.type = (eventAttributeTarget a.name).type ∧
      W.es.Reaches ev a.node (eventAttributeTarget a.name).capture := by
  have hi := h.ok.page
  have hp := eventPath_ok hi.doc ev.composed ev.target
  rcases dispatch_own _ hp ev.bubbles {} c hc with ⟨-, -, h3, -⟩ | ho
  · rw [deleg_cell h h3 k] at hk; cases hk
  have key : ∀ (js : List Nat) (cap : Bool),
      c ∈ own (W.page.doc.env (W.es.eff ev) ev.type ev.composed ev.target) js cap →
      ∃ a ∈ W.handlers, a.cell = k ∧ c = a.call ∧ ev.type = (eventAttributeTarget a.name).type ∧
        (eventAttributeTarget a.name).capture = cap ∧
        ∃ j ∈ js, (nodesOf (W.es.path ev))[j]? = some a.node := by
    intro js cap hc
    unfold own at hc
    obtain ⟨j, hj, hc⟩ := List.mem_flatMap.mp hc
    split at hc
    · rename_i b hb
      obtain ⟨l, hl, hc⟩ := List.mem_flatMap.mp hc
      have hl' : l ∈ (W.page.doc.nd b).listeners := hl
      rw [← hi.sync b] at hl'
      obtain ⟨pl, hpl, rfl⟩ := List.mem_map.mp hl'
      cases e : pl.lis with
      | root t => rw [e] at hc; cases hc
      | native t c' g' =>
        rw [e] at hc
        simp only [ownCall] at hc
        split at hc
        · simp only [List.mem_singleton] at hc; subst hc
          have hlo := hi.lis b pl hpl
          unfold LisOK at hlo; rw [e] at hlo
          obtain ⟨y, n, hg⟩ := isCellH_iff.mp hk
          simp only at hg hlo; rw [hg] at hlo; cases hlo
        · cases hc
      | managed t c' g' =>
        rw [e] at hc
        simp only [ownCall] at hc
        split at hc
        · rename_i ht
          simp only [List.mem_singleton] at hc; subst hc
          obtain ⟨a, ha, a1, rfl, rfl⟩ := lis_of_cell h hpl e hk
          simp only [Handler.lis, Lis.managed.injEq] at e
          obtain ⟨e1, e2, e3⟩ := e
          have e2' : (eventAttributeTarget a.name).capture = cap := e2.trans ht.2
          refine ⟨a, ha, a1, ?_, (e1.trans ht.1).symm, e2', j, hj, hb⟩
          rw [Handler.call, e3, e2']
        · cases hc
    · cases hc
  rcases List.mem_append.mp ho with ho | ho
  · obtain ⟨a, a1, a2, a3, a4, a5, j, -, hj⟩ := key _ _ ho
    exact ⟨a, a1, a2, a3, a4, j, hj, .inl a5⟩
  · obtain ⟨a, a1, a2, a3, a4, a5, j, hjb, hj⟩ := key _ _ ho
    exact ⟨a, a1, a2, a3, a4, j, hj, .inr hjb⟩

/-- The calls of the handler function of a cell by the listeners of one node, if nothing stops the event. -/
theorem sel_node {a : Handler} (ha : a ∈ W.handlers) (E : Env (H U)) (b : Nat) (cap : Bool) :
    sel (isCellH a.cell) (((W.page.ls b).map (·.lis)).flatMap (ownCall E b cap)) =
      if b = a.node then ownCall E b cap (a.lis : PLis U).lis else [] := by
  -- only the listeners of special elements matter
  have h1 : ∀ ls : List (PLis U), (∀ l ∈ ls, LisOK b l) →
      sel (isCellH a.cell) ((ls.map (·.lis)).flatMap (ownCall E b cap)) =
        sel (isCellH a.cell) (((ls.filter isSpecial).map (·.lis)).flatMap (ownCall E b cap)) := by
    intro ls
    induction ls with
    | nil => exact fun _ => rfl
    | cons l ls ih =>
      intro hls
      have ih := ih fun l hl => hls l (List.mem_cons_of_mem _ hl)
      rw [List.map_cons, List.flatMap_cons, sel_append, ih]
      cases hs : isSpecial l with
      | true => rw [List.filter_cons_of_pos hs, List.map_cons, List.flatMap_cons, sel_append]
      | false =>
        rw [List.filter_cons_of_neg (by simp [hs])]
        have : sel (isCellH a.cell) (ownCall E b cap l.lis) = [] := by
          refine sel_none fun c hc => ?_
          cases hk : isCellH a.cell c.h with
          | false => rfl
          | true =>
            exfalso
            obtain ⟨y, n, hg⟩ := isCellH_iff.mp hk
            have hlo := hls l (by simp)
            cases e : l.lis with
            | root t => rw [e] at hc; cases hc
            | native t c' g' =>
              rw [e] at hc; simp only [ownCall] at hc
              split at hc
              · simp only [List.mem_singleton] at hc; subst hc
                unfold LisOK at hlo; rw [e] at hlo
                simp only at hg hlo; rw [hg] at hlo; cases hlo
              · cases hc
            | managed t c' g' =>
              rw [e] at hc; simp only [ownCall] at hc
              split at hc
              · simp only [List.mem_singleton] at hc; subst hc
                simp only at hg
                rw [isSpecial, e, hg] at hs; cases hs
              · cases hc
        rw [this]; rfl
  rw [h1 _ (h.ok.page.lis b)]
  have h2 : (W.page.ls b).filter isSpecial = (W.handlers.filter (·.node == b)).map Handler.lis := h.ok.spec b
  rw [h2]
  -- and of these only the one of the cell
  have hcall : ∀ (d : Handler), ∀ c ∈ ownCall E b cap (d.lis : PLis U).lis, c.h = ⟨.special d.node d.name, .reread d.cell⟩ := by
    intro d c hc
    simp only [Handler.lis, ownCall] at hc
    split at hc
    · simp only [List.mem_singleton] at hc; rw [hc]
    · cases hc
  have h3 : ∀ hs : List Handler, (hs.map (·.cell)).Nodup → (∀ d ∈ hs, d ∈ W.handlers) →
      sel (isCellH a.cell) (((hs.map (Handler.lis (U := U))).map (·.lis)).flatMap (ownCall E b cap)) =
        if a ∈ hs then ownCall E b cap (a.lis : PLis U).lis else [] := by
    intro hs
    induction hs with
    | nil => intro _ _; rfl
    | cons d hs ih =>
      intro hn hm
      rw [List.map_cons, List.nodup_cons] at hn
      rw [List.map_cons, List.map_cons, List.flatMap_cons, sel_append,
        ih hn.2 (fun x hx => hm x (List.mem_cons_of_mem _ hx))]
      by_cases e : a = d
      · subst e
        have hna : a ∉ hs := fun hx => hn.1 (List.mem_map_of_mem hx)
        rw [ite_eq_right hna, ite_eq_left (by simp), List.append_nil]
        unfold sel
        rw [List.filter_eq_self]
        intro c hc
        rw [hcall a c hc]; simp [isCellH]
      · have hz : sel (isCellH a.cell) (ownCall E b cap (d.lis : PLis U).lis) = [] := by
          refine sel_none fun c hc => ?_
          rw [hcall d c hc]
          simp only [isCellH, beq_eq_false_iff_ne]
          intro hcell
          exact e (cell_inj h (hm d (by simp)) ha hcell).symm
        rw [hz, List.nil_append]
        simp [e]
  rw [h3 _ ((List.filter_sublist.map _).nodup h.ok.nodup) (fun d hd => (List.mem_filter.mp hd).1)]
  by_cases e : b = a.node
  · rw [ite_eq_left e, ite_eq_left (List.mem_filter.mpr ⟨ha, by simp [e]⟩)]
  · rw [ite_eq_right e, ite_eq_right (fun hm => e (by
      have := (List.mem_filter.mp hm).2
      exact (beq_iff_eq.mp this).symm))]

theorem sel_path {a : Handler} (ha : a ∈ W.handlers) (ev : Ev U) {j : Nat}
    (hj : (nodesOf (W.es.path ev))[j]? = some a.node) (cap : Bool) {js : List Nat} (hjs : js.Nodup) :
    let E := W.page.doc.env (W.es.eff ev) ev.type ev.composed ev.target
    sel (isCellH a.cell) (own E js cap) = if j ∈ js then ownCall E a.node cap (a.lis : PLis U).lis else [] := by
  intro E
  have hp : PathOK (W.es.path ev) := eventPath_ok h.ok.page.doc ev.composed ev.target
  rw [← flatMap_single _ j js hjs]
  clear hjs
  induction js with
  | nil => rfl
  | cons k js ih =>
    have e : own E (k :: js) cap = own E [k] cap ++ own E js cap := by simp [own]
    rw [e, sel_append, ih, List.flatMap_cons]
    congr 1
    simp only [own, List.flatMap_cons, List.flatMap_nil, List.append_nil]
    cases hk : (nodesOf E.path)[k]? with
    | none =>
      have : k ≠ j := by
        rintro rfl
        have hj' : (nodesOf E.path)[k]? = some a.node := hj
        rw [hj'] at hk; cases hk
      simp [this, sel]
    | some b =>
      simp only
      rw [show (E.nd b).listeners = (W.page.ls b).map (·.lis) from (h.ok.page.sync b).symm, sel_node h ha]
      by_cases e : k = j
      · subst e
        have hj' : (nodesOf E.path)[k]? = some a.node := hj
        rw [hj'] at hk; cases hk; simp
      · have hb : b ≠ a.node := by rintro rfl; exact e (inj_of hp.nodup hk hj)
        rw [ite_eq_right e, ite_eq_right hb]

/-- **A listener is invoked exactly once by each event of its type that reaches its target in its phase, and
    calls its handler function, or a handler called before it stopped the event** (svelte-window.event,
    svelte-document.event, svelte-body.event). -/
theorem hlog_once (ev : Ev U) {a : Handler} (ha : a ∈ W.handlers)
    (hty : ev.type = (eventAttributeTarget a.name).type)
    (hr : W.es.Reaches ev a.node (eventAttributeTarget a.name).capture) :
    sel (isCellH a.cell) (W.hlog ev) = [a.call] ∨
      (sel (isCellH a.cell) (W.hlog ev) = [] ∧ W.es.StoppedAt ev a.node (eventAttributeTarget a.name).capture) := by
  obtain ⟨j, hj, hph⟩ := hr
  have hp : PathOK (W.es.path ev) := eventPath_ok h.ok.page.doc ev.composed ev.target
  let E := W.page.doc.env (W.es.eff ev) ev.type ev.composed ev.target
  have hm : Lis.managed ev.type (eventAttributeTarget a.name).capture
      (⟨.special a.node a.name, .reread a.cell⟩ : H U) ∈ (E.nd a.node).listeners := by
    show _ ∈ (W.page.doc.nd a.node).listeners
    rw [← h.ok.page.sync, hty]
    exact List.mem_map.mpr ⟨a.lis, lis_mem h ha, rfl⟩
  have := managed_outcome E hp ev.bubbles {} (p := isCellH a.cell)
    (fun x k hk => deleg_cell h (t := ev.type) hk a.cell) hj hm hph ?_
  · rcases this with e | ⟨e, hs⟩
    · exact .inl e
    · exact .inr ⟨e, j, hj, hs⟩
  · unfold ownCalls
    have hjl : j ∈ (List.range E.path.length).reverse := by
      have := lt_of_get hj
      simp only [List.mem_reverse, List.mem_range]
      unfold nodesOf at this
      rw [List.length_map] at this
      exact this
    have hrev : (List.range E.path.length).reverse.Nodup :=
      List.pairwise_reverse.mpr (List.Pairwise.imp (fun h e => h e.symm) List.nodup_range)
    rw [sel_append, sel_path h ha ev hj true hrev, sel_path h ha ev hj false (nodup_bubbleEntries _ _),
      ite_eq_left hjl]
    have hE : E.type = (eventAttributeTarget a.name).type := hty
    show ownCall E a.node true (a.lis : PLis U).lis ++
      (if j ∈ bubbleEntries (W.es.path ev) ev.bubbles then ownCall E a.node false (a.lis : PLis U).lis else []) = _
    simp only [Handler.lis, ownCall, hE, true_and]
    cases hc : (eventAttributeTarget a.name).capture with
    | true => simp
    | false =>
      have hj2 : j ∈ bubbleEntries (W.es.path ev) ev.bubbles := hph.resolve_left (by simp [hc])
      simp [hj2]

/-! ## Functions of user code -/

/-- The call of a function of user code that a listener makes. -/
def Handler.key (a : Handler) (u : U) : Key U :=
  (.special a.node a.name, u, .node a.node, [.event], .managed, a.node, (eventAttributeTarget a.name).capture)

/-- **A listener of `svelte:window`, `svelte:document` or `svelte:body`** (svelte-window.event,
    svelte-window.event.current-handler, svelte-document.event, svelte-body.event) of an instance that is not
    destroyed:

    * it makes only one kind of call: of the value that its handler expression has now, which is a function,
      with the target as the this value and the event as the only argument, as a managed listener on the
      target itself, in the phase of the name, for an event of the type of the name that reaches the target;
    * and when the value is a function, it makes exactly one such call for every such event, unless a handler
      that was called before stopped the event. -/
theorem listener_calls (ev : Ev U) {a : Handler} (ha : a ∈ W.handlers) :
    let T := eventAttributeTarget a.name
    (∀ c ∈ W.callsOf ev a.cell, ∃ u, W.value a.cell = .fn u ∧ ev.type = T.type ∧
      W.es.Reaches ev a.node T.capture ∧ c = a.key u) ∧
    (∀ u, W.value a.cell = .fn u → ev.type = T.type → W.es.Reaches ev a.node T.capture →
      W.callsOf ev a.cell = [a.key u] ∨ (W.callsOf ev a.cell = [] ∧ W.es.StoppedAt ev a.node T.capture)) := by
  intro T
  have hv : W.view ev a.call = (W.value a.cell).fn?.map a.key := view_cell W ev rfl
  constructor
  · intro c hc
    obtain ⟨d, hd, hdc⟩ := List.mem_filterMap.mp hc
    obtain ⟨hd1, hd2⟩ := List.mem_filter.mp hd
    obtain ⟨b, hb, b1, rfl, b3, b4⟩ := hlog_only h ev hd1 hd2
    obtain rfl := cell_inj h hb ha b1
    have hdc' : W.view ev b.call = some c := hdc
    rw [hv] at hdc'
    cases hval : W.value b.cell <;> rw [hval] at hdc' <;> try (cases hdc')
    exact ⟨_, rfl, b3, b4, rfl⟩
  · intro u hu hty hr
    rcases hlog_once h ev ha hty hr with e | ⟨e, hs⟩
    · left
      unfold World.callsOf
      rw [e]
      have : W.view ev a.call = some (a.key u) := by rw [hv, hu]; rfl
      exact List.filterMap_cons_some this
    · right
      refine ⟨?_, hs⟩
      unfold World.callsOf; rw [e]; rfl

/-- **Every call that comes from an event attribute of a special element** is made by a listener of an
    instance that is not destroyed (svelte-window.event.teardown, svelte-document.event.teardown,
    svelte-body.event.teardown). -/
theorem special_calls (ev : Ev U) {o : UCall U} (ho : o ∈ (W.fire ev).calls) {y : Nat} {n : String}
    (hs : o.src = .special y n) : ∃ a ∈ W.handlers, a.node = y ∧ a.name = n ∧ W.value a.cell = .fn o.fn ∧
      o.key = a.key o.fn ∧ o.key ∈ W.callsOf ev a.cell := by
  have hi := h.ok.page
  have hm : o.key ∈ (W.hlog ev).filterMap (W.view ev) := by
    rw [← fire_calls h]; exact List.mem_map_of_mem ho
  obtain ⟨c, hc, hvc⟩ := List.mem_filterMap.mp hm
  have hsrc : c.h.src = .special y n := by
    have : ∀ k, W.view ev c = some k → k.1 = c.h.src := by
      intro k hk; unfold World.view Pkg12Events02.view at hk; split at hk <;> cases hk; rfl
    rw [← this _ hvc]; exact hs
  -- the handler function is that of a listener on its node
  have hcell : ∃ k, isCellH k c.h = true := by
    rcases dispatch_own _ (eventPath_ok hi.doc ev.composed ev.target) ev.bubbles {} c hc with ⟨-, -, h3, -⟩ | h4
    · have := hi.del c.node (ev.type, c.h) (mem_of_lookup h3)
      unfold DelOK at this; rw [hsrc] at this; exact this.elim
    · have key : ∀ (js : List Nat) (cap : Bool),
          c ∈ own (W.page.doc.env (W.es.eff ev) ev.type ev.composed ev.target) js cap →
          ∃ k, isCellH k c.h = true := by
        intro js cap hc
        unfold own at hc
        obtain ⟨j, hj, hc⟩ := List.mem_flatMap.mp hc
        split at hc
        · rename_i b hb
          obtain ⟨l, hl, hc⟩ := List.mem_flatMap.mp hc
          have hl' : l ∈ (W.page.doc.nd b).listeners := hl
          rw [← hi.sync b] at hl'
          obtain ⟨pl, hpl, rfl⟩ := List.mem_map.mp hl'
          cases e : pl.lis with
          | root t => rw [e] at hc; cases hc
          | native t c' g' =>
            rw [e] at hc; simp only [ownCall] at hc
            split at hc
            · simp only [List.mem_singleton] at hc; subst hc
              have hlo := hi.lis b pl hpl
              unfold LisOK at hlo; rw [e] at hlo
              simp only at hsrc hlo; rw [hsrc] at hlo; cases hlo
            · cases hc
          | managed t c' g' =>
            rw [e] at hc; simp only [ownCall] at hc
            split at hc
            · simp only [List.mem_singleton] at hc; subst hc
              simp only at hsrc
              have hsp : pl ∈ specials W.page b := List.mem_filter.mpr ⟨hpl, by simp [isSpecial, e, hsrc]⟩
              rw [h.ok.spec b] at hsp
              obtain ⟨a, -, rfl⟩ := List.mem_map.mp hsp
              simp only [Handler.lis, Lis.managed.injEq] at e
              rw [← e.2.2]
              exact ⟨a.cell, by simp [isCellH]⟩
            · cases hc
        · cases hc
      rcases List.mem_append.mp h4 with h4 | h4 <;> exact key _ _ h4
  obtain ⟨k, hk⟩ := hcell
  obtain ⟨a, ha, rfl, rfl, -, -⟩ := hlog_only h ev hc hk
  have hin : o.key ∈ W.callsOf ev a.cell :=
    List.mem_filterMap.mpr ⟨_, List.mem_filter.mpr ⟨hc, hk⟩, hvc⟩
  obtain ⟨u, hu, -, -, hku⟩ := (listener_calls h ev ha).1 _ hin
  have hfn : o.fn = u := congrArg (fun k : Key U => k.2.1) hku
  simp only [Handler.call, Src.special.injEq] at hsrc
  exact ⟨a, ha, hsrc.1, hsrc.2, by rw [hfn]; exact hu, by rw [hfn]; exact hku, hin⟩

/-- The calls of one listener are among the calls of the dispatch, in the same order. -/
theorem callsOf_sublist (ev : Ev U) (k : Nat) :
    (W.callsOf ev k).Sublist ((W.fire ev).calls.map UCall.key) := by
  rw [fire_calls h]
  exact (List.filter_sublist).filterMap _

/-- A cell without a listener calls nothing. -/
theorem callsOf_gone (ev : Ev U) {k : Nat} (hk : ∀ a ∈ W.handlers, a.cell ≠ k) : W.callsOf ev k = [] := by
  rw [List.eq_nil_iff_forall_not_mem]
  intro c hc
  obtain ⟨d, hd, -⟩ := List.mem_filterMap.mp hc
  obtain ⟨hd1, hd2⟩ := List.mem_filter.mp hd
  obtain ⟨a, ha, h1, -⟩ := hlog_only h ev hd1 hd2
  exact hk a ha h1

end SvelteRender.Pkg16SpecialElements04
