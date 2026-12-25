/-
  Annex D.6 (SvelteRender), work package 16-special-elements-04: the requirements on the listeners, actions,
  attachments and `bind:this` of `svelte:window`, `svelte:document` and `svelte:body`
  (sec-svelte-window-client, sec-svelte-document-client, sec-svelte-body-client).

  The theorems are about every sequence of operations (`Op`): an instance is mounted in any state that
  operations produce (`Reach`), then any operations follow, by user code, by the runtime for other elements
  and for other instances, then the instance is destroyed, and again any operations follow. `t.node W.body` is
  the target of the element `t`: the Window (1), the document (0) or `document.body` at the time when the
  instance is mounted.

  * svelte-window.event, svelte-document.event, svelte-body.event: `attribute_called`, `reaches_target`,
    `reaches_bubbling`, `calm_called`, `on_window`, `on_document`, `on_body`
  * svelte-body.event.non-bubbling: `body_non_bubbling`
  * svelte-window.event.current-handler: `current_handler`, `nullish_ignored`
  * svelte-window.event.capture: `window_capture_handler`, `window_capture_first`,
    `capture_reaches`
  * svelte-window.event.teardown, svelte-document.event.teardown, svelte-body.event.teardown:
    `attribute_removed`, `listeners_exact`, `destroy_handlers`, `special_calls`
  * svelte-window.action, svelte-document.action, svelte-body.action: `action_applied`,
    `attachment_applied`, `action_called`, `attachment_called`, `directive_cleaned`, `Proto.args`, `Proto.followed`
  * svelte-document.bind-this, svelte-body.bind-this: `bind_this`
  * svelte-window.class-directive-ignored: `class_style_ignored`, `lowerTargetAttrs_ignores`
-/
import SvelteRender.Pkg16SpecialElements04Dispatch
import SvelteRender.Pkg16SpecialElements04Effects
import SvelteRender.Lower

namespace SvelteRender.Pkg16SpecialElements04

open SvelteRender.BindEvents (Lis Call CallKind)
open SvelteRender.Pkg12Events01 SvelteRender.Pkg12Events02 SvelteRender.Pkg12Events03

variable {U : Type}

/-! ## The listeners of an instance -/

theorem addEvents_next (y : Nat) : ∀ (es : List (String × HExpr U)) (W : World U),
    W.next ≤ (addEvents y es W).1.next ∧
    (∀ k, k < W.next → (addEvents y es W).1.cells k = W.cells k) ∧
    (∀ a ∈ (addEvents y es W).2, W.next ≤ a.cell) ∧
    ∀ p ∈ es, ∃ a ∈ (addEvents y es W).2, a.node = y ∧ a.name = p.1 ∧ a.cell < (addEvents y es W).1.next ∧
      (addEvents y es W).1.cells a.cell = p.2
  | [], _ => ⟨Nat.le_refl _, fun _ _ => rfl, fun _ h => (by cases h), fun _ h => (by cases h)⟩
  | (n, e) :: es, W => by
    obtain ⟨a1, a2, a3, a4⟩ := addEvents_next y es (W.withCell e (.special y n))
    have hn : (W.withCell e (.special y n)).next = W.next + 1 := rfl
    rw [hn] at a1 a2 a3
    simp only [addEvents]
    refine ⟨by omega, fun k hk => ?_, fun a ha => ?_, fun p hp => ?_⟩
    · rw [a2 k (by omega)]
      show (if k = W.next then e else W.cells k) = _
      rw [ite_eq_right (by omega)]
    · rcases List.mem_cons.mp ha with rfl | ha
      · exact Nat.le_refl _
      · have := a3 a ha; omega
    · rcases List.mem_cons.mp hp with rfl | hp
      · refine ⟨_, List.mem_cons_self .., rfl, rfl, by simp only; omega, ?_⟩
        rw [a2 _ (Nat.lt_succ_self _)]
        show (if W.next = W.next then e else _) = _
        rw [ite_eq_left rfl]
      · obtain ⟨a, b1, b2⟩ := a4 p hp
        exact ⟨a, List.mem_cons_of_mem _ b1, b2⟩

theorem addHosts_next : ∀ (els : List (Host × List (SpItem U))) (W : World U),
    W.next ≤ (addHosts els W).1.next ∧
    (∀ k, k < W.next → (addHosts els W).1.cells k = W.cells k) ∧
    (∀ a ∈ (addHosts els W).2.handlers, W.next ≤ a.cell) ∧
    ∀ q ∈ els, ∀ p ∈ eventsOf q.2, ∃ a ∈ (addHosts els W).2.handlers, a.node = q.1.node W.body ∧
      a.name = p.1 ∧ a.cell < (addHosts els W).1.next ∧ (addHosts els W).1.cells a.cell = p.2
  | [], _ => ⟨Nat.le_refl _, fun _ _ => rfl, fun _ h => (by cases h), fun _ h => (by cases h)⟩
  | (t, items) :: els, W => by
    obtain ⟨a1, a2, a3, a4⟩ := addEvents_next (t.node W.body) (eventsOf items) W
    obtain ⟨b1, b2, b3, b4⟩ := addHosts_next els (addEvents (t.node W.body) (eventsOf items) W).1
    simp only [addHosts]
    refine ⟨Nat.le_trans a1 b1, fun k hk => ?_, fun a ha => ?_, fun q hq p hp => ?_⟩
    · rw [b2 k (Nat.lt_of_lt_of_le hk a1), a2 k hk]
    · rcases List.mem_append.mp ha with ha | ha
      · exact a3 a ha
      · exact Nat.le_trans a1 (b3 a ha)
    · rcases List.mem_cons.mp hq with rfl | hq
      · obtain ⟨a, c1, c2, c3, c4, c5⟩ := a4 p hp
        exact ⟨a, List.mem_append_left _ c1, c2, c3, Nat.lt_of_lt_of_le c4 b1, by rw [b2 _ c4, c5]⟩
      · obtain ⟨a, c1, c2, c3⟩ := b4 q hq p hp
        rw [addEvents_body] at c2
        exact ⟨a, List.mem_append_right _ c1, c2, c3⟩

variable [DecidableEq U] (ret : U → List (JS U) → Option U)

theorem step_cells (W : World U) (o : Op U) :
    W.next ≤ (step ret W o).next ∧ ∀ k, k < W.next → (step ret W o).cells k = W.cells k := by
  cases o with
  | page o =>
    cases o with
    | attr x n e =>
      refine ⟨Nat.le_succ _, fun k hk => ?_⟩
      show (if k = W.next then e else W.cells k) = _
      rw [ite_eq_right (by omega)]
    | _ => exact ⟨Nat.le_refl _, fun _ _ => rfl⟩
  | body x => simp only [step]; split <;> exact ⟨Nat.le_refl _, fun _ _ => rfl⟩
  | set x v => exact ⟨Nat.le_refl _, fun _ _ => rfl⟩
  | mount els => exact ⟨(addHosts_next els W).1, (addHosts_next els W).2.1⟩
  | flush => exact ⟨Nat.le_refl _, fun _ _ => rfl⟩
  | destroy i => simp only [step, World.destroy]; split <;> exact ⟨Nat.le_refl _, fun _ _ => rfl⟩

/-- An operation other than the destruction of an instance keeps its listeners. -/
theorem step_handlers (W : World U) (o : Op U) {i : Nat} {I : Inst U} (hi : W.insts[i]? = some I)
    (ho : o ≠ .destroy i) : ∃ I', (step ret W o).insts[i]? = some I' ∧ I'.handlers = I.handlers := by
  cases o with
  | page o => exact ⟨I, by rw [(plain_step ret W (o := .page o) rfl).1]; exact hi, rfl⟩
  | body x => exact ⟨I, by rw [(plain_step ret W (o := .body x) rfl).1]; exact hi, rfl⟩
  | set x v => exact ⟨I, hi, rfl⟩
  | mount els =>
    refine ⟨I, ?_, rfl⟩
    simp only [step, (mount_insts W els).1]
    rw [List.getElem?_append_left (List.getElem?_eq_some_iff.mp hi).1]; exact hi
  | flush =>
    have h := congrArg (·[i]?) (flush_handlers ret W)
    simp only [List.getElem?_map, hi, Option.map_some] at h
    cases h' : (W.flush ret).insts[i]? with
    | none => rw [h'] at h; cases h
    | some I' => rw [h'] at h; exact ⟨I', h', by simpa using h⟩
  | destroy i' =>
    have hne : i' ≠ i := fun e => ho (by rw [e])
    refine ⟨I, ?_, rfl⟩
    simp only [step, World.destroy]; split
    · simp only [List.getElem?_set_ne hne]; exact hi
    · exact hi

theorem steps_handlers : ∀ (os : List (Op U)) (W : World U) {i : Nat} {I : Inst U}, W.insts[i]? = some I →
    (∀ o ∈ os, o ≠ .destroy i) → ∃ I', (steps ret W os).insts[i]? = some I' ∧ I'.handlers = I.handlers
  | [], _, _, I, hi, _ => ⟨I, hi, rfl⟩
  | o :: os, W, i, I, hi, h => by
    obtain ⟨J, h1, h2⟩ := step_handlers ret W o hi (h o (by simp))
    obtain ⟨K, h3, h4⟩ := steps_handlers os _ h1 (fun o ho => h o (List.mem_cons_of_mem _ ho))
    exact ⟨K, h3, h4.trans h2⟩

theorem steps_cells : ∀ (os : List (Op U)) (W : World U),
    W.next ≤ (steps ret W os).next ∧ ∀ k, k < W.next → (steps ret W os).cells k = W.cells k
  | [], _ => ⟨Nat.le_refl _, fun _ _ => rfl⟩
  | o :: os, W => by
    obtain ⟨a, b⟩ := step_cells ret W o
    obtain ⟨c, d⟩ := steps_cells os (step ret W o)
    exact ⟨Nat.le_trans a c, fun k hk => (d k (Nat.lt_of_lt_of_le hk a)).trans (b k hk)⟩

/-- A cell without a listener never gets one. -/
theorem gone_step (W : World U) (o : Op U) {k : Nat} (hk : k < W.next) (h : ∀ a ∈ W.handlers, a.cell ≠ k) :
    ∀ a ∈ (step ret W o).handlers, a.cell ≠ k := by
  cases o with
  | page o =>
    unfold World.handlers; rw [(plain_step ret W (o := .page o) rfl).1]; exact h
  | body x =>
    unfold World.handlers; rw [(plain_step ret W (o := .body x) rfl).1]; exact h
  | set x v => exact h
  | mount els =>
    intro a ha
    simp only [step, World.handlers, (mount_insts W els).1, List.flatMap_append, List.flatMap_cons,
      List.flatMap_nil, List.append_nil] at ha
    rcases List.mem_append.mp ha with ha | ha
    · exact h a ha
    · have := (addHosts_next els W).2.2.1 a ha
      omega
  | flush =>
    simp only [step]; rw [handlers_eq (flush_handlers ret W)]; exact h
  | destroy i =>
    simp only [step, World.destroy]; split
    · intro a ha
      obtain ⟨J, hJ, ha⟩ := List.mem_flatMap.mp ha
      rcases List.mem_or_eq_of_mem_set hJ with hJ | rfl
      · exact h a (List.mem_flatMap.mpr ⟨J, hJ, ha⟩)
      · cases ha
    · exact h

theorem gone_steps : ∀ (os : List (Op U)) (W : World U) {k : Nat}, k < W.next →
    (∀ a ∈ W.handlers, a.cell ≠ k) → ∀ a ∈ (steps ret W os).handlers, a.cell ≠ k
  | [], _, _, _, h => h
  | o :: os, W, _, hk, h =>
    gone_steps os _ (Nat.lt_of_lt_of_le hk (step_cells ret W o).1) (gone_step ret W o hk h)

variable {ret} {W : World U}

/-- **The listeners of the special elements on the page** (svelte-window.event, svelte-window.event.teardown,
    and the same for the others): on every node they are exactly those of the event attributes of the
    instances that are not destroyed, one for each, in the order in which they were added, managed, with the
    type and the phase of the name. -/
theorem listeners_exact (h : Reach ret W) (z : Nat) :
    specials W.page z = (W.handlers.filter (·.node == z)).map Handler.lis :=
  (reach_ok ret h).ok.spec z

/-- **The destruction of an instance removes its listeners and no other** (svelte-window.event.teardown,
    svelte-document.event.teardown, svelte-body.event.teardown), with `listeners_exact`. -/
theorem destroy_handlers (i : Nat) :
    (step ret W (.destroy i)).handlers = (W.insts.set i {}).flatMap (·.handlers) := by
  simp only [step, World.destroy]; split
  · rfl
  · rename_i hi
    rw [List.set_eq_of_length_le (List.getElem?_eq_none_iff.mp hi)]; rfl

theorem steps_append (os os' : List (Op U)) : steps ret W (os ++ os') = steps ret (steps ret W os) os' := by
  simp [steps, List.foldl_append]

omit [DecidableEq U] in
theorem mem_eventsOf {items : List (SpItem U)} {n : String} {e : HExpr U} (h : .event n e ∈ items)
    (hn : startsWithOn n = true) : (n, e) ∈ eventsOf items :=
  List.mem_filterMap.mpr ⟨_, h, by simp [hn]⟩

/-- The listener of an event attribute of an instance, after any operations that do not destroy it. -/
theorem attribute_listener {els : List (Host × List (SpItem U))} {t : Host}
    {items : List (SpItem U)} (ht : (t, items) ∈ els) {n : String} {e : HExpr U} (he : .event n e ∈ items)
    (hn : startsWithOn n = true) {os : List (Op U)} (hos : ∀ o ∈ os, o ≠ .destroy W.insts.length) :
    let W' := steps ret (step ret W (.mount els)) os
    ∃ I, W'.insts[W.insts.length]? = some I ∧ ∃ a ∈ I.handlers, a.node = t.node W.body ∧ a.name = n ∧
      W'.cells a.cell = e ∧ a.cell < W'.next := by
  intro W'
  obtain ⟨a, a1, a2, a3, a4, a5⟩ := (addHosts_next els W).2.2.2 _ ht _ (mem_eventsOf he hn)
  have hI : (step ret W (.mount els)).insts[W.insts.length]? = some (addHosts els W).2 := by
    simp only [step, (mount_insts W els).1]; simp
  obtain ⟨I, b1, b2⟩ := steps_handlers ret os _ hI hos
  obtain ⟨c1, c2⟩ := steps_cells ret os (step ret W (.mount els))
  refine ⟨I, b1, a, by rw [b2]; exact a1, a2, a3, ?_, Nat.lt_of_lt_of_le a4 c1⟩
  rw [c2 _ a4]; exact a5

/-! ## Events -/

/-- **An event attribute of `svelte:window`, `svelte:document` or `svelte:body`** (svelte-window.event,
    svelte-document.event, svelte-body.event), of an instance that was mounted in any state, after any
    operations `os` that do not destroy it. It has a listener of its own, `a`, on its target, such that for
    every event:

    * the listener makes no call but this one: a call of the function that is the value of the handler
      expression at the time of the dispatch, with the target as the this value and the event as its only
      argument, made by a managed listener on the target itself and never by event delegation, in the phase of
      the name, for an event whose type is that of the name and that reaches the target in this phase;
    * and for every such event it makes that call exactly once when the value is a function, unless a handler
      that was called before stopped the event. -/
theorem attribute_called (h : Reach ret W) {els : List (Host × List (SpItem U))} {t : Host}
    {items : List (SpItem U)} (ht : (t, items) ∈ els) {n : String} {e : HExpr U} (he : .event n e ∈ items)
    (hn : startsWithOn n = true) {os : List (Op U)} (hos : ∀ o ∈ os, o ≠ .destroy W.insts.length) :
    let W' := steps ret (step ret W (.mount els)) os
    let y := t.node W.body
    let T := eventAttributeTarget n
    ∃ I, W'.insts[W.insts.length]? = some I ∧ ∃ a ∈ I.handlers, a.node = y ∧ a.name = n ∧ ∀ ev : Ev U,
      (∀ c ∈ W'.callsOf ev a.cell, ∃ u, evalJ W'.vals e = .fn u ∧ ev.type = T.type ∧
        W'.es.Reaches ev y T.capture ∧ c = (.special y n, u, .node y, [.event], .managed, y, T.capture)) ∧
      (∀ u, evalJ W'.vals e = .fn u → ev.type = T.type → W'.es.Reaches ev y T.capture →
        W'.callsOf ev a.cell = [(.special y n, u, .node y, [.event], .managed, y, T.capture)] ∨
          (W'.callsOf ev a.cell = [] ∧ W'.es.StoppedAt ev y T.capture)) := by
  intro W' y T
  obtain ⟨I, hI, a, ha, h1, h2, h3, -⟩ := attribute_listener (ret := ret) ht he hn hos
  refine ⟨I, hI, a, ha, h1, h2, fun ev => ?_⟩
  have hW' : WOK W' := reach_ok ret ((h.steps ret [.mount els]).steps ret os)
  have hv : W'.value a.cell = evalJ W'.vals e := by unfold World.value; rw [h3]
  have := listener_calls hW' ev (mem_handlers hI ha)
  unfold Handler.key at this
  rw [hv, h1, h2] at this
  exact this

omit [DecidableEq U] in
/-- **An event that is dispatched on the target itself** reaches it in both phases, whether it bubbles or not
    (svelte-window.event, svelte-document.event, svelte-body.event, svelte-body.event.non-bubbling). -/
theorem reaches_target (hW : 0 < W.page.doc.size) (ev : Ev U) (capture : Bool) :
    W.es.Reaches ev ev.target capture := by
  have h0 : (W.es.path ev)[0]?.map (fun e => (e.node, e.isTarget)) = some (ev.target, true) := by
    show (pathFrom W.page.doc ev.composed W.page.doc.size ev.target true)[0]?.map _ = _
    obtain ⟨m, hm⟩ : ∃ m, W.page.doc.size = m + 1 := ⟨W.page.doc.size - 1, by omega⟩
    rw [hm]; rfl
  cases hp : (W.es.path ev)[0]? with
  | none => rw [hp] at h0; cases h0
  | some e =>
    rw [hp] at h0
    simp only [Option.map_some, Option.some.injEq, Prod.mk.injEq] at h0
    refine ⟨0, by unfold nodesOf; rw [List.getElem?_map, hp]; exact congrArg some h0.1, .inr ?_⟩
    refine List.mem_filter.mpr ⟨List.mem_range.mpr (List.getElem?_eq_some_iff.mp hp).1, ?_⟩
    rw [hp]; simp [h0.2]

omit [DecidableEq U] in
/-- **An event that bubbles to the target** reaches it in both phases (svelte-document.event,
    svelte-body.event). -/
theorem reaches_bubbling {ev : Ev U} {y : Nat} (hy : y ∈ nodesOf (W.es.path ev)) (hb : ev.bubbles = true)
    (capture : Bool) : W.es.Reaches ev y capture := by
  obtain ⟨j, hj⟩ := List.mem_iff_getElem?.mp hy
  refine ⟨j, hj, .inr (List.mem_filter.mpr ⟨List.mem_range.mpr ?_, by simp [hb]⟩)⟩
  have := (List.getElem?_eq_some_iff.mp hj).1
  simpa [nodesOf] using this

omit [DecidableEq U] in
/-- **The capture phase includes every node of the path** (svelte-window.event.capture), also for an event
    that does not bubble. -/
theorem capture_reaches {ev : Ev U} {y : Nat} (hy : y ∈ nodesOf (W.es.path ev)) :
    W.es.Reaches ev y true := by
  obtain ⟨j, hj⟩ := List.mem_iff_getElem?.mp hy
  exact ⟨j, hj, .inl rfl⟩

omit [DecidableEq U] in
/-- When no handler that is called stops the event or throws, nothing prevents a listener. -/
theorem not_stopped {ev : Ev U} (hc : ∀ c ∈ W.hlog ev, W.es.eff ev c.h = {}) (y : Nat) (capture : Bool) :
    ¬ W.es.StoppedAt ev y capture := by
  rintro ⟨j, -, ⟨c, h1, h2 | h2, -⟩ | ⟨-, c, h1, -, -, h2⟩⟩ <;> rw [hc c h1] at h2 <;> cases h2

/-- **When no handler stops the event, the listener calls the handler exactly once** (svelte-window.event,
    svelte-document.event, svelte-body.event): `attribute_called` for an event that nothing stops. -/
theorem calm_called (h : Reach ret W) {els : List (Host × List (SpItem U))} {t : Host}
    {items : List (SpItem U)} (ht : (t, items) ∈ els) {n : String} {e : HExpr U} (he : .event n e ∈ items)
    (hn : startsWithOn n = true) {os : List (Op U)} (hos : ∀ o ∈ os, o ≠ .destroy W.insts.length)
    {ev : Ev U} {u : U} :
    let W' := steps ret (step ret W (.mount els)) os
    let y := t.node W.body
    let T := eventAttributeTarget n
    evalJ W'.vals e = .fn u → ev.type = T.type → W'.es.Reaches ev y T.capture →
    (∀ c ∈ W'.hlog ev, W'.es.eff ev c.h = {}) →
    ∃ o ∈ (W'.fire ev).calls, o.key = (.special y n, u, .node y, [.event], .managed, y, T.capture) ∧
      ∃ I, W'.insts[W.insts.length]? = some I ∧ ∃ a ∈ I.handlers, W'.callsOf ev a.cell = [o.key] := by
  intro W' y T hv hty hr hc
  obtain ⟨I, hI, a, ha, -, -, hcalls⟩ := attribute_called h ht he hn hos
  rcases (hcalls ev).2 u hv hty hr with e1 | ⟨-, hs⟩
  · have hW' : WOK W' := reach_ok ret ((h.steps ret [.mount els]).steps ret os)
    have hm := (callsOf_sublist hW' ev a.cell).subset (a := (.special y n, u, .node y, [.event], .managed, y, T.capture))
      (by rw [e1]; simp [y, T])
    obtain ⟨o, ho, ho'⟩ := List.mem_map.mp hm
    exact ⟨o, ho, ho', I, hI, a, ha, by rw [ho']; exact e1⟩
  · exact absurd hs (not_stopped hc y T.capture)

theorem page_size (h : Reach ret W) : 2 ≤ W.page.doc.size := size2 (reach_ok ret h).ok.page

/-- **svelte-window.event**: an event of the type, dispatched on `window`, whether it bubbles or not, calls
    the current value of the handler expression with the event, by a listener on `window` itself, exactly
    once; the only exception is that a handler that was called before stopped the event. -/
theorem on_window (h : Reach ret W) {els : List (Host × List (SpItem U))} {items : List (SpItem U)}
    (ht : (.window, items) ∈ els) {n : String} {e : HExpr U} (he : .event n e ∈ items)
    (hn : startsWithOn n = true) {os : List (Op U)} (hos : ∀ o ∈ os, o ≠ .destroy W.insts.length) :
    let W' := steps ret (step ret W (.mount els)) os
    let T := eventAttributeTarget n
    ∃ k, ∀ (ev : Ev U) (u : U), ev.target = 1 → ev.type = T.type → evalJ W'.vals e = .fn u →
      W'.callsOf ev k = [(.special 1 n, u, .node 1, [.event], .managed, 1, T.capture)] ∨
        (W'.callsOf ev k = [] ∧ W'.es.StoppedAt ev 1 T.capture) := by
  intro W' T
  obtain ⟨I, -, a, -, -, -, hc⟩ := attribute_called h ht he hn hos
  have hs := page_size ((h.steps ret [.mount els]).steps ret os)
  refine ⟨a.cell, fun ev u h1 h2 h3 => (hc ev).2 u h3 h2 ?_⟩
  have := reaches_target (W := W') (Nat.lt_of_lt_of_le (by decide) hs) ev T.capture
  rw [h1] at this; exact this

/-- **svelte-document.event**: an event of the type, dispatched on `document`, or one that bubbles to it,
    calls the current value of the handler expression exactly once, by a listener on `document` itself, unless
    a handler that was called before stopped the event. -/
theorem on_document (h : Reach ret W) {els : List (Host × List (SpItem U))} {items : List (SpItem U)}
    (ht : (.document, items) ∈ els) {n : String} {e : HExpr U} (he : .event n e ∈ items)
    (hn : startsWithOn n = true) {os : List (Op U)} (hos : ∀ o ∈ os, o ≠ .destroy W.insts.length) :
    let W' := steps ret (step ret W (.mount els)) os
    let T := eventAttributeTarget n
    ∃ k, ∀ (ev : Ev U) (u : U), (ev.target = 0 ∨ 0 ∈ nodesOf (W'.es.path ev) ∧ ev.bubbles = true) →
      ev.type = T.type → evalJ W'.vals e = .fn u →
      W'.callsOf ev k = [(.special 0 n, u, .node 0, [.event], .managed, 0, T.capture)] ∨
        (W'.callsOf ev k = [] ∧ W'.es.StoppedAt ev 0 T.capture) := by
  intro W' T
  obtain ⟨I, -, a, -, -, -, hc⟩ := attribute_called h ht he hn hos
  have hs := page_size ((h.steps ret [.mount els]).steps ret os)
  refine ⟨a.cell, fun ev u h1 h2 h3 => (hc ev).2 u h3 h2 ?_⟩
  rcases h1 with h1 | ⟨h1, h4⟩
  · have := reaches_target (W := W') (Nat.lt_of_lt_of_le (by decide) hs) ev T.capture
    rw [h1] at this; exact this
  · exact reaches_bubbling h1 h4 _

/-- **svelte-body.event**: the same for `svelte:body`, where the target is the body element that the document
    has when the instance is mounted, also when it gets another one later. -/
theorem on_body (h : Reach ret W) {els : List (Host × List (SpItem U))} {items : List (SpItem U)}
    (ht : (.body, items) ∈ els) {n : String} {e : HExpr U} (he : .event n e ∈ items)
    (hn : startsWithOn n = true) {os : List (Op U)} (hos : ∀ o ∈ os, o ≠ .destroy W.insts.length) :
    let W' := steps ret (step ret W (.mount els)) os
    let T := eventAttributeTarget n
    ∃ k, ∀ (ev : Ev U) (u : U),
      (ev.target = W.body ∨ W.body ∈ nodesOf (W'.es.path ev) ∧ ev.bubbles = true) →
      ev.type = T.type → evalJ W'.vals e = .fn u →
      W'.callsOf ev k = [(.special W.body n, u, .node W.body, [.event], .managed, W.body, T.capture)] ∨
        (W'.callsOf ev k = [] ∧ W'.es.StoppedAt ev W.body T.capture) := by
  intro W' T
  obtain ⟨I, -, a, -, -, -, hc⟩ := attribute_called h ht he hn hos
  have hs := page_size ((h.steps ret [.mount els]).steps ret os)
  refine ⟨a.cell, fun ev u h1 h2 h3 => (hc ev).2 u h3 h2 ?_⟩
  rcases h1 with h1 | ⟨h1, h4⟩
  · exact h1 ▸ reaches_target (W := W') (Nat.lt_of_lt_of_le (by decide) hs) ev _
  · exact reaches_bubbling h1 h4 _

/-- **svelte-body.event.non-bubbling**: an event of the type of the name that does not bubble, such as
    `mouseenter` or `mouseleave`, dispatched on the body element, calls the handler exactly once when no
    handler that is called stops it. -/
theorem body_non_bubbling (h : Reach ret W) {els : List (Host × List (SpItem U))} {items : List (SpItem U)}
    (ht : (.body, items) ∈ els) {n : String} {e : HExpr U} (he : .event n e ∈ items)
    (hn : startsWithOn n = true) {os : List (Op U)} (hos : ∀ o ∈ os, o ≠ .destroy W.insts.length)
    {ev : Ev U} {u : U} (_hb : ev.bubbles = false) (h1 : ev.target = W.body) :
    let W' := steps ret (step ret W (.mount els)) os
    let T := eventAttributeTarget n
    ev.type = T.type → evalJ W'.vals e = .fn u → (∀ c ∈ W'.hlog ev, W'.es.eff ev c.h = {}) →
    ∃ o ∈ (W'.fire ev).calls,
      o.key = (.special W.body n, u, .node W.body, [.event], .managed, W.body, T.capture) ∧
      ∃ I, W'.insts[W.insts.length]? = some I ∧ ∃ a ∈ I.handlers, W'.callsOf ev a.cell = [o.key] := by
  intro W' T h2 h3 hc
  have hs := page_size ((h.steps ret [.mount els]).steps ret os)
  exact calm_called h ht he hn hos h3 h2
    (h1 ▸ reaches_target (W := W') (Nat.lt_of_lt_of_le (by decide) hs) ev _) hc

/-- **svelte-window.event.current-handler**: after the variable `x` of the handler expression was assigned the
    function `u`, and then any operations that do not change `x`, a call of the listener is a call of `u`,
    and an event that reaches the target calls `u`; the functions that were the value before are not called. -/
theorem current_handler (h : Reach ret W) {els : List (Host × List (SpItem U))} {t : Host}
    {items : List (SpItem U)} (ht : (t, items) ∈ els) {n : String} {x : Nat}
    (he : .event n (.expr x) ∈ items) (hn : startsWithOn n = true) {os os2 : List (Op U)}
    (hos : ∀ o ∈ os, o ≠ .destroy W.insts.length) (hos2 : ∀ o ∈ os2, o ≠ .destroy W.insts.length) (u : U) :
    let W1 := step ret (steps ret (step ret W (.mount els)) os) (.set x (.fn u))
    let W' := steps ret W1 os2
    let y := t.node W.body
    let T := eventAttributeTarget n
    W'.vals x = W1.vals x →
    ∃ k, ∀ ev : Ev U, (∀ c ∈ W'.callsOf ev k, c.2.1 = u) ∧
      (ev.type = T.type → W'.es.Reaches ev y T.capture →
        W'.callsOf ev k = [(.special y n, u, .node y, [.event], .managed, y, T.capture)] ∨
          (W'.callsOf ev k = [] ∧ W'.es.StoppedAt ev y T.capture)) := by
  intro W1 W' y T hx
  have hW' : W' = steps ret (step ret W (.mount els)) (os ++ .set x (.fn u) :: os2) := by
    rw [steps_append]; rfl
  have hos' : ∀ o ∈ os ++ .set x (.fn u) :: os2, o ≠ .destroy W.insts.length := by
    intro o ho
    rcases List.mem_append.mp ho with ho | ho
    · exact hos o ho
    · rcases List.mem_cons.mp ho with rfl | ho
      · intro e; cases e
      · exact hos2 o ho
  obtain ⟨I, -, a, -, -, -, hc⟩ := attribute_called h ht he hn hos'
  rw [← hW'] at hc
  have hv : evalJ W'.vals (.expr x) = .fn u := by
    show W'.vals x = _
    rw [hx]; simp [W1, step, assign]
  refine ⟨a.cell, fun ev => ⟨fun c hcm => ?_, fun h1 h2 => (hc ev).2 u hv h1 h2⟩⟩
  obtain ⟨u', h1, -, -, h4⟩ := (hc ev).1 c hcm
  rw [hv] at h1; cases h1; rw [h4]

/-- **svelte-window.event.current-handler, a nullish value**: while the value of the handler expression is
    undefined or null, no event calls anything through the listener, and its handler function neither throws
    nor stops the event. -/
theorem nullish_ignored (h : Reach ret W) {els : List (Host × List (SpItem U))} {t : Host}
    {items : List (SpItem U)} (ht : (t, items) ∈ els) {n : String} {e : HExpr U} (he : .event n e ∈ items)
    (hn : startsWithOn n = true) {os : List (Op U)} (hos : ∀ o ∈ os, o ≠ .destroy W.insts.length) :
    let W' := steps ret (step ret W (.mount els)) os
    (evalJ W'.vals e = .undef ∨ evalJ W'.vals e = .null) →
    ∃ I, W'.insts[W.insts.length]? = some I ∧ ∃ a ∈ I.handlers, a.node = t.node W.body ∧ a.name = n ∧
      ∀ ev : Ev U, W'.callsOf ev a.cell = [] ∧
        ∀ c ∈ W'.hlog ev, isCellH a.cell c.h = true → W'.es.eff ev c.h = {} := by
  intro W' hv
  obtain ⟨I, hI, a, ha, h1, h2, h3, -⟩ := attribute_listener (ret := ret) ht he hn hos
  have hW' : WOK W' := reach_ok ret ((h.steps ret [.mount els]).steps ret os)
  have hval : W'.value a.cell = evalJ W'.vals e := by unfold World.value; rw [h3]
  refine ⟨I, hI, a, ha, h1, h2, fun ev => ⟨?_, fun c _ hk => ?_⟩⟩
  · rw [List.eq_nil_iff_forall_not_mem]
    intro c hc
    obtain ⟨u, hu, -⟩ := (listener_calls hW' ev (mem_handlers hI ha)).1 c hc
    rw [hval] at hu
    rcases hv with hv | hv <;> rw [hv] at hu <;> cases hu
  · obtain ⟨y, m, hg⟩ := isCellH_iff.mp hk
    exact eff_nullish W' ev (by rw [hg]) (by rw [hval]; exact hv)

omit [DecidableEq U] in
/-- **svelte-window.event.capture**: in every dispatch the calls of the listeners of `window` in the capture
    phase come before all calls of listeners of other nodes, in any phase, and before the calls of `window` in
    the bubble phase. With `attribute_called`: the attributes with the `capture` suffix are such listeners. -/
theorem window_capture_first (h : WOK W) (ev : Ev U) : ∃ A B, (W.fire ev).calls = A ++ B ∧
    (∀ o ∈ A, o.at_ = 1 ∧ o.capture = true) ∧ ∀ o ∈ B, o.at_ ≠ 1 ∨ o.capture = false := by
  have hp : PathOK (W.es.path ev) := eventPath_ok h.ok.page.doc ev.composed ev.target
  let E := W.page.doc.env (W.es.eff ev) ev.type ev.composed ev.target
  have hpE : PathOK E.path := hp
  -- on the log of handler functions
  suffices hl : ∃ A B, W.hlog ev = A ++ B ∧ (∀ c ∈ A, c.at_ = 1 ∧ c.capture = true) ∧
      ∀ c ∈ B, c.at_ ≠ 1 ∨ c.capture = false by
    obtain ⟨A, B, e, hA, hB⟩ := hl
    have hf := fire_calls h ev
    rw [e, List.filterMap_append] at hf
    obtain ⟨A', B', e1, e2, e3⟩ := List.map_eq_append_iff.mp hf
    have hv : ∀ (o : UCall U) (l : List (Call (H U))), o.key ∈ l.filterMap (W.view ev) →
        ∃ c ∈ l, o.at_ = c.at_ ∧ o.capture = c.capture := by
      intro o l ho
      obtain ⟨c, hc, hvc⟩ := List.mem_filterMap.mp ho
      refine ⟨c, hc, ?_⟩
      unfold World.view Pkg12Events02.view at hvc
      split at hvc
      · simp only [Option.some.injEq, UCall.key, Prod.mk.injEq] at hvc
        exact ⟨hvc.2.2.2.2.2.1.symm, hvc.2.2.2.2.2.2.symm⟩
      · cases hvc
    refine ⟨A', B', e1, fun o ho => ?_, fun o ho => ?_⟩
    · obtain ⟨c, hc, h1, h2⟩ := hv o A (by rw [← e2]; exact List.mem_map_of_mem ho)
      rw [h1, h2]; exact hA c hc
    · obtain ⟨c, hc, h1, h2⟩ := hv o B (by rw [← e3]; exact List.mem_map_of_mem ho)
      rw [h1, h2]; exact hB c hc
  have hlog : W.hlog ev = ((bubbleEntries E.path ev.bubbles).foldl (invokeNode E false) (afterCapture E {})).log := rfl
  obtain ⟨cs, e1, p1⟩ := foldN_calls E hpE false (bubbleEntries E.path ev.bubbles) (afterCapture E {})
  rw [hlog, e1]
  cases hN : E.path.length with
  | zero =>
    refine ⟨[], (afterCapture E {}).log ++ cs, rfl, by simp, fun c hc => ?_⟩
    rcases List.mem_append.mp hc with hc | hc
    · unfold afterCapture at hc; rw [hN] at hc; cases hc
    · exact .inr (p1 c hc).2.1
  | succ m =>
    have hrev : (List.range E.path.length).reverse = m :: (List.range m).reverse := by
      rw [hN, List.range_succ, List.reverse_append]; rfl
    have hcap : (afterCapture E {}).log =
        ((List.range m).reverse.foldl (invokeNode E true) (invokeNode E true (St.start {}) m)).log := by
      unfold afterCapture; rw [hrev]; rfl
    obtain ⟨c1, e2, p2⟩ := foldN_calls E hpE true [m] (St.start {})
    obtain ⟨c2, e3, p3⟩ := foldN_calls E hpE true (List.range m).reverse (invokeNode E true (St.start {}) m)
    have e2' : (invokeNode E true (St.start {}) m).log = c1 := by
      have : (invokeNode E true (St.start {}) m).log = (St.start {}).log ++ c1 := e2
      rw [this]; rfl
    rw [hcap, e3, e2']
    by_cases h1 : (nodesOf E.path)[m]? = some 1
    · refine ⟨c1, c2 ++ cs, by simp, fun c hc => ?_, fun c hc => ?_⟩
      · obtain ⟨⟨j, hj, hat⟩, a2, -⟩ := p2 c hc
        simp only [List.mem_singleton] at hj; subst hj
        rw [h1] at hat
        exact ⟨(Option.some.inj hat).symm, a2⟩
      · rcases List.mem_append.mp hc with hc | hc
        · obtain ⟨⟨j, hj, hat⟩, -, -⟩ := p3 c hc
          refine .inl fun e => ?_
          rw [e] at hat
          have := inj_of hpE.nodup hat h1
          simp only [List.mem_reverse, List.mem_range] at hj; omega
        · exact .inr (p1 c hc).2.1
    · -- `window` is not on the path: it could only be its last entry
      have hno : ∀ j : Nat, (nodesOf E.path)[j]? ≠ some 1 := by
        intro j hj
        have hjl : j < m + 1 := by rw [← hN]; simpa [nodesOf] using (List.getElem?_eq_some_iff.mp hj).1
        by_cases e : j = m
        · exact h1 (e ▸ hj)
        · have hm : m < (nodesOf E.path).length := by simp [nodesOf, hN]
          have hl := hpE.tail hj (List.getElem?_eq_getElem hm) rfl (by omega)
          exact h1 (by rw [List.getElem?_eq_getElem hm, hl])
      refine ⟨[], c1 ++ (c2 ++ cs), by simp, by simp, fun c hc => ?_⟩
      rcases List.mem_append.mp hc with hc | hc
      · obtain ⟨⟨j, -, hat⟩, -, -⟩ := p2 c hc
        exact .inl fun e => hno j (e ▸ hat)
      · rcases List.mem_append.mp hc with hc | hc
        · obtain ⟨⟨j, -, hat⟩, -, -⟩ := p3 c hc
          exact .inl fun e => hno j (e ▸ hat)
        · exact .inr (p1 c hc).2.1

/-- **svelte-window.event.capture**, for the attribute `on` + `t` + `capture` of `svelte:window`, for every
    type `t` but `gotpointer` and `lostpointer`. For every event of the type `t` whose path contains `window`,
    whether it bubbles or not, the calls of the dispatch are `A` and then `B`, where `A` are the calls of
    `window` in the capture phase and `B` those of all other nodes, in any phase, and of `window` in the bubble
    phase. The handler is called in `A`, exactly once, unless a handler that was called before stopped the
    event. -/
theorem window_capture_handler (h : Reach ret W) {els : List (Host × List (SpItem U))}
    {items : List (SpItem U)} (ht : (.window, items) ∈ els) {t : String} {e : HExpr U}
    (he : .event ("on" ++ (t ++ "capture")) e ∈ items) (hg : t ≠ "gotpointer") (hl : t ≠ "lostpointer")
    {os : List (Op U)} (hos : ∀ o ∈ os, o ≠ .destroy W.insts.length) :
    let W' := steps ret (step ret W (.mount els)) os
    ∃ k, ∀ (ev : Ev U) (u : U), ev.type = t → 1 ∈ nodesOf (W'.es.path ev) → evalJ W'.vals e = .fn u →
      ∃ A B, (W'.fire ev).calls = A ++ B ∧ (∀ o ∈ A, o.at_ = 1 ∧ o.capture = true) ∧
        (∀ o ∈ B, o.at_ ≠ 1 ∨ o.capture = false) ∧
        ((∃ o ∈ A, o.key = (.special 1 ("on" ++ (t ++ "capture")), u, .node 1, [.event], .managed, 1, true) ∧
            W'.callsOf ev k = [o.key]) ∨
          (W'.callsOf ev k = [] ∧ W'.es.StoppedAt ev 1 true)) := by
  intro W'
  have hn : startsWithOn ("on" ++ (t ++ "capture")) = true := by
    unfold startsWithOn
    rw [List.isPrefixOf_iff_prefix, String.toList_append]
    exact List.prefix_append _ _
  obtain ⟨I, -, a, -, -, -, hc⟩ := attribute_called h ht he hn hos
  have hW' : WOK W' := reach_ok ret ((h.steps ret [.mount els]).steps ret os)
  refine ⟨a.cell, fun ev u h1 h2 h3 => ?_⟩
  obtain ⟨A, B, e1, hA, hB⟩ := window_capture_first hW' ev
  refine ⟨A, B, e1, hA, hB, ?_⟩
  have hcalls := (hc ev).2 u h3
  rw [target_capture t hg hl] at hcalls
  rcases hcalls h1 (capture_reaches h2) with e2 | e2
  · left
    have hm := (callsOf_sublist hW' ev a.cell).subset (by rw [e2]; exact List.mem_singleton.mpr rfl)
    obtain ⟨o, ho, ho'⟩ := List.mem_map.mp hm
    refine ⟨o, ?_, ho', by rw [e2, ho']⟩
    rw [e1] at ho
    rcases List.mem_append.mp ho with ho | ho
    · exact ho
    · simp only [UCall.key, Prod.mk.injEq] at ho'
      rcases hB o ho with h4 | h4
      · exact absurd ho'.2.2.2.2.2.1 h4
      · rw [ho'.2.2.2.2.2.2] at h4; cases h4
  · exact .inr e2

/-- **svelte-window.event.teardown, svelte-document.event.teardown, svelte-body.event.teardown**: when the
    instance is destroyed, at any time after it was mounted, the listener of each of its event attributes is
    removed: no later event, after any further operations, calls anything through it. Other instances may have
    the same attribute; `special_calls` gives, for every call that comes from an event attribute of a special
    element, the instance that is not destroyed whose listener makes it. -/
theorem attribute_removed (h : Reach ret W) {els : List (Host × List (SpItem U))} {t : Host}
    {items : List (SpItem U)} (ht : (t, items) ∈ els) {n : String} {e : HExpr U} (he : .event n e ∈ items)
    (hn : startsWithOn n = true) {os : List (Op U)} (hos : ∀ o ∈ os, o ≠ .destroy W.insts.length) :
    let W' := steps ret (step ret W (.mount els)) os
    ∃ I, W'.insts[W.insts.length]? = some I ∧ ∃ a ∈ I.handlers, a.node = t.node W.body ∧ a.name = n ∧
      ∀ os' ev, let W2 := steps ret (step ret W' (.destroy W.insts.length)) os'
        W2.callsOf ev a.cell = [] ∧ ∀ z, ∀ l ∈ W2.page.ls z, isLis (eventAttributeTarget n).type
          (eventAttributeTarget n).capture a.cell l.lis = false := by
  intro W'
  obtain ⟨I, hI, a, ha, h1, h2, -, h4⟩ := attribute_listener (ret := ret) ht he hn hos
  have hr : Reach ret W' := (h.steps ret [.mount els]).steps ret os
  have hW' : WOK W' := reach_ok ret hr
  refine ⟨I, hI, a, ha, h1, h2, fun os' ev => ?_⟩
  intro W2
  have hW2 : WOK W2 := reach_ok ret ((hr.steps ret [.destroy W.insts.length]).steps ret os')
  have hgone : ∀ b ∈ W2.handlers, b.cell ≠ a.cell := by
    refine gone_steps ret os' _ (Nat.lt_of_lt_of_le h4 (step_cells ret W' _).1) ?_
    rw [destroy_handlers, ← set_handlers hI hW'.ok.nodup]
    intro b hb e
    have := (List.mem_filter.mp hb).2
    simp only [Bool.not_eq_true', ← Bool.not_eq_true, List.contains_iff_mem] at this
    exact this (List.mem_map.mpr ⟨a, ha, e.symm⟩)
  refine ⟨callsOf_gone hW2 ev hgone, fun z l hl => ?_⟩
  cases hk : isLis (eventAttributeTarget n).type (eventAttributeTarget n).capture a.cell l.lis with
  | false => rfl
  | true =>
    exfalso
    unfold isLis at hk
    split at hk
    · rename_i t' d g hg
      simp only [Bool.and_eq_true] at hk
      obtain ⟨b, hb, hbc, -⟩ := lis_of_cell hW2 hl hg hk.2
      exact hgone b hb hbc
    · cases hk

/-! ## Actions and attachments -/

/-- No effect of `bind:this` that has not run yet binds the variable `x`. -/
def Free (W : World U) (x : Nat) : Prop :=
  ∀ i j e, W.eff i j = some e → e.dir = .bindThis x → e.ran = true

omit [DecidableEq U] in
theorem mem_effsOf {b : Nat} {els : List (Host × List (SpItem U))} {t : Host} {items : List (SpItem U)}
    (ht : (t, items) ∈ els) {d : Dir U} (hd : d ∈ dirsOf items) :
    ∃ j : Nat, (effsOf b els)[j]? = some (DirEff.new (t.node b) d) :=
  List.mem_iff_getElem?.mp (List.mem_flatMap.mpr ⟨_, ht, List.mem_map_of_mem hd⟩)

theorem mount_eff (els : List (Host × List (SpItem U))) {j : Nat} {e : DirEff U}
    (hj : (effsOf W.body els)[j]? = some e) :
    (step ret W (.mount els)).eff W.insts.length j = some e := by
  simp only [step]; rw [mount_eff_new]; exact hj

theorem mount_trace (h : Reach ret W) (els : List (Host × List (SpItem U))) (j : Nat) :
    (step ret W (.mount els)).trace W.insts.length j = [] := by
  unfold World.trace
  rw [show (step ret W (.mount els)).log = W.log from (mount_insts W els).2.2]
  exact (reach_eok ret h).fresh _ j (Nat.le_refl _)

theorem mount_lt (els : List (Host × List (SpItem U))) :
    W.insts.length < (step ret W (.mount els)).insts.length := by
  simp only [step, (mount_insts W els).1, List.length_append, List.length_cons, List.length_nil]; omega

/-- An effect keeps its node and its directive until the instance is destroyed. -/
theorem eff_keeps : ∀ (os : List (Op U)) (W : World U) {i j : Nat} {e : DirEff U}, W.eff i j = some e →
    (∀ o ∈ os, o ≠ .destroy i) → ∃ e', (steps ret W os).eff i j = some e' ∧ e'.node = e.node ∧ e'.dir = e.dir
  | [], _, _, _, e, he, _ => ⟨e, he, rfl, rfl⟩
  | o :: os, W, i, j, e, he, h => by
    have h1 : ∃ e', (step ret W o).eff i j = some e' ∧ e'.node = e.node ∧ e'.dir = e.dir := by
      by_cases ho : o = .flush
      · subst ho
        obtain ⟨s, -, h2, -⟩ := flush_eff ret W (fun _ => True) trivial (fun _ _ _ _ _ _ _ _ _ => trivial) he
        refine ⟨_, h2, ?_, ?_⟩
        · rw [(userStep_same ret s _).1, (blockStep_same W.vals e).1]
        · rw [(userStep_same ret s _).2, (blockStep_same W.vals e).2.1]
      · obtain ⟨I, hI, -⟩ := eff_some.mp he
        exact ⟨e, by rw [(step_quiet ret W o (List.getElem?_eq_some_iff.mp hI).1 ho (h o (by simp)) j).1]; exact he,
          rfl, rfl⟩
    obtain ⟨e1, h2, h3, h4⟩ := h1
    obtain ⟨e2, h5, h6, h7⟩ := eff_keeps os _ h2 (fun o ho => h o (List.mem_cons_of_mem _ ho))
    exact ⟨e2, h5, h6.trans h3, h7.trans h4⟩

/-- The calls of an effect of a destroyed instance do not change. -/
theorem none_steps : ∀ (os : List (Op U)) (W : World U) {i : Nat}, i < W.insts.length → ∀ {j : Nat},
    W.eff i j = none → (steps ret W os).trace i j = W.trace i j
  | [], _, _, _, _, _ => rfl
  | o :: os, W, i, hi, j, h => by
    have h1 : (step ret W o).eff i j = none ∧ (step ret W o).trace i j = W.trace i j := by
      by_cases ho : o = .flush
      · subst ho; exact flush_none ret W h
      · by_cases ho2 : o = .destroy i
        · subst ho2
          obtain ⟨a, b⟩ := destroy_self W i j
          rw [h] at b
          exact ⟨a, by rw [show (step ret W (.destroy i)).trace i j = _ from b]; simp⟩
        · obtain ⟨a, b⟩ := step_quiet ret W o hi ho ho2 j
          exact ⟨a.trans h, b⟩
    have := none_steps os (step ret W o) (Nat.lt_of_lt_of_le hi (step_length ret W o)) h1.1
    exact this.trans h1.2

/-- The effect of an action that has run does nothing until it is destroyed. -/
theorem ran_steps : ∀ (os : List (Op U)) (W : World U) {i j : Nat} {e : DirEff U} {a : Nat} {arg : Option Nat},
    W.eff i j = some e → e.dir = .action a arg → e.ran = true → (∀ o ∈ os, o ≠ .destroy i) →
    (steps ret W os).eff i j = some e ∧ (steps ret W os).trace i j = W.trace i j
  | [], _, _, _, _, _, _, he, _, _, _ => ⟨he, rfl⟩
  | o :: os, W, i, j, e, a, arg, he, hd, hr, h => by
    have h1 : (step ret W o).eff i j = some e ∧ (step ret W o).trace i j = W.trace i j := by
      by_cases ho : o = .flush
      · subst ho
        obtain ⟨s, -, h2, h3⟩ := flush_eff ret W (fun _ => True) trivial (fun _ _ _ _ _ _ _ _ _ => trivial) he
        have hb : blockStep W.vals e = (e, W.vals, []) := by unfold blockStep; rw [hd]
        have hu : userStep ret s e = (e, s, []) := by unfold userStep; rw [hd]; simp [hr]
        rw [hb, hu] at h2 h3
        exact ⟨h2, by rw [show (step ret W .flush).trace i j = _ from h3]; simp⟩
      · obtain ⟨I, hI, -⟩ := eff_some.mp he
        obtain ⟨c, d⟩ := step_quiet ret W o (List.getElem?_eq_some_iff.mp hI).1 ho (h o (by simp)) j
        exact ⟨c.trans he, d⟩
    obtain ⟨c, d⟩ := ran_steps os _ h1.1 hd hr (fun o ho => h o (List.mem_cons_of_mem _ ho))
    exact ⟨c, d.trans h1.2⟩

/-- **A `use:` action on `svelte:window`, `svelte:document` or `svelte:body`** (svelte-window.action,
    svelte-document.action, svelte-body.action). `j` is the number of the directive in the instance (it has
    one by `mem_effsOf`); `os1` are any operations between the mount and the first flush, `os2` any operations
    after it, also further flushes, that do not destroy the instance.

    * The action is called exactly once, in the first flush, with the target as its node, and with the value of
      the parameter if there is one.
    * When the instance is destroyed, the destroy function that the call returned is called, exactly once, and
      after that nothing is called, whatever operations `os3` follow.

    The hypotheses `Free` say that the name of the action and the parameter are not variables that a
    `bind:this` assigns in this very flush. -/
theorem action_called (h : Reach ret W) {els : List (Host × List (SpItem U))} {j : Nat} {t : Host}
    {a : Nat} {arg : Option Nat} (hj : (effsOf W.body els)[j]? = some (.new (t.node W.body) (.action a arg)))
    {os1 os2 : List (Op U)} (h1 : ∀ o ∈ os1, o ≠ .flush ∧ o ≠ .destroy W.insts.length)
    (h2 : ∀ o ∈ os2, o ≠ .destroy W.insts.length) {u : U} :
    let W1 := steps ret (step ret W (.mount els)) os1
    let W2 := steps ret (step ret W1 .flush) os2
    let args := .node (t.node W.body) :: arg.toList.map W1.vals
    Free W1 a → (∀ b, arg = some b → Free W1 b) → W1.vals a = .fn u →
    W2.trace W.insts.length j = [.called u args] ∧
    ∀ os3, (steps ret (step ret W2 (.destroy W.insts.length)) os3).trace W.insts.length j =
      .called u args :: (ret u args).toList.map .cleaned := by
  intro W1 W2 args f1 f2 hv
  obtain ⟨a1, a2⟩ := quiet_steps ret os1 _ (mount_lt (ret := ret) els) h1 j
  have he1 : W1.eff W.insts.length j = some (.new (t.node W.body) (.action a arg)) := a1.trans (mount_eff els hj)
  have ht1 : W1.trace W.insts.length j = [] := a2.trans (mount_trace h els j)
  obtain ⟨s, ⟨hs1, hs2⟩, b1, b2⟩ := flush_eff ret W1 (fun s => s a = W1.vals a ∧ ∀ b, arg = some b → s b = W1.vals b)
    ⟨rfl, fun _ _ => rfl⟩ (fun i' j' e he x hx hr v ⟨q1, q2⟩ => by
      refine ⟨?_, fun b hb => ?_⟩
      · unfold assign
        rw [ite_eq_right (fun e2 => by have := f1 i' j' e he (by rw [hx, e2]); rw [hr] at this; cases this)]
        exact q1
      · unfold assign
        rw [ite_eq_right (fun e2 => by have := f2 b hb i' j' e he (by rw [hx, e2]); rw [hr] at this; cases this)]
        exact q2 b hb) he1
  have hargs : arg.toList.map s = arg.toList.map W1.vals := by
    cases arg with
    | none => rfl
    | some b => simp [hs2 b rfl]
  have hb : blockStep W1.vals (DirEff.new (t.node W.body) (.action a arg)) =
      (.new (t.node W.body) (.action a arg), W1.vals, []) := rfl
  have hu : userStep ret s (DirEff.new (t.node W.body) (.action a arg)) =
      (⟨t.node W.body, .action a arg, true, .undef, false, ret u args⟩, s, [.called u args]) := by
    unfold userStep DirEff.new
    simp only [Bool.false_eq_true, ite_false, hs1, hv, hargs]; rfl
  rw [hb, hu] at b1 b2
  rw [ht1] at b2
  obtain ⟨c1, c2⟩ := ran_steps (ret := ret) os2 (step ret W1 .flush) b1 rfl rfl h2
  have ht2 : W2.trace W.insts.length j = [.called u args] := c2.trans b2
  refine ⟨ht2, fun os3 => ?_⟩
  obtain ⟨d1, d2⟩ := destroy_self W2 W.insts.length j
  have hlen : W.insts.length < (step ret W2 (.destroy W.insts.length)).insts.length := by
    refine Nat.lt_of_lt_of_le ?_ (step_length ret W2 _)
    obtain ⟨I, hI, -⟩ := eff_some.mp c1
    exact (List.getElem?_eq_some_iff.mp hI).1
  rw [none_steps os3 _ hlen d1]
  show (W2.destroy W.insts.length).trace W.insts.length j = _
  rw [d2, ht2, show W2.eff W.insts.length j = _ from c1]; rfl

/-- **An attachment on `svelte:window`, `svelte:document` or `svelte:body`** (svelte-window.action,
    svelte-document.action, svelte-body.action): after a flush, the last call of the effect is that of the
    value `u` that the expression has, with the target as its only argument; and when it was the first flush
    since the mount, it is the only call. So a new value is applied by the next flush. -/
theorem attachment_called (h : Reach ret W) {els : List (Host × List (SpItem U))} {j : Nat} {t : Host}
    {f : HExpr U} (hj : (effsOf W.body els)[j]? = some (.new (t.node W.body) (.attach f)))
    {os : List (Op U)} (h1 : ∀ o ∈ os, o ≠ .destroy W.insts.length) {u : U} :
    let W1 := steps ret (step ret W (.mount els)) os
    evalJ W1.vals f = .fn u →
    (∃ pre, (step ret W1 .flush).trace W.insts.length j = pre ++ [.called u [.node (t.node W.body)]]) ∧
    ((∀ o ∈ os, o ≠ .flush) →
      (step ret W1 .flush).trace W.insts.length j = [.called u [.node (t.node W.body)]]) := by
  intro W1 hv
  have hr1 : Reach ret W1 := (h.steps ret [.mount els]).steps ret os
  obtain ⟨e1, he1, hn1, hd1⟩ := eff_keeps (ret := ret) os _ (mount_eff els hj) h1
  have hn1 : e1.node = t.node W.body := hn1
  have hd1 : e1.dir = .attach f := hd1
  obtain ⟨s, -, b1, b2⟩ := flush_eff ret W1 (fun _ => True) trivial (fun _ _ _ _ _ _ _ _ _ => trivial) he1
  have hok := (reach_eok ret (hr1.steps ret [.flush])).live _ _ _ b1
  -- the effect that calls the attachment has run for the current value
  have hlast : (userStep ret s (blockStep W1.vals e1).1).1.last = .fn u ∧
      (userStep ret s (blockStep W1.vals e1).1).1.pending = false := by
    have hbl : (blockStep W1.vals e1).1.last = .fn u := by
      unfold blockStep; rw [hd1]; simp only [hv]
      split
      · rename_i hh; exact hh.symm
      · rfl
    have hbd : (blockStep W1.vals e1).1.dir = .attach f := (blockStep_same W1.vals e1).2.1.trans hd1
    unfold userStep; rw [hbd]; simp only
    split
    · rename_i hp; exact ⟨hbl, by simpa using hp⟩
    · rw [hbl]; exact ⟨rfl, rfl⟩
  have hnode : (userStep ret s (blockStep W1.vals e1).1).1.node = t.node W.body := by
    rw [(userStep_same ret s _).1, (blockStep_same W1.vals e1).1, hn1]
  have hdir : (userStep ret s (blockStep W1.vals e1).1).1.dir = .attach f := by
    rw [(userStep_same ret s _).2, (blockStep_same W1.vals e1).2.1, hd1]
  constructor
  · obtain ⟨pre, hp, -⟩ := hok.current f hdir hlast.2 u hlast.1
    exact ⟨pre, by rw [← hnode]; exact hp⟩
  · intro hq
    obtain ⟨a1, a2⟩ := quiet_steps ret os _ (mount_lt (ret := ret) els) (fun o ho => ⟨hq o ho, h1 o ho⟩) j
    have he1' : W1.eff W.insts.length j = some (.new (t.node W.body) (.attach f)) := a1.trans (mount_eff els hj)
    rw [he1] at he1'; cases he1'
    have ht1 : W1.trace W.insts.length j = [] := a2.trans (mount_trace h els j)
    show (W1.flush ret).trace W.insts.length j = _
    rw [b2, ht1]
    have hb : blockStep W1.vals (DirEff.new (t.node W.body) (.attach f)) =
        (⟨t.node W.body, .attach f, false, .fn u, true, none⟩, W1.vals, []) := by
      unfold blockStep DirEff.new; simp only [hv, reduceCtorEq, ite_false]; rfl
    rw [hb]; rfl

/-- **The cleanup of an action or attachment on `svelte:window`, `svelte:document` or `svelte:body`**
    (svelte-window.action, svelte-document.action, svelte-body.action): when the instance is destroyed, at any
    time after its mount, and whatever operations `os3` follow, the calls of the effect satisfy `Proto` with
    nothing left to clean up. So every call got the target as its node (`Proto.args`), and the cleanup function
    that a call returned was called, exactly once, as the next call (`Proto.followed`). -/
theorem directive_cleaned (h : Reach ret W) {els : List (Host × List (SpItem U))} {j : Nat} {t : Host}
    {d : Dir U} (hj : (effsOf W.body els)[j]? = some (.new (t.node W.body) d))
    {os : List (Op U)} (h1 : ∀ o ∈ os, o ≠ .destroy W.insts.length) (os3 : List (Op U)) :
    let W' := steps ret (step ret W (.mount els)) os
    let l := (steps ret (step ret W' (.destroy W.insts.length)) os3).trace W.insts.length j
    Proto ret (t.node W.body) l none ∧
      (∀ u args, .called u args ∈ l → args.head? = some (.node (t.node W.body))) ∧
      (∀ A B u args c, l = A ++ .called u args :: B → ret u args = some c → ∃ B', B = .cleaned c :: B') := by
  intro W' l
  have hr : Reach ret W' := (h.steps ret [.mount els]).steps ret os
  obtain ⟨e, he, hn, -⟩ := eff_keeps (ret := ret) os _ (mount_eff els hj) h1
  obtain ⟨d1, d2⟩ := destroy_self W' W.insts.length j
  have hlen : W.insts.length < (step ret W' (.destroy W.insts.length)).insts.length := by
    refine Nat.lt_of_lt_of_le ?_ (step_length ret W' _)
    obtain ⟨I, hI, -⟩ := eff_some.mp he
    exact (List.getElem?_eq_some_iff.mp hI).1
  have hl : l = W'.trace W.insts.length j ++ e.cleanup.toList.map .cleaned := by
    show (steps ret (step ret W' (.destroy W.insts.length)) os3).trace W.insts.length j = _
    rw [none_steps os3 _ hlen d1]
    show (W'.destroy W.insts.length).trace W.insts.length j = _
    rw [d2, show W'.eff W.insts.length j = _ from he]
  have hp : Proto ret (t.node W.body) l none := by
    have := ((reach_eok ret hr).live _ _ _ he).proto.clean
    rw [hn] at this
    rw [hl]; exact this
  refine ⟨hp, hp.args, fun A B u args c hAB hc => ?_⟩
  rcases hp.followed (ret := ret) hAB hc with h | ⟨-, h⟩
  · exact h
  · cases h

/-- **Every `use:` directive of the three elements is applied** (svelte-window.action, svelte-document.action,
    svelte-body.action): `action_called` for a directive among the items of an element. `j` does not depend on
    the operations that follow. -/
theorem action_applied (h : Reach ret W) {els : List (Host × List (SpItem U))} {t : Host}
    {items : List (SpItem U)} (ht : (t, items) ∈ els) {a : Nat} {arg : Option Nat}
    (hi : .action a arg ∈ items) :
    ∃ j, ∀ (os1 os2 : List (Op U)), (∀ o ∈ os1, o ≠ .flush ∧ o ≠ .destroy W.insts.length) →
      (∀ o ∈ os2, o ≠ .destroy W.insts.length) → ∀ u : U,
      let W1 := steps ret (step ret W (.mount els)) os1
      let W2 := steps ret (step ret W1 .flush) os2
      let args := .node (t.node W.body) :: arg.toList.map W1.vals
      Free W1 a → (∀ b, arg = some b → Free W1 b) → W1.vals a = .fn u →
      W2.trace W.insts.length j = [.called u args] ∧
      ∀ os3, (steps ret (step ret W2 (.destroy W.insts.length)) os3).trace W.insts.length j =
        .called u args :: (ret u args).toList.map .cleaned := by
  obtain ⟨j, hj⟩ := mem_effsOf (b := W.body) ht (d := .action a arg) (List.mem_filterMap.mpr ⟨_, hi, rfl⟩)
  exact ⟨j, fun _ _ h1 h2 _ => action_called h hj h1 h2⟩

/-- **Every attach tag of the three elements is applied** (svelte-window.action, svelte-document.action,
    svelte-body.action): after a flush the last call is that of the current value with the target, and the only
    one if the flush was the first; and when the instance is destroyed, every call had the target as its node,
    and its cleanup function was called, exactly once, as the next call (`directive_cleaned`). -/
theorem attachment_applied (h : Reach ret W) {els : List (Host × List (SpItem U))} {t : Host}
    {items : List (SpItem U)} (ht : (t, items) ∈ els) {f : HExpr U} (hi : .attach f ∈ items) :
    ∃ j, ∀ os : List (Op U), (∀ o ∈ os, o ≠ .destroy W.insts.length) →
      let W1 := steps ret (step ret W (.mount els)) os
      (∀ u, evalJ W1.vals f = .fn u →
        (∃ pre, (step ret W1 .flush).trace W.insts.length j = pre ++ [.called u [.node (t.node W.body)]]) ∧
        ((∀ o ∈ os, o ≠ .flush) →
          (step ret W1 .flush).trace W.insts.length j = [.called u [.node (t.node W.body)]])) ∧
      ∀ os3, let l := (steps ret (step ret W1 (.destroy W.insts.length)) os3).trace W.insts.length j
        Proto ret (t.node W.body) l none ∧
        (∀ u args, .called u args ∈ l → args.head? = some (.node (t.node W.body))) ∧
        ∀ A B u args c, l = A ++ .called u args :: B → ret u args = some c → ∃ B', B = .cleaned c :: B' := by
  obtain ⟨j, hj⟩ := mem_effsOf (b := W.body) ht (d := .attach f) (List.mem_filterMap.mpr ⟨_, hi, rfl⟩)
  exact ⟨j, fun _ h1 => ⟨fun _ => attachment_called h hj h1, directive_cleaned h hj h1⟩⟩

/-! ## `bind:this` -/

/-- The variable is bound by a `bind:this` of these elements. -/
def binds (els : List (Host × List (SpItem U))) (x : Nat) : Prop := ∃ q ∈ els, .bindThis x ∈ q.2

omit [DecidableEq U] in
theorem effsOf_binds {b : Nat} {els : List (Host × List (SpItem U))} {e : DirEff U} {x : Nat}
    (he : e ∈ effsOf b els) (hd : e.dir = .bindThis x) :
    ∃ q ∈ els, .bindThis x ∈ q.2 ∧ e.node = q.1.node b ∧ e.ran = false := by
  obtain ⟨q, hq, he⟩ := List.mem_flatMap.mp he
  obtain ⟨d, hd', rfl⟩ := List.mem_map.mp he
  obtain ⟨i, hi, h⟩ := List.mem_filterMap.mp hd'
  have hd : d = .bindThis x := hd
  subst hd
  refine ⟨q, hq, ?_, rfl, rfl⟩
  split at h <;> first | (cases h; done) | (cases h; exact hi) | cases h

/-- The effects that bind `x` are those of the instance `i`, with the node `y`; `ran` tells whether they have
    run. -/
def Bound (W : World U) (i y x : Nat) (ran : Bool) : Prop :=
  (∃ j e, W.eff i j = some e ∧ e.dir = .bindThis x) ∧
    ∀ i' j e, W.eff i' j = some e → e.dir = .bindThis x → i' = i ∧ e.node = y ∧ e.ran = ran

/-- The operation is not one that changes the variable by itself or binds it again, and does not destroy the
    instance `i`. -/
def Leaves (i x : Nat) (o : Op U) : Prop :=
  o ≠ .destroy i ∧ (∀ v, o ≠ .set x v) ∧ ∀ els, o = .mount els → ¬ binds els x

omit [DecidableEq U] in
theorem eff_lt {i j : Nat} {e : DirEff U} (h : W.eff i j = some e) : i < W.insts.length := by
  obtain ⟨I, hI, -⟩ := eff_some.mp h
  exact (List.getElem?_eq_some_iff.mp hI).1

/-- The new effects of a `mount`, and the others. -/
theorem mount_eff_cases (els : List (Host × List (SpItem U))) {i j : Nat} {e : DirEff U}
    (h : (step ret W (.mount els)).eff i j = some e) :
    W.eff i j = some e ∨ i = W.insts.length ∧ e ∈ effsOf W.body els := by
  simp only [step] at h
  rcases Nat.lt_trichotomy i W.insts.length with hi | rfl | hi
  · rw [mount_eff_old W els hi] at h; exact .inl h
  · rw [mount_eff_new] at h; exact .inr ⟨rfl, List.mem_of_getElem? h⟩
  · unfold World.eff at h
    rw [List.getElem?_eq_none_iff.mpr (by rw [(mount_insts W els).1]; simp; omega)] at h; cases h

/-- What the teardown of an effect does to the variable `x`: `bind:this` sets it to null when it still has
    the node (sec-bindthis), and otherwise nothing changes it. -/
theorem teardown_null {x : Nat} (v : Nat → JS U) (e : DirEff U) (hd : e.dir = .bindThis x) (hr : e.ran = true)
    (hv : v x = .node e.node) : (teardownStep v e).2.1 x = .null := by
  obtain ⟨n, d, r, l, p, c⟩ := e
  simp only at hd hr hv; subst hd hr
  simp [teardownStep, hv, assign]

theorem teardown_same {x : Nat} (v : Nat → JS U) (e : DirEff U)
    (h : ¬ (e.dir = .bindThis x ∧ e.ran = true ∧ v x = .node e.node)) : (teardownStep v e).2.1 x = v x := by
  obtain ⟨n, d, r, l, p, c⟩ := e
  cases d with
  | bindThis z =>
    simp only [teardownStep]
    split
    · rename_i hc
      by_cases hx : x = z
      · subst hx; exact absurd ⟨rfl, hc⟩ h
      · unfold assign; exact ite_eq_right hx
    · rfl
  | _ => rfl

/-- The variable when an effect of `bind:this` of another variable is torn down. -/
theorem teardown_other {x : Nat} (P : JS U → Prop) (v : Nat → JS U) (e : DirEff U) (hd : e.dir ≠ .bindThis x)
    (h : P (v x)) : P ((teardownStep v e).2.1 x) := by
  rw [teardown_same v e (fun h' => hd h'.1)]; exact h

/-- An operation that leaves `x` alone keeps the effects that bind it, and the value of `x`, unless it is a
    flush of effects that have not run. -/
theorem bound_step {i y x : Nat} {r : Bool} (hb : Bound W i y x r) {o : Op U} (ho : Leaves i x o)
    (hr : r = true ∨ o ≠ .flush) :
    Bound (step ret W o) i y x r ∧ (step ret W o).vals x = W.vals x := by
  obtain ⟨⟨j, e, he, hd⟩, hall⟩ := hb
  have hsame : ∀ W' : World U, W'.insts = W.insts → W'.vals = W.vals → Bound W' i y x r ∧ W'.vals x = W.vals x := by
    intro W' h1 h2
    have he' : ∀ i j, W'.eff i j = W.eff i j := fun i j => by unfold World.eff; rw [h1]
    exact ⟨⟨⟨j, e, he' i j ▸ he, hd⟩, fun i' j' e' hh => hall i' j' e' (he' i' j' ▸ hh)⟩, by rw [h2]⟩
  cases o with
  | page o => exact hsame _ (plain_step ret W (o := .page o) rfl).1 (plain_step ret W (o := .page o) rfl).2.1
  | body z => exact hsame _ (plain_step ret W (o := .body z) rfl).1 (plain_step ret W (o := .body z) rfl).2.1
  | set z v =>
    have hz : x ≠ z := fun e2 => ho.2.1 v (by rw [e2])
    exact ⟨⟨⟨j, e, he, hd⟩, hall⟩, by simp only [step, assign]; rw [ite_eq_right hz]⟩
  | mount els =>
    refine ⟨⟨⟨j, e, ?_, hd⟩, fun i' j' e' hh hd' => ?_⟩, by
      rw [show (step ret W (.mount els)).vals = W.vals from (mount_insts W els).2.1]⟩
    · simp only [step]; rw [mount_eff_old W els (eff_lt he)]; exact he
    · rcases mount_eff_cases els hh with hh | ⟨-, hh⟩
      · exact hall i' j' e' hh hd'
      · obtain ⟨q, hq, hx, -⟩ := effsOf_binds hh hd'
        exact absurd ⟨q, hq, hx⟩ (ho.2.2 els rfl)
  | flush =>
    obtain rfl : r = true := hr.resolve_right (fun h => h rfl)
    have hQ : ∀ i' j' d, W.eff i' j' = some d → ∀ z, d.dir = .bindThis z → d.ran = false →
        ∀ v, v x = W.vals x → assign v z (.node d.node) x = W.vals x := by
      intro i' j' d hh z hz hran v hv
      unfold assign
      rw [ite_eq_right (fun e2 => ?_)]
      · exact hv
      · have := (hall i' j' d hh (by rw [hz, e2])).2.2; rw [hran] at this; cases this
    have heff : ∀ i' j' d, W.eff i' j' = some d → d.dir = .bindThis x → (W.flush ret).eff i' j' = some d := by
      intro i' j' d hh hz
      obtain ⟨s, -, h2, -⟩ := flush_eff ret W (fun _ => True) trivial (fun _ _ _ _ _ _ _ _ _ => trivial) hh
      have hran := (hall i' j' d hh hz).2.2
      rw [h2]; unfold blockStep userStep; simp [hz, hran]
    refine ⟨⟨⟨j, e, heff i j e he hd, hd⟩, fun i' j' e' hh hd' => ?_⟩, ?_⟩
    · cases h0 : W.eff i' j' with
      | none =>
        have := (flush_none ret W h0).1
        rw [show (step ret W .flush).eff i' j' = none from this] at hh; cases hh
      | some d =>
        obtain ⟨s, -, h2, -⟩ := flush_eff ret W (fun _ => True) trivial (fun _ _ _ _ _ _ _ _ _ => trivial) h0
        rw [show (step ret W .flush).eff i' j' = _ from h2] at hh
        have hdd : d.dir = .bindThis x := by
          cases hh
          rw [(userStep_same ret s _).2, (blockStep_same W.vals d).2.1] at hd'; exact hd'
        rw [← h2, heff i' j' d h0 hdd] at hh
        rw [← Option.some.inj hh]; exact hall i' j' d h0 hdd
    · -- the value: every user effect keeps it
      have h1 := travI_state blockStep (fun v => v x = W.vals x) W.insts 0 W.vals
        (fun _ _ d _ v hv => by rw [(blockStep_same v d).2.2.1]; exact hv) rfl
      refine travI_state (userStep ret) (fun v => v x = W.vals x) _ 0 _ ?_ h1
      intro I1 hI1 d hd1 v hv
      obtain ⟨n, hn⟩ := List.mem_iff_getElem?.mp hI1
      obtain ⟨m, hm⟩ := List.mem_iff_getElem?.mp hd1
      have hlt : n < W.insts.length := by
        have := (List.getElem?_eq_some_iff.mp hn).1
        rwa [travI_length] at this
      obtain ⟨J1, b1, -, b2, b3⟩ := travI_at blockStep (fun _ => True) W.insts 0 W.vals
        (fun _ _ _ _ _ _ => trivial) trivial n _ (List.getElem?_eq_getElem hlt)
      rw [hn] at b1; cases b1
      have hmlt : m < (W.insts[n]).effs.length := by rw [← b2]; exact (List.getElem?_eq_some_iff.mp hm).1
      obtain ⟨s, -, b4, -⟩ := b3 m _ (List.getElem?_eq_getElem hmlt)
      rw [hm] at b4; cases b4
      have he0 : W.eff n m = some (W.insts[n]).effs[m] :=
        eff_some.mpr ⟨_, List.getElem?_eq_getElem hlt, List.getElem?_eq_getElem hmlt⟩
      generalize (W.insts[n]).effs[m] = d0 at he0 ⊢
      obtain ⟨c1, c2, -, c4⟩ := blockStep_same s d0
      unfold userStep
      split
      · split
        · exact hv
        · split <;> exact hv
      · split
        · exact hv
        · split <;> exact hv
      · rename_i z hz
        split
        · exact hv
        · rename_i hran
          rw [c1]
          exact hQ n m d0 he0 z (by rw [← c2]; exact hz) (by rw [← c4]; simpa using hran) v hv
  | destroy i' =>
    have hne : i' ≠ i := fun e2 => ho.1 (by rw [e2])
    refine ⟨⟨⟨j, e, by simp only [step]; rw [(destroy_other W hne j).1]; exact he, hd⟩, fun k j' e' hh hd' => ?_⟩, ?_⟩
    · by_cases hk : i' = k
      · subst hk
        rw [show (step ret W (.destroy i')).eff i' j' = none from (destroy_self W i' j').1] at hh; cases hh
      · rw [show (step ret W (.destroy i')).eff k j' = _ from (destroy_other W hk j').1] at hh
        exact hall k j' e' hh hd'
    · simp only [step, World.destroy]
      split
      · rename_i I hI
        refine travE_state teardownStep (fun v => v x = W.vals x) i' I.effs 0 W.vals (fun d hd1 v hv => ?_) rfl
        refine teardown_other (fun w => w = W.vals x) v d (fun hz => ?_) hv
        obtain ⟨m, hm⟩ := List.mem_iff_getElem?.mp hd1
        exact hne (hall i' m d (eff_some.mpr ⟨I, hI, hm⟩) hz).1
      · rfl

/-- The first flush gives the variable the node. -/
theorem bound_flush {i y x : Nat} (hb : Bound W i y x false) :
    Bound (step ret W .flush) i y x true ∧ (step ret W .flush).vals x = .node y := by
  obtain ⟨⟨j, e, he, hd⟩, hall⟩ := hb
  have heff : ∀ i' j' d, W.eff i' j' = some d → d.dir = .bindThis x →
      (W.flush ret).eff i' j' = some { d with ran := true } := by
    intro i' j' d hh hz
    obtain ⟨s, -, h2, -⟩ := flush_eff ret W (fun _ => True) trivial (fun _ _ _ _ _ _ _ _ _ => trivial) hh
    have hran := (hall i' j' d hh hz).2.2
    rw [h2]; unfold blockStep userStep; simp [hz, hran]
  refine ⟨⟨⟨j, _, heff i j e he hd, hd⟩, fun i' j' e' hh hd' => ?_⟩, ?_⟩
  · cases h0 : W.eff i' j' with
    | none =>
      rw [show (step ret W .flush).eff i' j' = none from (flush_none ret W h0).1] at hh; cases hh
    | some d =>
      obtain ⟨s, -, h2, -⟩ := flush_eff ret W (fun _ => True) trivial (fun _ _ _ _ _ _ _ _ _ => trivial) h0
      rw [show (step ret W .flush).eff i' j' = _ from h2] at hh
      have hdd : d.dir = .bindThis x := by
        cases hh
        rw [(userStep_same ret s _).2, (blockStep_same W.vals d).2.1] at hd'; exact hd'
      rw [← h2, heff i' j' d h0 hdd] at hh
      cases hh
      obtain ⟨a1, a2, -⟩ := hall i' j' d h0 hdd
      exact ⟨a1, a2, rfl⟩
  · -- one user effect assigns the node, the others that assign the variable assign the same node
    have key : ∀ I1 ∈ (travI blockStep 0 W.insts W.vals).1, ∀ d ∈ I1.effs, d.dir = .bindThis x →
        d.node = y ∧ d.ran = false := by
      intro I1 hI1 d hd1 hz
      obtain ⟨n, hn⟩ := List.mem_iff_getElem?.mp hI1
      obtain ⟨m, hm⟩ := List.mem_iff_getElem?.mp hd1
      have hlt : n < W.insts.length := by
        have := (List.getElem?_eq_some_iff.mp hn).1
        rwa [travI_length] at this
      obtain ⟨J1, b1, -, b2, b3⟩ := travI_at blockStep (fun _ => True) W.insts 0 W.vals
        (fun _ _ _ _ _ _ => trivial) trivial n _ (List.getElem?_eq_getElem hlt)
      rw [hn] at b1; cases b1
      have hmlt : m < (W.insts[n]).effs.length := by rw [← b2]; exact (List.getElem?_eq_some_iff.mp hm).1
      obtain ⟨s, -, b4, -⟩ := b3 m _ (List.getElem?_eq_getElem hmlt)
      rw [hm] at b4; cases b4
      have he0 : W.eff n m = some (W.insts[n]).effs[m] :=
        eff_some.mpr ⟨_, List.getElem?_eq_getElem hlt, List.getElem?_eq_getElem hmlt⟩
      generalize (W.insts[n]).effs[m] = d0 at he0 hz ⊢
      obtain ⟨c1, c2, -, c4⟩ := blockStep_same s d0
      obtain ⟨-, a2, a3⟩ := hall n m d0 he0 (by rw [← c2]; exact hz)
      exact ⟨c1.trans a2, c4.trans a3⟩
    refine travI_reaches (userStep ret) (fun v => v x = .node y) _ 0 _ (fun I1 hI1 d hd1 v hv => ?_) ?_
    · unfold userStep
      split
      · split
        · exact hv
        · split <;> exact hv
      · split
        · exact hv
        · split <;> exact hv
      · rename_i z hz
        split
        · exact hv
        · show assign v z (.node d.node) x = _
          unfold assign
          by_cases hx : x = z
          · rw [ite_eq_left hx, (key I1 hI1 d hd1 (by rw [hz, hx])).1]
          · rw [ite_eq_right hx]; exact hv
    · obtain ⟨I, hI, hj⟩ := eff_some.mp he
      obtain ⟨I1, a1, -, -, a3⟩ := travI_at blockStep (fun _ => True) W.insts 0 W.vals
        (fun _ _ _ _ _ _ => trivial) trivial i I hI
      obtain ⟨s, -, a4, -⟩ := a3 j e hj
      have hz : (blockStep s e).1.dir = .bindThis x := (blockStep_same s e).2.1.trans hd
      refine ⟨I1, List.mem_of_getElem? a1, _, List.mem_of_getElem? a4, fun v => ?_⟩
      have := key I1 (List.mem_of_getElem? a1) _ (List.mem_of_getElem? a4) hz
      unfold userStep
      rw [hz]; simp only [this.2, Bool.false_eq_true, ite_false, assign, ite_true, this.1]

theorem bound_steps : ∀ (os : List (Op U)) (W : World U) {i y x : Nat} {r : Bool}, Bound W i y x r →
    (∀ o ∈ os, Leaves i x o) → (r = true ∨ ∀ o ∈ os, o ≠ .flush) →
    Bound (steps ret W os) i y x r ∧ (steps ret W os).vals x = W.vals x
  | [], _, _, _, _, _, hb, _, _ => ⟨hb, rfl⟩
  | o :: os, W, _, _, _, _, hb, h, hr => by
    obtain ⟨a, b⟩ := bound_step (ret := ret) hb (h o (by simp)) (hr.imp_right fun h => h o (by simp))
    obtain ⟨c, d⟩ := bound_steps os _ a (fun o ho => h o (List.mem_cons_of_mem _ ho))
      (hr.imp_right fun h o ho => h o (List.mem_cons_of_mem _ ho))
    exact ⟨c, d.trans b⟩

/-- **`bind:this` on `svelte:document`, `svelte:body` or `svelte:window`** (svelte-document.bind-this,
    svelte-body.bind-this). An instance is mounted whose element `t` binds the variable `x`, which no other
    element binds (`hx`, `hu`). Then, after the first flush and any operations that do not assign or bind `x`
    themselves and do not destroy the instance (`Leaves`), the variable has the target of the element: the
    document, `document.body` at the time of the mount, or the Window. And when the instance is destroyed, the
    variable becomes null. -/
theorem bind_this {els : List (Host × List (SpItem U))} {t : Host} {items : List (SpItem U)}
    (ht : (t, items) ∈ els) {x : Nat} (hb : .bindThis x ∈ items)
    (hx : ∀ i j e, W.eff i j = some e → e.dir ≠ .bindThis x) (hu : ∀ q ∈ els, .bindThis x ∈ q.2 → q.1 = t)
    {os1 os2 : List (Op U)} (h1 : ∀ o ∈ os1, Leaves W.insts.length x o ∧ o ≠ .flush)
    (h2 : ∀ o ∈ os2, Leaves W.insts.length x o) :
    let W' := steps ret (step ret (steps ret (step ret W (.mount els)) os1) .flush) os2
    W'.vals x = .node (t.node W.body) ∧ (step ret W' (.destroy W.insts.length)).vals x = .null := by
  intro W'
  have b0 : Bound (step ret W (.mount els)) W.insts.length (t.node W.body) x false := by
    constructor
    · obtain ⟨j, hj⟩ := mem_effsOf (b := W.body) ht (d := .bindThis x)
        (List.mem_filterMap.mpr ⟨_, hb, rfl⟩)
      exact ⟨j, _, mount_eff els hj, rfl⟩
    · intro i j e he hd
      rcases mount_eff_cases els he with he | ⟨rfl, he'⟩
      · exact absurd hd (hx i j e he)
      · obtain ⟨q, hq, h3, h4, h5⟩ := effsOf_binds he' hd
        exact ⟨rfl, by rw [h4, hu q hq h3], h5⟩
  obtain ⟨b1, -⟩ := bound_steps (ret := ret) os1 _ b0 (fun o ho => (h1 o ho).1) (.inr fun o ho => (h1 o ho).2)
  obtain ⟨b2, v2⟩ := bound_flush (ret := ret) b1
  obtain ⟨b3, v3⟩ := bound_steps (ret := ret) os2 _ b2 h2 (.inl rfl)
  have hv : W'.vals x = .node (t.node W.body) := v3.trans v2
  refine ⟨hv, ?_⟩
  obtain ⟨⟨j, e, he, hd⟩, hall⟩ := b3
  obtain ⟨I, hI, hj⟩ := eff_some.mp he
  simp only [step, World.destroy, show W'.insts[W.insts.length]? = some I from hI]
  refine travE_reaches teardownStep (fun v => v x = .null) W.insts.length I.effs 0 W'.vals
    (fun d _ v hn => ?_) (fun v => v x = .node (t.node W.body) ∨ v x = .null) (.inl hv)
    (fun d hd1 v hp => ?_) ⟨e, List.mem_of_getElem? hj, fun v hp => ?_⟩
  · show (teardownStep v d).2.1 x = .null
    rw [teardown_same v d (fun h => by rw [hn] at h; exact absurd h.2.2 (by simp))]; exact hn
  · show (teardownStep v d).2.1 x = _ ∨ (teardownStep v d).2.1 x = _
    by_cases hc : d.dir = .bindThis x ∧ d.ran = true ∧ v x = .node d.node
    · exact .inr (teardown_null v d hc.1 hc.2.1 hc.2.2)
    · rw [teardown_same v d hc]; exact hp
  · obtain ⟨-, a2, a3⟩ := hall _ j e he hd
    show (teardownStep v e).2.1 x = .null
    rcases hp with hp | hp
    · exact teardown_null v e hd a3 (by rw [a2]; exact hp)
    · rw [teardown_same v e (fun h => by rw [hp] at h; exact absurd h.2.2 (by simp))]; exact hp

/-! ## `class:` and `style:` directives -/

/-- The item is not a `class:` or `style:` directive. -/
def SpItem.plain : SpItem U → Bool
  | .classDir _ _ | .styleDir _ _ => false
  | _ => true

/-- The elements without their `class:` and `style:` directives. -/
def withoutClassStyle (els : List (Host × List (SpItem U))) : List (Host × List (SpItem U)) :=
  els.map fun q => (q.1, q.2.filter SpItem.plain)

omit [DecidableEq U] in
theorem addHosts_ignores : ∀ (els : List (Host × List (SpItem U))) (W : World U),
    addHosts (withoutClassStyle els) W = addHosts els W
  | [], _ => rfl
  | (t, items) :: els, W => by
    have h1 : eventsOf (items.filter SpItem.plain) = eventsOf items := by
      unfold eventsOf
      rw [List.filterMap_filter]
      congr 1; funext i; cases i <;> rfl
    have h2 : dirsOf (items.filter SpItem.plain) = dirsOf items := by
      unfold dirsOf
      rw [List.filterMap_filter]
      congr 1; funext i; cases i <;> rfl
    simp only [withoutClassStyle, List.map_cons, addHosts, h1, h2]
    rw [show List.map _ els = withoutClassStyle els from rfl, addHosts_ignores els]

/-- An operation without the `class:` and `style:` directives of the elements that it mounts. -/
def Op.withoutClassStyle : Op U → Op U
  | .mount els => .mount (Pkg16SpecialElements04.withoutClassStyle els)
  | o => o

/-- **svelte-window.class-directive-ignored, no observable effect**: `class:` and `style:` directives on
    `svelte:window`, `svelte:document` and `svelte:body` change nothing in any run: without them the page with
    its listeners, the variables, the calls and the instances are the same after every operation, so every
    event gives the same calls too. -/
theorem class_style_ignored (os : List (Op U)) (W : World U) :
    steps ret W (os.map Op.withoutClassStyle) = steps ret W os := by
  unfold steps
  induction os generalizing W with
  | nil => rfl
  | cons o os ih =>
    rw [List.map_cons, List.foldl_cons, List.foldl_cons, ih]
    congr 1
    cases o with
    | mount els => simp only [Op.withoutClassStyle, step, World.mount, addHosts_ignores]
    | _ => rfl

/-- The item of a start tag is a `class:` or `style:` directive. -/
def isClassStyle : SvelteCore.AttrItem → Bool
  | .directive d => d.kind == .class_ || d.kind == .style
  | _ => false

omit [DecidableEq U] in
/-- **svelte-window.class-directive-ignored, for the lowering of `render`**: the start tag of a
    `svelte:window`, `svelte:document` or `svelte:body` with `class:` and `style:` directives, whatever their
    names and values are, is lowered to the same listeners as without them, and fails when it fails without
    them. -/
theorem lowerTargetAttrs_ignores (items : List SvelteCore.AttrItem) :
    Lower.lowerTargetAttrs items = Lower.lowerTargetAttrs (items.filter fun i => !isClassStyle i) := by
  induction items with
  | nil => rfl
  | cons i items ih =>
    cases hi : isClassStyle i with
    | false =>
      rw [List.filter_cons_of_pos (by simp [hi])]
      simp only [Lower.lowerTargetAttrs, ih]
    | true =>
      rw [List.filter_cons_of_neg (by simp [hi]), ← ih]
      cases i with
      | directive d =>
        simp only [isClassStyle, Bool.or_eq_true] at hi
        have : d.kind = .class_ ∨ d.kind = .style := by
          rcases hi with hi | hi
          · left; revert hi; cases d.kind <;> first | (intro _; rfl) | (intro h; cases h)
          · right; revert hi; cases d.kind <;> first | (intro _; rfl) | (intro h; cases h)
        simp only [Lower.lowerTargetAttrs]
        rcases this with h | h <;> rw [h] <;> simp
      | _ => cases hi

end SvelteRender.Pkg16SpecialElements04
