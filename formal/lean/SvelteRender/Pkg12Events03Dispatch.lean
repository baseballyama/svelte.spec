/-
  Annex D.6 (SvelteRender), work package 12-events-03: what one attribute or key `s` of an element, with the
  listener or the delegated handler that it attached (`Att`), does in one dispatch on the page.

  * `log_site`: every call of a handler that comes from `s` is a call of the attached handler, on the node of
    `s`, for an event of its type, in its phase, made by the attached managed listener or by event delegation.
  * `att_managed`: an attached managed listener calls the handler once, unless the event was stopped before.
  * `att_delegated`: an attached delegated handler is called once by event delegation, unless the event was
    stopped before.
-/
import SvelteRender.Pkg12Events03Once
import SvelteRender.Pkg12Events03Elements

namespace SvelteRender.Pkg12Events03

open SvelteRender.BindEvents (Lis Call CallKind)
open SvelteRender.Pkg12Events01 SvelteRender.Pkg12Events02

variable {U : Type}

/-! ## Calls of a log -/

section

variable {V : Type}

/-- **Every call of a dispatch is that of a delegated handler, made by a listener that performs
    DispatchDelegated outside its node, or that of the handler of a listener of the type and the phase**
    (sec-event-delegation, sec-addmanagedlistener). -/
theorem dispatch_own (E : Env V) (h : PathOK E.path) (bubbles : Bool) (s : Slots) :
    ∀ c ∈ (Pkg12Events01.dispatch E bubbles s).log,
      (c.kind = .delegated ∧ c.capture = false ∧ E.deleg c.node = some c.h ∧ c.node ≠ c.at_ ∧
        c.node ∈ nodesOf E.path) ∨ c ∈ ownCalls E bubbles := by
  let Q : Call V → Prop := fun c => c.kind = .delegated ∧ c.capture = false ∧ E.deleg c.node = some c.h ∧
    c.node ≠ c.at_ ∧ c.node ∈ nodesOf E.path
  have hL : ∀ {j b : Nat}, (nodesOf E.path)[j]? = some b → ∀ (cap : Bool) (ls : List (Lis V)) (st : St V),
      ∀ c ∈ (ls.foldl (invokeI E j b cap) st).log, c ∈ st.log ∨ Q c ∨ c ∈ ls.flatMap (ownCall E b cap) := by
    intro j b hj cap ls
    induction ls with
    | nil => exact fun st c hc => .inl hc
    | cons l ls ih =>
      intro st c hc
      rcases ih _ c hc with hc | hc | hc
      · obtain ⟨R, M, e, hR, _, hM, _⟩ := invokeI_adds E h hj cap st l
        have hlog : (invokeI E j b cap st l).log = st.log ++ (R ++ M) := e.log
        rw [hlog] at hc
        rcases List.mem_append.mp hc with hc | hc
        · exact .inl hc
        rcases List.mem_append.mp hc with hc | hc
        · obtain ⟨a1, a2, a3, a4, i, hi, a5⟩ := hR c hc
          refine .inr (.inl ⟨a1, a2, a4, fun e => ?_, List.mem_of_getElem? a5⟩)
          rw [e, a3] at a5
          have := inj_of h.nodup a5 hj
          omega
        · rcases hM with rfl | rfl
          · cases hc
          · exact .inr (.inr (by rw [List.flatMap_cons]; exact List.mem_append_left _ hc))
      · exact .inr (.inl hc)
      · exact .inr (.inr (by rw [List.flatMap_cons]; exact List.mem_append_right _ hc))
  have hN : ∀ (cap : Bool) (js : List Nat) (st : St V),
      ∀ c ∈ (js.foldl (invokeNode E cap) st).log, c ∈ st.log ∨ Q c ∨ c ∈ own E js cap := by
    intro cap js
    induction js with
    | nil => exact fun st c hc => .inl hc
    | cons j js ih =>
      intro st c hc
      have e : own E (j :: js) cap = own E [j] cap ++ own E js cap := by simp [own]
      rw [e]
      rcases ih _ c hc with hc | hc | hc
      · unfold invokeNode at hc
        split at hc
        · exact .inl hc
        · split at hc
          · rename_i e he
            rcases hL (node_at he) cap _ st c hc with hc | hc | hc
            · exact .inl hc
            · exact .inr (.inl hc)
            · refine .inr (.inr (List.mem_append_left _ ?_))
              simpa [own, node_at he] using hc
          · exact .inl hc
      · exact .inr (.inl hc)
      · exact .inr (.inr (List.mem_append_right _ hc))
  intro c hc
  rcases hN false _ _ c hc with hc | hc | hc
  · rcases hN true _ _ c hc with hc | hc | hc
    · cases hc
    · exact .inl hc
    · exact .inr (List.mem_append_left _ hc)
  · exact .inl hc
  · exact .inr (List.mem_append_right _ hc)

theorem flatMap_single {α : Type} (a : List α) (j : Nat) : ∀ (js : List Nat), js.Nodup →
    js.flatMap (fun k => if k = j then a else []) = if j ∈ js then a else []
  | [], _ => by simp
  | k :: js, h => by
    rw [List.nodup_cons] at h
    rw [List.flatMap_cons, flatMap_single a j js h.2]
    by_cases e : k = j
    · subst e; simp [h.1]
    · have e' : ¬ j = k := fun h => e h.symm
      simp [e, e']

end

/-! ## The listeners that come from one source -/

theorem sel_listeners (E : Env (H U)) {s : Src} (hs : s ≠ .user) (b : Nat) (cap : Bool) :
    ∀ ls : List (PLis U), (∀ l ∈ ls, LisOK b l) →
      sel (fun h => h.src == s) ((ls.map (·.lis)).flatMap (ownCall E b cap)) =
        (ls.filter (isFrom s)).flatMap fun l => ownCall E b cap l.lis
  | [], _ => rfl
  | l :: ls, h => by
    have ih := sel_listeners E hs b cap ls fun l hl => h l (List.mem_cons_of_mem _ hl)
    have hl := h l (by simp)
    have hneg : isFrom s l = false →
        sel (fun h => h.src == s) (ownCall E b cap l.lis) = [] →
        sel (fun h => h.src == s) (((l :: ls).map (·.lis)).flatMap (ownCall E b cap)) =
          ((l :: ls).filter (isFrom s)).flatMap fun l => ownCall E b cap l.lis := by
      intro h1 h2
      rw [List.filter_cons_of_neg (by simp [h1]), List.map_cons, List.flatMap_cons, sel_append, h2, ih]
      rfl
    obtain ⟨lis, pas⟩ := l
    cases lis with
    | root t => exact hneg rfl rfl
    | native t c g =>
      have hu : g.src = .user := hl
      refine hneg rfl (sel_none fun c' hc => ?_)
      simp only [ownCall] at hc
      split at hc
      · simp only [List.mem_singleton] at hc; subst hc
        simp only [hu, beq_eq_false_iff_ne]; exact fun e => hs e.symm
      · cases hc
    | managed t c g =>
      by_cases e : g.src = s
      · rw [List.filter_cons_of_pos (by simp [isFrom, e]), List.map_cons, List.flatMap_cons,
          List.flatMap_cons, sel_append, ih]
        congr 1
        simp only [ownCall]; split <;> simp [sel, e]
      · refine hneg (by simp [isFrom, e]) (sel_none fun c' hc => ?_)
        simp only [ownCall] at hc
        split at hc
        · simp only [List.mem_singleton] at hc; subst hc; simpa using e
        · cases hc

/-- **A delegated handler on a page** (event.attach.delegated, event.spread.delegated): the delegated handler
    of an element `x` in the mount target `r` of a component runs exactly once for a new bubbling event whose
    path contains `x`, or a handler that is called before the listener of `r` has done its part stopped it.
    The invariant `DInv` of documents is enough. -/
theorem delegated_once {V : Type} {d : Doc V} (hd : DInv d) (fx : V → Eff) (ty : String) (composed : Bool)
    {t x r : Nat} (ht : t < d.size) {g : V} (hdel : (d.nd x).dels.lookup ty = some g)
    (hr : Runs (d.env fx ty composed t) x) (hin : InTarget d x r) (hr0 : r ≠ 0)
    (hx : x ∈ nodesOf (Pkg12Events01.eventPath d composed t)) :
    ran (Pkg12Events01.dispatch (d.env fx ty composed t) true {}).log x = [g] ∨
      (¬ Called (Pkg12Events01.dispatch (d.env fx ty composed t) true {}).log x ∧
        ∃ m, (nodesOf (Pkg12Events01.eventPath d composed t))[m]? = some r ∧
          PreventedAt fx (Pkg12Events01.eventPath d composed t) m
            (Pkg12Events01.dispatch (d.env fx ty composed t) true {}).log x) := by
  have hp := eventPath_ok hd composed t
  by_cases hc : Called (Pkg12Events01.dispatch (d.env fx ty composed t) true {}).log x
  · exact .inl (ran_eq _ hp true {} hdel hc)
  obtain ⟨hroot, l, hl, hb⟩ := hin
  obtain ⟨i, hi⟩ := List.mem_iff_getElem?.mp hx
  obtain ⟨h1, h2⟩ := below_on_path hd composed ht hb hl hi
  have hg : isGlobal r = false := by
    have := (hd.roots hroot).1
    simp only [isGlobal, Bool.or_eq_false_iff, beq_eq_false_iff_ne]; exact ⟨hr0, this⟩
  have hlen : 0 < l.length := List.length_pos_iff.mpr hl
  exact .inr ⟨hc, _, h1, (covered_or_prevented (d.env fx ty composed t) hp h1 hg
    ⟨_, hd.listens (by simp [listening, hroot]) (hd.dels hdel), rfl⟩ (by omega) h2 hi hr).resolve_left hc⟩

/-- `s` is the event attribute or the key `n` of the element `x`. -/
def Of (s : Src) (x : Nat) (n : String) : Prop := s = .attr x n ∨ s = .spread x n

theorem Of.ne_user {s : Src} {x : Nat} {n : String} (h : Of s x n) : s ≠ .user := by
  rcases h with rfl | rfl <;> simp

theorem of_lis {b : Nat} {l : PLis U} (h : LisOK b l) {t : String} {c : Bool} {g : H U}
    (hl : l.lis = .managed t c g) {x : Nat} {n : String} (hs : Of g.src x n) :
    x = b ∧ eventAttributeTarget n = ⟨t, c⟩ ∧ (c = true ∨ isDelegatedEventType t = false) := by
  unfold LisOK at h
  rw [hl] at h
  simp only at h
  rcases hs with hs | hs <;> (rw [hs] at h; exact ⟨h.1, h.2.1, h.2.2.1⟩)

theorem of_del {b : Nat} {t : String} {g : H U} (h : DelOK b t g) {x : Nat} {n : String}
    (hs : Of g.src x n) : x = b ∧ eventAttributeTarget n = ⟨t, false⟩ ∧ isDelegatedEventType t = true := by
  unfold DelOK at h
  rcases hs with hs | hs <;> (rw [hs] at h; exact h)

/-- What `s`, the event attribute or key `n` of the element `x`, has attached: with `g` the delegated
    handler of the element for the type, or one managed listener on the element for the type and the phase
    of EventAttributeTarget; with none nothing. -/
def Att (D : Page U) (x : Nat) (s : Src) (n : String) (g : Option (H U)) : Prop :=
  (∀ h, g = some h → h.src = s) ∧
  if delegates n then delOf D x (eventAttributeTarget n).type = g ∧ slot D x s = []
  else ∃ p, slot D x s =
    g.toList.map fun h => ⟨.managed (eventAttributeTarget n).type (eventAttributeTarget n).capture h, p⟩

variable {D : Page U} (hD : PReach D) (fx : H U → Eff) (ty : String) (composed bubbles : Bool) (t : Nat)
  (sl : Slots) {x : Nat} {s : Src} {n : String} (hs : Of s x n) {g : Option (H U)} (ha : Att D x s n g)

include hD hs in
/-- A listener that comes from `s` is on the node `x`. -/
theorem slot_node {b : Nat} (hb : b ≠ x) : slot D b s = [] := by
  unfold slot
  rw [List.filter_eq_nil_iff]
  intro l hl e
  unfold isFrom at e
  split at e
  · rename_i t c g hg
    have := of_lis ((preach_inv hD).lis b l hl) hg (x := x) (n := n) (by rw [beq_iff_eq.mp e]; exact hs)
    exact hb this.1.symm
  · cases e

/-- The calls of `ownCalls` of the handlers that come from `s`. -/
theorem sel_own {E : Env (H U)} (hE : E.nd = D.doc.nd) (hp : PathOK E.path) {j : Nat}
    (hj : (nodesOf E.path)[j]? = some x) (cap : Bool) {js : List Nat} (hjs : js.Nodup)
    (hD : PReach D) (hs : Of s x n) :
    sel (fun h => h.src == s) (own E js cap) =
      if j ∈ js then (slot D x s).flatMap fun l => ownCall E x cap l.lis else [] := by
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
      have : k ≠ j := by rintro rfl; rw [hj] at hk; cases hk
      simp [this, sel]
    | some b =>
      simp only
      have hi := preach_inv hD
      rw [hE, ← hi.sync b, sel_listeners E hs.ne_user b cap _ (hi.lis b)]
      by_cases e : k = j
      · subst e; rw [hj] at hk; cases hk; simp [slot]
      · have hb : b ≠ x := by rintro rfl; exact e (inj_of hp.nodup hk hj)
        rw [ite_eq_right e]
        show (slot D b s).flatMap _ = _
        rw [slot_node hD hs hb]; rfl

theorem nodup_bubbleEntries (path : List PEntry) (bubbles : Bool) : (bubbleEntries path bubbles).Nodup :=
  (List.filter_sublist).nodup List.nodup_range

include hD hs ha in
/-- **Every call of a handler that comes from the attribute or key `n` of `x`** is a call of the handler
    that is attached, with the node `x`, which is on the event path, for an event of exactly the type of
    EventAttributeTarget, and in its phase (event.attr.type, event.attr.capture); it is made by event
    delegation exactly when the type is delegated and there is no `capture` suffix (event.attach.delegated,
    event.attach.direct, event.spread.delegated). -/
theorem log_site : ∀ c ∈ (Pkg12Events01.dispatch (D.doc.env fx ty composed t) bubbles sl).log, c.h.src = s →
    g = some c.h ∧ c.node = x ∧ x ∈ nodesOf (Pkg12Events01.eventPath D.doc composed t) ∧
      eventAttributeTarget n = ⟨ty, c.capture⟩ ∧
      (delegates n = true ∧ c.kind = .delegated ∧ c.at_ ≠ x ∨
        delegates n = false ∧ c.kind = .managed ∧ c.at_ = x ∧ ∃ j,
          (nodesOf (Pkg12Events01.eventPath D.doc composed t))[j]? = some x ∧
            (c.capture = true ∨ j ∈ bubbleEntries (Pkg12Events01.eventPath D.doc composed t) bubbles)) := by
  have hi := preach_inv hD
  have hp := eventPath_ok hi.doc composed t
  intro c hc hcs
  rcases dispatch_own _ hp bubbles sl c hc with ⟨h1, h2, h3, h4, h5⟩ | ho
  · have h3' : (D.doc.nd c.node).dels.lookup ty = some c.h := h3
    obtain ⟨rfl, a2, a3⟩ := of_del (hi.del c.node (ty, c.h) (mem_of_lookup h3')) (n := n) (x := x)
      (by rw [hcs]; exact hs)
    simp only at a2 a3
    have hd : delegates n = true := by unfold delegates; rw [a2]; simp [a3]
    have ha2 := ha.2
    rw [ite_eq_left hd, a2] at ha2
    refine ⟨?_, rfl, h5, by rw [h2]; exact a2, .inl ⟨hd, h1, fun e => h4 e.symm⟩⟩
    rw [← ha2.1]; exact h3'
  · -- a call of the handler of a listener
    have key : ∀ (js : List Nat) (cap : Bool), c ∈ own (D.doc.env fx ty composed t) js cap →
        g = some c.h ∧ c.node = x ∧ eventAttributeTarget n = ⟨ty, c.capture⟩ ∧ delegates n = false ∧
          c.kind = .managed ∧ c.at_ = x ∧ c.capture = cap ∧ ∃ j ∈ js,
            (nodesOf (Pkg12Events01.eventPath D.doc composed t))[j]? = some x := by
      intro js cap hc
      unfold own at hc
      obtain ⟨j, hj, hc⟩ := List.mem_flatMap.mp hc
      split at hc
      · rename_i b hb
        obtain ⟨l, hl, hc⟩ := List.mem_flatMap.mp hc
        have hl' : l ∈ (D.doc.nd b).listeners := hl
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
            exact absurd (hcs.symm.trans hlo) hs.ne_user
          · cases hc
        | managed t' c' g' =>
          rw [e] at hc
          simp only [ownCall] at hc
          split at hc
          · rename_i ht
            simp only [List.mem_singleton] at hc; subst hc
            obtain ⟨rfl, rfl⟩ := ht
            simp only at hcs ⊢
            obtain ⟨rfl, a2, a3⟩ := of_lis hlo e (n := n) (x := x) (by rw [hcs]; exact hs)
            have hd : delegates n = false := by
              unfold delegates; rw [a2]
              rcases a3 with a3 | a3 <;> simp [a3]
            have ha2 := ha.2
            rw [ite_eq_right (by simp [hd])] at ha2
            obtain ⟨p, ha2⟩ := ha2
            have hm : pl ∈ slot D x s := List.mem_filter.mpr ⟨hpl, by simp [isFrom, e, hcs]⟩
            rw [ha2] at hm
            obtain ⟨h, hh, hm⟩ := List.mem_map.mp hm
            rw [← hm] at e
            cases e
            exact ⟨Option.mem_toList.mp hh, rfl, a2, hd, trivial, rfl, trivial, j, hj, hb⟩
          · cases hc
      · cases hc
    rcases List.mem_append.mp ho with ho | ho
    · obtain ⟨a1, a2, a3, a4, a5, a6, a7, j, _, hj⟩ := key _ _ ho
      exact ⟨a1, a2, List.mem_of_getElem? hj, a3, .inr ⟨a4, a5, a6, j, hj, .inl a7⟩⟩
    · obtain ⟨a1, a2, a3, a4, a5, a6, a7, j, hjb, hj⟩ := key _ _ ho
      exact ⟨a1, a2, List.mem_of_getElem? hj, a3, .inr ⟨a4, a5, a6, j, hj, .inr hjb⟩⟩

/-- **An attached managed listener calls the handler exactly once**, in the capture phase with a `capture`
    suffix and otherwise in the target and bubble phases (event.attr.capture, event.attach.direct,
    event.spread.delegated), for any handlers of the page; or an earlier handler stopped the event. -/
theorem att_managed {h : H U} (ha : Att D x s n (some h)) (hd : delegates n = false)
    (hD : PReach D) (hs : Of s x n) (hty : (eventAttributeTarget n).type = ty) {j : Nat}
    (hj : (nodesOf (Pkg12Events01.eventPath D.doc composed t))[j]? = some x)
    (hph : (eventAttributeTarget n).capture = true ∨
      j ∈ bubbleEntries (Pkg12Events01.eventPath D.doc composed t) bubbles) :
    let log := (Pkg12Events01.dispatch (D.doc.env fx ty composed t) bubbles sl).log
    sel (fun k => k.src == s) log = [⟨h, x, x, .managed, (eventAttributeTarget n).capture⟩] ∨
      (sel (fun k => k.src == s) log = [] ∧
        Prevented fx (Pkg12Events01.eventPath D.doc composed t) (eventAttributeTarget n).capture j log) := by
  have hi := preach_inv hD
  have hp := eventPath_ok hi.doc composed t
  have ha2 := ha.2
  rw [ite_eq_right (by simp [hd])] at ha2
  obtain ⟨p, ha2⟩ := ha2
  have ha2' : slot D x s = [⟨.managed ty (eventAttributeTarget n).capture h, p⟩] := by rw [ha2, hty]; rfl
  refine managed_outcome (D.doc.env fx ty composed t) hp bubbles sl (fun y k hk => ?_) hj ?_ hph ?_
  · rw [beq_eq_false_iff_ne]
    intro e
    have hk' : (D.doc.nd y).dels.lookup ty = some k := hk
    obtain ⟨_, a2, a3⟩ := of_del (hi.del y (ty, k) (mem_of_lookup hk')) (n := n) (x := x) (by rw [e]; exact hs)
    unfold delegates at hd; rw [a2] at hd; simp only at a3; simp [a3] at hd
  · have hm : (⟨.managed ty (eventAttributeTarget n).capture h, p⟩ : PLis U) ∈ slot D x s := by
      rw [ha2']; simp
    show _ ∈ (D.doc.nd x).listeners
    rw [← hi.sync x]
    exact List.mem_map.mpr ⟨_, (List.mem_filter.mp hm).1, rfl⟩
  · unfold ownCalls
    have hjl : j ∈ (List.range (D.doc.env fx ty composed t).path.length).reverse := by
      have := lt_of_get hj
      simp only [List.mem_reverse, List.mem_range]
      simpa [nodesOf, Doc.env] using this
    have hp' : PathOK (D.doc.env fx ty composed t).path := hp
    have hj' : (nodesOf (D.doc.env fx ty composed t).path)[j]? = some x := hj
    have hrev : (List.range (D.doc.env fx ty composed t).path.length).reverse.Nodup :=
      List.pairwise_reverse.mpr (List.Pairwise.imp (fun h e => h e.symm) List.nodup_range)
    have hE : (D.doc.env fx ty composed t).type = ty := rfl
    rw [sel_append, sel_own rfl hp' hj' true hrev hD hs,
      sel_own rfl hp' hj' false (nodup_bubbleEntries _ _) hD hs, ite_eq_left hjl, ha2']
    simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil, ownCall, hE, true_and]
    cases hc : (eventAttributeTarget n).capture with
    | true => simp
    | false =>
      have hj2 : j ∈ bubbleEntries (D.doc.env fx ty composed t).path bubbles :=
        hph.resolve_left (by simp [hc])
      simp [hj2]

/-- **An attached delegated handler is called exactly once by event delegation**, for a bubbling event whose
    path contains the element, in the mount target of a component (event.attach.delegated,
    event.spread.delegated), for any handlers of the page; or an earlier handler stopped the event. -/
theorem att_delegated {h : H U} (ha : Att D x s n (some h)) (hd : delegates n = true)
    (hD : PReach D) (hs : Of s x n) (hty : (eventAttributeTarget n).type = ty) (ht : t < D.doc.size)
    (hx : x ∈ nodesOf (Pkg12Events01.eventPath D.doc composed t)) {r : Nat} (hin : InTarget D.doc x r)
    (hr : r ≠ 0) (hrun : Runs (D.doc.env fx ty composed t) x) :
    let log := (Pkg12Events01.dispatch (D.doc.env fx ty composed t) true {}).log
    (∃ b, b ≠ x ∧ sel (fun k => k.src == s) log = [⟨h, x, b, .delegated, false⟩]) ∨
      (sel (fun k => k.src == s) log = [] ∧
        ∃ m, (nodesOf (Pkg12Events01.eventPath D.doc composed t))[m]? = some r ∧
          PreventedAt fx (Pkg12Events01.eventPath D.doc composed t) m log x) := by
  intro log
  have hi := preach_inv hD
  have ha2 := ha.2
  rw [ite_eq_left hd, hty] at ha2
  have hsite := log_site hD fx ty composed true t {} hs ha
  have hsel : sel (fun k => k.src == s) log = (dcalls log).filter fun c => c.node == x := by
    unfold sel dcalls
    rw [List.filter_filter]
    apply List.filter_congr
    intro c hc
    rw [Bool.eq_iff_iff]
    simp only [beq_iff_eq, Bool.and_eq_true]
    constructor
    · intro e
      obtain ⟨_, b2, _, _, b5⟩ := hsite c hc e
      refine ⟨b2, ?_⟩
      rcases b5 with ⟨_, b, _⟩ | ⟨b, _⟩
      · exact b
      · rw [hd] at b; cases b
    · rintro ⟨e1, e2⟩
      have := (calls_good _ (eventPath_ok hi.doc composed t) true {} c hc e2).1
      rw [e1] at this
      have h' : delOf D x ty = some c.h := this
      rw [ha2.1] at h'
      cases h'
      exact ha.1 _ rfl
  rcases delegated_once hi.doc fx ty composed ht ha2.1 hrun hin hr hx with e | e
  · refine .inl ?_
    have e' : ((dcalls log).filter fun c => c.node == x).map (·.h) = [h] := e
    rw [← hsel] at e'
    obtain ⟨c, hc, hch⟩ := List.map_eq_singleton_iff.mp e'
    have hm : c ∈ sel (fun k => k.src == s) log := by rw [hc]; simp
    obtain ⟨m1, m2⟩ := List.mem_filter.mp hm
    obtain ⟨_, b2, _, b4, b5⟩ := hsite c m1 (by simpa using m2)
    rcases b5 with ⟨_, b6, b7⟩ | ⟨b, _⟩
    · refine ⟨c.at_, b7, ?_⟩
      have hcap : c.capture = false := by
        unfold delegates at hd; rw [b4] at hd
        cases hcc : c.capture with
        | false => rfl
        | true => rw [hcc] at hd; cases hd
      rw [hc]
      obtain ⟨c1, c2, c3, c4, c5⟩ := c
      simp only at hch b2 b6 hcap ⊢
      rw [hch, b2, b6, hcap]
    · rw [hd] at b; cases b
  · refine .inr ⟨?_, e.2⟩
    rw [hsel, List.filter_eq_nil_iff]
    intro c hc hcx
    exact e.1 (List.mem_map.mpr ⟨c, hc, by simpa using hcx⟩)

end SvelteRender.Pkg12Events03
