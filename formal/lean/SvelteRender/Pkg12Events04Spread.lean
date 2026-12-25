/-
  Annex D.6 (SvelteRender), work package 12-events-04: elements whose attributes are applied together as one
  merged object (sec-event-spread): elements with a spread attribute, and `svelte:element`.

  * `applySpread_lis`: ApplySpreadAttributes with ApplySpreadEventHandler gives an element exactly one listener
    for each event key whose value is neither undefined nor null, and none for the others.
  * `MEl`: this holds for the listeners and the merged object of an element in every state, and no event key is
    set as a content attribute.
  * `Applied`: the merged object has the values of an evaluation of the attributes of the element, whose recorded
    reads are the dependencies of the effect that applied them.
  * `merged_moves`: the invariant of all elements and effects.
-/
import SvelteRender.Pkg12Events04Reqs
import SvelteRender.Rows1112AllForward

namespace SvelteRender.Pkg12Events04

open SvelteRender.Pkg12Events02 (eventAttributeTarget isDelegatedEventType)
open SvelteRender.Unify.Spread
open SvelteRender.BindEventsExt.Markup (Obj oget oset ohas merge withRemoved oget_oset)
open SvelteRender.Rows1112All (EvKey step6_ev fold_ev)

variable {P : Pr}

theorem evKey_iff (k : String) : evKey k = true ↔ "on".toList <+: k.toList := by
  unfold evKey; exact String.startsWith_string_iff

theorem evKey_on : evKey "on" = true := (evKey_iff _).mpr (List.prefix_refl _)

theorem ev_key {k : String} (h : evKey k = true) : EvKey k := by
  refine ⟨h, ?_, ?_, ?_, ?_, ?_⟩
  · rintro rfl; rw [evKey_iff] at h; revert h; decide
  · rintro rfl; rw [evKey_iff] at h; revert h; decide
  · rintro rfl; rw [evKey_iff] at h; revert h; decide
  · rintro rfl; rw [evKey_iff] at h; revert h; decide
  · cases hd : k.startsWith "$$" with
    | false => rfl
    | true =>
      unfold evKey at h
      rw [String.startsWith_string_iff] at h hd
      obtain ⟨a, ha⟩ := h
      obtain ⟨b, hb⟩ := hd
      rw [← ha] at hb
      simp at hb

/-! ## The event handlers of one application -/

/-- The listeners for the key `k` with the value `v` (sec-applyspreadeventhandler): none when `v` is undefined or
    null; otherwise one, delegated or managed by the name of the key, which calls `v`, or reads the current value
    of the key. -/
def lisFor (k : String) (v : Val) : List Lis :=
  if v.nullish then [] else [lisOf k (if delegates k then .value v else .current k)]

theorem spreadEv_filter (pv : String → Val) (ls : List Lis) (k0 : String) (v : Val) (k : String)
    (h : ls.filter (·.key == k) = lisFor k (pv k)) :
    (spreadEv pv ls (k0, v)).filter (·.key == k) = if k0 = k then lisFor k v else lisFor k (pv k) := by
  have hn : ∀ (ls : List Lis), (ls.filter (fun l => l.key != k)).filter (·.key == k) = [] := fun ls => by
    rw [List.filter_filter, List.filter_eq_nil_iff]; intro l _; simp
  have ho : ∀ (ls : List Lis), k0 ≠ k → (ls.filter (fun l => l.key != k0)).filter (·.key == k) =
      ls.filter (·.key == k) := fun ls e => by
    rw [List.filter_filter]
    apply List.filter_congr
    intro l _
    by_cases hl : l.key = k
    · simp [hl, Ne.symm e]
    · simp [hl]
  have hone : ∀ (j : String) (f : HFn), [lisOf j f].filter (·.key == k) = if j = k then [lisOf j f] else [] :=
    fun j f => by
      by_cases e : j = k <;> simp [lisOf, e]
  unfold spreadEv
  dsimp only
  by_cases e : k0 = k
  · subst e
    simp only [↓reduceIte]
    by_cases hd : delegates k0 = true
    · simp only [hd, ↓reduceIte, List.filter_append, hn, List.nil_append]
      unfold lisFor
      by_cases hv : v.nullish = true
      · simp [hv]
      · simp [hv, hd, lisOf]
    · simp only [hd, Bool.false_eq_true, ↓reduceIte]
      by_cases hp : (pv k0).nullish = true
      · have h' : ls.filter (·.key == k0) = [] := by rw [h]; simp [lisFor, hp]
        by_cases hv : v.nullish = true
        · simp [hp, hv, h', lisFor]
        · simp [hp, hv, h', lisFor, hd, lisOf, List.filter_append]
      · by_cases hv : v.nullish = true
        · simp only [hp, hv, Bool.not_false, Bool.not_true, Bool.false_eq_true, ↓reduceIte, hn]
          simp [lisFor, hv]
        · simp only [hp, hv, Bool.not_false, ↓reduceIte, h]
          simp [lisFor, hv, hp, hd]
  · simp only [e, ↓reduceIte]
    by_cases hd : delegates k0 = true
    · simp only [hd, ↓reduceIte, List.filter_append, ho _ e, h]
      split
      · simp
      · rw [hone]; simp [e]
    · simp only [hd, Bool.false_eq_true, ↓reduceIte]
      split
      · split
        · exact h
        · rw [ho _ e]; exact h
      · split
        · exact h
        · rw [List.filter_append, hone, h]; simp [e]

/-- Event handlers of other keys do not change the listeners of a key. -/
theorem spreadEvs_other (pv : String → Val) (k : String) : ∀ (ps : List (String × Val)),
    (∀ p ∈ ps, p.1 ≠ k) → ∀ ls, (ps.foldl (spreadEv pv) ls).filter (·.key == k) = ls.filter (·.key == k)
  | [], _, _ => rfl
  | (j, v) :: ps, h, ls => by
    have hj : j ≠ k := h (j, v) (List.mem_cons_self ..)
    rw [List.foldl_cons, spreadEvs_other pv k ps (fun p hp => h p (List.mem_cons_of_mem _ hp))]
    have ho : (ls.filter (fun l => l.key != j)).filter (·.key == k) = ls.filter (·.key == k) := by
      rw [List.filter_filter]
      apply List.filter_congr
      intro l _
      by_cases hl : l.key = k
      · simp [hl, Ne.symm hj]
      · simp [hl]
    have hone : ∀ (f : HFn), [lisOf j f].filter (·.key == k) = [] := fun f => by simp [lisOf, hj]
    unfold spreadEv
    dsimp only
    repeat' split
    all_goals first | rfl | exact ho | (rw [List.filter_append, ho]; first | (rw [hone, List.append_nil]) | simp) |
      (rw [List.filter_append, hone, List.append_nil])

/-- The event handlers among the operations. -/
def evs (os : List (Unify.Spread.Op Val)) : List (String × Val) := os.filterMap eventOf

theorem stepKM_noEvent (s : ElS Val) (k : String) (v pv : Val) :
    ∀ a ∈ stepKM so ek s k v pv, ∀ w, a ≠ .event w := by
  intro a ha w e
  subst e
  unfold stepKM at ha
  dsimp only at ha
  repeat' split at ha
  all_goals simp_all

/-- Step 6 for a key that is no event key applies no event handler. -/
theorem step6_noEvent (s : ElS Val) (prev : Obj Val) (k : String) (v : Val) (hk : evKey k = false) :
    ∀ a ∈ step6 so ek s prev k v, ∀ w, a ≠ .event w := by
  intro a ha w e
  unfold step6 at ha
  dsimp only at ha
  repeat' split at ha
  all_goals first
    | (rename_i h; exact absurd (hk.symm.trans h) (by decide))
    | (exact absurd e (stepKM_noEvent s k v _ a ha w))
    | (simp only [List.mem_singleton] at ha; subst ha; cases e)
    | (cases ha)

/-- The operations of one entry of the merged object: the event handler of an event key, if its value changed. -/
theorem doKey_evs (s : ElS Val) (prev : Obj Val) (k : String) (v : Val) :
    ∃ os, doKey so ek prev s (k, v) = performAll s os ∧ (∀ o ∈ os, o.key = k) ∧
      (evKey k = false → evs os = []) ∧
      (evKey k = true → (evs os = [(k, v)] ∨ (evs os = [] ∧ v = valOf prev k)) ∧ ∀ o ∈ os, o.act = .event v) := by
  refine ⟨(step6 so ek s prev k v).map fun a => ⟨k, a⟩, rfl, fun o ho => ?_, fun hk => ?_, fun hk => ?_⟩
  · obtain ⟨a, _, rfl⟩ := List.mem_map.mp ho; rfl
  · unfold evs
    rw [List.filterMap_eq_nil_iff]
    intro o ho
    obtain ⟨a, ha, rfl⟩ := List.mem_map.mp ho
    have := step6_noEvent s prev k v hk a ha
    unfold eventOf
    split
    · rename_i w hw; exact absurd hw (this w)
    · rfl
  · rw [step6_ev so ek s prev k v (ev_key hk)]
    split
    · rename_i h
      simp only [Bool.and_eq_true] at h
      refine ⟨.inr ⟨rfl, ?_⟩, fun o ho => (by cases ho)⟩
      simpa [so, valOf] using h.1
    · exact ⟨.inl rfl, fun o ho => by simp only [List.map_cons, List.map_nil, List.mem_singleton] at ho; rw [ho]⟩

theorem evs_append (a b : List (Unify.Spread.Op Val)) : evs (a ++ b) = evs a ++ evs b := List.filterMap_append

/-- The operations of all entries of a merged object. -/
theorem fold_evs (prev : Obj Val) (k : String) (hk : evKey k = true) :
    ∀ (es : List (String × Val)) (s : ElS Val), Keyed es →
      ∃ os, es.foldl (doKey so ek prev) s = performAll s os ∧
        (∀ o ∈ os, o.key ∈ es.map (·.1) ∧ (evKey o.key = true → ∃ v, o.act = .event v)) ∧
        ∀ ls, ls.filter (·.key == k) = lisFor k (valOf prev k) →
          ((evs os).foldl (spreadEv (valOf prev)) ls).filter (·.key == k) =
            lisFor k ((oget es k).getD (valOf prev k))
  | [], s, _ => ⟨[], rfl, fun o ho => (by cases ho), fun ls h => h⟩
  | (j, v) :: es, s, hn => by
    simp only [Keyed, List.map_cons, List.nodup_cons] at hn
    obtain ⟨o1, h1, h2, h3, h4⟩ := doKey_evs s prev j v
    obtain ⟨o2, h5, h6, h7⟩ := fold_evs prev k hk es (performAll s o1) hn.2
    refine ⟨o1 ++ o2, ?_, fun o ho => ?_, fun ls hl => ?_⟩
    · rw [List.foldl_cons, h1, h5]; unfold performAll; rw [List.foldl_append]
    · rcases List.mem_append.mp ho with ho | ho
      · refine ⟨by rw [h2 o ho]; exact List.mem_cons_self .., fun he => ⟨v, ?_⟩⟩
        rw [h2 o ho] at he
        exact (h4 he).2 o ho
      · exact ⟨List.mem_cons_of_mem _ (h6 o ho).1, (h6 o ho).2⟩
    · rw [evs_append, List.foldl_append]
      by_cases e : j = k
      · subst e
        have hno : oget es j = none := by
          cases hg : oget es j with
          | none => rfl
          | some w =>
            have := has_of_oget es j w hg
            simp only [ohas, List.any_eq_true, beq_iff_eq] at this
            obtain ⟨q, hq, hqk⟩ := this
            exact absurd (List.mem_map.mpr ⟨q, hq, hqk⟩) hn.1
        have hg : oget ((j, v) :: es) j = some v := by simp [oget]
        rw [hg, Option.getD_some]
        -- the rest of the entries has another key
        have hrest : ∀ ls, ((evs o2).foldl (spreadEv (valOf prev)) ls).filter (·.key == j) =
            ls.filter (·.key == j) := by
          have hk2 : ∀ p ∈ evs o2, p.1 ≠ j := fun p hp => by
            obtain ⟨o, ho, hop⟩ := List.mem_filterMap.mp hp
            unfold eventOf at hop
            split at hop
            · cases hop; exact fun e => hn.1 (e ▸ (h6 o ho).1)
            · cases hop
          intro ls
          exact spreadEvs_other _ j _ hk2 ls
        rw [hrest]
        rcases (h4 hk).1 with e1 | ⟨e1, e2⟩
        · rw [e1]
          simp only [List.foldl_cons, List.foldl_nil]
          rw [spreadEv_filter _ _ _ _ _ hl]; simp
        · rw [e1, e2]; exact hl
      · have hg : oget ((j, v) :: es) k = oget es k := by simp [oget, e]
        rw [hg]
        apply h7
        by_cases hj : evKey j = true
        · rcases (h4 hj).1 with e1 | ⟨e1, _⟩
          · rw [e1]
            simp only [List.foldl_cons, List.foldl_nil]
            rw [spreadEv_filter _ _ _ _ _ hl]; simp [e]
          · rw [e1]; exact hl
        · rw [h3 (by simpa using hj)]; exact hl

/-! ## The invariant of an element with a merged object -/

/-- The listeners and the merged object of an element agree: an event key whose value is neither undefined nor
    null has exactly one listener, the others none (`lisFor`); and no operation on the element for an event key was
    other than its event handler: it was never set as an attribute (event.spread.handler, event.svelte-element). -/
structure MEl (el : El) : Prop where
  keyed : Keyed el.prev
  lis : ∀ k, evKey k = true → el.lis.filter (·.key == k) = lisFor k (valOf el.prev k)
  trace : ∀ o ∈ el.dom.trace, evKey o.key = true → ∃ v, o.act = .event v
  attrs : ∀ k, evKey k = true → el.dom.attrs k = none

/-- The merged object of an application. -/
def nextObj (prev : Obj Val) (vs : List (String × Val)) : Obj Val := step4 so (withRemoved .null prev (merge vs))

theorem applySpread_prev (el : El) (vs : List (String × Val)) : (el.applySpread vs).prev = nextObj el.prev vs :=
  apply_snd so ek { el.dom with trace := [] } el.prev vs

theorem apply_eq (s : ElS Val) (prev : Obj Val) (vs : List (String × Val)) :
    (Unify.Spread.apply so ek s prev vs).1 = (nextObj prev vs).foldl (doKey so ek prev) s := by
  unfold Unify.Spread.apply step5 nextObj
  simp only [ek, Bool.false_and, Bool.false_eq_true, ↓reduceIte]
  rfl

/-- The value of an event key in the merged object of an application: the last value of the key, and for a key that
    disappeared null (step 3). -/
theorem oget_next (prev : Obj Val) (vs : List (String × Val)) {k : String} (hk : evKey k = true) :
    oget (nextObj prev vs) k = if ohas (merge vs) k then oget (merge vs) k
      else if ohas prev k then some .null else none := by
  unfold nextObj
  rw [oget_step4 so _ k (ev_key hk).notClass, oget_withRemoved]
  simp [(ev_key hk).notDollar]

/-- **ApplySpreadEventHandler for all event keys** (sec-applyspreadeventhandler): the invariant holds after every
    application of the attributes. -/
theorem MEl.apply {el : El} (h : MEl el) (vs : List (String × Val)) : MEl (el.applySpread vs) := by
  have hkeyed : Keyed (nextObj el.prev vs) :=
    keyed_step4 so _ (keyed_withRemoved .null el.prev _ (keyed_merge vs))
  have htr : ∀ k (hk : evKey k = true), ∃ os, (Unify.Spread.apply so ek { el.dom with trace := [] } el.prev vs).1 =
      performAll { el.dom with trace := [] } os ∧ (∀ o ∈ os, evKey o.key = true → ∃ v, o.act = .event v) ∧
      ((evs os).foldl (spreadEv (valOf el.prev)) el.lis).filter (·.key == k) =
        lisFor k ((oget (nextObj el.prev vs) k).getD (valOf el.prev k)) := fun k hk => by
    obtain ⟨os, h1, h2, h3⟩ := fold_evs el.prev k hk (nextObj el.prev vs) { el.dom with trace := [] } hkeyed
    exact ⟨os, by rw [apply_eq, h1], fun o ho => (h2 o ho).2, h3 _ (h.lis k hk)⟩
  refine ⟨by rw [applySpread_prev]; exact hkeyed, fun k hk => ?_, fun o ho => ?_, fun k hk => ?_⟩
  · obtain ⟨os, h1, _, h3⟩ := htr k hk
    have e : (el.applySpread vs).lis = (evs os).foldl (spreadEv (valOf el.prev)) el.lis := by
      unfold El.applySpread
      dsimp only
      rw [h1, performAll_trace]; rfl
    rw [e, h3, applySpread_prev]
    congr 1
    unfold valOf
    rw [oget_next _ _ hk]
    by_cases h4 : ohas (merge vs) k = true
    · simp only [h4, ↓reduceIte]
      cases hg : oget (merge vs) k with
      | none => exact absurd hg (oget_ne_none_of_has _ _ h4)
      | some v => rfl
    · simp only [h4, Bool.false_eq_true, ↓reduceIte]
      by_cases h5 : ohas el.prev k = true
      · simp [h5]
      · simp only [h5, Bool.false_eq_true, ↓reduceIte, Option.getD_none]
        rw [oget_none_of_not_has _ _ (by simpa using h5)]; rfl
  · obtain ⟨os, h1, h2, _⟩ := htr "on" evKey_on
    have e : (el.applySpread vs).dom.trace = el.dom.trace ++ os := by
      unfold El.applySpread
      dsimp only
      rw [h1, performAll_trace]; rfl
    rw [e] at ho
    rcases List.mem_append.mp ho with ho | ho
    · exact h.trace o ho
    · exact h2 o ho
  · have e : (el.applySpread vs).dom.attrs k =
        (Unify.Spread.apply so ek { el.dom with trace := [] } el.prev vs).1.attrs k := rfl
    rw [e, apply_eq, (fold_ev so ek el.prev k (ev_key hk) _ _ hkeyed (fun _ _ h => h)).1]
    exact h.attrs k hk

end SvelteRender.Pkg12Events04
