/-
  Annex D.6 (SvelteRender), work package 12-events-03: the invariant of the pages of elements (`EInv`,
  `ereach_inv`): every element has exactly the listeners and delegated handlers that its event attributes,
  or the event handler keys of its merged object, give (event.attach.delegated, event.attach.direct,
  event.spread.delegated, event.spread.handler, event.spread.other-case).
-/
import SvelteRender.Pkg12Events03Page

namespace SvelteRender.Pkg12Events03

open SvelteRender.BindEvents (Lis Call CallKind)
open SvelteRender.Pkg12Events01 SvelteRender.Pkg12Events02
open SvelteRender.Unify.Spread (SO EK Act evKey otherOnKey step4 stepKM step6 Keyed keyed_lookup keyed_merge
  keyed_withRemoved keyed_step4 oget_step4 oget_withRemoved oget_ne_none_of_has has_of_oget
  oget_none_of_not_has)
open SvelteRender.BindEventsExt.Markup (Obj merge withRemoved oget ohas)

variable {U : Type}

/-! ## The event attributes of one element -/

/-- What the event attribute `n` with the handler expression `e` attaches to the element `x`
    (sec-attacheventattribute): the delegated handler of its type and no managed listener, or one managed
    listener. -/
def AttrOK (D : Page U) (x : Nat) (n : String) (e : HExpr U) : Prop :=
  if delegates n then
    delOf D x (eventAttributeTarget n).type = some (attrH x n e) ∧ slot D x (.attr x n) = []
  else slot D x (.attr x n) = [attrLis x n e]

theorem AttrOK.keeps {D D' : Page U} {x : Nat} {n : String} {e : HExpr U} (h : AttrOK D x n e)
    (hk : Keeps D D' x) : AttrOK D' x n e := by
  unfold AttrOK at h ⊢
  rw [hk.slot _ rfl, hk.del]; exact h

theorem KeyOK.keeps {D D' : Page U} {x : Nat} {k : String} {v : Val U} (h : KeyOK D x k v)
    (hk : Keeps D D' x) : KeyOK D' x k v := by
  unfold KeyOK at h ⊢
  rw [hk.slot _ rfl, hk.del]; exact h

theorem attr_ne {y : Nat} {a b : String} (h : a ≠ b) : Src.attr y a ≠ Src.attr y b :=
  fun e => h (Src.attr.inj e).2

theorem spread_ne {y : Nat} {a b : String} (h : a ≠ b) : Src.spread y a ≠ Src.spread y b :=
  fun e => h (Src.spread.inj e).2

/-- Two delegated names with the same type are the same name. -/
theorem delegates_inj {n m : String} (hn : startsWithOn n = true) (hm : startsWithOn m = true)
    (h1 : delegates n = true) (h2 : delegates m = true)
    (h : (eventAttributeTarget n).type = (eventAttributeTarget m).type) : n = m := by
  have cap : ∀ {n}, delegates n = true → (eventAttributeTarget n).capture = false := by
    intro n h; unfold delegates at h
    cases hc : (eventAttributeTarget n).capture with
    | false => rfl
    | true => rw [hc] at h; cases h
  rw [name_of_noncapture hn (cap h1), name_of_noncapture hm (cap h2), h]

/-- **All event attributes of an element** (sec-attaching-event-attributes), attached in source order:
    each attaches its own handler or listener, and none removes that of another. -/
theorem attachAll_spec {y : Nat} : ∀ (evs : List (String × HExpr U)) (D : Page U), IsElement D.doc y →
    (evs.map (·.1)).Nodup → (∀ p ∈ evs, startsWithOn p.1 = true) →
    (∀ p ∈ evs, slot D y (.attr y p.1) = []) →
    (∀ p ∈ evs, AttrOK (attachAll y D evs) y p.1 p.2) ∧
    (∀ x s, ¬ (x = y ∧ ∃ p ∈ evs, s = .attr y p.1) → slot (attachAll y D evs) x s = slot D x s) ∧
    (∀ x t, ¬ (x = y ∧ ∃ p ∈ evs, delegates p.1 = true ∧ t = (eventAttributeTarget p.1).type) →
      delOf (attachAll y D evs) x t = delOf D x t) ∧
    (attachAll y D evs).merged = D.merged ∧
    (∀ x, IsElement D.doc x → IsElement (attachAll y D evs).doc x)
  | [], D, _, _, _, _ => ⟨by simp, fun _ _ _ => rfl, fun _ _ _ => rfl, rfl, fun _ h => h⟩
  | p :: evs, D, hy, hn, hon, h0 => by
    have a := fun x => attach_spec D hy (hon p (by simp)) p.2 x
    rw [List.map_cons, List.nodup_cons] at hn
    have hne : ∀ q ∈ evs, q.1 ≠ p.1 := fun q hq e => hn.1 (e ▸ List.mem_map_of_mem hq)
    have hs1 : ∀ q ∈ evs, slot (pstep D (.attr y p.1 p.2)) y (.attr y q.1) = slot D y (.attr y q.1) := by
      intro q hq
      rw [(a y).1, ite_eq_right (fun h => attr_ne (hne q hq) h.2.1), List.append_nil]
    obtain ⟨b1, b2, b3, b4, b5⟩ := attachAll_spec evs (pstep D (.attr y p.1 p.2)) ((a y).2.2.2 hy) hn.2
      (fun q hq => hon q (List.mem_cons_of_mem _ hq))
      (fun q hq => by rw [hs1 q hq]; exact h0 q (List.mem_cons_of_mem _ hq))
    have hu : attachAll y D (p :: evs) = attachAll y (pstep D (.attr y p.1 p.2)) evs := rfl
    rw [hu]
    refine ⟨fun q hq => ?_, fun x s h => ?_, fun x t h => ?_, ?_, fun x h => b5 x ((a x).2.2.2 h)⟩
    · rcases List.mem_cons.mp hq with rfl | hq
      · have e1 : slot (attachAll y (pstep D (.attr y q.1 q.2)) evs) y (.attr y q.1) =
            if delegates q.1 = false then [attrLis y q.1 q.2] else [] := by
          rw [b2 y _ (fun ⟨_, r, hr, e⟩ => attr_ne (hne r hr) e.symm), (a y).1, h0 q (by simp)]
          simp
        unfold AttrOK
        cases hd : delegates q.1 with
        | true =>
          rw [ite_eq_left rfl]
          refine ⟨?_, by rw [e1, hd]; rfl⟩
          rw [b3 y _ (fun ⟨_, r, hr, hdr, e⟩ => hne r hr
            (delegates_inj (hon r (List.mem_cons_of_mem _ hr)) (hon q (by simp)) hdr hd e.symm)),
            (a y).2.1, ite_eq_left ⟨rfl, hd, rfl⟩]
        | false => rw [ite_eq_right (by simp), e1, hd]; rfl
      · exact b1 q hq
    · rw [b2 x s (fun ⟨h1, r, hr, e⟩ => h ⟨h1, r, List.mem_cons_of_mem _ hr, e⟩), (a x).1,
        ite_eq_right (fun h' => h ⟨h'.1, p, by simp, h'.2.1⟩), List.append_nil]
    · rw [b3 x t (fun ⟨h1, r, hr, e⟩ => h ⟨h1, r, List.mem_cons_of_mem _ hr, e⟩), (a x).2.1,
        ite_eq_right (fun h' => h ⟨h'.1, p, by simp, h'.2.1, h'.2.2⟩)]
    · rw [b4]; exact (a y).2.2.1

/-! ## The event handler keys of one element -/

/-- Every event handler key of the element has what its value in the merged object gives. -/
def KeysOK (D : Page U) (y : Nat) : Prop :=
  (∀ k, startsWithOn k = true → KeyOK D y k (D.merged y k)) ∧
  (∀ k, startsWithOn k = false → slot D y (.spread y k) = [] ∧
    ∀ t h, delOf D y t = some h → h.src ≠ .spread y k)

/-- The keys other than `k` keep what they have attached when the key `k` is applied. -/
theorem keyOK_other {D : Page U} {y : Nat} (hy : IsElement D.doc y) {k k' : String}
    (hk : startsWithOn k = true) (hk' : startsWithOn k' = true) (hne : k' ≠ k) (v : Val U)
    (hD : KeyOK D y k (D.merged y k)) {w : Val U} (h : KeyOK D y k' w) :
    KeyOK (pstep D (.spread y k v)) y k' w := by
  obtain ⟨_, a2, a3, _, _⟩ := spread_spec D hy hk v hD
  unfold KeyOK at h ⊢
  have hs : slot (pstep D (.spread y k v)) y (.spread y k') = slot D y (.spread y k') :=
    a2 _ _ (fun ⟨_, e⟩ => spread_ne hne e)
  cases hd' : delegates k' with
  | false =>
    rw [hd'] at h
    simp only [Bool.false_eq_true, ite_false] at h ⊢
    rw [hs]; exact h
  | true =>
    rw [hd'] at h
    simp only [ite_true] at h ⊢
    rw [hs, a3 _ _ (fun ⟨_, hd, e⟩ => hne (delegates_inj hk' hk hd' hd e))]
    exact h

/-- **ApplySpreadEventHandler for any keys and values** (event.spread.delegated,
    sec-applyspreadeventhandler). -/
theorem spreadAll_spec {y : Nat} : ∀ (evs : List (String × AV U)) (D : Page U), IsElement D.doc y →
    (∀ p ∈ evs, startsWithOn p.1 = true) → KeysOK D y →
    KeysOK (spreadAll y D evs) y ∧
    (∀ x, x ≠ y → Keeps D (spreadAll y D evs) x) ∧
    (∀ k w, (∀ p ∈ evs, p.1 = k → p.2.toVal = w) → (D.merged y k = w ∨ ∃ p ∈ evs, p.1 = k) →
      (spreadAll y D evs).merged y k = w) ∧
    IsElement (spreadAll y D evs).doc y
  | [], D, hy, _, hD => ⟨hD, fun _ _ => Keeps.rfl', fun k w _ h => h.resolve_right (by simp), hy⟩
  | p :: evs, D, hy, hon, hD => by
    have hk := hon p (by simp)
    obtain ⟨a1, a2, a3, a4, a5⟩ := spread_spec D hy hk p.2.toVal (hD.1 p.1 hk)
    have hD' : KeysOK (pstep D (.spread y p.1 p.2.toVal)) y := by
      refine ⟨fun k hk' => ?_, fun k hk' => ?_⟩
      · rw [a4]
        by_cases e : k = p.1
        · subst e; rw [ite_eq_left ⟨rfl, rfl⟩]; exact a1
        · rw [ite_eq_right (fun h => e h.2)]
          exact keyOK_other hy hk hk' e _ (hD.1 p.1 hk) (hD.1 k hk')
      · have hne : k ≠ p.1 := fun e => by rw [e, hk] at hk'; cases hk'
        obtain ⟨b1, b2⟩ := hD.2 k hk'
        refine ⟨by rw [a2 y _ (fun ⟨_, e⟩ => spread_ne hne e)]; exact b1, fun t h ht => ?_⟩
        by_cases ht' : delegates p.1 = true ∧ t = (eventAttributeTarget p.1).type
        · obtain ⟨hd, rfl⟩ := ht'
          unfold KeyOK at a1
          rw [ite_eq_left hd] at a1
          rw [a1.1] at ht
          split at ht
          · cases ht
          · cases ht; exact fun e => spread_ne hne e.symm
        · rw [a3 y t (fun h' => ht' h'.2)] at ht
          exact b2 t h ht
    obtain ⟨b1, b2, b3, b4⟩ := spreadAll_spec evs _ (a5 y hy)
      (fun q hq => hon q (List.mem_cons_of_mem _ hq)) hD'
    have hu : spreadAll y D (p :: evs) = spreadAll y (pstep D (.spread y p.1 p.2.toVal)) evs := rfl
    rw [hu]
    refine ⟨b1, fun x hx => ?_, fun k w h1 h2 => ?_, b4⟩
    · refine Keeps.trans ⟨fun s _ => a2 x s (fun h => hx h.1), fun t => a3 x t (fun h => hx h.1), ?_, a5 x⟩
        (b2 x hx)
      funext m; rw [a4, ite_eq_right (fun h => hx h.1)]
    · refine b3 k w (fun q hq => h1 q (List.mem_cons_of_mem _ hq)) ?_
      rw [a4]
      by_cases e : k = p.1
      · subst e; rw [ite_eq_left ⟨rfl, rfl⟩]; exact .inl (h1 p (by simp) rfl)
      · rw [ite_eq_right (fun h => e h.2)]
        rcases h2 with h2 | ⟨q, hq, hq'⟩
        · exact .inl h2
        · rcases List.mem_cons.mp hq with rfl | hq
          · exact absurd hq'.symm e
          · exact .inr ⟨q, hq, hq'⟩

/-! ## The event handlers of ApplySpreadAttributes -/

section

variable [DecidableEq U]

/-- The current value of a key in a merged object (undefined when it is absent). -/
def cur (o : Obj (AV U)) (k : String) : AV U := (oget o k).getD .undef

theorem ne_of_evKey {k : String} (h : evKey k = true) {a b : Char} {r : List Char} (s : String)
    (hs : s.toList = a :: b :: r) (hne : (a, b) ≠ ('o', 'n')) : k ≠ s := by
  rintro rfl
  rw [evKey_iff, startsWithOn_iff] at h
  obtain ⟨t, h⟩ := h
  rw [h, String.toList_append] at hs
  have : ("on" : String).toList = ['o', 'n'] := rfl
  rw [this] at hs
  simp only [List.cons_append, List.nil_append, List.cons.injEq] at hs
  exact hne (by rw [← hs.1, ← hs.2.1])

/-- Step 6 for an event handler key (sec-applyspreadattributes step 6.e): the operation is the event
    handler, and nothing is set on the element; nothing is done when the value has not changed. -/
theorem step6_event (K : Kind) (s : Unify.Spread.ElS (AV U)) (prev : Obj (AV U)) {k : String} (v : AV U)
    (h : evKey k = true) : step6 so K.ek s prev k v = [.event v] ∨
      (step6 so K.ek s prev k v = [] ∧ v = cur prev k) := by
  have h1 := ne_of_evKey h "class" (a := 'c') (b := 'l') (r := ['a', 's', 's']) rfl (by decide)
  have h2 := ne_of_evKey h "style" (a := 's') (b := 't') (r := ['y', 'l', 'e']) rfl (by decide)
  have h3 := ne_of_evKey h "value" (a := 'v') (b := 'a') (r := ['l', 'u', 'e']) rfl (by decide)
  have h4 : k.startsWith "$$" = false := by
    rw [String.startsWith_string_eq_false_iff]
    rintro ⟨r, hr⟩
    rw [evKey_iff, startsWithOn_iff] at h
    obtain ⟨t, h⟩ := h
    rw [h, String.toList_append] at hr
    have e1 : ("on" : String).toList = ['o', 'n'] := rfl
    have e2 : ("$$" : String).toList = ['$', '$'] := rfl
    rw [e1, e2] at hr
    simp only [List.cons_append, List.cons.injEq] at hr
    exact absurd hr.1 (by decide)
  have b1 : (k == "class") = false := by simpa using h1
  have b2 : (k == "style") = false := by simpa using h2
  have b3 : (k == "value") = false := by simpa using h3
  unfold step6
  simp only [b1, b2, b3, Bool.or_self, Bool.false_eq_true, ite_false, Bool.and_false, Bool.false_and]
  split
  · rename_i hc
    simp only [Bool.and_eq_true] at hc
    exact .inr ⟨rfl, by simpa [so, cur] using hc.1⟩
  · rw [ite_eq_right (by simpa using h4)]
    exact .inl rfl

/-- Steps 6.k to 6.m apply no event handler. -/
theorem stepKM_no_event (E : EK) (s : Unify.Spread.ElS (AV U)) (k : String) (v pv w : AV U) :
    Act.event w ∉ stepKM so E s k v pv := by
  unfold stepKM
  simp only
  repeat' split
  all_goals simp

/-- Step 6 applies an event handler for event handler keys only (sec-applyspreadattributes step 6.e,
    event.spread.other-case). -/
theorem step6_no_event (K : Kind) (s : Unify.Spread.ElS (AV U)) (prev : Obj (AV U)) {k : String} (v w : AV U)
    (h : evKey k = false) : Act.event w ∉ step6 so K.ek s prev k v := by
  unfold step6
  simp only [h, Bool.false_eq_true, ite_false]
  repeat' split
  all_goals (first | exact stepKM_no_event _ _ _ _ _ w | simp)

/-- The event handlers that operations record. -/
def events (d : Dom U) : List (String × AV U) := d.trace.filterMap eventOf

omit [DecidableEq U] in
theorem foldPerform_trace (K : Kind) : ∀ (os : List (DOp U)) (d : Dom U),
    (os.foldl (Dom.perform K) d).trace = d.trace ++ os
  | [], d => by simp
  | o :: os, d => by
    have : (Dom.perform K d o).trace = d.trace ++ [o] := by unfold Dom.perform; simp only; split <;> rfl
    rw [List.foldl_cons, foldPerform_trace K os, this, List.append_assoc]; rfl

omit [DecidableEq U] in
theorem performAll_trace' (K : Kind) (d : Dom U) (k : String) (as : List (Act (AV U))) :
    (d.performAll K k as).trace = d.trace ++ as.map fun a => ⟨k, a⟩ := foldPerform_trace K _ d

omit [DecidableEq U] in
theorem events_performAll (K : Kind) (d : Dom U) (k : String) (as : List (Act (AV U))) :
    events (d.performAll K k as) = events d ++ (as.map fun a => (⟨k, a⟩ : DOp U)).filterMap eventOf := by
  unfold events; rw [performAll_trace', List.filterMap_append]

omit [DecidableEq U] in
theorem no_events {k : String} {as : List (Act (AV U))} (h : ∀ w, Act.event w ∉ as) :
    (as.map fun a => (⟨k, a⟩ : DOp U)).filterMap eventOf = [] := by
  rw [List.filterMap_eq_nil_iff]
  intro o ho
  obtain ⟨a, ha, rfl⟩ := List.mem_map.mp ho
  unfold eventOf
  cases a with
  | event w => exact absurd ha (h w)
  | _ => rfl

/-- The event handlers that step 6 applies: entries of the merged object with an event handler key, among
    them all whose value has changed. -/
theorem fold_events (K : Kind) (prev : Obj (AV U)) : ∀ (es : List (String × AV U)) (d : Dom U),
    ∃ evs, events (es.foldl (Dom.key K prev) d) = events d ++ evs ∧
      (∀ p ∈ evs, p ∈ es ∧ evKey p.1 = true) ∧
      (∀ p ∈ es, evKey p.1 = true → p ∈ evs ∨ p.2 = cur prev p.1)
  | [], d => ⟨[], by simp, by simp, by simp⟩
  | p :: es, d => by
    obtain ⟨evs, e, h1, h2⟩ := fold_events K prev es (Dom.key K prev d p)
    rw [List.foldl_cons, e]
    unfold Dom.key
    rw [events_performAll]
    cases hk : evKey p.1 with
    | false =>
      rw [no_events (fun w => step6_no_event K _ prev p.2 w hk), List.append_nil]
      refine ⟨evs, rfl, fun q hq => ⟨List.mem_cons_of_mem _ (h1 q hq).1, (h1 q hq).2⟩, fun q hq hq' => ?_⟩
      rcases List.mem_cons.mp hq with rfl | hq
      · rw [hk] at hq'; cases hq'
      · exact h2 q hq hq'
    | true =>
      rcases step6_event K (d.view K) prev p.2 hk with e' | ⟨e', hv⟩
      · rw [e']
        refine ⟨p :: evs, by simp [eventOf], fun q hq => ?_, fun q hq hq' => ?_⟩
        · rcases List.mem_cons.mp hq with rfl | hq
          · exact ⟨by simp, hk⟩
          · exact ⟨List.mem_cons_of_mem _ (h1 q hq).1, (h1 q hq).2⟩
        · rcases List.mem_cons.mp hq with rfl | hq
          · exact .inl (by simp)
          · exact (h2 q hq hq').imp (fun h => List.mem_cons_of_mem _ h) id
      · rw [e']
        refine ⟨evs, by simp, fun q hq => ⟨List.mem_cons_of_mem _ (h1 q hq).1, (h1 q hq).2⟩, fun q hq hq' => ?_⟩
        rcases List.mem_cons.mp hq with rfl | hq
        · exact .inr hv
        · exact h2 q hq hq'

theorem typeFirst_events (K : Kind) (prev next : Obj (AV U)) (d : Dom U) :
    events (d.typeFirst K prev next).1 = events d := by
  unfold Dom.typeFirst
  split
  · simp only
    split
    · simp only
      rw [events_performAll, no_events (fun w => stepKM_no_event _ _ _ _ _ w), List.append_nil]
    · rfl
  · rfl

theorem keyed_nextObj (prev : Obj (AV U)) (items : List (String × AV U)) : Keyed (nextObj prev items) :=
  keyed_step4 _ _ (keyed_withRemoved _ _ _ (keyed_merge _))

omit [DecidableEq U] in
theorem mem_of_oget {o : Obj (AV U)} {k : String} {v : AV U} (h : oget o k = some v) : (k, v) ∈ o := by
  induction o with
  | nil => cases h
  | cons p o ih =>
    simp only [oget] at h
    split at h
    · rename_i hk
      cases h
      rw [← beq_iff_eq.mp hk]; simp
    · exact List.mem_cons_of_mem _ (ih h)

/-- A key of the previous merged object that is an event handler key is a key of the next one
    (sec-applyspreadattributes step 3). -/
theorem next_has {prev : Obj (AV U)} {items : List (String × AV U)} {k : String} (hk : evKey k = true)
    (h : oget (nextObj prev items) k = none) : oget prev k = none := by
  have h1 := ne_of_evKey hk "class" (a := 'c') (b := 'l') (r := ['a', 's', 's']) rfl (by decide)
  have h4 : k.startsWith "$$" = false := by
    cases h' : k.startsWith "$$" with
    | false => rfl
    | true =>
      exfalso
      rw [String.startsWith_string_iff] at h'
      obtain ⟨r, hr⟩ := h'
      refine ne_of_evKey hk k (a := '$') (b := '$') (r := r) ?_ (by decide) rfl
      rw [← hr]; rfl
  unfold nextObj at h
  rw [oget_step4 _ _ _ h1, oget_withRemoved, h4] at h
  cases hp : ohas prev k with
  | false => exact oget_none_of_not_has _ _ hp
  | true =>
    rw [hp] at h
    cases hm : ohas (merge items) k with
    | true => rw [hm] at h; exact absurd h (oget_ne_none_of_has _ _ hm)
    | false => rw [hm] at h; simp at h

/-- **The event handlers that one application of ApplySpreadAttributes applies**
    (sec-applyspreadattributes, event.spread.handler): each is an event handler key with its value in the
    merged object, and every event handler key whose value has changed is among them. -/
theorem applySpread_events (K : Kind) (d : Dom U) (prev : Obj (AV U)) (items : List (String × AV U)) :
    ∃ evs, events (d.applySpread K prev items).1 = events d ++ evs ∧
      (∀ p ∈ evs, evKey p.1 = true ∧ p.2 = cur (d.applySpread K prev items).2 p.1) ∧
      (∀ k, evKey k = true → (∃ p ∈ evs, p.1 = k) ∨
        cur (d.applySpread K prev items).2 k = cur prev k) := by
  have he : (d.applySpread K prev items).2 = nextObj prev items := rfl
  rw [he]
  obtain ⟨evs, e, h1, h2⟩ := fold_events K prev
    ((nextObj prev items).filter fun p => !((d.typeFirst K prev (nextObj prev items)).2 && p.1 == "type"))
    (d.typeFirst K prev (nextObj prev items)).1
  rw [typeFirst_events] at e
  refine ⟨evs, e, fun p hp => ⟨(h1 p hp).2, ?_⟩, fun k hk => ?_⟩
  · have := keyed_lookup _ (keyed_nextObj prev items) p.1 p.2 (List.mem_filter.mp (h1 p hp).1).1
    unfold cur; rw [this]; rfl
  · cases ho : oget (nextObj prev items) k with
    | none =>
      refine .inr ?_
      unfold cur; rw [ho, next_has hk ho]
    | some v =>
      have hm := mem_of_oget ho
      have ht := ne_of_evKey hk "type" (a := 't') (b := 'y') (r := ['p', 'e']) rfl (by decide)
      have hb : (k == "type") = false := by simpa using ht
      rcases h2 (k, v) (List.mem_filter.mpr ⟨hm, by simp [hb]⟩) hk with h | h
      · exact .inl ⟨_, h, rfl⟩
      · refine .inr ?_
        unfold cur at h ⊢; rw [ho]; exact h

/-! ## The invariant -/

/-- What an element of the page has attached (sec-attaching-event-attributes, sec-event-spread): without a
    merged object, what each of its event attributes gives; with one, what each event handler key gives for
    its current value, and nothing for other keys. -/
structure ElOK (D : Page U) (x : Nat) (el : El U) : Prop where
  elem : IsElement D.doc x
  plain : el.decl.merges = false → (el.decl.events.map (·.1)).Nodup ∧
    ∀ p ∈ el.decl.events, AttrOK D x p.1 p.2
  spread : el.decl.merges = true → KeysOK D x ∧
    ∀ k, startsWithOn k = true → D.merged x k = (cur el.prev k).toVal

omit [DecidableEq U] in
theorem ElOK.keeps {D D' : Page U} {x : Nat} {el : El U} (h : ElOK D x el) (hk : Keeps D D' x) :
    ElOK D' x el := by
  refine ⟨hk.elem h.elem, fun e => ⟨(h.plain e).1, fun p hp => ((h.plain e).2 p hp).keeps hk⟩, fun e => ?_⟩
  obtain ⟨⟨a, b⟩, c⟩ := h.spread e
  refine ⟨⟨fun k k' => ?_, fun k k' => ?_⟩, fun k k' => by rw [hk.merged]; exact c k k'⟩
  · rw [hk.merged]; exact (a k k').keeps hk
  · rw [hk.slot _ rfl]
    refine ⟨(b k k').1, fun t g ht => (b k k').2 t g ?_⟩
    rw [← hk.del]; exact ht

/-- The invariant of the pages of elements. -/
structure EInv (S : ES U) : Prop where
  page : PReach S.page
  els : ∀ x el, S.els x = some el → ElOK S.page x el
  blank : ∀ x, S.els x = none → ∀ k, S.page.merged x k = .nullish

omit [DecidableEq U] in
theorem event_on {i : Item U} {p : String × HExpr U} (h : i.event = some p) : startsWithOn p.1 = true := by
  cases i with
  | expr n e =>
    simp only [Item.event] at h
    split at h
    · cases h; assumption
    · cases h
  | _ => cases h

omit [DecidableEq U] in
/-- The names of event attributes start with `on` (sec-iseventattribute). -/
theorem events_on (d : Decl U) : ∀ p ∈ d.events, startsWithOn p.1 = true := by
  intro p hp
  obtain ⟨i, _, hi⟩ := List.mem_filterMap.mp hp
  exact event_on hi

omit [DecidableEq U] in
theorem reach_step {D : Page U} (h : PReach D) (o : POp U) : PReach (pstep D o) := by
  obtain ⟨os, rfl⟩ := h
  exact ⟨os ++ [o], by simp⟩

omit [DecidableEq U] in
theorem reach_attachAll (x : Nat) : ∀ (evs : List (String × HExpr U)) {D : Page U}, PReach D →
    PReach (attachAll x D evs)
  | [], _, h => h
  | _ :: evs, _, h => reach_attachAll x evs (reach_step h _)

omit [DecidableEq U] in
theorem reach_spreadAll (x : Nat) : ∀ (evs : List (String × AV U)) {D : Page U}, PReach D →
    PReach (spreadAll x D evs)
  | [], _, h => h
  | _ :: evs, _, h => reach_spreadAll x evs (reach_step h _)

omit [DecidableEq U] in
/-- A new node is an element without listeners and delegated handlers. -/
theorem create_spec (D : Page U) (h : PInv D) :
    IsElement (pstep D .create).doc D.doc.size ∧ (∀ s, slot (pstep D .create) D.doc.size s = []) ∧
      (∀ t, delOf (pstep D .create) D.doc.size t = none) ∧ (pstep D .create).merged = D.merged := by
  refine ⟨⟨h.doc.size, ?_, ?_⟩, fun s => ?_, fun t => ?_, rfl⟩
  · simp [pstep, Page.move, step, Op.ok, Op.run]
  · simp [pstep, Page.move, step, Op.ok, Op.run]
  · simp [slot, pstep, updLs]
  · simp [delOf, pstep, Page.move, step, Op.ok, Op.run]

/-- ApplySpreadAttributes on an element keeps the invariant. -/
theorem spread_inv {S : ES U} {D : Page U} {x : Nat} {el : El U} (hD : PReach D) (hx : IsElement D.doc x)
    (hm : el.decl.merges = true) (hk : KeysOK D x)
    (hc : ∀ k, startsWithOn k = true → D.merged x k = (cur el.prev k).toVal)
    (hels : ∀ y e, y ≠ x → S.els y = some e → ElOK D y e)
    (hb : ∀ y, y ≠ x → S.els y = none → ∀ k, D.merged y k = .nullish) : EInv (S.spread D x el) := by
  obtain ⟨evs, e, h1, h2⟩ := applySpread_events el.decl.kind { el.dom with trace := [] } el.prev
    (evalItems S.vals el.decl.items)
  have e' : (Dom.applySpread el.decl.kind { el.dom with trace := [] } el.prev
      (evalItems S.vals el.decl.items)).1.trace.filterMap eventOf = evs := by
    have : events ({ el.dom with trace := [] } : Dom U) = [] := rfl
    rw [this, List.nil_append] at e; exact e
  obtain ⟨b1, b2, b3, b4⟩ := spreadAll_spec evs D hx
    (fun p hp => by rw [← evKey_iff]; exact (h1 p hp).1) hk
  unfold ES.spread
  simp only
  rw [e']
  refine ⟨reach_spreadAll x evs hD, fun y g hy => ?_, fun y hy => ?_⟩
  · simp only [ES.put] at hy
    split at hy
    · rename_i hyx
      subst hyx; cases hy
      refine ⟨b4, fun h => (by rw [hm] at h; cases h), fun _ => ⟨b1, fun k hk' => ?_⟩⟩
      refine b3 k _ (fun p hp hpk => by rw [(h1 p hp).2, hpk]) ?_
      rcases h2 k (by rw [evKey_iff]; exact hk') with h | h
      · exact .inr h
      · exact .inl (by rw [hc k hk', h])
    · rename_i hyx
      exact (hels y g hyx hy).keeps (b2 y hyx)
  · simp only [ES.put] at hy
    split at hy
    · cases hy
    · rename_i hyx
      simp only
      rw [(b2 y hyx).merged]; exact hb y hyx hy

omit [DecidableEq U] in
theorem EInv.init : EInv (ES.init : ES U) :=
  ⟨⟨[], rfl⟩, fun _ _ h => (by cases h), fun _ _ _ => rfl⟩

omit [DecidableEq U] in
theorem other_merged (D : Page U) (o : POp U) (ho : isOther o = true) : (pstep D o).merged = D.merged := by
  cases o with
  | attr => cases ho
  | spread => cases ho
  | special y n e =>
    simp only [pstep, Page.attach]
    split
    · rfl
    · simp only [Bool.false_and, Bool.false_eq_true, ite_false]
      unfold Page.addListener; split <;> rfl
  | on | listen => simp only [pstep]; unfold Page.addListener; split <;> rfl
  | attachShadow | mount | unmount => simp only [pstep]; split <;> rfl
  | _ => rfl

theorem EInv.step {S : ES U} (h : EInv S) (o : EOp U) : EInv (estep S o) := by
  have hlt : ∀ x el, S.els x = some el → x < S.page.doc.size := fun x el e => (h.els x el e).elem.2.1
  cases o with
  | set n v => exact ⟨h.page, h.els, h.blank⟩
  | other o =>
    simp only [estep]
    split
    · rename_i ho
      exact ⟨reach_step h.page o, fun x el e => (h.els x el e).keeps (keep_other _ o ho (hlt x el e)),
        fun x e k => by simp only; rw [other_merged _ _ ho]; exact h.blank x e k⟩
    · exact h
  | update x =>
    simp only [estep]
    split
    · rename_i el e
      split
      · rename_i hm
        have a := h.els x el e
        exact spread_inv h.page a.elem hm (a.spread hm).1 (a.spread hm).2 (fun y g _ => h.els y g)
          (fun y _ => h.blank y)
      · refine ⟨h.page, fun y g hy => ?_, fun y hy => ?_⟩
        · simp only [ES.put] at hy
          split at hy
          · rename_i hyx
            subst hyx; cases hy
            have a := h.els y el e
            exact ⟨a.elem, a.plain, a.spread⟩
          · exact h.els y g hy
        · simp only [ES.put] at hy
          split at hy
          · cases hy
          · exact h.blank y hy
    · exact h
  | element d =>
    have hi := preach_inv h.page
    obtain ⟨c1, c2, c3, c4⟩ := create_spec S.page hi
    have hr := reach_step h.page (.create : POp U)
    have hnone : S.els S.page.doc.size = none := by
      cases e : S.els S.page.doc.size with
      | none => rfl
      | some el => exact absurd (hlt _ _ e) (Nat.lt_irrefl _)
    have hblank : ∀ k, (pstep S.page .create).merged S.page.doc.size k = .nullish := fun k => by
      rw [c4]; exact h.blank _ hnone k
    have hels : ∀ y e, y ≠ S.page.doc.size → S.els y = some e → ElOK (pstep S.page .create) y e :=
      fun y g _ e => (h.els y g e).keeps (keep_other _ .create rfl (hlt y g e))
    simp only [estep, ES.element]
    split
    · rename_i hm
      refine spread_inv hr c1 hm ⟨fun k _ => ?_, fun k _ => ⟨c2 _, fun t g e => ?_⟩⟩ (fun k _ => hblank k)
        hels (fun y _ e k => by rw [c4]; exact h.blank y e k)
      · unfold KeyOK
        rw [hblank k]
        split
        · exact ⟨c3 _, c2 _⟩
        · exact c2 _
      · rw [c3] at e; cases e
    · split
      · rename_i hm hn
        obtain ⟨b1, b2, b3, b4, b5⟩ := attachAll_spec d.events (pstep S.page .create) c1 hn (events_on d)
          (fun p _ => c2 _)
        refine ⟨reach_attachAll _ _ hr, fun y g e => ?_, fun y e k => ?_⟩
        · simp only [ES.put] at e
          split at e
          · rename_i hyx
            subst hyx; cases e
            exact ⟨b5 _ c1, fun _ => ⟨hn, b1⟩, fun h' => absurd h' hm⟩
          · rename_i hyx
            refine (hels y g hyx e).keeps ⟨fun s _ => b2 y s (fun h' => hyx h'.1),
              fun t => b3 y t (fun h' => hyx h'.1), by rw [b4], b5 y⟩
        · simp only [ES.put] at e
          split at e
          · cases e
          · simp only; rw [b4, c4]; exact h.blank y e k
      · exact h

/-- **The pages of elements satisfy the invariant** (event.attach.delegated, event.attach.direct,
    event.spread.delegated). -/
theorem ereach_inv {S : ES U} (h : EReach S) : EInv S := by
  obtain ⟨os, rfl⟩ := h
  suffices ∀ (os : List (EOp U)) (S : ES U), EInv S → EInv (os.foldl estep S) from this os _ EInv.init
  intro os
  induction os with
  | nil => exact fun _ h => h
  | cons o os ih => exact fun S h => ih _ (h.step o)

end

end SvelteRender.Pkg12Events03
