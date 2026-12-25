/-
  Annex D.6 (SvelteRender), work package 12-events-03: what the attributes of an element set on it
  (`DInv3`, `ereach_dom`), for every page of elements that operations produce.

  * Without a merged object, the content attributes and properties are those that the attributes which are
    not event attributes set: an event attribute sets nothing (event.custom-element).
  * With a merged object, every operation for a key that starts with `on` is its event handler, and there is
    no operation for a longer key that starts with `On`, `ON` or `oN` (event.spread.handler,
    event.spread.other-case).
  * `TwoOK`: the content attribute of the keys `On`, `ON` and `oN` (event.spread.other-case).
-/
import SvelteRender.Pkg12Events03Elements

namespace SvelteRender.Pkg12Events03

open SvelteRender.Pkg12Events01 SvelteRender.Pkg12Events02
open SvelteRender.Unify.Spread (SO EK Act evKey otherOnKey step4 stepKM step6 Keyed keyed_lookup)
open SvelteRender.BindEventsExt.Markup (Obj merge withRemoved oget ohas otherCaseOn)

variable {U : Type}

/-- The content attributes and properties of `d` were set by `setAttribute` and by assignments that `T`
    records. -/
def SetBy (K : Kind) (T : List (DOp U)) (d : Dom U) : Prop :=
  (∀ m v, d.attrs m = some v → ∃ o ∈ T, ∃ n, o.act = .setAttr n v ∧ K.lc n = m) ∧
  (∀ m v, d.props m = some v → ∃ o ∈ T, o.act = .setProp m v)

theorem perform_setBy (K : Kind) (T : List (DOp U)) (d : Dom U) (o : DOp U) (h : SetBy K T d) :
    SetBy K (T ++ [o]) (d.perform K o) := by
  have keep : SetBy K (T ++ [o]) d :=
    ⟨fun m v e => by obtain ⟨p, hp, r⟩ := h.1 m v e; exact ⟨p, by simp [hp], r⟩,
      fun m v e => by obtain ⟨p, hp, r⟩ := h.2 m v e; exact ⟨p, by simp [hp], r⟩⟩
  unfold Dom.perform
  cases ho : o.act with
  | setAttr n v =>
    refine ⟨fun m w e => ?_, keep.2⟩
    simp only at e
    split at e
    · rename_i hm; cases e; exact ⟨o, by simp, n, ho, hm.symm⟩
    · exact keep.1 m w e
  | removeAttr n =>
    refine ⟨fun m w e => ?_, keep.2⟩
    simp only at e
    split at e
    · cases e
    · exact keep.1 m w e
  | setProp n v =>
    refine ⟨keep.1, fun m w e => ?_⟩
    simp only at e
    split at e
    · rename_i hm; cases e; subst hm; exact ⟨o, by simp, ho⟩
    · exact keep.2 m w e
  | _ => exact keep

theorem foldPerform_setBy (K : Kind) : ∀ (os T : List (DOp U)) (d : Dom U), SetBy K T d →
    SetBy K (T ++ os) (os.foldl (Dom.perform K) d)
  | [], T, d, h => by simpa using h
  | o :: os, T, d, h => by
    have := foldPerform_setBy K os (T ++ [o]) _ (perform_setBy K T d o h)
    rw [List.append_assoc] at this
    exact this

/-! ## Which operations a key causes -/

section

variable [DecidableEq U]

/-- An operation of ApplySpreadAttributes, with its key (sec-applyspreadattributes steps 6.e, 6.i to 6.m):
    a key that starts with `on` causes its event handler only, and only such a key does; a longer key that
    starts with another case of `on` causes nothing; `setAttribute` is called with the normalized name, and
    `removeAttribute` with the key. -/
structure GoodOp (K : Kind) (o : DOp U) : Prop where
  ev : evKey o.key = true ↔ ∃ v, o.act = .event v
  other : otherOnKey o.key = false
  set : ∀ n v, o.act = .setAttr n v → n = K.norm o.key
  remove : ∀ n, o.act = .removeAttr n → n = o.key

theorem stepKM_names (K : Kind) (s : Unify.Spread.ElS (AV U)) (k : String) (v pv : AV U) :
    ∀ a ∈ stepKM so K.ek s k v pv, (∀ n w, a = .setAttr n w → n = K.norm k) ∧
      (∀ n, a = .removeAttr n → n = k) := by
  intro a ha
  unfold stepKM at ha
  simp only at ha
  repeat' split at ha
  all_goals
    simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
  all_goals (first
    | (rcases ha with rfl | rfl <;> simp [Kind.ek])
    | (subst ha; simp [Kind.ek]))

theorem ne_of_other {k : String} (h : otherOnKey k = true) (s : String)
    (hs : otherCaseOn s = false) : k ≠ s := by
  rintro rfl
  unfold otherOnKey at h
  rw [hs] at h; simp at h

/-- Step 6 does nothing for a key of more than two code points that starts with another case of `on`
    (event.spread.other-case, sec-applyspreadattributes step 6.e). -/
theorem step6_other (K : Kind) (s : Unify.Spread.ElS (AV U)) (prev : Obj (AV U)) {k : String} (v : AV U)
    (h : otherOnKey k = true) : step6 so K.ek s prev k v = [] := by
  have b1 : (k == "class") = false := by simpa using ne_of_other h "class" (by decide)
  have b2 : (k == "style") = false := by simpa using ne_of_other h "style" (by decide)
  have b3 : (k == "value") = false := by simpa using ne_of_other h "value" (by decide)
  have b4 : evKey k = false := by
    cases h' : evKey k with
    | false => rfl
    | true =>
      exfalso
      rw [evKey_iff, startsWithOn_iff] at h'
      obtain ⟨t, rfl⟩ := h'
      unfold otherOnKey otherCaseOn at h
      rw [String.toList_append] at h
      have : ("on" : String).toList = ['o', 'n'] := rfl
      rw [this] at h
      simp at h
  unfold step6
  simp only [b1, b2, b3, b4, h, Bool.or_self, Bool.false_eq_true, ite_false, Bool.and_false,
    Bool.false_and, ite_true, ite_self]

theorem step6_names (K : Kind) (s : Unify.Spread.ElS (AV U)) (prev : Obj (AV U)) (k : String) (v : AV U) :
    ∀ a ∈ step6 so K.ek s prev k v, (∀ n w, a = .setAttr n w → n = K.norm k) ∧
      (∀ n, a = .removeAttr n → n = k) := by
  intro a ha
  unfold step6 at ha
  simp only at ha
  repeat' split at ha
  all_goals (first
    | exact stepKM_names K _ _ _ _ a ha
    | (simp only [List.mem_cons, List.not_mem_nil, or_false] at ha; try subst ha; simp))

theorem step6_goodOp (K : Kind) (s : Unify.Spread.ElS (AV U)) (prev : Obj (AV U)) (k : String) (v : AV U) :
    ∀ a ∈ step6 so K.ek s prev k v, GoodOp K (⟨k, a⟩ : DOp U) := by
  intro a ha
  obtain ⟨h1, h2⟩ := step6_names K s prev k v a ha
  refine ⟨⟨fun h => ?_, fun ⟨w, hw⟩ => ?_⟩, ?_, h1, h2⟩
  · rcases step6_event K s prev v h with e | ⟨e, _⟩
    · rw [e] at ha; simp only [List.mem_singleton] at ha; exact ⟨v, ha⟩
    · rw [e] at ha; cases ha
  · cases h : evKey k with
    | true => rfl
    | false =>
      simp only at hw
      exact absurd (hw ▸ ha) (step6_no_event K s prev v w h)
  · cases h : otherOnKey k with
    | false => rfl
    | true => rw [step6_other K s prev v h] at ha; cases ha

theorem type_goodOp (K : Kind) (s : Unify.Spread.ElS (AV U)) (v pv : AV U) :
    ∀ a ∈ stepKM so K.ek s "type" v pv, GoodOp K (⟨"type", a⟩ : DOp U) := by
  intro a ha
  obtain ⟨h1, h2⟩ := stepKM_names K s "type" v pv a ha
  refine ⟨⟨fun h => ?_, fun ⟨w, hw⟩ => ?_⟩, (show otherOnKey "type" = false by decide), h1, h2⟩
  · rw [evKey_iff] at h; exact absurd (show startsWithOn "type" = true from h) (by decide)
  · simp only at hw
    exact absurd (hw ▸ ha) (stepKM_no_event _ _ _ _ _ w)

/-- One application of ApplySpreadAttributes performs operations `os` with `GoodOp`, in order. -/
theorem applySpread_ops (K : Kind) (d : Dom U) (prev : Obj (AV U)) (items : List (String × AV U)) :
    ∃ os : List (DOp U), (∀ o ∈ os, GoodOp K o) ∧
      (d.applySpread K prev items).1 = os.foldl (Dom.perform K) d := by
  have hf : ∀ (es : List (String × AV U)) (d : Dom U), ∃ os : List (DOp U), (∀ o ∈ os, GoodOp K o) ∧
      es.foldl (Dom.key K prev) d = os.foldl (Dom.perform K) d := by
    intro es
    induction es with
    | nil => exact fun d => ⟨[], by simp, rfl⟩
    | cons p es ih =>
      intro d
      obtain ⟨os, h1, h2⟩ := ih (Dom.key K prev d p)
      refine ⟨((step6 so K.ek (d.view K) prev p.1 p.2).map fun a => ⟨p.1, a⟩) ++ os, fun o ho => ?_, ?_⟩
      · rcases List.mem_append.mp ho with ho | ho
        · obtain ⟨a, ha, rfl⟩ := List.mem_map.mp ho
          exact step6_goodOp K _ prev _ _ a ha
        · exact h1 o ho
      · rw [List.foldl_cons, h2, List.foldl_append]; rfl
  obtain ⟨os, h1, h2⟩ := hf ((nextObj prev items).filter fun p =>
    !((d.typeFirst K prev (nextObj prev items)).2 && p.1 == "type")) (d.typeFirst K prev (nextObj prev items)).1
  have ht : ∃ os : List (DOp U), (∀ o ∈ os, GoodOp K o) ∧
      (d.typeFirst K prev (nextObj prev items)).1 = os.foldl (Dom.perform K) d := by
    unfold Dom.typeFirst
    split
    · simp only
      split
      · refine ⟨_, fun o ho => ?_, rfl⟩
        obtain ⟨a, ha, rfl⟩ := List.mem_map.mp ho
        exact type_goodOp K _ _ _ a ha
      · exact ⟨[], by simp, rfl⟩
    · exact ⟨[], by simp, rfl⟩
  obtain ⟨os0, h3, h4⟩ := ht
  refine ⟨os0 ++ os, fun o ho => (List.mem_append.mp ho).elim (h3 o) (h1 o), ?_⟩
  rw [List.foldl_append, ← h4, ← h2]; rfl

/-! ## The keys `On`, `ON` and `oN` -/

/-- A key of two code points that starts with another case of `on` (event.spread.other-case). -/
def twoKey (k : String) : Prop := k = "On" ∨ k = "ON" ∨ k = "oN"

/-- The operation changes the content attribute `m`. -/
def touches (K : Kind) (m : String) (o : DOp U) : Prop :=
  (∃ n v, o.act = .setAttr n v ∧ K.lc n = m) ∨ ∃ n, o.act = .removeAttr n ∧ K.lc n = m

/-- ASCII lowercase of a code point, as a number. -/
theorem toLower_toNat (c : Char) :
    c.toLower.toNat = if 65 ≤ c.toNat ∧ c.toNat ≤ 90 then c.toNat + 32 else c.toNat := by
  unfold Char.toLower
  split
  · rename_i hx
    have h1 : 65 ≤ c.toNat := UInt32.le_iff_toNat_le.mp hx.1
    have h2 : c.toNat ≤ 90 := UInt32.le_iff_toNat_le.mp hx.2
    rw [ite_eq_left ⟨h1, h2⟩]
    show (c.val + 32).toNat = _
    rw [UInt32.toNat_add]
    show (c.toNat + 32) % 4294967296 = _
    omega
  · rename_i hx
    rw [ite_eq_right (fun h => hx ⟨UInt32.le_iff_toNat_le.mpr h.1, UInt32.le_iff_toNat_le.mpr h.2⟩)]

theorem toLower_idem (c : Char) : c.toLower.toLower = c.toLower := by
  apply Char.toNat_inj.mp
  rw [toLower_toNat c.toLower, toLower_toNat c]
  repeat' split
  all_goals omega

/-- The names whose lowercase is `on`. -/
theorem lower_two {s : String} (h : lower s = "on") : s = "on" ∨ twoKey s := by
  have h1 : s.toList.map Char.toLower = ['o', 'n'] := by
    have := congrArg String.toList h
    unfold lower at this
    rw [String.toList_ofList] at this
    exact this
  have hc : ∀ (c d : Char), c.toLower = d → c = d ∨ c.toNat = d.toNat - 32 := by
    intro c d hd
    have := toLower_toNat c
    rw [hd] at this
    split at this
    · right; omega
    · exact .inl (Char.toNat_inj.mp this.symm)
  have ho : ∀ c : Char, c.toLower = 'o' → c = 'o' ∨ c = 'O' := fun c h => by
    rcases hc c 'o' h with h | h
    · exact .inl h
    · exact .inr (Char.toNat_inj.mp h)
  have hn : ∀ c : Char, c.toLower = 'n' → c = 'n' ∨ c = 'N' := fun c h => by
    rcases hc c 'n' h with h | h
    · exact .inl h
    · exact .inr (Char.toNat_inj.mp h)
  have hs : ∀ l : List Char, s.toList = l → s = String.ofList l := fun l e => by
    rw [← e, String.ofList_toList]
  match e : s.toList with
  | [] => rw [e] at h1; simp at h1
  | [_] => rw [e] at h1; simp at h1
  | _ :: _ :: _ :: _ => rw [e] at h1; simp at h1
  | [a, b] =>
    rw [e] at h1
    simp only [List.map_cons, List.map_nil, List.cons.injEq, and_true] at h1
    have hs := hs _ e
    rcases ho a h1.1 with e1 | e1 <;> rcases hn b h1.2 with e2 | e2 <;> rw [e1, e2] at hs
    · exact .inl hs
    · exact .inr (.inr (.inr hs))
    · exact .inr (.inl hs)
    · exact .inr (.inr (.inl hs))

omit [DecidableEq U] in
/-- An operation that changes the content attribute of a key `On`, `ON` or `oN` is one for such a key. -/
theorem touches_two {K : Kind} {o : DOp U} (ho : GoodOp K o) {k : String} (hk : twoKey k)
    (ht : touches K (K.lc k) o) : twoKey o.key := by
  have hon : o.key ≠ "on" := by
    intro e
    obtain ⟨v, hv⟩ := ho.ev.mp (by rw [e, evKey_iff]; decide)
    rcases ht with ⟨n, w, h, _⟩ | ⟨n, h, _⟩ <;> rw [hv] at h <;> cases h
  have hlow : lower k = "on" := by rcases hk with rfl | rfl | rfl <;> decide
  -- the name of the attribute is that of the key
  have hname : K.lc (K.norm o.key) = K.lc k ∨ K.lc o.key = K.lc k := by
    rcases ht with ⟨n, w, h, e⟩ | ⟨n, h, e⟩
    · rw [ho.set n w h] at e; exact .inl e
    · rw [ho.remove n h] at e; exact .inr e
  cases hf : K.foreign with
  | true =>
    have : o.key = k := by simpa [Kind.lc, Kind.norm, hf] using hname
    rw [this]; exact hk
  | false =>
    simp only [Kind.lc, hf, Bool.false_eq_true, ite_false, hlow] at hname
    have hl : lower o.key = "on" := by
      rcases hname with h | h
      · unfold Kind.norm at h
        split at h
        · exact h
        · cases hk' : aliases.lookup (lower o.key) with
          | some v =>
            exfalso
            rw [hk'] at h
            have hm : ∀ p ∈ aliases, lower p.2 ≠ "on" := by decide
            exact hm (lower o.key, v) (mem_of_lookup hk') h
          | none =>
            rw [hk'] at h
            have hid : lower (lower o.key) = lower o.key := by
              unfold lower
              rw [String.toList_ofList, List.map_map]
              congr 1
              apply List.map_congr_left
              exact fun c _ => toLower_idem c
            rw [← hid]; exact h
      · exact h
    exact (lower_two hl).resolve_left hon

omit [DecidableEq U] in
theorem perform_attr (K : Kind) (d : Dom U) (o : DOp U) {m : String} (h : ¬ touches K m o) :
    (d.perform K o).attrs m = d.attrs m := by
  unfold Dom.perform
  cases ho : o.act with
  | setAttr n v => simp only; rw [ite_eq_right (fun e => h (.inl ⟨n, v, ho, e.symm⟩))]
  | removeAttr n => simp only; rw [ite_eq_right (fun e => h (.inr ⟨n, ho, e.symm⟩))]
  | _ => rfl

omit [DecidableEq U] in
theorem foldPerform_attr (K : Kind) {m : String} : ∀ (os : List (DOp U)) (d : Dom U),
    (∀ o ∈ os, ¬ touches K m o) → (os.foldl (Dom.perform K) d).attrs m = d.attrs m
  | [], _, _ => rfl
  | o :: os, d, h => by
    rw [List.foldl_cons, foldPerform_attr K os _ (fun p hp => h p (List.mem_cons_of_mem _ hp)),
      perform_attr K d o (h o (by simp))]

omit [DecidableEq U] in
theorem performAll_attr (K : Kind) (d : Dom U) (k : String) (as : List (Act (AV U))) {m : String}
    (h : ∀ a ∈ as, ¬ touches K m (⟨k, a⟩ : DOp U)) : (d.performAll K k as).attrs m = d.attrs m :=
  foldPerform_attr K _ d (fun o ho => by obtain ⟨a, ha, rfl⟩ := List.mem_map.mp ho; exact h a ha)

/-- The value of the key as a content attribute: absent for undefined or null, and the value otherwise; a
    function is not set. -/
def ShownAs (a : Option (AV U)) (v : AV U) : Prop :=
  (v.nullish = true → a = none) ∧ (v.nullish = false → (∀ u, v ≠ .fn u) → a = some v)

/-- The attribute name of the keys `On`, `ON` and `oN`: `on` on an HTML element, the key on another. -/
theorem two_name (K : Kind) {k : String} (hk : twoKey k) : K.lc (K.norm k) = K.lc k := by
  unfold Kind.lc Kind.norm
  cases K.foreign with
  | true => rfl
  | false => cases K.custom with
    | true => rfl
    | false => rcases hk with rfl | rfl | rfl <;> decide

/-- Step 6 for a key `On`, `ON` or `oN` without a property setter (sec-applyspreadattributes steps 6.c,
    6.k, 6.m): like any other attribute. -/
theorem step6_two (K : Kind) (s : Unify.Spread.ElS (AV U)) (prev : Obj (AV U)) {k : String} (v : AV U)
    (hk : twoKey k) (hs : K.setters.contains (K.norm k) = false) :
    (step6 so K.ek s prev k v = [] ∧ v = cur prev k ∧ (v = .undef → (s.attrs k).isSome = false)) ∨
    step6 so K.ek s prev k v = (if v.nullish then [.removeAttr k]
      else if so.isFn v then [] else [.setAttr (K.norm k) v]) := by
  have b1 : (k == "class") = false := by rcases hk with rfl | rfl | rfl <;> decide
  have b2 : (k == "style") = false := by rcases hk with rfl | rfl | rfl <;> decide
  have b3 : (k == "value") = false := by rcases hk with rfl | rfl | rfl <;> decide
  have b4 : evKey k = false := by rw [evKey_iff]; rcases hk with rfl | rfl | rfl <;> decide
  have b5 : otherOnKey k = false := by rcases hk with rfl | rfl | rfl <;> decide
  have b6 : (k == "autofocus") = false := by rcases hk with rfl | rfl | rfl <;> decide
  have b7 : (k == "selected") = false := by rcases hk with rfl | rfl | rfl <;> decide
  have b8 : (k == "checked") = false := by rcases hk with rfl | rfl | rfl <;> decide
  have b9 : k.startsWith "$$" = false := by
    rw [String.startsWith_string_eq_false_iff]
    rcases hk with rfl | rfl | rfl <;> decide
  have b10 : (K.norm k == "defaultValue") = false ∧ (K.norm k == "defaultChecked") = false := by
    unfold Kind.norm
    split <;> rcases hk with rfl | rfl | rfl <;> decide
  unfold step6
  simp only [b1, b2, b3, b4, b5, b6, b7, b9, Bool.or_self, Bool.false_eq_true, ite_false, Bool.and_false,
    Bool.false_and]
  split
  · rename_i hc
    simp only [Bool.and_eq_true, Bool.not_eq_true'] at hc
    refine .inl ⟨rfl, by have := hc.1; simpa [so, cur] using this, fun hv => ?_⟩
    have h2 := hc.2
    rw [hv] at h2
    simpa [so] using h2
  · refine .inr ?_
    unfold stepKM
    simp only [Kind.ek, bne, b10.1, b10.2, hs, b3, b8, Bool.or_self, Bool.and_false, Bool.not_false,
      Bool.and_true, Bool.or_true, Bool.false_eq_true, ite_false, so]
    cases hn : v.nullish with
    | true => simp
    | false =>
      simp only [Bool.false_eq_true, ite_false]
      cases v <;> simp

/-- The content attribute of a key `On`, `ON` or `oN` of the merged object of an element
    (event.spread.other-case): the value of the key in the merged object, when no operation for another key
    changed the content attribute of that name (as another of these keys does on an HTML element), and the
    element has no property setter of that name. -/
def TwoOK (el : El U) : Prop := ∀ k, twoKey k → el.decl.kind.setters.contains (el.decl.kind.norm k) = false →
  (∀ o ∈ el.dom.trace, o.key ≠ k → ¬ touches el.decl.kind (el.decl.kind.lc k) o) →
  ShownAs (el.dom.attrs (el.decl.kind.lc k)) (cur el.prev k)

/-- One application of ApplySpreadAttributes and the content attribute of the key `k`. -/
theorem apply_two (K : Kind) (d : Dom U) (prev : Obj (AV U)) (items : List (String × AV U)) {k : String}
    (hk : twoKey k) (hs : K.setters.contains (K.norm k) = false)
    (hother : ∀ o ∈ (d.applySpread K prev items).1.trace, o.key ≠ k → ¬ touches K (K.lc k) o)
    (h0 : ShownAs (d.attrs (K.lc k)) (cur prev k)) :
    ShownAs ((d.applySpread K prev items).1.attrs (K.lc k)) (cur (d.applySpread K prev items).2 k) := by
  -- the entries of the merged object, one by one
  have hf : ∀ (es : List (String × AV U)) (d' : Dom U), Keyed es →
      (∀ o ∈ (es.foldl (Dom.key K prev) d').trace, o.key ≠ k → ¬ touches K (K.lc k) o) →
      ShownAs (d'.attrs (K.lc k)) (cur prev k) →
      (∀ v, (k, v) ∈ es → ShownAs ((es.foldl (Dom.key K prev) d').attrs (K.lc k)) v) ∧
      ((∀ v, (k, v) ∉ es) → (es.foldl (Dom.key K prev) d').attrs (K.lc k) = d'.attrs (K.lc k)) := by
    intro es
    induction es with
    | nil => exact fun d' _ _ _ => ⟨by simp, fun _ => rfl⟩
    | cons p es ih =>
      intro d' hkd ho hp
      rw [List.foldl_cons] at ho ⊢
      have hkd' : Keyed es := by
        unfold Keyed at hkd ⊢; rw [List.map_cons, List.nodup_cons] at hkd; exact hkd.2
      have hgrow : ∃ T, (es.foldl (Dom.key K prev) (Dom.key K prev d' p)).trace =
          (Dom.key K prev d' p).trace ++ T := by
        clear ih ho hp hkd hkd'
        generalize Dom.key K prev d' p = e
        induction es generalizing e with
        | nil => exact ⟨[], by simp⟩
        | cons q es ih =>
          obtain ⟨T, hT⟩ := ih (Dom.key K prev e q)
          refine ⟨_, by rw [List.foldl_cons, hT, Dom.key, performAll_trace', List.append_assoc]⟩
      by_cases hpk : p.1 = k
      · obtain ⟨p1, v⟩ := p
        simp only at hpk; subst hpk
        have hnot : ∀ w, (p1, w) ∉ es := by
          intro w hw
          unfold Keyed at hkd
          rw [List.map_cons, List.nodup_cons] at hkd
          exact hkd.1 (List.mem_map.mpr ⟨_, hw, rfl⟩)
        have hv : ShownAs ((Dom.key K prev d' (p1, v)).attrs (K.lc p1)) v := by
          unfold Dom.key
          rcases step6_two K (d'.view K) prev v hk hs with ⟨e, hv, _⟩ | e
          · simp only [e]
            show ShownAs (d'.attrs (K.lc p1)) v
            rw [hv]; exact hp
          · simp only [e]
            cases hn : v.nullish with
            | true => simp [Dom.performAll, Dom.perform, ShownAs, hn]
            | false =>
              cases v with
              | fn u => exact ⟨fun h => (by cases h), fun _ h => absurd rfl (h u)⟩
              | undef => cases hn
              | null => cases hn
              | _ => simp [Dom.performAll, Dom.perform, ShownAs, two_name K hk, so, AV.nullish]
        have hrest : (es.foldl (Dom.key K prev) (Dom.key K prev d' (p1, v))).attrs (K.lc p1) =
            (Dom.key K prev d' (p1, v)).attrs (K.lc p1) := by
          clear ih hv
          generalize Dom.key K prev d' (p1, v) = e at ho
          clear hgrow hkd
          induction es generalizing e with
          | nil => rfl
          | cons q es ih2 =>
            rw [List.foldl_cons] at ho ⊢
            have hq : q.1 ≠ p1 := fun e => hnot q.2 (by rw [← e]; simp)
            have hg : ∃ T, (es.foldl (Dom.key K prev) (Dom.key K prev e q)).trace =
                (Dom.key K prev e q).trace ++ T := by
              generalize Dom.key K prev e q = e'
              clear ih2 ho hnot hkd'
              induction es generalizing e' with
              | nil => exact ⟨[], by simp⟩
              | cons q es ih =>
                obtain ⟨T, hT⟩ := ih (Dom.key K prev e' q)
                refine ⟨_, by rw [List.foldl_cons, hT, Dom.key, performAll_trace', List.append_assoc]⟩
            obtain ⟨T, hT⟩ := hg
            rw [ih2 (by unfold Keyed at hkd' ⊢; rw [List.map_cons, List.nodup_cons] at hkd'; exact hkd'.2)
              (fun w hw => hnot w (List.mem_cons_of_mem _ hw)) (Dom.key K prev e q) ho]
            refine performAll_attr K e q.1 _ (fun a ha => ho _ ?_ hq)
            rw [hT, Dom.key, performAll_trace']
            simp only [List.mem_append, List.mem_map]
            exact .inl (.inr ⟨a, ha, rfl⟩)
        refine ⟨fun w hw => ?_, fun h => absurd (by simp) (h v)⟩
        rcases List.mem_cons.mp hw with e | hw
        · cases e; rw [hrest]; exact hv
        · exact absurd hw (hnot w)
      · obtain ⟨T, hT⟩ := hgrow
        have hkeep : (Dom.key K prev d' p).attrs (K.lc k) = d'.attrs (K.lc k) := by
          refine performAll_attr K d' p.1 _ (fun a ha => ho _ ?_ hpk)
          rw [hT, Dom.key, performAll_trace']
          simp only [List.mem_append, List.mem_map]
          exact .inl (.inr ⟨a, ha, rfl⟩)
        obtain ⟨i1, i2⟩ := ih (Dom.key K prev d' p) hkd' ho (by rw [hkeep]; exact hp)
        refine ⟨fun v hv => ?_, fun h => ?_⟩
        · rcases List.mem_cons.mp hv with e | hv
          · exact absurd (by rw [← e]) hpk
          · exact i1 v hv
        · rw [i2 (fun v hv => h v (List.mem_cons_of_mem _ hv)), hkeep]
  let next := nextObj prev items
  let r := d.typeFirst K prev next
  let es := next.filter fun p => !(r.2 && p.1 == "type")
  have hr : (d.applySpread K prev items).1 = es.foldl (Dom.key K prev) r.1 := rfl
  have hr2 : (d.applySpread K prev items).2 = next := rfl
  rw [hr] at hother
  rw [hr, hr2]
  have hes : Keyed es := by
    have := keyed_nextObj prev items
    unfold Keyed at this ⊢
    exact (List.filter_sublist.map _).nodup this
  have ht : r.1.attrs (K.lc k) = d.attrs (K.lc k) := by
    have hgrow : ∀ (es : List (String × AV U)) (e : Dom U), ∃ T,
        (es.foldl (Dom.key K prev) e).trace = e.trace ++ T := by
      intro es
      induction es with
      | nil => exact fun e => ⟨[], by simp⟩
      | cons q es ih =>
        intro e
        obtain ⟨T, hT⟩ := ih (Dom.key K prev e q)
        refine ⟨_, by rw [List.foldl_cons, hT, Dom.key, performAll_trace', List.append_assoc]⟩
    obtain ⟨T, hT⟩ := hgrow es r.1
    rw [hT] at hother
    show (d.typeFirst K prev next).1.attrs _ = _
    have ho' : ∀ o ∈ (d.typeFirst K prev next).1.trace, o.key ≠ k → ¬ touches K (K.lc k) o :=
      fun o h => hother o (List.mem_append_left _ h)
    clear hother hT hf
    unfold Dom.typeFirst at ho' ⊢
    split
    · rename_i h1
      rw [ite_eq_left h1] at ho'
      simp only at ho' ⊢
      split
      · rename_i h2
        rw [ite_eq_left h2] at ho'
        refine performAll_attr K d "type" _ (fun a ha => ho' _ ?_ ?_)
        · simp only; rw [performAll_trace']
          simp only [List.mem_append, List.mem_map]
          exact .inr ⟨a, ha, rfl⟩
        · rcases hk with rfl | rfl | rfl
          · exact (by decide : "type" ≠ "On")
          · exact (by decide : "type" ≠ "ON")
          · exact (by decide : "type" ≠ "oN")
      · rfl
    · rfl
  obtain ⟨g1, g2⟩ := hf es r.1 hes hother (by rw [ht]; exact h0)
  have htype : (k == "type") = false := by rcases hk with rfl | rfl | rfl <;> decide
  cases ho : oget next k with
  | some v =>
    have := g1 v (List.mem_filter.mpr ⟨mem_of_oget ho, by simp [htype]⟩)
    unfold cur; rw [ho]; exact this
  | none =>
    have hp : oget prev k = none := by
      have h1 : k ≠ "class" := by rcases hk with rfl | rfl | rfl <;> decide
      have h4 : k.startsWith "$$" = false := by
        rw [String.startsWith_string_eq_false_iff]
        rcases hk with rfl | rfl | rfl <;> decide
      have h := ho
      simp only [next, nextObj] at h
      rw [Unify.Spread.oget_step4 _ _ _ h1, Unify.Spread.oget_withRemoved, h4] at h
      cases hp : ohas prev k with
      | false => exact Unify.Spread.oget_none_of_not_has _ _ hp
      | true =>
        rw [hp] at h
        cases hm : ohas (merge items) k with
        | true => rw [hm] at h; exact absurd h (Unify.Spread.oget_ne_none_of_has _ _ hm)
        | false => rw [hm] at h; simp at h
    rw [g2 (fun v hv => ?_), ht]
    · unfold cur at h0 ⊢; rw [ho]; rw [hp] at h0; exact h0
    · have := keyed_lookup _ (keyed_nextObj prev items) k v (List.mem_filter.mp hv).1
      rw [show oget next k = _ from this] at ho; cases ho

/-! ## The invariant -/

/-- What the items `items` of an element without a merged object set on it: when it is created, with the
    values `vals`, and at each update, with the values of `updates` (sec-attribute-runtime-client). -/
def plainDom (K : Kind) (items : List (Item U)) (vals : Nat → AV U) (updates : List (Nat → AV U)) : Dom U :=
  updates.foldl (fun d vals => items.foldl (Item.update K vals) d) (items.foldl (Item.apply K vals) {})

/-- What is set on an element: the attributes that are not event attributes, or the keys of the merged
    object that are attributes (event.custom-element, event.spread.handler, event.spread.other-case). -/
structure DomOK (el : El U) : Prop where
  plain : el.decl.merges = false → ∃ vals updates, el.dom =
    plainDom el.decl.kind (el.decl.items.filter fun i => i.event.isNone) vals updates
  ops : el.decl.merges = true → ∀ o ∈ el.dom.trace, GoodOp el.decl.kind o
  set : el.decl.merges = true → SetBy el.decl.kind el.dom.trace el.dom
  two : el.decl.merges = true → TwoOK el

omit [DecidableEq U] in
/-- An event attribute sets nothing on the element (sec-applyattribute step 2). -/
theorem apply_filter (K : Kind) (vals : Nat → AV U) : ∀ (items : List (Item U)) (d : Dom U),
    items.foldl (Item.apply K vals) d =
      (items.filter fun i => i.event.isNone).foldl (Item.apply K vals) d
  | [], _ => rfl
  | i :: items, d => by
    cases h : i.event with
    | some p =>
      have h' : ¬ (i.event.isNone = true) := by simp [h]
      rw [List.filter_cons_of_neg (p := fun i : Item U => i.event.isNone) h', List.foldl_cons]
      have : Item.apply K vals d i = d := by unfold Item.apply; rw [h]
      rw [this, apply_filter K vals items d]
    | none =>
      rw [List.filter_cons_of_pos (by simp [h]), List.foldl_cons, List.foldl_cons, apply_filter K vals items]

omit [DecidableEq U] in
/-- An event attribute sets nothing on the element at an update (sec-applyattribute step 2). -/
theorem update_filter (K : Kind) (vals : Nat → AV U) : ∀ (items : List (Item U)) (d : Dom U),
    items.foldl (Item.update K vals) d =
      (items.filter fun i => i.event.isNone).foldl (Item.update K vals) d
  | [], _ => rfl
  | i :: items, d => by
    cases h : i.event with
    | some p =>
      have h' : ¬ (i.event.isNone = true) := by simp [h]
      rw [List.filter_cons_of_neg (p := fun i : Item U => i.event.isNone) h', List.foldl_cons]
      have : Item.update K vals d i = d := by
        unfold Item.update; split
        · unfold Item.apply; rw [h]
        · rfl
      rw [this, update_filter K vals items d]
    | none =>
      rw [List.filter_cons_of_pos (by simp [h]), List.foldl_cons, List.foldl_cons, update_filter K vals items]

omit [DecidableEq U] in
/-- Without items nothing is set, whatever the updates are. -/
theorem plainDom_nil (K : Kind) (vals : Nat → AV U) : ∀ updates, plainDom K [] vals updates = {} := by
  intro updates
  unfold plainDom
  induction updates with
  | nil => rfl
  | cons v vs ih => exact ih

theorem spread_dom {S : ES U} (D : Page U) (x : Nat) {el : El U} (hm : el.decl.merges = true)
    (h : DomOK el) : ∀ y g, (S.spread D x el).els y = some g → DomOK g ∨ S.els y = some g := by
  intro y g hy
  simp only [ES.spread, ES.put] at hy
  split at hy
  · refine .inl ?_
    cases hy
    obtain ⟨os, h1, h2⟩ := applySpread_ops el.decl.kind { el.dom with trace := [] } el.prev
      (evalItems S.vals el.decl.items)
    have ht : (Dom.applySpread el.decl.kind { el.dom with trace := [] } el.prev
        (evalItems S.vals el.decl.items)).1.trace = os := by rw [h2, foldPerform_trace]; rfl
    refine ⟨fun h' => (by simp only at h'; rw [hm] at h'; cases h'), fun _ o ho => ?_, fun _ => ?_, fun _ => ?_⟩
    · simp only at ho ⊢
      rcases List.mem_append.mp ho with ho | ho
      · exact h.ops hm o ho
      · exact h1 o (by rw [← ht]; exact ho)
    · simp only
      rw [ht]
      have := foldPerform_setBy el.decl.kind os el.dom.trace { el.dom with trace := [] } (h.set hm)
      rw [← h2] at this
      exact this
    · intro k hk hs ho
      simp only at hs ho ⊢
      refine apply_two el.decl.kind _ el.prev _ hk hs (fun o ho' => ho o (List.mem_append_right _ ho')) ?_
      exact h.two hm k hk hs (fun o ho' => ho o (List.mem_append_left _ ho'))
  · exact .inr hy

/-- **What the attributes set on every element of a page** (`DomOK`). -/
theorem ereach_dom {S : ES U} (h : EReach S) : ∀ x el, S.els x = some el → DomOK el := by
  obtain ⟨os, rfl⟩ := h
  suffices ∀ (os : List (EOp U)) (S : ES U), (∀ x el, S.els x = some el → DomOK el) →
      ∀ x el, (os.foldl estep S).els x = some el → DomOK el from
    this os _ (fun x el h => by cases h)
  intro os
  induction os with
  | nil => exact fun _ h => h
  | cons o os ih =>
    refine fun S h => ih _ ?_
    cases o with
    | set n v => exact h
    | other o => simp only [estep]; split <;> exact h
    | update x =>
      simp only [estep]
      split
      · rename_i el e
        split
        · rename_i hm
          exact fun y g hy => (spread_dom S.page x hm (h x el e) y g hy).elim id (h y g)
        · rename_i hm
          intro y g hy
          simp only [ES.put] at hy
          split at hy
          · cases hy
            refine ⟨fun h' => ?_, fun h' => absurd h' hm, fun h' => absurd h' hm, fun h' => absurd h' hm⟩
            obtain ⟨vals, vs, hv⟩ := (h x el e).plain h'
            refine ⟨vals, vs ++ [S.vals], ?_⟩
            simp only
            rw [update_filter, hv]
            simp [plainDom, List.foldl_append]
          · exact h y g hy
      · exact h
    | element d =>
      simp only [estep, ES.element]
      split
      · rename_i hm
        refine fun y g hy => (spread_dom _ _ (el := ⟨d, {}, []⟩) hm ?_ y g hy).elim id (h y g)
        refine ⟨fun h' => (by rw [hm] at h'; cases h'), fun _ o ho => (by cases ho),
          fun _ => ⟨fun _ _ e => (by cases e), fun _ _ e => (by cases e)⟩, fun _ k _ _ _ => ?_⟩
        exact ⟨fun _ => rfl, fun e => (by cases e)⟩
      · split
        · rename_i hm _
          intro y g hy
          simp only [ES.put] at hy
          split at hy
          · cases hy
            exact ⟨fun _ => ⟨S.vals, [], apply_filter d.kind S.vals d.items {}⟩, fun h' => absurd h' hm,
              fun h' => absurd h' hm, fun h' => absurd h' hm⟩
          · exact h y g hy
        · exact h

end

end SvelteRender.Pkg12Events03
