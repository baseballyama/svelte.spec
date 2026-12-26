/-
  Annex D.6 (SvelteRender), work package 16-special-elements-09: the start tag of `<svelte:element>` next to
  that of a regular element (`applyTag_agree`), and the attributes and properties that it leaves on the
  element that was created (`applyTag_shown`).

  * ApplySpreadAttributes and ApplyAttribute do the same operations for an attribute on which the two sets of
    rules agree (`Plain`), from every state that a sequence of applications reaches (`KeysOK`, `UndefOK`).
  * An attribute whose name is a property of a custom element is set as that property; an attribute whose name
    is no property of the element is set as a content attribute (`Shown`).
-/
import SvelteRender.Pkg16SpecialElements09

namespace SvelteRender.Pkg16SpecialElements09

open SvelteCore
open SvelteRender.Unify.Spread (SO EK ElS Lawful AttrOK performAll perform apply doKey step4 step5 step6 stepKM
  evKey otherOnKey apply_attrOK oget_none_of_not_has has_of_oget)
open SvelteRender.BindEventsExt.Markup (Obj oget ohas oset merge withRemoved removeStep)

variable {V : Type}

/-! ## Results -/

theorem R.bind_ok {α β : Type} {x : R V α} {f : α → R V β} {b : β} (h : (x >>= f) = .ok b) :
    ∃ a, x = .ok a ∧ f a = .ok b := by
  cases x with
  | error e => cases h
  | ok a => exact ⟨a, rfl, h⟩

/-! ## The merged object of a start tag without a spread attribute -/

theorem oget_none {o : Obj V} {k : String} (h : k ∉ o.map (·.1)) : oget o k = none := by
  induction o with
  | nil => rfl
  | cons p o ih =>
    simp only [List.map_cons, List.mem_cons, not_or] at h
    simp only [oget, beq_iff_eq, Ne.symm h.1, ite_false]
    exact ih h.2

theorem oset_new {o : Obj V} {k : String} (v : V) (h : k ∉ o.map (·.1)) : oset o k v = o ++ [(k, v)] := by
  induction o with
  | nil => rfl
  | cons p o ih =>
    simp only [List.map_cons, List.mem_cons, not_or] at h
    simp only [oset, beq_iff_eq, Ne.symm h.1, ite_false, List.cons_append, ih h.2]

theorem merge_nodup {items : Obj V} (h : (items.map (·.1)).Nodup) : merge items = items := by
  suffices ∀ (l acc : Obj V), ((acc ++ l).map (·.1)).Nodup →
      l.foldl (fun o p => oset o p.1 p.2) acc = acc ++ l from this items [] h
  intro l
  induction l with
  | nil => intro acc _; simp
  | cons p l ih =>
    intro acc h
    have hn : p.1 ∉ acc.map (·.1) := by
      simp only [List.map_append, List.map_cons] at h
      exact fun hm => (List.nodup_append.mp h).2.2 _ hm _ (List.mem_cons_self ..) rfl
    rw [List.foldl_cons, oset_new _ hn, ih _ (by simpa using h)]
    simp

theorem withRemoved_same {null : V} {prev next : Obj V} (h : ∀ k ∈ prev.map (·.1), k ∈ next.map (·.1)) :
    withRemoved null prev next = next := by
  unfold withRemoved
  suffices ∀ l : List String, (∀ k ∈ l, k ∈ next.map (·.1)) → l.foldl (removeStep null next) next = next from
    this _ h
  intro l
  induction l with
  | nil => intro _; rfl
  | cons k l ih =>
    intro hl
    have hk : ohas next k = true := by
      obtain ⟨p, hp, he⟩ := List.mem_map.mp (hl k (List.mem_cons_self ..))
      simp only [ohas, List.any_eq_true, beq_iff_eq]
      exact ⟨p, hp, he⟩
    rw [List.foldl_cons, show removeStep null next next k = next from by simp [removeStep, hk]]
    exact ih fun k hk => hl k (List.mem_cons_of_mem _ hk)

/-- The names of the attributes of a start tag are different, which `attribute_duplicate` guarantees, and
    `class` and `style` are not among them (they are `RAttr.classAttr` and `RAttr.styleAttr`). -/
structure Named (items : List Item) : Prop where
  nodup : ((general items).map (·.1)).Nodup
  notCS : ∀ k ∈ (general items).map (·.1), k ≠ "class" ∧ k ≠ "style"

theorem next_eq {O : SO V} {prev items : Obj V} (hn : (items.map (·.1)).Nodup)
    (hc : "class" ∉ items.map (·.1)) (hp : ∀ k ∈ prev.map (·.1), k ∈ items.map (·.1)) :
    step4 O (withRemoved O.null prev (merge items)) = items := by
  rw [merge_nodup hn, withRemoved_same hp, step4, oget_none hc]

theorem apply_snd_eq {O : SO V} {E : EK} {s : ElS V} {prev items : Obj V} (hn : (items.map (·.1)).Nodup)
    (hc : "class" ∉ items.map (·.1)) (hp : ∀ k ∈ prev.map (·.1), k ∈ items.map (·.1)) :
    (apply O E s prev items).2 = items := by
  unfold apply
  simp only [next_eq hn hc hp]

theorem ohas_mem {o : Obj V} {k : String} : ohas o k = true ↔ k ∈ o.map (·.1) := by
  simp only [ohas, List.any_eq_true, beq_iff_eq, List.mem_map]

theorem oget_mem {o : Obj V} (hn : (o.map (·.1)).Nodup) {p : String × V} (h : p ∈ o) : oget o p.1 = some p.2 := by
  obtain ⟨k, v⟩ := p
  exact Unify.Spread.keyed_lookup o hn k v h

/-! ## The values of the attributes -/

theorem evalGen_keys {W : World V} {dyn : Bool} {sc : Scope V} : ∀ {as : List (String × AVal)}
    {vs : List (String × AVal × V)}, evalGen W dyn sc as = .ok vs → vs.map (fun p => (p.1, p.2.1)) = as
  | [], vs, h => by cases h; rfl
  | (k, a) :: as, vs, h => by
    unfold evalGen at h
    obtain ⟨v, _, h⟩ := R.bind_ok h
    obtain ⟨ws, h2, h⟩ := R.bind_ok h
    cases h
    simp only [List.map_cons, evalGen_keys h2]

theorem evalGen_vals {W : World V} {sc : Scope V} : ∀ {as : List (String × AVal)}
    {vs : List (String × AVal × V)}, evalGen W true sc as = .ok vs → ∀ p ∈ vs, attrValue W.C sc p.2.1 = .ok p.2.2
  | [], vs, h, p, hp => by cases h; cases hp
  | (k, a) :: as, vs, h, p, hp => by
    unfold evalGen at h
    obtain ⟨v, h1, h⟩ := R.bind_ok h
    obtain ⟨ws, h2, h⟩ := R.bind_ok h
    cases h
    rcases List.mem_cons.mp hp with rfl | hp
    · exact h1
    · exact evalGen_vals h2 p hp

theorem objOf_keys {W : World V} {dyn : Bool} {sc : Scope V} {items : List Item} {vs : List (String × AVal × V)}
    (h : evalGen W dyn sc (general items) = .ok vs) : (objOf vs).map (·.1) = (general items).map (·.1) := by
  rw [← evalGen_keys h]
  simp [objOf, Function.comp_def]

/-- The result of applying a start tag to the element of a `<svelte:element>`, from an element to which only
    this start tag was applied. -/
theorem applyTag_dyn {W : World V} {E : EK} {sc : Scope V} {items : List Item} {s s' : ElS V} {prev o : Obj V}
    {d : EData V} (hN : Named items) (hp : ∀ k ∈ prev.map (·.1), k ∈ (general items).map (·.1))
    (h : applyTag W true E sc items s prev = .ok (s', o, d)) :
    ∃ vs, evalGen W true sc (general items) = .ok vs ∧ s' = (apply W.O E s prev (objOf vs)).1 ∧ o = objOf vs := by
  unfold applyTag at h
  obtain ⟨vs, h1, h⟩ := R.bind_ok h
  obtain ⟨d', _, h⟩ := R.bind_ok h
  simp only [ite_true] at h
  cases h
  have hk := objOf_keys h1
  exact ⟨vs, h1, rfl, apply_snd_eq (by rw [hk]; exact hN.nodup)
    (by rw [hk]; exact fun hm => (hN.notCS _ hm).1 rfl) (by rw [hk]; exact hp)⟩

/-! ## The rules agree -/

/-- The laws of the oracles that connect values and their Strings: SameValue is equality, a String is not
    undefined, null or a function, and ToString and ToClassAttribute of a String give it back
    (ECMA-262, sec-toclassvalue). -/
structure Laws (W : World V) : Prop where
  lawful : Lawful W.O
  str_isStr : ∀ s, W.O.isStr (W.C.ofString s) = true
  str_nullish : ∀ s, W.O.nullish (W.C.ofString s) = false
  str_isFn : ∀ s, W.O.isFn (W.C.ofString s) = false
  str_text : ∀ s, W.C.text (W.C.ofString s) = .ok s
  str_nullishC : ∀ s, W.C.nullish (W.C.ofString s) = false
  str_class : ∀ s, W.C.classOf true (W.C.ofString s) = .ok (if s = "" then none else some s)

/-- An attribute on which ApplyAttribute and ApplySpreadAttributes agree: it has a value (an attribute without
    a value is `true` in a merged object, and the empty String on a regular element), its value is not a
    function, its name is written in the normalized form, and it is none of the names for which one of the two
    algorithms has a step of its own: `class`, `style`, names that start with `$$` or `on` in any case,
    `autofocus`, `muted`, `value`, `checked`, `selected`, `defaultValue`, `defaultChecked`.
    * `prop`: a property attribute name (`disabled`, `hidden`, ...) has a property setter, and its values are
      no Strings and not undefined or null: ApplyAttribute sets the property for these too, where
      ApplySpreadAttributes uses the content attribute (attr.spread.boolean-string).
    * `defined`: on a custom element the value is not undefined, which SetCustomElementData assigns to a setter
      of a new element, and ApplySpreadAttributes does not. -/
structure Plain (W : World V) (E : EK) (k : String) (a : AVal) : Prop where
  hasValue : a ≠ .bool
  notFn : ∀ sc v, attrValue W.C sc a = .ok v → W.O.isFn v = false
  norm : E.norm k = k
  notCS : k ≠ "class" ∧ k ≠ "style"
  notDollar : k.startsWith "$$" = false
  notOn : evKey k = false ∧ otherOnKey k = false
  notSpecial : k ≠ "autofocus" ∧ k ≠ "muted" ∧ k ≠ "value" ∧ k ≠ "checked" ∧ k ≠ "selected" ∧
    k ≠ "defaultValue" ∧ k ≠ "defaultChecked"
  prop : W.isProp k = true → E.custom = false → E.hasSetter k = true ∧
    ∀ sc v, attrValue W.C sc a = .ok v → W.O.nullish v = false ∧ W.O.isStr v = false
  defined : E.custom = true → ∀ sc v, attrValue W.C sc a = .ok v → W.O.isUndef v = false

/-- An item on which the rules agree: a `Plain` attribute, a `class` attribute with a value whose single
    expression is not quoted (sec-toclassattribute), a `style` attribute with a value, or any event attribute,
    `class:` or `style:` directive, action, attachment, `bind:this` or transition. -/
def Agrees (W : World V) (E : EK) : Item → Prop
  | .tag (.attr k a) => Plain W E k a
  | .tag (.classAttr a clsx) => a ≠ .bool ∧ ∀ e, a = .expr e → clsx = true
  | .tag (.styleAttr a) => a ≠ .bool
  | _ => True

/-- A start tag on which the rules agree, for an element, which may be a custom element. -/
structure Agree (W : World V) (E : EK) (items : List Item) : Prop where
  named : Named items
  items : ∀ i ∈ items, Agrees W E i

theorem mem_general {items : List Item} {p : String × AVal} : p ∈ general items ↔ .tag (.attr p.1 p.2) ∈ items := by
  simp only [general, List.mem_filterMap]
  constructor
  · rintro ⟨i, hi, h⟩
    split at h
    · cases h; exact hi
    · cases h
  · exact fun h => ⟨_, h, rfl⟩

theorem mem_others {items : List Item} {a : RAttr} (h : a ∈ others items) : .tag a ∈ items := by
  simp only [others, List.mem_filterMap] at h
  obtain ⟨i, hi, h⟩ := h
  split at h
  · cases h
  · cases h; exact hi
  · cases h

theorem Agree.plain {W : World V} {E : EK} {items : List Item} (H : Agree W E items) {p : String × AVal}
    (h : p ∈ general items) : Plain W E p.1 p.2 := H.items _ (mem_general.mp h)

theorem evalGen_agree {W : World V} {E : EK} {sc : Scope V} : ∀ {as : List (String × AVal)},
    (∀ p ∈ as, Plain W E p.1 p.2) → evalGen W true sc as = evalGen W false sc as
  | [], _ => rfl
  | (k, a) :: as, h => by
    have ha := (h _ (List.mem_cons_self ..)).hasValue
    rw [evalGen, evalGen, evalGen_agree fun p hp => h p (List.mem_cons_of_mem _ hp)]
    cases a <;> first | rfl | exact absurd rfl ha

theorem attrStep_agree {W : World V} (L : Laws W) {E : EK} {sc : Scope V} {acc : AttrAcc V} {a : RAttr}
    (hne : ∀ k v, a ≠ .attr k v) (h : Agrees W E (.tag a)) :
    attrStep W.C true sc acc a = attrStep W.C false sc acc a := by
  cases a with
  | attr k v => exact absurd rfl (hne k v)
  | classAttr v clsx =>
    obtain ⟨hb, hq⟩ := h
    unfold attrStep
    simp only [ite_true, Bool.false_eq_true, ite_false]
    cases v with
    | bool => exact absurd rfl hb
    | text s =>
      show (W.C.classOf true (W.C.ofString s) >>= _) = _
      rw [L.str_class]; rfl
    | expr e =>
      rw [hq e rfl]
      simp only [attrValue, classBase]
      cases W.C.eval sc e <;> rfl
    | concat ps =>
      simp only [attrValue, classBase]
      cases textRun W.C sc ps with
      | error e => rfl
      | ok s =>
        show (W.C.classOf true (W.C.ofString s) >>= _) = _
        rw [L.str_class]; rfl
  | styleAttr v =>
    unfold attrStep
    simp only [ite_true, Bool.false_eq_true, ite_false]
    have hs : ∀ s, styleBaseV W.C (W.C.ofString s) = .ok (some s) := fun s => by
      unfold styleBaseV
      rw [L.str_nullishC, L.str_text]; rfl
    cases v with
    | bool => exact absurd rfl h
    | text s =>
      show (styleBaseV W.C (W.C.ofString s) >>= _) = _
      rw [hs]; rfl
    | expr e =>
      simp only [attrValue, styleBase]
      cases W.C.eval sc e <;> rfl
    | concat ps =>
      simp only [attrValue, styleBase]
      cases textRun W.C sc ps with
      | error e => rfl
      | ok s =>
        show (styleBaseV W.C (W.C.ofString s) >>= _) = _
        rw [hs]; rfl
  | classDir n e => rfl
  | styleDir n a i => rfl
  | event t e => rfl

theorem attrsOf_agree {W : World V} (L : Laws W) {E : EK} {sc : Scope V} {items : List Item}
    (h : ∀ i ∈ items, Agrees W E i) : attrsOf W.C true sc (others items) = attrsOf W.C false sc (others items) := by
  unfold attrsOf
  suffices ∀ (l : List RAttr) (acc : AttrAcc V), (∀ a ∈ l, (∀ k v, a ≠ .attr k v) ∧ Agrees W E (.tag a)) →
      l.foldlM (attrStep W.C true sc) acc = l.foldlM (attrStep W.C false sc) acc by
    rw [this]
    intro a ha
    refine ⟨fun k v hk => ?_, h _ (mem_others ha)⟩
    subst hk
    simp only [others, List.mem_filterMap] at ha
    obtain ⟨i, _, h⟩ := ha
    split at h
    · cases h
    · rename_i hx _; cases h; exact hx _ _ rfl
    · cases h
  intro l
  induction l with
  | nil => intro _ _; rfl
  | cons a l ih =>
    intro acc h
    have ha := h a (List.mem_cons_self ..)
    rw [List.foldlM_cons, List.foldlM_cons, attrStep_agree L ha.1 ha.2]
    exact bind_congr fun acc' => ih acc' fun a ha => h a (List.mem_cons_of_mem _ ha)

/-! ## The operations of one attribute -/

/-- What both sets of rules do for a `Plain` attribute whose value changed. -/
def plainActs (W : World V) (E : EK) (k : String) (v : V) : List (Unify.Spread.Act V) :=
  if W.O.nullish v && !(E.custom && E.hasSetter k) then [.removeAttr k]
  else if (E.custom || !W.O.isStr v) && E.hasSetter k then [.setProp k v] else [.setAttr k v]

/-- A text value is a String. -/
theorem static_str {W : World V} (L : Laws W) {sc : Scope V} {a : AVal} {v : V} (hb : a ≠ .bool)
    (hv : attrValue W.C sc a = .ok v) (h : isStatic a = true) : W.O.nullish v = false ∧ W.O.isStr v = true := by
  cases a with
  | bool => exact absurd rfl hb
  | text t => cases hv; exact ⟨L.str_nullish t, L.str_isStr t⟩
  | expr e => cases h
  | concat ps => cases h

theorem regActs_plain {W : World V} (L : Laws W) {E : EK} {sc : Scope V} {k : String} {a : AVal} {v : V}
    (h : Plain W E k a) (hv : attrValue W.C sc a = .ok v) : regActs W E k a v = plainActs W E k v := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7⟩ := h.notSpecial
  unfold regActs plainActs
  cases hE : E.custom with
  | true =>
    simp only [h.norm, ite_true, Bool.true_and, Bool.true_or]
    cases E.hasSetter k <;> cases W.O.nullish v <;> rfl
  | false =>
    simp only [h.norm, beq_iff_eq, h1, h2, h3, h5, Bool.false_eq_true, Bool.false_or, Bool.false_and,
      beq_eq_false_iff_ne.mpr h4, beq_eq_false_iff_ne.mpr h6, beq_eq_false_iff_ne.mpr h7, ite_false,
      Bool.not_false, Bool.and_true]
    cases hst : isStatic a with
    | true =>
      have := static_str L h.hasValue hv hst
      simp [this.1, this.2]
    | false =>
      cases hp : W.isProp k with
      | true =>
        have := h.prop hp hE
        simp [this.1, (this.2 _ _ hv).1, (this.2 _ _ hv).2]
      | false => rfl

theorem step6_plain {W : World V} {E : EK} {k : String} {a : AVal} {v : V} {s : ElS V} {prev : Obj V}
    (h : Plain W E k a) (hv : W.O.isFn v = false) : step6 W.O E s prev k v =
      if W.O.sameValue v ((oget prev k).getD W.O.undef) && !(W.O.isUndef v && (s.attrs k).isSome) then []
      else plainActs W E k v := by
  obtain ⟨h1, _, h3, h4, h5, h6, h7⟩ := h.notSpecial
  unfold step6 stepKM plainActs
  simp only [h.norm, h.notDollar, h.notOn.1, h.notOn.2, hv, beq_eq_false_iff_ne.mpr h1,
    beq_eq_false_iff_ne.mpr h3, beq_eq_false_iff_ne.mpr h4, beq_eq_false_iff_ne.mpr h5,
    beq_eq_false_iff_ne.mpr h6, beq_eq_false_iff_ne.mpr h7, beq_eq_false_iff_ne.mpr h.notCS.1,
    beq_eq_false_iff_ne.mpr h.notCS.2, bne, Bool.false_eq_true, Bool.and_false, Bool.false_and, Bool.or_false,
    Bool.false_or, Bool.not_false, Bool.and_true, ite_false, ite_true, Bool.not_and]

/-- The attribute of an undefined value is absent, as is one that was not applied. -/
def UndefOK (O : SO V) (prev : Obj V) (s : ElS V) : Prop :=
  ∀ k, O.isUndef ((oget prev k).getD O.undef) = true → s.attrs k = none

theorem key_agree {W : World V} (L : Laws W) {E : EK} {sc : Scope V} {k : String} {a : AVal} {v : V} {s : ElS V}
    {prev : Obj V} (h : Plain W E k a) (hv : attrValue W.C sc a = .ok v)
    (hu : W.O.isUndef ((oget prev k).getD W.O.undef) = true → s.attrs k = none) :
    doKey W.O E prev s (k, v) = regKey W E prev s (k, a, v) := by
  unfold doKey regKey
  simp only
  rw [step6_plain h (h.notFn _ _ hv), regActs_plain L h hv]
  cases hs : W.O.sameValue v ((oget prev k).getD W.O.undef) with
  | true =>
    have h1 : (W.O.isUndef v && (s.attrs k).isSome) = false := by
      cases hd : W.O.isUndef v with
      | false => rfl
      | true => rw [L.lawful.same_eq _ _ hs] at hd; rw [hu hd]; rfl
    have h2 : (E.custom && (oget prev k).isNone) = false := by
      cases hE : E.custom with
      | false => rfl
      | true =>
        cases ho : oget prev k with
        | some _ => rfl
        | none =>
          have hd := h.defined hE _ _ hv
          rw [L.lawful.same_eq _ _ hs, ho] at hd
          rw [Option.getD_none, show W.O.isUndef W.O.undef = true from L.lawful.undef_isUndef] at hd
          cases hd
    simp only [h1, h2, Bool.not_false, Bool.and_true, ite_true, List.map_nil, performAll, List.foldl_nil]
  | false => simp only [Bool.false_and, Bool.false_eq_true, ite_false]

theorem regKey_other {W : World V} (L : Laws W) {E : EK} {sc : Scope V} {k k' : String} {a : AVal} {v : V} {s : ElS V}
    {prev : Obj V} (h : Plain W E k a) (hv : attrValue W.C sc a = .ok v) (hk : k' ≠ k) :
    (regKey W E prev s (k, a, v)).attrs k' = s.attrs k' := by
  unfold regKey
  simp only
  split
  · rfl
  · rw [regActs_plain L h hv]
    unfold plainActs
    split
    · simp [performAll, perform, hk]
    · split <;> simp [performAll, perform, hk]

theorem regKey_undef {W : World V} (L : Laws W) {E : EK} {sc : Scope V} {k : String} {a : AVal} {v : V} {s : ElS V}
    {prev : Obj V} (h : Plain W E k a) (hv : attrValue W.C sc a = .ok v)
    (hu : W.O.isUndef ((oget prev k).getD W.O.undef) = true → s.attrs k = none) (hd : W.O.isUndef v = true) :
    (regKey W E prev s (k, a, v)).attrs k = none := by
  have hE : E.custom = false := by
    cases hE : E.custom with
    | false => rfl
    | true => rw [h.defined hE _ _ hv] at hd; cases hd
  unfold regKey
  simp only [hE, Bool.false_and, Bool.not_false, Bool.and_true]
  split
  · rename_i hs; rw [L.lawful.same_eq _ _ hs] at hd; exact hu hd
  · rw [regActs_plain L h hv]
    unfold plainActs
    simp [hE, L.lawful.isUndef_nullish _ hd, performAll, perform]

/-- The two folds are equal, and the invariant holds after them for the new values. -/
theorem folds_agree {W : World V} (L : Laws W) {E : EK} {sc : Scope V} {prev : Obj V} :
    ∀ (vs : List (String × AVal × V)) (s : ElS V), (vs.map (·.1)).Nodup →
      (∀ p ∈ vs, Plain W E p.1 p.2.1 ∧ attrValue W.C sc p.2.1 = .ok p.2.2) →
      (∀ p ∈ vs, W.O.isUndef ((oget prev p.1).getD W.O.undef) = true → s.attrs p.1 = none) →
      (objOf vs).foldl (doKey W.O E prev) s = vs.foldl (regKey W E prev) s ∧
        (∀ p ∈ vs, W.O.isUndef p.2.2 = true → (vs.foldl (regKey W E prev) s).attrs p.1 = none) ∧
        ∀ k, k ∉ vs.map (·.1) → (vs.foldl (regKey W E prev) s).attrs k = s.attrs k
  | [], s, _, _, _ => ⟨rfl, fun _ h => (by cases h), fun _ _ => rfl⟩
  | (k, a, v) :: vs, s, hn, hP, hu => by
    simp only [List.map_cons, List.nodup_cons] at hn
    obtain ⟨hp, hv⟩ := hP _ (List.mem_cons_self ..)
    have hu0 := hu _ (List.mem_cons_self ..)
    have hne : ∀ p ∈ vs, p.1 ≠ k := fun p hm he => hn.1 (List.mem_map.mpr ⟨p, hm, he⟩)
    obtain ⟨h1, h2, h3⟩ := folds_agree L vs (regKey W E prev s (k, a, v)) hn.2
      (fun p hm => hP p (List.mem_cons_of_mem _ hm))
      (fun p hm hd => by rw [regKey_other L hp hv (hne p hm)]; exact hu p (List.mem_cons_of_mem _ hm) hd)
    refine ⟨?_, ?_, ?_⟩
    · show List.foldl _ (doKey W.O E prev s (k, v)) (objOf vs) = _
      rw [key_agree L hp hv hu0, h1]; rfl
    · intro p hm hd
      rcases List.mem_cons.mp hm with rfl | hm
      · show (List.foldl _ (regKey W E prev s (k, a, v)) vs).attrs k = none
        rw [h3 k hn.1]
        exact regKey_undef L hp hv hu0 hd
      · exact h2 p hm hd
    · intro k' hk'
      simp only [List.map_cons, List.mem_cons, not_or] at hk'
      show (List.foldl _ (regKey W E prev s (k, a, v)) vs).attrs k' = _
      rw [h3 k' hk'.2, regKey_other L hp hv hk'.1]

/-- What an element keeps while only this start tag is applied to it. -/
structure KeysOK (W : World V) (items : List Item) (s : ElS V) (prev : Obj V) : Prop where
  keys : ∀ k ∈ prev.map (·.1), k ∈ (general items).map (·.1)
  undef : UndefOK W.O prev s

theorem KeysOK.init {W : World V} {items : List Item} : KeysOK W items (ElS.init : ElS V) [] :=
  ⟨fun _ h => (by cases h), fun _ _ => rfl⟩

/-- **The start tag of a `<svelte:element>` does to its element what it does to a regular element**
    (svelte-element.attributes): with the rules for a spread attribute and with those for a regular element,
    the attributes, properties, classes, styles and listeners are the same, and so is an exception. -/
theorem applyTag_agree {W : World V} (L : Laws W) {E : EK} {sc : Scope V} {items : List Item} (H : Agree W E items)
    {s : ElS V} {prev : Obj V} (hs : KeysOK W items s prev) :
    applyTag W true E sc items s prev = applyTag W false E sc items s prev ∧
      ∀ s' o d, applyTag W false E sc items s prev = .ok (s', o, d) → KeysOK W items s' o := by
  have hv : evalGen W false sc (general items) = evalGen W true sc (general items) :=
    (evalGen_agree fun p hp => H.plain hp).symm
  unfold applyTag
  rw [hv, attrsOf_agree L H.items]
  cases hg : evalGen W true sc (general items) with
  | error e => exact ⟨rfl, fun _ _ _ h => by cases h⟩
  | ok vs =>
    cases hd : attrsOf W.C false sc (others items) with
    | error e => exact ⟨rfl, fun _ _ _ h => by cases h⟩
    | ok d =>
      have hk := objOf_keys hg
      have hk' : vs.map (·.1) = (general items).map (·.1) := by rw [← hk]; simp [objOf, Function.comp_def]
      have hP : ∀ p ∈ vs, Plain W E p.1 p.2.1 ∧ attrValue W.C sc p.2.1 = .ok p.2.2 := fun p hp =>
        ⟨H.plain (p := (p.1, p.2.1)) (by rw [← evalGen_keys hg]; exact List.mem_map.mpr ⟨p, hp, rfl⟩),
          evalGen_vals hg p hp⟩
      obtain ⟨h1, h2, h3⟩ := folds_agree L vs s (by rw [hk']; exact H.named.nodup) hP
        (fun p _ hu => hs.undef p.1 hu)
      have hn : ((objOf vs).map (·.1)).Nodup := by rw [hk]; exact H.named.nodup
      have hc : "class" ∉ (objOf vs).map (·.1) := by rw [hk]; exact fun hm => (H.named.notCS _ hm).1 rfl
      have hap : apply W.O E s prev (objOf vs) = (vs.foldl (regKey W E prev) s, objOf vs) := by
        unfold apply
        simp only [next_eq (O := W.O) (prev := prev) hn hc (by rw [hk]; exact hs.keys)]
        have h5 : step5 W.O E s prev (objOf vs) = (s, false) := by
          have : ohas (objOf vs) "value" = false := by
            rw [Bool.eq_false_iff, ne_eq, ohas_mem, hk]
            intro hm
            obtain ⟨p, hp, he⟩ := List.mem_map.mp hm
            exact (H.plain hp).notSpecial.2.2.1 he
          simp [step5, this]
        rw [h5]
        simp only [Bool.false_eq_true, ite_false, h1]
      constructor
      · show Except.ok ((apply W.O E s prev (objOf vs)).1, (apply W.O E s prev (objOf vs)).2, d) = _
        rw [hap]; rfl
      · intro s' o d' h
        cases h
        refine ⟨fun k hm => by rw [← hk]; exact hm, fun k hu => ?_⟩
        by_cases hm : k ∈ vs.map (·.1)
        · obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hm
          refine h2 p hp ?_
          have : oget (objOf vs) p.1 = some p.2.2 := oget_mem hn (List.mem_map.mpr ⟨p, hp, rfl⟩)
          rw [this] at hu
          exact hu
        · show (List.foldl (regKey W E prev) s vs).attrs k = none
          rw [h3 k hm]
          refine hs.undef k ?_
          rw [oget_none fun hk1 => hm (by rw [hk']; exact hs.keys k hk1)]
          exact L.lawful.undef_isUndef

/-! ## Properties and content attributes -/

/-- An attribute that ApplySpreadAttributes sets as the property or as the content attribute of its name:
    none of the names with a step of their own (sec-applyspreadattributes steps 5, 6.b to 6.h and 6.l), written
    in the normalized form, with a value that is not a function. -/
structure Generic (W : World V) (E : EK) (k : String) (a : AVal) : Prop where
  notCS : k ≠ "class" ∧ k ≠ "style"
  notDollar : k.startsWith "$$" = false
  notOn : evKey k = false ∧ otherOnKey k = false
  notSpecial : k ≠ "autofocus" ∧ k ≠ "value" ∧ k ≠ "checked" ∧ k ≠ "type" ∧ k ≠ "selected"
  notDefault : k ≠ "defaultValue" ∧ k ≠ "defaultChecked"
  norm : E.norm k = k
  notFn : ∀ sc v, attrValue W.C sc a = .ok v → W.O.isFn v = false

/-- An assignment to the property `n`. -/
def setsProp (n : String) (a : Unify.Spread.Act V) : Bool :=
  match a with
  | .setProp m _ => m == n
  | _ => false

theorem performAll_props {n : String} (k : String) : ∀ (l : List (Unify.Spread.Act V)) (s : ElS V),
    (∀ a ∈ l, setsProp n a = false) → (performAll s (l.map fun a => ⟨k, a⟩)).props n = s.props n
  | [], _, _ => rfl
  | a :: l, s, h => by
    show (performAll (perform s ⟨k, a⟩) (l.map fun a => ⟨k, a⟩)).props n = _
    rw [performAll_props k l _ fun a ha => h a (List.mem_cons_of_mem _ ha)]
    have ha := h a (List.mem_cons_self ..)
    cases a with
    | setProp m v =>
      have : n ≠ m := fun e => by simp [setsProp, e] at ha
      simp [perform, this]
    | _ => rfl

/-- A custom element is no `input` and no `option` element, and its attributes keep their names
    (ce.data.spread). -/
structure Custom (E : EK) (items : List Item) : Prop where
  custom : E.custom = true
  noInput : E.input = false
  noOption : E.option = false
  norm : ∀ k ∈ (general items).map (·.1), E.norm k = k

theorem step6_custom_other {O : SO V} {E : EK} {s : ElS V} {prev : Obj V} {k n : String} {v : V}
    (hi : E.input = false) (ho : E.option = false) (hc : E.custom = true) (hk : E.norm k = k) (hn : n ≠ k) :
    ∀ a ∈ step6 O E s prev k v, setsProp n a = false := by
  intro a ha
  have hb : (k == n) = false := beq_eq_false_iff_ne.mpr (Ne.symm hn)
  unfold step6 stepKM at ha
  simp only [hi, ho, hc, hk, Bool.false_and, Bool.not_true, Bool.false_eq_true, ite_false] at ha
  repeat' split at ha
  all_goals first
    | (simp only [List.mem_singleton] at ha; subst ha; first | rfl | exact hb)
    | cases ha

theorem step6_custom_key {W : World V} {E : EK} {s : ElS V} {prev : Obj V} {k : String} {a : AVal} {v : V}
    {items : List Item} (hE : Custom E items) (h : Generic W E k a) (hset : E.hasSetter k = true) :
    step6 W.O E s prev k v =
      if W.O.sameValue v ((oget prev k).getD W.O.undef) && !(W.O.isUndef v && (s.attrs k).isSome) then []
      else [.setProp k v] := by
  obtain ⟨h1, h2, h3, _, h5⟩ := h.notSpecial
  unfold step6 stepKM
  simp only [hE.custom, hE.noOption, hE.noInput, hset, h.norm, h.notDollar, h.notOn.1, h.notOn.2,
    beq_eq_false_iff_ne.mpr h1, beq_eq_false_iff_ne.mpr h.notDefault.1, beq_eq_false_iff_ne.mpr h.notDefault.2,
    beq_eq_false_iff_ne.mpr h.notCS.1, beq_eq_false_iff_ne.mpr h.notCS.2, bne, Bool.false_eq_true,
    Bool.false_and, Bool.or_false, Bool.false_or, Bool.not_true, Bool.true_or, Bool.not_false, Bool.and_false, Bool.and_true,
    ite_false, ite_true]

/-- What the element of a `<svelte:element>` has for an attribute whose value is `v`: when it is a custom
    element with a property of that name, the property is `v` (or was never set, when `v` is undefined) and
    there is no content attribute; when it has no property of that name, the content attribute is `v`, and is
    absent when `v` is undefined or null. -/
def KeyIs (W : World V) (E : EK) (s : ElS V) (k : String) (v : V) : Prop :=
  (E.custom = true → E.hasSetter k = true → (s.props k).getD W.O.undef = v ∧ s.attrs k = none) ∧
  (E.hasSetter k = false → s.attrs k = if W.O.nullish v then none else some v)

/-- The same for the values applied last; an attribute that has not been applied counts as undefined. -/
def KeysAre (W : World V) (E : EK) (items : List Item) (s : ElS V) (prev : Obj V) : Prop :=
  (∀ k ∈ prev.map (·.1), k ∈ (general items).map (·.1)) ∧
  ∀ p ∈ general items, Generic W E p.1 p.2 → KeyIs W E s p.1 ((oget prev p.1).getD W.O.undef) ∧
    W.O.isFn ((oget prev p.1).getD W.O.undef) = false

theorem fold_prop {W : World V} (L : Laws W) {E : EK} {items : List Item} (hE : Custom E items) {prev : Obj V}
    {k : String} {a : AVal} (h : Generic W E k a) (hset : E.hasSetter k = true) :
    ∀ (es : Obj V) (s : ElS V), (es.map (·.1)).Nodup → (∀ k' ∈ es.map (·.1), E.norm k' = k') →
      s.attrs k = none → (s.props k).getD W.O.undef = (oget prev k).getD W.O.undef →
      let r := es.foldl (doKey W.O E prev) s
      r.attrs k = none ∧ (r.props k).getD W.O.undef = ((oget es k).getD ((oget prev k).getD W.O.undef))
  | [], s, _, _, ha, hp => ⟨ha, hp⟩
  | (k', v) :: es, s, hn, hk, ha, hp => by
    simp only [List.map_cons, List.nodup_cons] at hn
    have hk1 := hk k' (List.mem_cons_self ..)
    have hk2 : ∀ k' ∈ es.map (·.1), E.norm k' = k' := fun k hm => hk k (List.mem_cons_of_mem _ hm)
    simp only [List.foldl_cons]
    by_cases he : k' = k
    · subst he
      -- the entries after it do not touch the key
      have rest : ∀ (l : Obj V) (t : ElS V), k' ∉ l.map (·.1) → (∀ j ∈ l.map (·.1), E.norm j = j) →
          (l.foldl (doKey W.O E prev) t).attrs k' = t.attrs k' ∧
            (l.foldl (doKey W.O E prev) t).props k' = t.props k' := by
        intro l
        induction l with
        | nil => intro t _ _; exact ⟨rfl, rfl⟩
        | cons q l ih =>
          intro t hm hj
          simp only [List.map_cons, List.mem_cons, not_or] at hm
          have hq := hj q.1 (List.mem_cons_self ..)
          have := ih (doKey W.O E prev t q) hm.2 fun j h => hj j (List.mem_cons_of_mem _ h)
          simp only [List.foldl_cons]
          rw [this.1, this.2]
          constructor
          · unfold doKey
            apply Unify.Spread.performAll_attrs
            intro o ho
            obtain ⟨b, hb, rfl⟩ := List.mem_map.mp ho
            exact Unify.Spread.step6_touch W.O E t prev q.1 q.2 k' hm.1 (by rw [hq]; exact hm.1) b hb
          · exact performAll_props q.1 _ _ (step6_custom_other hE.noInput hE.noOption hE.custom hq hm.1)
      have hr := rest es (doKey W.O E prev s (k', v)) hn.1 hk2
      simp only [oget, beq_self_eq_true, ite_true, Option.getD_some]
      rw [hr.1, hr.2]
      unfold doKey
      simp only
      rw [step6_custom_key hE h hset, ha]
      simp only [Option.isSome_none, Bool.and_false, Bool.not_false, Bool.and_true]
      split
      · rename_i hs
        refine ⟨ha, ?_⟩
        rw [L.lawful.same_eq _ _ hs]
        exact hp
      · simp [performAll, perform, ha]
    · have h1 : (doKey W.O E prev s (k', v)).attrs k = s.attrs k := by
        unfold doKey
        apply Unify.Spread.performAll_attrs
        intro o ho
        obtain ⟨b, hb, rfl⟩ := List.mem_map.mp ho
        exact Unify.Spread.step6_touch W.O E s prev k' v k (Ne.symm he) (by rw [hk1]; exact Ne.symm he) b hb
      have h2 : (doKey W.O E prev s (k', v)).props k = s.props k :=
        performAll_props k' _ _ (step6_custom_other hE.noInput hE.noOption hE.custom hk1 (Ne.symm he))
      have := fold_prop L hE h hset es (doKey W.O E prev s (k', v)) hn.2 hk2 (by rw [h1]; exact ha)
        (by rw [h2]; exact hp)
      simp only [oget, beq_iff_eq, he, ite_false]
      exact this

/-- **How an attribute reaches the element** (svelte-element.custom-element-props): after the start tag of a
    `<svelte:element>` is applied, to a new element or again to one that is kept, each generic attribute is
    the property of its name or the content attribute of its name, by the property setters of the element
    that was created, with its value in this scope. -/
theorem applyTag_shown {W : World V} (L : Laws W) {E : EK} {sc : Scope V} {items : List Item} (hN : Named items)
    (hE : E.custom = true → Custom E items) (hnorm : ∀ k ∈ (general items).map (·.1), E.norm k = k)
    {s s' : ElS V} {prev o : Obj V} {d : EData V} (hs : KeysAre W E items s prev)
    (h : applyTag W true E sc items s prev = .ok (s', o, d)) :
    KeysAre W E items s' o ∧ ∀ p ∈ general items, Generic W E p.1 p.2 →
      ∃ v, attrValue W.C sc p.2 = .ok v ∧ KeyIs W E s' p.1 v := by
  obtain ⟨vs, hg, rfl, rfl⟩ := applyTag_dyn hN hs.1 h
  have hk := objOf_keys hg
  have hn : ((objOf vs).map (·.1)).Nodup := by rw [hk]; exact hN.nodup
  have hc : "class" ∉ (objOf vs).map (·.1) := by rw [hk]; exact fun hm => (hN.notCS _ hm).1 rfl
  have hp : ∀ k ∈ prev.map (·.1), k ∈ (objOf vs).map (·.1) := by rw [hk]; exact hs.1
  have key : ∀ p ∈ general items, Generic W E p.1 p.2 →
      ∃ v, attrValue W.C sc p.2 = .ok v ∧ oget (objOf vs) p.1 = some v ∧ KeyIs W E (apply W.O E s prev (objOf vs)).1 p.1 v := by
    intro p hm hG
    rw [← evalGen_keys hg] at hm
    obtain ⟨⟨k, a, v⟩, hq, rfl⟩ := List.mem_map.mp hm
    have hv := evalGen_vals hg _ hq
    have ho : oget (objOf vs) k = some v := oget_mem hn (p := (k, v)) (List.mem_map.mpr ⟨_, hq, rfl⟩)
    refine ⟨v, hv, ho, fun hcu hset => ?_, fun hset => ?_⟩
    · have hC := hE hcu
      have hold := (hs.2 (k, a) (by rw [← evalGen_keys hg]; exact hm) hG).1.1 hcu hset
      unfold apply
      simp only [next_eq hn hc hp, step5, hC.noInput, Bool.false_and, Bool.false_eq_true, ite_false]
      have := fold_prop L hC hG hset (objOf vs) s hn (by rw [hk]; exact hC.norm) hold.2 hold.1
      rw [ho] at this
      exact ⟨this.2, this.1⟩
    · have hP : Unify.Spread.Plain E k :=
        ⟨hG.notCS, hG.notDollar, hG.notOn, hG.notSpecial, hG.norm, hset, hG.notDefault⟩
      have hinv : AttrOK W.O s prev k := by
        have hold := hs.2 (k, a) (by rw [← evalGen_keys hg]; exact hm) hG
        have h1 := hold.1.2 hset
        unfold AttrOK
        cases hg : oget prev k with
        | none => rw [hg] at h1; simp only [Option.getD_none, L.lawful.undef_nullish, ite_true] at h1; exact h1
        | some w => rw [hg] at h1; intro _; exact h1
      have := apply_attrOK W.O L.lawful E s prev (objOf vs) k hP
        (fun k' hk' hne => by
          rw [next_eq hn hc hp, ohas_mem, hk] at hk'
          rw [hnorm k' hk']; exact hne) hinv
      unfold AttrOK at this
      rw [apply_snd_eq hn hc hp, ho] at this
      exact this (hG.notFn _ _ hv)
  refine ⟨⟨fun k hm => by rw [← hk]; exact hm, fun p hm hG => ?_⟩, fun p hm hG => ?_⟩
  · obtain ⟨v, hv, ho, hK⟩ := key p hm hG
    rw [ho]
    exact ⟨hK, hG.notFn _ _ hv⟩
  · obtain ⟨v, hv, _, hK⟩ := key p hm hG
    exact ⟨v, hv, hK⟩

theorem KeysAre.init {W : World V} (L : Laws W) (hf : W.O.isFn W.O.undef = false) {E : EK} {items : List Item} :
    KeysAre W E items (ElS.init : ElS V) [] := by
  refine ⟨fun _ h => (by cases h), fun p _ _ => ⟨⟨fun _ _ => ⟨rfl, rfl⟩, fun _ => ?_⟩, hf⟩⟩
  show none = _
  simp only [oget, Option.getD_none, L.lawful.undef_nullish, ite_true]

end SvelteRender.Pkg16SpecialElements09
