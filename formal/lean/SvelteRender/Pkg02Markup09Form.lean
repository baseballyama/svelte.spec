/-
  Annex D.6 (SvelteRender), work package 02-markup-09: the attributes `value`, `checked`, `selected`,
  `defaultValue`, `defaultChecked`, `muted` and `autofocus` on the client, and event attributes
  (attr.runtime.value-property, attr.runtime.value-progress, attr.runtime.checked-property,
  attr.runtime.selected, attr.runtime.default-value, attr.runtime.default-value-plain, attr.runtime.autofocus,
  attr.runtime.muted, attr.runtime.event-not-attribute). See `Pkg02Markup09Thm.lean` for the hypotheses.
-/
import SvelteRender.Pkg02Markup09Thm
import SvelteRender.UnifySpread

namespace SvelteRender.Pkg02Markup09

open SvelteCore

variable {V : Type} {C : ACtx V} {I : Idl} {T : Tag} {items : List Item} {text : String} {sc : Scope V}
  {S : List Slot} {L : Live V}

/-! ## The value -/

/-- The String that the `value` property gets: the empty String for undefined and null. -/
def valueString (C : ACtx V) (w : V) : R V String := if C.nullish w then pure "" else C.toStr w

theorem toStr_empty (HL : Laws C) : C.toStr (C.ofString "") = .ok "" := HL.str_string _ _ (HL.string_ofString "")

theorem toStr_or (HL : Laws C) {w : V} {s : String}
    (h : C.toStr (if C.nullish w = true then C.ofString "" else w) = .ok s) : valueString C w = .ok s := by
  unfold valueString
  split at h <;> rename_i hn <;> simp only [hn]
  · rw [toStr_empty HL] at h; cases h; rfl
  · exact h

/-- **The first value of a `value` attribute is not applied when it is `undefined` or `null`**
    (attr.runtime.value-property; sec-applyattribute step 6.b): the parts of the created element that the
    assignment of the `value` property would change are those of the template; so with a state of its own the
    element has no value, and shows its default value. -/
theorem value_initial {n : String} {v : AVal} (hr : route T (n, v) = .value)
    (ha : Alone I T items (n, v) (propSlots I T "value")) (h : create C I T items text sc = .ok L) {w : V}
    (hw : attrValue C.toRCtx sc v = .ok w) (hn : C.nullish w = true) :
    (∀ s ∈ propSlots I T "value", Same s (template I T items text) L.dom) ∧
      (I.kind T.ns T.name "value" = .value → T.own I = true → L.dom.value = none ∧
        L.dom.valueOf I T = I.sanitize T.type (L.dom.defaultOf T)) := by
  have key : ∀ s ∈ propSlots I T "value", Same s (template I T items text) L.dom := by
    intro s hs
    refine steps_slot (create_eq h) fun j i v' h1 h2 h3 h4 => ?_
    obtain ⟨-, pre, post, rfl, hs'⟩ := ha
    have hi := List.mem_of_getElem? h1
    simp only [dyn, List.mem_filter, List.mem_append, List.mem_cons] at hi
    have hc : i = (n, v) ∨ i ∈ pre ++ post := by
      rcases hi.1 with h | h | h
      · exact .inr (List.mem_append_left _ h)
      · exact .inl h
      · exact .inr (List.mem_append_right _ h)
    rcases hc with rfl | hc
    · have := steps_val (create_eq h) j _ v' h1 h2
      rw [show attrValue C.toRCtx sc v = _ from hw] at this
      cases this
      simp [kept, hr, hn] at h3
    · exact hs' i hc hi.2 s hs h4
  refine ⟨key, fun hk ho => ?_⟩
  have h1 : L.dom.value = none := key .value (by simp [propSlots, hk, ho])
  exact ⟨h1, by simp [Dom.valueOf, h1]⟩

/-- **The `value` attribute of an `input` is applied to the `value` property** (attr.runtime.value-property), after
    creation and after every update: with an expression, the value of the control is the value converted to a
    String, the empty String for `undefined` and `null` (sanitized according to the type), also when that is the
    empty String; or the value has been `undefined` or `null` since the creation, and the control shows its
    default value (`value_initial`). This holds as long as the user does not edit the control; the next change of
    the value applies it again. -/
theorem value_property (HL : Laws C) {n : String} {v : AVal} (hr : route T (n, v) = .value)
    (hk : I.kind T.ns T.name "value" = .value) (ho : T.own I = true) (ha : Alone I T items (n, v) [.value])
    (h : Reach C I T items text [.value] sc L) :
    ∃ w, attrValue C.toRCtx sc v = .ok w ∧
      ((∃ s, valueString C w = .ok s ∧ L.dom.valueOf I T = I.sanitize T.type s) ∨
        (C.nullish w = true ∧ L.dom.value = none ∧
          L.dom.valueOf I T = I.sanitize T.type (L.dom.defaultOf T))) := by
  obtain ⟨hi, pre, post, rfl, hs⟩ := ha
  obtain ⟨w, -, hw, h1⟩ := current_at HL (P := fun d => d.value = none)
    (Q := fun w d => (∃ s, valueString C w = .ok s ∧ d.value = some s) ∨ (C.nullish w = true ∧ d.value = none))
    hi hs
    (fun w d d' h1 => by
      rw [hr] at h1
      have h2 := setProp_reflects (p := "value") h1
      simp only [Reflects, hk] at h2
      obtain ⟨s, h3, h4, -⟩ := h2
      exact .inl ⟨s, toStr_or HL h3, h4 ho⟩)
    (fun w d _ hn hp => .inr ⟨hn, hp⟩)
    (fun w d d' h1 h2 => by
      dsimp only at h2 ⊢
      rw [show d'.value = d.value from h1 _ (List.mem_singleton_self _)]; exact h2)
    (fun d d' h1 h2 => by
      dsimp only at h2 ⊢
      rw [show d'.value = d.value from h1 _ (List.mem_singleton_self _)]; exact h2) rfl h
  refine ⟨w, hw, ?_⟩
  rcases h1 with ⟨s, h1, h2⟩ | ⟨h1, h2⟩
  · exact .inl ⟨s, h1, by simp [Dom.valueOf, h2]⟩
  · exact .inr ⟨h1, h2, by simp [Dom.valueOf, h2]⟩

/-- **An update to `undefined` or `null` sets the value to the empty String** (attr.runtime.value-property,
    attr.runtime.nullish-removed): when the value of the attribute was `o` and an update gives another value that
    is `undefined` or `null`. -/
theorem value_update (HL : Laws C) {n : String} {v : AVal} (hr : route T (n, v) = .value)
    (hk : I.kind T.ns T.name "value" = .value) (ho : T.own I = true) (ha : Alone I T items (n, v) [.value])
    (h : Reach C I T items text [.value] sc L) {sc' : Scope V} {L' : Live V}
    (hu : update C I T items sc' L = .ok L') {o w : V} (h1 : attrValue C.toRCtx sc v = .ok o)
    (h2 : attrValue C.toRCtx sc' v = .ok w) (hn : C.nullish w = true) (hne : o ≠ w) :
    L'.dom.value = some "" ∧ L'.dom.valueOf I T = I.sanitize T.type "" := by
  obtain ⟨hi, pre, post, rfl, hs⟩ := ha
  have hl : Local [.value] fun d : Dom V => d.value = some "" := fun d d' h1 h2 => by
    dsimp only at h2 ⊢
    rw [show d'.value = d.value from h1 _ (List.mem_singleton_self _)]; exact h2
  obtain ⟨o', hv, ho', -⟩ := current_at HL (P := fun _ => True) (Q := fun _ _ => True) hi hs
    (fun _ _ _ _ => trivial) (fun _ _ _ _ _ => trivial) (fun _ _ _ _ _ => trivial) (fun _ _ _ _ => trivial)
    trivial h
  have ho' : attrValue C.toRCtx sc v = .ok o' := ho'
  rw [h1] at ho'
  cases ho'
  have hu := update_eq hu
  rw [dyn_split hi] at hu
  obtain ⟨w', -, hw', h3⟩ := steps_at HL (Q := fun x d => x = w → d.value = some "") (P := fun _ => False)
    (fun x d d' h1 hx => by
      subst hx
      rw [hr] at h1
      have h2 := setProp_reflects (p := "value") h1
      simp only [Reflects, hk, hn, ↓reduceIte] at h2
      obtain ⟨s, h3, h4, -⟩ := h2
      rw [toStr_empty HL] at h3; cases h3; exact h4 ho)
    (fun _ _ _ _ h => h.elim)
    (fun x => keeps_local (fun d d' h1 h2 hx => hl d d' h1 (h2 hx)) hs)
    (fun _ _ _ _ _ _ h => h.elim) (fun hn => by rw [hv] at hn; cases hn) hu
    (fun x hx e => by rw [hv] at hx; cases hx; exact absurd e hne)
  have hw' : attrValue C.toRCtx sc' v = .ok w' := hw'
  rw [h2] at hw'; cases hw'
  have h4 := h3 rfl
  exact ⟨h4, by simp [Dom.valueOf, h4]⟩

/-- For the types of `input` whose `value` property reflects the `value` content attribute (`hidden`, `submit`,
    `checkbox`, …), the assignment of the property sets the content attribute to the value converted to a String
    (attr.runtime.value-property); a value that has been `undefined` or `null` since the creation leaves the one
    of the template. -/
theorem value_reflecting (HL : Laws C) {n : String} {v : AVal} (hr : route T (n, v) = .value)
    (hk : I.kind T.ns T.name "value" = .value) (ho : T.own I = false)
    (ha : Alone I T items (n, v) [.attr (false, "value")])
    (h : Reach C I T items text [.attr (false, "value")] sc L) :
    ∃ w, attrValue C.toRCtx sc v = .ok w ∧
      ((∃ s, valueString C w = .ok s ∧ look L.dom.attrs (false, "value") = some s) ∨
        (C.nullish w = true ∧ look L.dom.attrs (false, "value") =
          look (template (V := V) I T items text).attrs (false, "value"))) := by
  obtain ⟨hi, pre, post, rfl, hs⟩ := ha
  have h := current_at HL
    (P := fun d => look d.attrs (false, "value") = look (template (V := V) I T (pre ++ (n, v) :: post) text).attrs
      (false, "value"))
    (Q := fun w d => (∃ s, valueString C w = .ok s ∧ look d.attrs (false, "value") = some s) ∨
      (C.nullish w = true ∧ look d.attrs (false, "value") =
        look (template (V := V) I T (pre ++ (n, v) :: post) text).attrs (false, "value"))) hi hs
    (fun w d d' h1 => by
      rw [hr] at h1
      simp only [apply, setProp, hk] at h1
      obtain ⟨s, hs, h1⟩ := E.bind_ok h1
      rw [ho] at h1
      cases ok_eq h1
      exact .inl ⟨s, toStr_or HL hs, by simp [Dom.setA, look_put]⟩)
    (fun w d _ hn hp => .inr ⟨hn, hp⟩)
    (fun w d d' h1 h2 => by
      dsimp only at h2 ⊢
      rw [show look d'.attrs _ = look d.attrs _ from h1 _ (List.mem_singleton_self _)]; exact h2)
    (fun d d' h1 h2 => by
      dsimp only at h2 ⊢
      rw [show look d'.attrs _ = look d.attrs _ from h1 _ (List.mem_singleton_self _)]; exact h2) rfl h
  obtain ⟨w, -, h⟩ := h
  exact ⟨w, h⟩

/-- **A `value` or `checked` attribute with an expression does not set the content attribute**
    (attr.runtime.value-property, attr.runtime.checked-property): its step changes no content attribute, so the
    content attribute and with it `defaultValue` (`defaultChecked`) stay what the template and the other
    attributes make of them (`attr_from`); for `value` when the value of the element is a state of its own. -/
theorem value_checked_slots (hv : I.kind T.ns T.name "value" = .value) (ho : T.own I = true)
    (hc : I.kind T.ns T.name "checked" = .checked) :
    slots I T .value = [.value] ∧ slots I T .checked = [.checked] := by
  simp [slots, propSlots, hv, ho, hc]

/-- The `defaultValue` of an `input` is unchanged by its `value` and other attributes, unless one of them can set
    the content attribute `value` (attr.runtime.value-property): it is always the one of the template, which is the
    text of the static `value` attribute, or the empty String without one. -/
theorem default_kept (hu : Untouched I T items (.attr (false, "value"))) (ht : T.name ≠ "textarea")
    (h : Reach C I T items text [.attr (false, "value")] sc L) :
    L.dom.defaultOf T = ((items.find? fun i => route T i = .template ∧ templateKey I T i.1 = (false, "value")).map
      (staticText ·.2)).getD "" := by
  have h1 := same_always hu h (List.mem_singleton_self _)
  have ht : (T.name == "textarea") = false := by simp [ht]
  simp only [Dom.defaultOf, ht, Bool.false_eq_true, ↓reduceIte]
  rw [show look L.dom.attrs (false, "value") = look (templateAttrs I T items) (false, "value") from h1, template_look]

/-- The `defaultChecked` of an `input` with a `checked` attribute whose value is an expression is that of the
    template (attr.runtime.checked-property): false without a static attribute `checked`. -/
theorem default_checked_kept (hu : Untouched I T items (.attr (false, "checked")))
    (h : Reach C I T items text [.attr (false, "checked")] sc L) :
    L.dom.defaultCheckedOf = (items.find? fun i => route T i = .template ∧
      templateKey I T i.1 = (false, "checked")).isSome := by
  have h1 := same_always hu h (List.mem_singleton_self _)
  simp only [Dom.defaultCheckedOf]
  rw [show look L.dom.attrs (false, "checked") = look (templateAttrs I T items) (false, "checked") from h1,
    template_look]
  simp

/-- A static `value` attribute of an `input` is its default value and, until the value is set, its value
    (attr.runtime.value-property). -/
theorem static_value {pre post : List Item} {t : String} (hi : items = pre ++ ("value", .text t) :: post)
    (ht : T.ns = .html) (hc : T.custom = false) (hn : T.name ≠ "textarea")
    (hf : ∀ j ∈ pre, route T j = .template → templateKey I T j.1 ≠ (false, "value"))
    (hu : Untouched I T items (.attr (false, "value"))) (hu' : Untouched I T items .value)
    (h : Reach C I T items text [.attr (false, "value"), .value] sc L) :
    look L.dom.attrs (false, "value") = some t ∧ L.dom.defaultOf T = t ∧
      L.dom.valueOf I T = I.sanitize T.type t := by
  have hrn : runName T.ns "value" = "value" := by simp only [runName, ht, ↓reduceIte]; decide +kernel
  have hr : route T ("value", .text t) = .template := by
    refine (static_name_exact rfl hc (by rw [hrn]; decide)).mpr ?_
    rw [hrn]; simp only [hn]
    have : "value".toLower = "value" := by decide +kernel
    rw [this]; simp
  have hk : templateKey I T "value" = (false, "value") := by
    have : "value".toLower = "value" := by decide +kernel
    simp [templateKey, ht, domName, this]
  have h1 := same_always hu h (List.mem_cons_self ..)
  have h2 : look L.dom.attrs (false, "value") = some t := by
    rw [show look L.dom.attrs _ = look (templateAttrs I T items) _ from h1, template_look, hi, List.find?_append,
      List.find?_eq_none.mpr (fun j hj => by simpa using hf j hj)]
    simp [hr, hk, staticText]
  have h3 : L.dom.value = none := same_always hu' h (List.mem_cons_of_mem _ (List.mem_singleton_self _))
  have h4 : L.dom.defaultOf T = t := by simp [Dom.defaultOf, hn, h2]
  exact ⟨h2, h4, by simp [Dom.valueOf, h3, h4]⟩

/-- **The `value` attribute of a `progress`, `meter` or `li` element is applied for every value, also when it is 0**
    (attr.runtime.value-progress): on an element whose `value` property reflects the content attribute as a number,
    the element has the content attribute `value`, the String of the number, after creation and after every update
    with a value that is neither `undefined` nor `null`; with such a value the assignment is that of the empty
    String, or, since the creation, the attribute is that of the template. A `progress` element is determinate if
    and only if it has this attribute (HTML), so it does not match `:indeterminate`. -/
theorem value_progress (HL : Laws C) {n : String} {v : AVal} (hr : route T (n, v) = .value)
    (hk : I.kind T.ns T.name "value" = .num "value") (ha : Alone I T items (n, v) [.attr (false, "value")])
    (h : Reach C I T items text [.attr (false, "value")] sc L) :
    ∃ w, attrValue C.toRCtx sc v = .ok w ∧
      (C.nullish w = false → ∃ s, C.toDouble w = .ok s ∧ look L.dom.attrs (false, "value") = some s) ∧
      (C.nullish w = true → (∃ s, C.toDouble (C.ofString "") = .ok s ∧
          look L.dom.attrs (false, "value") = some s) ∨
        look L.dom.attrs (false, "value") = look (template (V := V) I T items text).attrs (false, "value")) := by
  obtain ⟨hi, pre, post, rfl, hs⟩ := ha
  have h := current_at HL
    (P := fun d => look d.attrs (false, "value") = look (template (V := V) I T (pre ++ (n, v) :: post) text).attrs
      (false, "value"))
    (Q := fun w d => (C.nullish w = false → ∃ s, C.toDouble w = .ok s ∧ look d.attrs (false, "value") = some s) ∧
      (C.nullish w = true → (∃ s, C.toDouble (C.ofString "") = .ok s ∧ look d.attrs (false, "value") = some s) ∨
        look d.attrs (false, "value") =
          look (template (V := V) I T (pre ++ (n, v) :: post) text).attrs (false, "value"))) hi hs
    (fun w d d' h1 => by
      rw [hr] at h1
      have h2 := setProp_reflects (p := "value") h1
      simp only [Reflects, hk] at h2
      constructor <;> intro hn <;> simp only [hn, ↓reduceIte, Bool.false_eq_true] at h2
      · exact h2
      · exact .inl h2)
    (fun w d _ hn hp => ⟨fun h => (by rw [hn] at h; cases h), fun _ => .inr hp⟩)
    (fun w d d' h1 h2 => by
      dsimp only at h2 ⊢
      rw [show look d'.attrs _ = look d.attrs _ from h1 _ (List.mem_singleton_self _)]; exact h2)
    (fun d d' h1 h2 => by
      dsimp only at h2 ⊢
      rw [show look d'.attrs _ = look d.attrs _ from h1 _ (List.mem_singleton_self _)]; exact h2) rfl h
  obtain ⟨w, -, h⟩ := h
  exact ⟨w, h⟩

/-- **A spread `value` of a `progress` element is applied too, also when it is 0** (attr.runtime.value-progress):
    whenever step 6 of ApplySpreadAttributes (`Unify.Spread.step6`) reaches the property `value` with a new value
    that is neither undefined nor null, on an element that is neither a custom element nor an `option`, its only
    operation is the assignment of that value to the `value` property, whatever the value is and whatever the
    property already is; and this assignment gives a `progress` element the content attribute. -/
theorem spread_progress (O : Unify.Spread.SO V) (K : Unify.Spread.EK) (s : Unify.Spread.ElS V)
    (prev : BindEventsExt.Markup.Obj V) {w : V} (hc : K.custom = false) (ho : K.option = false)
    (hn : O.nullish w = false) (hs : O.sameValue w ((BindEventsExt.Markup.oget prev "value").getD O.undef) = false)
    (hk : I.kind T.ns T.name "value" = .num "value") :
    Unify.Spread.step6 O K s prev "value" w = [.setProp "value" w] ∧
      ∀ d d' : Dom V, setProp C I T "value" w d = .ok d' →
        ∃ t, C.toDouble w = .ok t ∧ look d'.attrs (false, "value") = some t := by
  constructor
  · have h1 : "value".startsWith "$$" = false := by
      rw [String.startsWith_string_eq_false_iff]; decide
    have h2 : Unify.Spread.evKey "value" = false := by
      unfold Unify.Spread.evKey; rw [String.startsWith_string_eq_false_iff]; decide
    have h3 : Unify.Spread.otherOnKey "value" = false := by decide
    unfold Unify.Spread.step6
    simp [hc, ho, hn, hs, h1, h2, h3]
  · intro d d' h
    have := setProp_reflects h
    simpa only [Reflects, hk] using this

/-- What setAttribute and removeAttribute of ApplySpreadAttributes (`Unify.Spread.Act`) do to an element: step 6.m
    performs steps 12 and 14 of ApplyAttribute, so a name that starts with `xlink:` is in the XLink namespace. -/
def spreadAttr (C : ACtx V) (a : Unify.Spread.Act V) (d : Dom V) : R V (Dom V) :=
  let key := fun n : String => (n.startsWith "xlink:", n)
  match a with
  | .setAttr n v => do pure { d with attrs := put d.attrs (key n) (← C.toStr v) }
  | .removeAttr n => pure { d with attrs := del d.attrs (key n) }
  | _ => pure d

/-- **A spread property whose name starts with `xlink:` is set in the XLink namespace** (attr.runtime.xlink): for a
    plain name (`Unify.Spread.Plain`) and a value that is not SameValue to the previous one and not a function,
    step 6 of ApplySpreadAttributes performs one operation, after which the attribute in the XLink namespace is
    ToString of the value, or absent when the value is `undefined` or `null`. -/
theorem xlink_spread (O : Unify.Spread.SO V) (K : Unify.Spread.EK) (s : Unify.Spread.ElS V)
    (prev : BindEventsExt.Markup.Obj V) {n : String} {w : V} (hp : Unify.Spread.Plain K n)
    (hx : n.startsWith "xlink:" = true) (hf : O.isFn w = false)
    (hs : O.sameValue w ((BindEventsExt.Markup.oget prev n).getD O.undef) = false) :
    ∃ a, Unify.Spread.step6 O K s prev n w = [a] ∧ ∀ d d' : Dom V, spreadAttr C a d = .ok d' →
      (O.nullish w = true → look d'.attrs (true, n) = none) ∧
      (O.nullish w = false → ∃ t, C.toStr w = .ok t ∧ look d'.attrs (true, n) = some t) := by
  rw [Unify.Spread.step6_plain O K s prev n w hp]
  simp only [hs, Bool.false_and, Bool.false_eq_true, ↓reduceIte, hf, Bool.not_false]
  cases hn : O.nullish w
  · refine ⟨_, rfl, fun d d' h => ⟨nofun, fun _ => ?_⟩⟩
    simp only [spreadAttr, hx] at h
    obtain ⟨t, h1, h⟩ := E.bind_ok h
    cases ok_eq h; exact ⟨t, h1, by simp [look_put]⟩
  · refine ⟨_, rfl, fun d d' h => ⟨fun _ => ?_, nofun⟩⟩
    simp only [spreadAttr, hx] at h
    cases ok_eq h; simp [look_del]

/-! ## Checkedness and selectedness -/

/-- **The `checked` attribute of an `input` is applied to the `checked` property** (attr.runtime.checked-property)
    when its value is an expression: after creation and after every update the control is checked if and only if
    the value is truthy. `value_checked_slots` and `default_checked_kept`: the content attribute and
    `defaultChecked` are unchanged. -/
theorem checked_property (HL : Laws C) {n : String} {v : AVal} (hr : route T (n, v) = .checked)
    (hk : I.kind T.ns T.name "checked" = .checked) (ha : Alone I T items (n, v) [.checked])
    (h : Reach C I T items text [.checked] sc L) :
    ∃ w, attrValue C.toRCtx sc v = .ok w ∧ L.dom.checkedOf = C.truthy w := by
  obtain ⟨w, hw, h1⟩ := current HL (Q := fun w d => d.checked = some (C.truthy w)) ha (by rw [hr]; exact nofun)
    (fun w d d' h1 => by
      rw [hr] at h1
      have h2 := setProp_reflects (p := "checked") h1
      simpa only [Reflects, hk] using h2)
    (fun w d d' h1 h2 => by rw [← h2]; exact h1 _ (List.mem_singleton_self _)) h
  exact ⟨w, hw, by simp [Dom.checkedOf, h1]⟩

/-- **The `selected` attribute adds or removes the content attribute `selected`** (attr.runtime.selected): after
    creation and after every update it is present if and only if the value is truthy. -/
theorem selected_shows (HL : Laws C) {n : String} {v : AVal} (hr : route T (n, v) = .selected)
    (ha : Alone I T items (n, v) [.attr (false, "selected")])
    (h : Reach C I T items text [.attr (false, "selected")] sc L) :
    ∃ w, attrValue C.toRCtx sc v = .ok w ∧ (look L.dom.attrs (false, "selected")).isSome = C.truthy w :=
  current HL (Q := fun w d => (look d.attrs (false, "selected")).isSome = C.truthy w) ha (by rw [hr]; exact nofun)
    (fun w d d' h1 => by
      rw [hr] at h1
      cases ok_eq h1
      split
      · split <;> simp_all
      · simp_all)
    (fun w d d' h1 h2 => by
      dsimp only at h2 ⊢
      rw [← h2, show look d'.attrs _ = _ from h1 _ (List.mem_singleton_self _)]) h

/-! ## Default values -/

theorem keepValue_value (hi : I.SanIdem) {w : V} {d d' : Dom V} (hk : I.kind T.ns T.name "value" = .value)
    (ho : T.own I = true) (h : apply C I T .keepValue w d = .ok d') : d'.valueOf I T = d.valueOf I T := by
  obtain ⟨e, he, h⟩ := E.bind_ok h
  rw [ite_eq_left hk] at h
  cases ok_eq h
  rw [ite_eq_left ho]
  exact hi _ _

theorem valueOf_congr {d d' : Dom V} (h1 : d'.value = d.value) (h2 : ∀ s ∈ propSlots I T "defaultValue", Same s d d')
    (hd : I.kind T.ns T.name "defaultValue" = .defaultValue) : d'.valueOf I T = d.valueOf I T := by
  simp only [propSlots, hd] at h2
  unfold Dom.valueOf Dom.defaultOf
  rw [h1]
  split at h2 <;> rename_i ht <;>
    simp only [ht, ↓reduceIte, Bool.false_eq_true, List.mem_singleton, forall_eq] at h2 ⊢
  · rw [show d'.text = d.text from h2]
  · rw [show look d'.attrs _ = _ from h2]

/-- **`defaultValue` on an element with a static `value` attribute, or on a `textarea` with content, sets the
    default value and does not change the value** (attr.runtime.default-value): after creation and after every
    update the `defaultValue` property is the value converted to a String, and the `value` property is still the one
    that the element has in the template: the static value (`static_text`) or the content of the `textarea`. -/
theorem default_value (HL : Laws C) (hi : I.SanIdem) {n : String} {v : AVal} (hr : route T (n, v) = .keepValue)
    (hv : I.kind T.ns T.name "value" = .value) (ho : T.own I = true)
    (hd : I.kind T.ns T.name "defaultValue" = .defaultValue)
    (ha : Alone I T items (n, v) (.value :: propSlots I T "defaultValue"))
    (h : Reach C I T items text (.value :: propSlots I T "defaultValue") sc L) :
    (∃ w s, attrValue C.toRCtx sc v = .ok w ∧ C.toStr w = .ok s ∧ L.dom.defaultOf T = s) ∧
      L.dom.valueOf I T = (template (V := V) I T items text).valueOf I T := by
  constructor
  · obtain ⟨w, hw, h1⟩ := current HL (Q := Reflects C I T "defaultValue")
      (ha.mono fun _ h => List.mem_cons_of_mem _ h) (by rw [hr]; exact nofun)
      (fun w d d' h1 => by
        rw [hr] at h1
        obtain ⟨e, he, h1⟩ := E.bind_ok h1
        have h2 := setProp_reflects he
        simp only [Reflects, hd] at h2 ⊢
        rw [ite_eq_left hv, ho] at h1
        cases ok_eq h1
        exact h2)
      (reflects_local _) (h.mono fun _ h => List.mem_cons_of_mem _ h)
    simp only [Reflects, hd] at h1
    obtain ⟨s, h2, h3⟩ := h1
    exact ⟨w, s, hw, h2, h3⟩
  · obtain ⟨-, pre, post, rfl, hs⟩ := ha
    refine always (P := fun d => d.valueOf I T = (template (V := V) I T _ text).valueOf I T) rfl ?_ ?_ h
    · intro j hj w d d' h1 h2
      simp only [dyn, List.mem_filter] at hj
      rw [← h2]
      by_cases hjv : route T j = .keepValue
      · rw [hjv] at h1; exact keepValue_value hi hv ho h1
      · have hj' : j ∈ pre ++ post := by
          rcases List.mem_append.mp hj.1 with h | h
          · exact List.mem_append_left _ h
          · rcases List.mem_cons.mp h with rfl | h
            · exact absurd hr hjv
            · exact List.mem_append_right _ h
        have hf := fun s h => apply_frame h1 (hs j hj' hj.2 s h)
        exact valueOf_congr (hf _ (List.mem_cons_self ..)) (fun s h => hf s (List.mem_cons_of_mem _ h)) hd
    · intro x hx d h2
      rw [← h2]
      have hf := fun s h => edit_frame x d (s := s) fun e => hx (e ▸ h)
      exact valueOf_congr (hf _ (List.mem_cons_self ..)) (fun s h => hf s (List.mem_cons_of_mem _ h)) hd

theorem keepChecked_checked {w : V} {d d' : Dom V} (hk : I.kind T.ns T.name "checked" = .checked)
    (h : apply C I T .keepChecked w d = .ok d') : d'.checkedOf = d.checkedOf := by
  obtain ⟨e, he, h⟩ := E.bind_ok h
  rw [ite_eq_left hk] at h
  cases ok_eq h
  rfl

theorem checkedOf_congr {d d' : Dom V} (h1 : d'.checked = d.checked)
    (h2 : look d'.attrs (false, "checked") = look d.attrs (false, "checked")) : d'.checkedOf = d.checkedOf := by
  simp [Dom.checkedOf, Dom.defaultCheckedOf, h1, h2]

/-- **`defaultChecked` on an element with a `checked` attribute without a value sets the default checkedness and
    does not change the checkedness** (attr.runtime.default-value): `defaultChecked` is the truthiness of the
    value after creation and after every update, and the control is still checked. -/
theorem default_checked (HL : Laws C) {n : String} {v : AVal} (hr : route T (n, v) = .keepChecked)
    (hv : I.kind T.ns T.name "checked" = .checked) (hd : I.kind T.ns T.name "defaultChecked" = .defaultChecked)
    (hb : ("checked", .bool) ∈ items) (ht : T.ns = .html) (hc : T.custom = false)
    (ha : Alone I T items (n, v) [.checked, .attr (false, "checked")])
    (h : Reach C I T items text [.checked, .attr (false, "checked")] sc L) :
    (∃ w, attrValue C.toRCtx sc v = .ok w ∧ L.dom.defaultCheckedOf = C.truthy w) ∧ L.dom.checkedOf = true := by
  have hp : propSlots I T "defaultChecked" = [.attr (false, "checked")] := by simp [propSlots, hd]
  constructor
  · obtain ⟨w, hw, h1⟩ := current HL (Q := Reflects C I T "defaultChecked")
      (ha.mono (S' := propSlots I T "defaultChecked") fun s h => by rw [hp] at h; exact List.mem_cons_of_mem _ h)
      (by rw [hr]; exact nofun) (fun w d d' h1 => by
        rw [hr] at h1
        obtain ⟨e, he, h1⟩ := E.bind_ok h1
        have h2 := setProp_reflects he
        simp only [Reflects, hd] at h2 ⊢
        rw [ite_eq_left hv] at h1
        cases ok_eq h1
        exact h2)
      (reflects_local _) (h.mono fun s h => by rw [hp] at h; exact List.mem_cons_of_mem _ h)
    simp only [Reflects, hd] at h1
    exact ⟨w, hw, h1⟩
  · have h0 : (template (V := V) I T items text).checkedOf = true := by
      have hl : "checked".toLower = "checked" := by decide +kernel
      have hrn : runName T.ns "checked" = "checked" := by simp only [runName, ht, ↓reduceIte]; decide +kernel
      have hr : route T ("checked", .bool) = .template := by
        refine (static_name_exact rfl hc (by rw [hrn]; decide)).mpr ?_
        rw [hrn, hl]; simp
      show (none : Option Bool).getD (look (templateAttrs I T items) (false, "checked")).isSome = true
      rw [template_look]
      simp only [Option.getD_none, Option.isSome_map, List.find?_isSome]
      exact ⟨_, hb, by simp [hr, templateKey, ht, domName, hl]⟩
    rw [← h0]
    obtain ⟨-, pre, post, rfl, hs⟩ := ha
    refine always (P := fun d => d.checkedOf = (template (V := V) I T _ text).checkedOf) rfl ?_ ?_ h
    · intro j hj w d d' h1 h2
      simp only [dyn, List.mem_filter] at hj
      rw [← h2]
      by_cases hjv : route T j = .keepChecked
      · rw [hjv] at h1; exact keepChecked_checked hv h1
      · have hj' : j ∈ pre ++ post := by
          rcases List.mem_append.mp hj.1 with h | h
          · exact List.mem_append_left _ h
          · rcases List.mem_cons.mp h with rfl | h
            · exact absurd hr hjv
            · exact List.mem_append_right _ h
        have hf := fun s h => apply_frame h1 (hs j hj' hj.2 s h)
        exact checkedOf_congr (hf _ (List.mem_cons_self ..)) (hf _ (List.mem_cons_of_mem _ (List.mem_singleton_self _)))
    · intro x hx d h2
      rw [← h2]
      have hf := fun s h => edit_frame x d (s := s) fun e => hx (e ▸ h)
      exact checkedOf_congr (hf _ (List.mem_cons_self ..)) (hf _ (List.mem_cons_of_mem _ (List.mem_singleton_self _)))

/-- **`defaultValue` without a static `value` attribute or content is the value of a control that the user has not
    changed** (attr.runtime.default-value-plain): it is applied by assigning the property; after creation and
    after every update the `defaultValue` property is the value converted to a String, and as long as neither the
    user nor another attribute has set the value of the control, the `value` property is the same String
    (sanitized according to the type). -/
theorem default_value_plain (HL : Laws C) {n : String} {v : AVal} (hr : route T (n, v) = .prop "defaultValue")
    (hd : I.kind T.ns T.name "defaultValue" = .defaultValue) (hu : Untouched I T items .value)
    (ha : Alone I T items (n, v) (propSlots I T "defaultValue"))
    (h : Reach C I T items text (.value :: propSlots I T "defaultValue") sc L) :
    ∃ w s, attrValue C.toRCtx sc v = .ok w ∧ C.toStr w = .ok s ∧ L.dom.defaultOf T = s ∧
      L.dom.valueOf I T = I.sanitize T.type s := by
  obtain ⟨w, hw, h1⟩ := current HL (Q := Reflects C I T "defaultValue") ha
    (by rw [hr]; exact nofun) (fun w d d' h1 => by rw [hr] at h1; exact setProp_reflects h1) (reflects_local _)
    (h.mono fun _ h => List.mem_cons_of_mem _ h)
  simp only [Reflects, hd] at h1
  obtain ⟨s, h2, h3⟩ := h1
  have h4 : L.dom.value = none := same_always hu h (List.mem_cons_self ..)
  exact ⟨w, s, hw, h2, h3, by simp [Dom.valueOf, h4, h3]⟩

/-- A control that the user has edited keeps its value when `defaultValue` or `defaultChecked` changes
    (attr.runtime.default-value-plain). -/
theorem default_edited {w : V} {d d' : Dom V} {p : String}
    (hd : I.kind T.ns T.name p = .defaultValue ∨ I.kind T.ns T.name p = .defaultChecked)
    (h : apply C I T (.prop p) w d = .ok d') :
    (∀ s, d.value = some s → d'.valueOf I T = d.valueOf I T) ∧ (∀ b, d.checked = some b → d'.checkedOf = b) := by
  have hf : ∀ s, s = .value ∨ s = .checked → Same s d d' := fun s hs => setProp_frame h (by
    unfold propSlots
    rcases hd with hd | hd <;> simp only [hd] <;> rcases hs with rfl | rfl <;> (try split) <;> simp)
  constructor
  · intro s hs
    have h1 : d'.value = d.value := hf _ (.inl rfl)
    simp [Dom.valueOf, h1, hs]
  · intro b hb
    have h1 : d'.checked = d.checked := hf _ (.inr rfl)
    simp [Dom.checkedOf, h1, hb]

/-- **`defaultChecked` without a `checked` attribute without a value is the checkedness of a control that the user
    has not changed** (attr.runtime.default-value-plain). -/
theorem default_checked_plain (HL : Laws C) {n : String} {v : AVal} (hr : route T (n, v) = .prop "defaultChecked")
    (hd : I.kind T.ns T.name "defaultChecked" = .defaultChecked) (hu : Untouched I T items .checked)
    (ha : Alone I T items (n, v) [.attr (false, "checked")])
    (h : Reach C I T items text [.checked, .attr (false, "checked")] sc L) :
    ∃ w, attrValue C.toRCtx sc v = .ok w ∧ L.dom.defaultCheckedOf = C.truthy w ∧ L.dom.checkedOf = C.truthy w := by
  have hp : propSlots I T "defaultChecked" = [.attr (false, "checked")] := by simp [propSlots, hd]
  obtain ⟨w, hw, h1⟩ := current HL (Q := Reflects C I T "defaultChecked") (hp ▸ ha)
    (by rw [hr]; exact nofun) (fun w d d' h1 => by rw [hr] at h1; exact setProp_reflects h1) (reflects_local _)
    (h.mono fun _ h => by rw [hp] at h; exact List.mem_cons_of_mem _ h)
  simp only [Reflects, hd] at h1
  have h4 : L.dom.checked = none := same_always hu h (List.mem_cons_self ..)
  exact ⟨w, hw, h1, by simp [Dom.checkedOf, h4, h1]⟩

/-! ## The routes of these attributes -/

/-- Which attributes reach the steps of this file: on an element in the HTML namespace that is not a custom
    element, with an expression, the names in any case; `muted`, `defaultValue` and `defaultChecked` written
    exactly so also when they are static (attr.runtime.static-name-exact, attr.runtime.alias-case). -/
theorem form_routes (ht : T.ns = .html) (hc : T.custom = false) {n : String} {v : AVal}
    (h : isStatic v = false ∧ isEvent n v = false ∨ isStatic v = true ∧ n ∈ exactNames) :
    (n.toLower = "value" → T.name ≠ "select" → route T (n, v) = .value) ∧
    (n.toLower = "checked" → route T (n, v) = .checked) ∧
    (n.toLower = "selected" → route T (n, v) = .selected) ∧
    (n.toLower = "muted" → route T (n, v) = .muted) ∧
    (n.toLower = "autofocus" → route T (n, v) = .autofocus) ∧
    (n.toLower = "defaultvalue" → T.name ≠ "select" → (T.hasValue || (T.name == "textarea" && T.content)) = true →
      route T (n, v) = .keepValue) ∧
    (n.toLower = "defaultvalue" → T.name ≠ "select" → (T.hasValue || (T.name == "textarea" && T.content)) = false →
      route T (n, v) = .prop "defaultValue") ∧
    (n.toLower = "defaultchecked" → T.hasChecked = true → route T (n, v) = .keepChecked) ∧
    (n.toLower = "defaultchecked" → T.hasChecked = false → route T (n, v) = .prop "defaultChecked") := by
  have key : ∀ p, runName T.ns n = p → p ≠ "class" ∧ p ≠ "style" → route T (n, v) = routeOf T p := by
    rintro p rfl hp
    rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact route_dyn h1 h2 hc hp
    · have he : isEvent n v = false := by cases v <;> simp_all [isStatic, isEvent]
      have ha : asContent T n = false := by
        unfold asContent; simp only [List.contains_iff_mem.mpr h2, Bool.not_true, Bool.and_false, Bool.false_and]
      unfold route
      simp only [hp.1, hp.2, or_self, ha, he, hc, Bool.and_false, Bool.false_eq_true, ↓reduceIte]
  have hr : ∀ l, n.toLower = l → runName T.ns n = (aliases.lookup l).getD l := by
    rintro l rfl; simp [runName, ht]
  refine ⟨fun h hs => ?_, fun h => ?_, fun h => ?_, fun h => ?_, fun h => ?_, fun h hs hv => ?_, fun h hs hv => ?_,
    fun h hv => ?_, fun h hv => ?_⟩
  · rw [key "value" (hr _ h) (by decide)]; simp [routeOf, hs]
  · rw [key "checked" (hr _ h) (by decide)]; simp [routeOf]
  · rw [key "selected" (hr _ h) (by decide)]; simp [routeOf]
  · rw [key "muted" (hr _ h) (by decide)]; simp [routeOf]
  · rw [key "autofocus" (hr _ h) (by decide)]; simp [routeOf]
  · rw [key "defaultValue" (hr _ h) (by decide)]; simp only [routeOf, hs, hv]; simp
  · rw [key "defaultValue" (hr _ h) (by decide)]; simp only [routeOf, hs, hv]; simp
  · rw [key "defaultChecked" (hr _ h) (by decide)]; simp only [routeOf, hv]; simp
  · rw [key "defaultChecked" (hr _ h) (by decide)]; simp only [routeOf, hv]; simp

/-- The facts of the start tag that select the cases of step 9 (attr.runtime.default-value): an attribute written
    `value` whose value is text-only, and an attribute written `checked` without a value. -/
theorem tag_facts (ns : Ns) (name : String) (content : Bool) (items : List Item) :
    ((Tag.of ns name content items).hasValue = true ↔ ∃ t, ("value", .text t) ∈ items) ∧
      ((Tag.of ns name content items).hasChecked = true ↔ ("checked", .bool) ∈ items) := by
  simp only [Tag.of, List.any_eq_true, Bool.and_eq_true, beq_iff_eq]
  constructor
  · constructor
    · rintro ⟨⟨n, v⟩, hi, rfl, h⟩
      cases v <;> simp at h
      exact ⟨_, hi⟩
    · rintro ⟨t, hi⟩; exact ⟨_, hi, rfl, rfl⟩
  · constructor
    · rintro ⟨⟨n, v⟩, hi, rfl, h⟩
      cases v <;> simp at h
      exact hi
    · intro hi; exact ⟨_, hi, rfl, rfl⟩

/-- The value of the element of the template: the content of a `textarea`, or the text of the static `value`
    attribute (attr.runtime.default-value; the value that `default_value` keeps). -/
theorem template_value (hc : T.custom = false) (ht : T.ns = .html) :
    (T.name = "textarea" → (template (V := V) I T items text).valueOf I T = I.sanitize T.type text) ∧
      (∀ pre post t, T.name ≠ "textarea" → items = pre ++ ("value", .text t) :: post →
        (∀ j ∈ pre, route T j = .template → templateKey I T j.1 ≠ (false, "value")) →
        (template (V := V) I T items text).valueOf I T = I.sanitize T.type t) := by
  constructor
  · intro h; simp [Dom.valueOf, Dom.defaultOf, template, h]
  · intro pre post t hn hi hf
    have hl : "value".toLower = "value" := by decide +kernel
    have hrn : runName T.ns "value" = "value" := by simp only [runName, ht, ↓reduceIte]; decide +kernel
    have hr : route T ("value", .text t) = .template := by
      refine (static_name_exact rfl hc (by rw [hrn]; decide)).mpr ?_
      rw [hrn, hl]; simp [hn]
    have h2 : look (templateAttrs I T items) (false, "value") = some t := by
      rw [template_look, hi, List.find?_append, List.find?_eq_none.mpr (fun j hj => by simpa using hf j hj)]
      simp [hr, templateKey, ht, domName, hl, staticText]
    simp [Dom.valueOf, Dom.defaultOf, template, hn, h2]

/-! ## `muted` and `autofocus` -/

/-- **The `muted` attribute sets the `muted` property** (attr.runtime.muted), which no content attribute reflects on
    a media element: after creation and after every update it is the value; without a value it is `true`. -/
theorem muted_property (HL : Laws C) {n : String} {v : AVal} (hr : route T (n, v) = .muted)
    (hk : I.kind T.ns T.name "muted" = .own) (ha : Alone I T items (n, v) [.prop "muted"])
    (h : Reach C I T items text [.prop "muted"] sc L) :
    ∃ w, attrValue C.toRCtx sc v = .ok w ∧ look L.dom.props "muted" = some w ∧ (v = .bool → C.truthy w = true) := by
  have hp : propSlots I T "muted" = [.prop "muted"] := by simp [propSlots, hk]
  obtain ⟨w, hw, h1⟩ := current HL (Q := Reflects C I T "muted") (hp ▸ ha)
    (by rw [hr]; exact nofun) (fun w d d' h1 => by rw [hr] at h1; exact setProp_reflects h1) (reflects_local _) (hp ▸ h)
  simp only [Reflects, hk] at h1
  refine ⟨w, hw, h1, ?_⟩
  rintro rfl
  cases ok_eq hw; exact HL.truthy_true

theorem steps_queued : ∀ {is : List Item} {vs : List V} {d d' : Dom V}, steps C I T sc is [] d = .ok (vs, d') →
    (0 < d'.queued ↔ 0 < d.queued ∨ ∃ i ∈ is, route T i = .autofocus ∧
      ∃ w, attrValue C.toRCtx sc i.2 = .ok w ∧ C.truthy w = true)
  | [], _, _, _, h => by cases ok_eq h; simp
  | i :: is, vs, d, d', h => by
    obtain ⟨v, e, vs', hv, h1, h2, rfl⟩ := steps_cons h
    rw [steps_queued h2]
    rcases h1 with ⟨hu, rfl⟩ | ⟨-, h1⟩
    · -- a nullish `value` is not applied
      have hi : route T i ≠ .autofocus := by
        intro hi; simp [kept, unchanged, hi] at hu
      constructor
      · rintro (h | ⟨j, hj, h⟩)
        · exact .inl h
        · exact .inr ⟨j, List.mem_cons_of_mem _ hj, h⟩
      · rintro (h | ⟨j, hj, h'⟩)
        · exact .inl h
        · rcases List.mem_cons.mp hj with rfl | hj
          · exact absurd h'.1 hi
          · exact .inr ⟨j, hj, h'⟩
    by_cases hi : route T i = .autofocus
    · rw [hi] at h1
      unfold apply at h1
      dsimp only at h1
      split at h1
      · rename_i ht
        obtain ⟨e', he, h1⟩ := E.bind_ok h1
        cases ok_eq h1
        exact ⟨fun _ => .inr ⟨i, List.mem_cons_self .., hi, v, hv, ht⟩, fun _ => .inl (Nat.succ_pos _)⟩
      · rename_i ht
        cases ok_eq h1
        constructor
        · rintro (h | ⟨j, hj, h⟩)
          · exact .inl h
          · exact .inr ⟨j, List.mem_cons_of_mem _ hj, h⟩
        · rintro (h | ⟨j, hj, h'⟩)
          · exact .inl h
          · rcases List.mem_cons.mp hj with rfl | hj
            · obtain ⟨-, w, hw, hw'⟩ := h'
              rw [hv] at hw
              rw [← Except.ok.inj hw] at hw'
              exact absurd hw' ht
            · exact .inr ⟨j, hj, h'⟩
    · have hq : e.queued = d.queued := apply_frame h1 (s := .queue) (by
        have hp : ∀ p, Slot.queue ∉ propSlots I T p := by
          intro p; unfold propSlots; split <;> (try split) <;> simp
        unfold slots
        split <;> simp_all <;> split <;> simp_all)
      rw [hq]
      constructor
      · rintro (h | ⟨j, hj, h⟩)
        · exact .inl h
        · exact .inr ⟨j, List.mem_cons_of_mem _ hj, h⟩
      · rintro (h | ⟨j, hj, h'⟩)
        · exact .inl h
        · rcases List.mem_cons.mp hj with rfl | hj
          · exact absurd h'.1 hi
          · exact .inr ⟨j, hj, h'⟩

/-- An element asks for the focus at its creation if and only if it has an `autofocus` attribute whose value is
    truthy (attr.runtime.autofocus; step 4 of ApplyAttribute). -/
theorem autofocus_queued (h : create C I T items text sc = .ok L) :
    0 < L.dom.queued ↔ ∃ i ∈ items, route T i = .autofocus ∧
      ∃ w, attrValue C.toRCtx sc i.2 = .ok w ∧ C.truthy w = true := by
  rw [steps_queued (create_eq h)]
  simp only [template, Nat.lt_irrefl, false_or, dyn, List.mem_filter]
  exact ⟨fun ⟨i, h1, h2⟩ => ⟨i, h1.1, h2⟩, fun ⟨i, h1, h2⟩ => ⟨i, ⟨h1, by rw [h2.1]; rfl⟩, h2⟩⟩

/-- An element whose `autofocus` attribute has a truthy value has the `autofocus` property set
    (attr.runtime.autofocus): it is assigned `true`. -/
theorem autofocus_property (HL : Laws C) {n : String} {v : AVal} (hr : route T (n, v) = .autofocus)
    (ha : Alone I T items (n, v) (propSlots I T "autofocus"))
    (h : Reach C I T items text (propSlots I T "autofocus") sc L) :
    ∃ w, attrValue C.toRCtx sc v = .ok w ∧ (C.truthy w = true → Reflects C I T "autofocus" C.true_ L.dom) :=
  current HL (Q := fun w d => C.truthy w = true → Reflects C I T "autofocus" C.true_ d) ha
    (by rw [hr]; exact nofun) (fun w d d' h1 hw => by
      rw [hr] at h1
      unfold apply at h1
      rw [ite_eq_left hw] at h1
      obtain ⟨e, he, h1⟩ := E.bind_ok h1
      cases ok_eq h1
      exact reflects_local _ _ e _ (fun s hs => by
        cases s <;> first | rfl | (exfalso; revert hs; unfold propSlots; split <;> (try split) <;> simp))
        (setProp_reflects he))
    (fun w d d' h1 h2 hw => reflects_local _ _ d d' h1 (h2 hw)) h

theorem focus_some (f : Nat → Bool) (a : Nat) (l : List Nat) : l.foldl (focusTask f) (some a) = some a := by
  induction l with
  | nil => rfl
  | cons i l ih => exact ih

theorem focus_none (f : Nat → Bool) (l : List Nat) : l.foldl (focusTask f) none = l.find? f := by
  induction l with
  | nil => rfl
  | cons i l ih =>
    simp only [List.foldl_cons, List.find?_cons, focusTask, Option.isNone_none, Bool.true_and]
    cases h : f i
    · simpa using ih
    · simp [focus_some]

theorem tasks_find (f : Nat → Bool) : ∀ (ds : List (Dom V)) (k : Nat),
    ((ds.zipIdx k).flatMap fun p => List.replicate p.1.queued p.2).find? f =
      ((ds.zipIdx k).find? fun p => decide (0 < p.1.queued) && f p.2).map (·.2)
  | [], _ => rfl
  | d :: ds, k => by
    simp only [List.zipIdx_cons, List.flatMap_cons, List.find?_append, List.find?_cons]
    rw [tasks_find f ds (k + 1)]
    cases hq : d.queued with
    | zero => simp
    | succ q =>
      cases hf : f k <;> simp [List.replicate_succ, hf]

/-- **An element with a truthy `autofocus` attribute is focused after mounting, unless another element has the
    focus** (attr.runtime.autofocus): after the microtasks of the elements `ds` of a page, in document order,
    * the active element is unchanged if there was one other than the body;
    * otherwise it is the first focusable element that asked for the focus (`autofocus_queued`), and the body only
      if there is none. -/
theorem autofocus_focus (focusable : Nat → Bool) (ds : List (Dom V)) :
    (∀ a, settle focusable (some a) ds = some a) ∧
    (∀ i, settle focusable none ds = some i ↔ (∃ d, ds[i]? = some d ∧ 0 < d.queued) ∧ focusable i = true ∧
      ∀ j < i, ∀ d, ds[j]? = some d → 0 < d.queued → focusable j = false) ∧
    (settle focusable none ds = none ↔ ∀ i d, ds[i]? = some d → 0 < d.queued → focusable i = false) := by
  have h1 : settle focusable none ds =
      (ds.zipIdx.find? fun p => decide (0 < p.1.queued) && focusable p.2).map (·.2) := by
    unfold settle tasks; rw [focus_none, tasks_find]
  refine ⟨fun a => focus_some _ _ _, fun i => ?_, ?_⟩
  · rw [h1]
    simp only [Option.map_eq_some_iff, List.find?_eq_some_iff_getElem]
    constructor
    · rintro ⟨⟨d, j⟩, ⟨hp, k, hk, hd, hm⟩, rfl⟩
      simp only [List.getElem_zipIdx, Nat.zero_add, Prod.mk.injEq] at hd
      obtain ⟨rfl, rfl⟩ := hd
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hp
      have hk' : k < ds.length := by simpa using hk
      refine ⟨⟨_, List.getElem?_eq_getElem hk', hp.1⟩, hp.2, fun j hj d hd hq => ?_⟩
      have := hm j hj
      obtain ⟨hl, rfl⟩ := List.getElem?_eq_some_iff.mp hd
      simpa [hq] using this
    · rintro ⟨⟨d, hd, hq⟩, hf, hm⟩
      obtain ⟨hl, rfl⟩ := List.getElem?_eq_some_iff.mp hd
      refine ⟨(ds[i], i), ⟨by simp [hq, hf], i, by simpa using hl, by simp, fun j hj => ?_⟩, rfl⟩
      have hl' : j < ds.length := Nat.lt_trans hj hl
      cases h0 : ds[j].queued with
      | zero => simp [h0]
      | succ q => simp [h0, hm j hj _ (List.getElem?_eq_getElem hl') (by rw [h0]; exact Nat.succ_pos _)]
  · rw [h1]
    simp only [Option.map_eq_none_iff, List.find?_eq_none]
    constructor
    · intro h i d hd hq
      have := h (d, i) (List.mem_zipIdx_iff_getElem?.mpr hd)
      simpa [hq] using this
    · rintro h ⟨d, i⟩ hp
      have hd := List.mem_zipIdx_iff_getElem?.mp hp
      simp only [Bool.and_eq_true, decide_eq_true_eq, not_and, Bool.not_eq_true]
      exact h i d hd

/-! ## Event attributes -/

/-- Whether an attribute is written as an event attribute. -/
def Item.event (i : Item) : Bool := isEvent i.1 i.2

/-- **An event attribute is not set as an attribute of the DOM** (attr.runtime.event-not-attribute): an element is
    created and updated as if its event attributes (a name as written that starts with `on`, and an expression,
    quoted or not) were not there; so no content attribute and no property comes from them. `Tag.of` has the
    same facts for both start tags. -/
theorem event_not_attribute (ns : Ns) (name : String) (content : Bool) (items : List Item) (text : String) :
    let T := Tag.of ns name content items
    let rest := items.filter fun i => !Item.event i
    Tag.of ns name content rest = T ∧ dyn T rest = dyn T items ∧
      template (V := V) I T rest text = template I T items text ∧
      (∀ sc : Scope V, create C I T rest text sc = create C I T items text sc) ∧
      ∀ (sc : Scope V) (L : Live V), update C I T rest sc L = update C I T items sc L := by
  have hev : ∀ i : Item, Item.event i = true → ∀ T, route T i = .event ∧ i.1 ≠ "is" ∧ i.1.toLower ≠ "type" ∧
      i.1 ≠ "value" ∧ i.1 ≠ "checked" := by
    rintro ⟨n, v⟩ h T
    unfold Item.event isEvent at h
    simp only [Bool.and_eq_true] at h
    have h1 := h.1
    have hs := starts_iff.mp h1
    cases v <;> simp at h
    refine ⟨event_route h1, ?_, ?_, ?_, ?_⟩
    · rintro rfl; exact absurd hs (by decide)
    · intro e
      have h2 := starts_iff.mp (lower_on h1)
      rw [e] at h2
      exact absurd h2 (by decide)
    · rintro rfl; exact absurd hs (by decide)
    · rintro rfl; exact absurd hs (by decide)
  have hT : Tag.of ns name content (items.filter fun i => !Item.event i) = Tag.of ns name content items := by
    have hany : ∀ p : Item → Bool, (∀ i, Item.event i = true → p i = false) →
        (items.filter fun i => !Item.event i).any p = items.any p := by
      intro p hp
      rw [List.any_filter]
      congr 1; funext i
      cases h : Item.event i
      · simp
      · simp [hp i h]
    have hfs : ∀ {β : Type} (p : Item → Option β), (∀ i, Item.event i = true → p i = none) →
        (items.filter fun i => !Item.event i).findSome? p = items.findSome? p := by
      intro β p hp
      clear hany
      induction items with
      | nil => rfl
      | cons i items ih =>
        cases h : Item.event i
        · simp only [List.filter_cons, h, Bool.not_false, ↓reduceIte, List.findSome?_cons, ih]
        · simp only [List.filter_cons, h, Bool.not_true, Bool.false_eq_true, ↓reduceIte, List.findSome?_cons,
            hp i h, ih]
    unfold Tag.of
    rw [hfs, hany, hany, hany]
    · intro i h; simp [(hev i h default).2.2.2.2]
    · intro i h; simp [(hev i h default).2.2.2.1]
    · intro i h; simp [(hev i h default).2.1]
    · intro i h
      split
      · exact ite_eq_right (hev _ h default).2.2.1
      · rfl
  have hd : ∀ T, dyn T (items.filter fun i => !Item.event i) = dyn T items := by
    intro T
    unfold dyn
    rw [List.filter_filter]
    refine List.filter_congr fun i _ => ?_
    cases h : Item.event i
    · simp
    · simp [(hev i h T).1, Route.dynamic]
  have ht : ∀ T, template (V := V) I T (items.filter fun i => !Item.event i) text = template I T items text := by
    intro T
    unfold template templateAttrs
    congr 1
    clear hT hd
    suffices ∀ l : List (Key × String), (items.filter fun i => !Item.event i).foldl (fun l i =>
        if route T i = .template ∧ (look l (templateKey I T i.1)).isNone
          then l ++ [(templateKey I T i.1, staticText i.2)] else l) l = items.foldl (fun l i =>
        if route T i = .template ∧ (look l (templateKey I T i.1)).isNone
          then l ++ [(templateKey I T i.1, staticText i.2)] else l) l from this _
    intro l
    induction items generalizing l with
    | nil => rfl
    | cons i items ih =>
      cases h : Item.event i
      · simp only [List.filter_cons, h, Bool.not_false, ↓reduceIte, List.foldl_cons]; exact ih _
      · simp only [List.filter_cons, h, Bool.not_true, Bool.false_eq_true, ↓reduceIte, List.foldl_cons,
          (hev i h T).1, reduceCtorEq, false_and]; exact ih _
  exact ⟨hT, hd _, ht _, fun sc => by unfold create; rw [hd, ht], fun sc L => by unfold update; rw [hd]⟩

end SvelteRender.Pkg02Markup09
