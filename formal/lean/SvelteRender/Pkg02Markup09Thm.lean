/-
  Annex D.6 (SvelteRender), work package 02-markup-09: the requirements of sec-attribute-runtime-client on the
  elements that `create`, `update` and `edit` reach (`Reach`), for all JavaScript operations (`ACtx`, `Laws`)
  and all interfaces of the DOM (`Idl`).

  The hypothesis `Alone I T items i S` says that no other attribute of the start tag can change the parts `S`
  of the element (the content attribute or property in question): with two attributes for the same part, such as
  `title` and `TITLE`, the last one that is applied wins. `S` in `Reach` says that nobody else changes them.
-/
import SvelteRender.Pkg02Markup09Frame
import SvelteRender.Pkg02Markup09Route
import SvelteRender.Pkg02Markup08Text
import SvelteRender.Reactive
import SvelteRender.Pkg02Markup02

namespace SvelteRender.Pkg02Markup09

open SvelteCore

variable {V : Type} {C : ACtx V} {I : Idl} {T : Tag} {items : List Item} {text : String} {sc : Scope V}
  {S : List Slot} {L : Live V}

/-! ## Evaluation (sec-evaluateattributevalue) -/

/-- **An attribute value that is a single expression, quoted or not, evaluates to the value of the expression**
    (attr.eval.single-expression): the written value has exactly one chunk, an expression, if and only if the
    model evaluates it as an expression, and the result is the value itself, not a String. -/
theorem single_expression (C : RCtx V) (sc : Scope V) (v : AttrValue) (e : Js) :
    (v.singleExpression? = some e ↔ Lower.avalOf v = .expr e) ∧
      (v.singleExpression? = some e → attrValue C sc (Lower.avalOf v) = C.eval sc e) := by
  have h : v.singleExpression? = some e ↔ Lower.avalOf v = .expr e := by
    cases v with
    | boolean => simp [AttrValue.singleExpression?, Lower.avalOf]
    | expression x _ _ => simp [AttrValue.singleExpression?, Lower.avalOf]
    | chunks q cs =>
      match cs with
      | [] | [.text _ _ _] | [.expression _ _] => simp [AttrValue.singleExpression?, Lower.avalOf]
      | c1 :: c2 :: cs => cases c1 <;> simp [AttrValue.singleExpression?, Lower.avalOf]
  exact ⟨h, fun h' => by rw [h.mp h']; rfl⟩

/-- The same value with quotes around a single expression, or without them. -/
def requote (q : Option Quote) (v : AttrValue) : AttrValue := match q, v with
  | some q, .expression e _ sp => .chunks q [.expression e sp]
  | none, .chunks _ [.expression e sp] => .expression e false sp
  | _, v => v

/-- **Quotes around a single expression change nothing** (attr.eval.single-expression): start tags that differ
    only in them have the same attributes in the model, and so give the same element at creation and after every
    update, for every type of the value. -/
theorem quotes_same (as : List AttrItem) (f : Attribute → Option Quote) :
    itemsOf (as.map fun a => match a with
      | .attribute a => .attribute { a with value := requote (f a) a.value }
      | a => a) = itemsOf as := by
  have h : ∀ q v, Lower.avalOf (requote q v) = Lower.avalOf v := by
    intro q v
    unfold requote
    split <;> rfl
  induction as with
  | nil => rfl
  | cons a as ih =>
    unfold itemsOf at ih ⊢
    cases a <;> simp only [List.map_cons, List.filterMap_cons, ih, h]

/-- **An attribute value with several chunks evaluates to the concatenation** (attr.eval.concatenation) of the
    decoded texts and of StringifyTextValue of the values of the expressions (`Strings`), in source order. -/
theorem concatenation (C : RCtx V) (sc : Scope V) (q : Quote) (c1 c2 : Chunk) (cs : List Chunk) :
    ∃ ps, Lower.avalOf (.chunks q (c1 :: c2 :: cs)) = .concat ps ∧
      ps = (c1 :: c2 :: cs).map (fun c => match c with
        | .text _ data _ => TPart.text data
        | .expression e _ => .expr e) ∧
      ∀ w, attrValue C sc (.concat ps) = .ok w ↔
        ∃ ss, Pkg02Markup08.Strings C sc ps ss ∧ w = C.ofString (ss.foldr (· ++ ·) "") := by
  refine ⟨_, ?_, rfl, fun w => ?_⟩
  · cases c1 <;> rfl
  · simp only [attrValue]
    constructor
    · intro h
      obtain ⟨s, hs, h⟩ := E.bind_ok h
      obtain ⟨ss, h1, rfl⟩ := (Pkg02Markup08.run_string C sc _ s).mp hs
      exact ⟨ss, h1, (ok_eq h).symm⟩
    · rintro ⟨ss, h1, rfl⟩
      rw [(Pkg02Markup08.run_string C sc _ _).mpr ⟨ss, h1, rfl⟩]; rfl

/-- **`undefined` and `null` contribute the empty String** to a value with several chunks
    (attr.eval.concatenation): the value is the one without the chunk. -/
theorem concatenation_nullish (HL : Laws C) (pre post : List TPart) (e : Js) {v : V}
    (he : C.eval sc e = .ok v) (hv : C.nullish v = true) :
    attrValue C.toRCtx sc (.concat (pre ++ .expr e :: post)) = attrValue C.toRCtx sc (.concat (pre ++ post)) := by
  have h1 : textRun C.toRCtx sc (.expr e :: post) = textRun C.toRCtx sc post := by
    simp only [textRun]
    rw [he]
    show (C.text v >>= _) = _
    rw [HL.text_nullish v hv]
    cases textRun C.toRCtx sc post with
    | error e => rfl
    | ok b => show Except.ok ("" ++ b) = _; simp
  simp only [attrValue]
  rw [Pkg02Markup08.run_append, Pkg02Markup08.run_append, h1]

/-! ## Static attributes (attr.runtime.static) -/

theorem template_look (items : List Item) (k : Key) :
    look (templateAttrs I T items) k =
      (items.find? fun i => route T i = .template ∧ templateKey I T i.1 = k).map (staticText ·.2) := by
  unfold templateAttrs
  suffices ∀ l : List (Key × String), look (items.foldl (fun l i => if route T i = .template ∧
      (look l (templateKey I T i.1)).isNone then l ++ [(templateKey I T i.1, staticText i.2)] else l) l) k =
      (look l k).or ((items.find? fun i => route T i = .template ∧ templateKey I T i.1 = k).map (staticText ·.2)) by
    simpa [look] using this []
  induction items with
  | nil => intro l; simp
  | cons i items ih =>
    intro l
    simp only [List.foldl_cons, List.find?_cons]
    rw [ih]
    by_cases h1 : route T i = .template
    · by_cases h2 : templateKey I T i.1 = k
      · subst h2
        cases h3 : look l (templateKey I T i.1) with
        | none => simp [h1, h3, look_append]
        | some s => simp [h1, h3]
      · cases h3 : look l (templateKey I T i.1) with
        | none => simp [h1, h2, look_append, Ne.symm h2]
        | some s => simp [h1, h2]
    · simp [h1]

/-- No attribute that is applied with ApplyAttribute can change the part `s`. -/
def Untouched (I : Idl) (T : Tag) (items : List Item) (s : Slot) : Prop :=
  ∀ j ∈ items, (route T j).dynamic = true → s ∉ slots I T (route T j)

theorem same_always {s : Slot} (hs : Untouched I T items s) (h : Reach C I T items text S sc L) (hS : s ∈ S) :
    Same s (template I T items text) L.dom := by
  refine always (P := fun d => Same s (template I T items text) d) (.refl _ _) ?_ ?_ h
  · intro j hj v d d' h1 h2
    simp only [dyn, List.mem_filter] at hj
    exact h2.trans (apply_frame h1 (hs j hj.1 hj.2))
  · exact fun x hx d h2 => h2.trans (edit_frame x d fun e => hx (e ▸ hS))

/-- **A static attribute gives a content attribute with its name and its decoded text, or the empty String**
    (attr.runtime.static): after creation and in every later state, for an attribute that is set as a content
    attribute (`static_name_exact` says which ones are) and that is the first of its name (of two attributes
    with the same name in different case, the HTML parser drops the second), when no attribute with an
    expression changes the same content attribute. -/
theorem static_attr {pre post : List Item} {n : String} {v : AVal} (hi : items = pre ++ (n, v) :: post)
    (hr : route T (n, v) = .template)
    (hf : ∀ j ∈ pre, route T j = .template → templateKey I T j.1 ≠ templateKey I T n)
    (hu : Untouched I T items (.attr (templateKey I T n)))
    (h : Reach C I T items text [.attr (templateKey I T n)] sc L) :
    look L.dom.attrs (templateKey I T n) = some (staticText v) := by
  have h1 := same_always hu h (List.mem_singleton_self _)
  rw [show look L.dom.attrs _ = look (templateAttrs I T items) _ from h1]
  rw [template_look, hi, List.find?_append,
    List.find?_eq_none.mpr (fun j hj => by simpa using hf j hj)]
  simp [hr]

/-- The attribute of `static_attr` from the source text of the component (attr.runtime.static, attr.eval.text):
    for a text-only attribute of an element of a component that has been parsed, `staticText` is
    DecodeCharacterReferences of the part of the source text that is the value (`ValueAt`). -/
theorem static_source {K : SvelteSyntax.Build.Ctx} {X : SvelteSyntax.Ext} {c : Component}
    (h : SvelteSyntax.Build.construct K X = some c) {m : SvelteSyntax.Pkg02Markup02.Mode} {e : Element}
    (ho : SvelteSyntax.Pkg02Markup02.Occurs c m (.element e)) {a : Attribute} (hi : .attribute a ∈ e.attributes)
    (ht : Pkg02Markup02.TextOnly a.value) :
    ∃ q cs i x y, a.value = .chunks q cs ∧ SvelteSyntax.Pkg02Markup02.EqualsAt K.S a.nameSpan.stop i ∧
      SvelteSyntax.Pkg02Markup02.ValueAt K.S i a.span.stop q x y ∧
      (a.name, Lower.avalOf a.value) ∈ itemsOf e.attributes ∧ isStatic (Lower.avalOf a.value) = true ∧
      staticText (Lower.avalOf a.value) = SvelteSyntax.cpsToString (SvelteSyntax.decodeCharRefs K.refs true (K.cps x y)) := by
  obtain ⟨q, cs, i, x, y, h1, -, h2, h3, h4, -⟩ := Pkg02Markup02.text_value_at h ho hi ht
  refine ⟨q, cs, i, x, y, h1, h2, h3, ?_, by rw [h4]; rfl, by rw [h4]; rfl⟩
  exact List.mem_filterMap.mpr ⟨_, hi, rfl⟩

/-- **Where a content attribute comes from** (attr.runtime.static-name-exact, attr.runtime.event-not-attribute):
    if an element has a content attribute that nobody else set, then a static attribute has set it in the
    template, or an attribute with an expression can set it. In particular an attribute that is an event
    attribute, or the static `defaultValue` of a `select`, sets none (their `slots` are empty and they are not
    in the template). -/
theorem attr_from {k : Key} (h : Reach C I T items text [.attr k] sc L) (hk : look L.dom.attrs k ≠ none) :
    ∃ i ∈ items, (route T i = .template ∧ templateKey I T i.1 = k) ∨
      ((route T i).dynamic = true ∧ .attr k ∈ slots I T (route T i)) := by
  by_cases hu : Untouched I T items (.attr k)
  · have h1 := same_always hu h (List.mem_singleton_self _)
    rw [show look L.dom.attrs k = look (templateAttrs I T items) k from h1, template_look] at hk
    cases hf : items.find? fun i => route T i = .template ∧ templateKey I T i.1 = k with
    | none => rw [hf] at hk; exact absurd rfl hk
    | some i =>
      have := List.find?_some hf
      exact ⟨i, List.mem_of_find?_eq_some hf, .inl (by simpa using this)⟩
  · unfold Untouched at hu
    simp only [Classical.not_forall, Classical.not_not] at hu
    obtain ⟨j, h1, h2, h3⟩ := hu
    exact ⟨j, h1, .inr ⟨h2, h3⟩⟩

/-! ## Properties -/

/-- What an element shows of a value assigned to its property `p` (`PKind`). -/
def Reflects (C : ACtx V) (I : Idl) (T : Tag) (p : String) (v : V) (d : Dom V) : Prop :=
  match I.kind T.ns T.name p with
  | .none | .own => look d.props p = some v
  | .bool a => (look d.attrs (false, a)).isSome = C.truthy v
  | .str a => ∃ s, C.toStr v = .ok s ∧ look d.attrs (false, a) = some s
  | .num a => ∃ s, C.toDouble v = .ok s ∧ look d.attrs (false, a) = some s
  | .flag a y n => look d.attrs (false, a) = some (if C.truthy v then y else n)
  | .value => ∃ s, C.toStr v = .ok s ∧ (T.own I = true → d.value = some s) ∧
      (T.own I = false → look d.attrs (false, "value") = some s)
  | .checked => d.checked = some (C.truthy v)
  | .defaultValue => ∃ s, C.toStr v = .ok s ∧ d.defaultOf T = s
  | .defaultChecked => d.defaultCheckedOf = C.truthy v

theorem setProp_reflects {p : String} {v : V} {d d' : Dom V} (h : setProp C I T p v d = .ok d') :
    Reflects C I T p v d' := by
  unfold setProp at h
  unfold Reflects
  split at h <;> rename_i hk <;> simp only [hk]
  · cases ok_eq h; simp [look_put]
  · cases ok_eq h; simp [look_put]
  · cases ok_eq h; split <;> simp_all
  · obtain ⟨t, h1, h⟩ := E.bind_ok h; cases ok_eq h; exact ⟨t, h1, by simp⟩
  · obtain ⟨t, h1, h⟩ := E.bind_ok h; cases ok_eq h; exact ⟨t, h1, by simp⟩
  · cases ok_eq h; simp
  · obtain ⟨t, h1, h⟩ := E.bind_ok h; cases ok_eq h
    refine ⟨t, h1, fun ho => ?_, fun ho => ?_⟩ <;> simp [ho]
  · cases ok_eq h; rfl
  · obtain ⟨t, h1, h⟩ := E.bind_ok h; cases ok_eq h
    refine ⟨t, h1, ?_⟩
    unfold Dom.defaultOf
    split <;> simp
  · cases ok_eq h; unfold Dom.defaultCheckedOf; split <;> simp_all

theorem reflects_local (p : String) (v : V) : Local (propSlots I T p) (Reflects C I T p v) := by
  intro d d' h
  unfold propSlots at h
  unfold Reflects
  split at h <;> rename_i hk <;> simp only [hk, List.mem_singleton, forall_eq] at h ⊢
  · intro h1; rw [← h1]; exact h
  · intro h1; rw [← h1]; exact h
  · intro h1; rw [← h1, show look d'.attrs _ = _ from h]
  · intro h1; rw [show look d'.attrs _ = _ from h]; exact h1
  · intro h1; rw [show look d'.attrs _ = _ from h]; exact h1
  · intro h1; rw [show look d'.attrs _ = _ from h]; exact h1
  · rintro ⟨s, h1, h2, h3⟩
    refine ⟨s, h1, fun ho => ?_, fun ho => ?_⟩
    · simp only [ho, ↓reduceIte, List.mem_singleton, forall_eq] at h
      rw [← h2 ho]; exact h
    · simp only [ho, Bool.false_eq_true, ↓reduceIte, List.mem_singleton, forall_eq] at h
      rw [← h3 ho]; exact h
  · intro h1; rw [← h1]; exact h
  · rintro ⟨s, h1, h2⟩
    refine ⟨s, h1, ?_⟩
    unfold Dom.defaultOf at h2 ⊢
    split at h <;> rename_i ht
    · simp only [ht, ↓reduceIte, List.mem_singleton, forall_eq] at h h2 ⊢
      rw [← h2]; exact h
    · simp only [ht, Bool.false_eq_true, ↓reduceIte, List.mem_singleton, forall_eq] at h h2 ⊢
      rw [← h2, show look d'.attrs _ = _ from h]
  · intro h1; rw [← h1]; unfold Dom.defaultCheckedOf; rw [show look d'.attrs _ = _ from h]

/-! ## Ordinary attributes (steps 11, 13 and 14 of ApplyAttribute) -/

/-- The content attribute `m` or the property `m` shows the value `v` (steps 11, 13 and 14). -/
def PlainShows (C : ACtx V) (I : Idl) (T : Tag) (m : String) (v : V) (d : Dom V) : Prop :=
  if C.nullish v = true then look d.attrs (false, m) = none
  else if (C.string? v).isNone = true ∧ hasSetter I T m = true then Reflects C I T m v d
  else ∃ s, C.toStr v = .ok s ∧ look d.attrs (false, m) = some s

theorem apply_plain {m : String} {v : V} {d d' : Dom V} (h : apply C I T (.plain m) v d = .ok d') :
    PlainShows C I T m v d' := by
  unfold apply at h
  unfold PlainShows
  dsimp only at h
  split at h
  · rename_i hn; cases ok_eq h; simp [hn]
  · rename_i hn
    rw [ite_eq_right hn]
    split at h
    · rename_i hs
      rw [ite_eq_left (by simpa using hs)]
      exact setProp_reflects h
    · rename_i hs
      rw [ite_eq_right (by simpa using hs)]
      obtain ⟨t, h1, h⟩ := E.bind_ok h
      cases ok_eq h
      exact ⟨t, h1, by simp⟩

theorem plainShows_local (m : String) (v : V) : Local (slots I T (.plain m)) (PlainShows C I T m v) := by
  intro d d' h
  have h0 : look d'.attrs (false, m) = look d.attrs (false, m) := h _ (List.mem_cons_self ..)
  unfold PlainShows
  split
  · intro h1; rw [h0]; exact h1
  · split
    · rename_i hs
      refine reflects_local m v d d' fun s hs' => h s (List.mem_cons_of_mem _ ?_)
      rw [ite_eq_left hs.2]; exact hs'
    · rintro ⟨s, h1, h2⟩; exact ⟨s, h1, by rw [h0]; exact h2⟩

/-- **An ordinary attribute shows its current value** (attr.runtime.stringified, attr.runtime.property,
    attr.runtime.update, attr.runtime.case; steps 11, 13 and 14 of ApplyAttribute), after creation and after every
    update: with `m` the name of `route_name`,
    * for `undefined` and `null` the content attribute `m` is absent;
    * for a value that is not a String, on an element with a property setter `m`, the property was set
      (`Reflects`);
    * otherwise the content attribute `m` is ToString of the value. -/
theorem plain_current (HL : Laws C) {n m : String} {v : AVal} (hr : route T (n, v) = .plain m)
    (ha : Alone I T items (n, v) (slots I T (.plain m)))
    (h : Reach C I T items text (slots I T (.plain m)) sc L) :
    ∃ w, attrValue C.toRCtx sc v = .ok w ∧ PlainShows C I T m w L.dom :=
  current HL (Q := PlainShows C I T m) ha (by rw [hr]; exact nofun) (fun v d d' h1 => by rw [hr] at h1; exact apply_plain h1)
    (plainShows_local m) h

/-- **A value that is not a String is converted** (attr.runtime.stringified): the attribute of a name without a
    property setter on the element is ToString of the value, for every value other than undefined and null,
    also `false`, `0` and the empty String. -/
theorem stringified (HL : Laws C) {n m : String} {v : AVal} (hr : route T (n, v) = .plain m)
    (hs : hasSetter I T m = false) (ha : Alone I T items (n, v) [.attr (false, m)])
    (h : Reach C I T items text [.attr (false, m)] sc L) :
    m = (if T.ns = .html then n.toLower else n) ∧ ∃ w, attrValue C.toRCtx sc v = .ok w ∧
      (C.nullish w = true → look L.dom.attrs (false, m) = none) ∧
      (C.nullish w = false → ∃ s, C.toStr w = .ok s ∧ look L.dom.attrs (false, m) = some s) := by
  have e : slots I T (.plain m) = [.attr (false, m)] := by simp [slots, hs]
  obtain ⟨w, hw, hp⟩ := plain_current HL hr (e ▸ ha) (e ▸ h)
  refine ⟨route_name (.inl hr), w, hw, ?_, ?_⟩ <;> intro hn <;> simpa [PlainShows, hn, hs] using hp

/-- **A value that is not a String is assigned to the property** when the element has a property setter of the
    name (attr.runtime.property), and the element shows the assignment (`Reflects`): for a property that reflects
    a boolean attribute, the attribute is present exactly for a truthy value; for one such as `translate`, it is
    one of two Strings. -/
theorem property_set (HL : Laws C) {n m : String} {v : AVal} (hr : route T (n, v) = .plain m)
    (hs : hasSetter I T m = true) (ha : Alone I T items (n, v) (.attr (false, m) :: propSlots I T m))
    (h : Reach C I T items text (.attr (false, m) :: propSlots I T m) sc L) :
    ∃ w, attrValue C.toRCtx sc v = .ok w ∧ (C.nullish w = false → C.string? w = none →
      Reflects C I T m w L.dom ∧
      (∀ a, I.kind T.ns T.name m = .bool a → (look L.dom.attrs (false, a)).isSome = C.truthy w) ∧
      (∀ a y z, I.kind T.ns T.name m = .flag a y z →
        look L.dom.attrs (false, a) = some (if C.truthy w then y else z))) := by
  have e : slots I T (.plain m) = .attr (false, m) :: propSlots I T m := by simp [slots, hs]
  obtain ⟨w, hw, hp⟩ := plain_current HL hr (e ▸ ha) (e ▸ h)
  refine ⟨w, hw, fun hn hstr => ?_⟩
  have hp : Reflects C I T m w L.dom := by simpa [PlainShows, hn, hs, hstr] using hp
  refine ⟨hp, fun a hk => ?_, fun a y z hk => ?_⟩ <;> simpa [Reflects, hk] using hp

/-- **An attribute whose name starts with `xlink:` is set in the XLink namespace** (attr.runtime.xlink): with an
    expression, under its name (`route_name`), with the value converted with ToString; and it is absent when the
    value is `undefined` or `null` (attr.runtime.nullish-removed). `xlink_spread` is for a spread property. -/
theorem xlink_set (HL : Laws C) {n : String} {v : AVal} (hv : isStatic v = false) (he : isEvent n v = false)
    (hc : T.custom = false) (hn : (domName T.ns n).startsWith "xlink:" = true)
    (ha : Alone I T items (n, v) [.attr (true, domName T.ns n)])
    (h : Reach C I T items text [.attr (true, domName T.ns n)] sc L) :
    ∃ w, attrValue C.toRCtx sc v = .ok w ∧
      (C.nullish w = true → look L.dom.attrs (true, domName T.ns n) = none) ∧
      (C.nullish w = false → ∃ s, C.toStr w = .ok s ∧ look L.dom.attrs (true, domName T.ns n) = some s) := by
  have hx := hn
  have hx' := starts_iff.mp hx
  have hrn : runName T.ns n = domName T.ns n := by
    rcases runName_cases T.ns n with h | ⟨h1, h, -⟩
    · exact h
    · have : ∀ q ∈ aliases, ¬ "xlink:".toList <+: q.1.toList := by decide
      have e : domName T.ns n = n.toLower := by simp [domName, h1]
      rw [e] at hx'; exact absurd hx' (this _ h)
  have hp : runName T.ns n ∉ propNames := by
    intro h1; have := (propNames_plain _ h1).2.1; rw [hrn, hx] at this; cases this
  have hr : route T (n, v) = .xlink (domName T.ns n) := by
    rw [route_plain hv he hc ⟨?_, ?_⟩ hp, hx]
    · rfl
    all_goals (rw [hrn]; intro h1; rw [h1] at hx'; exact absurd hx' (by decide))
  exact current HL
    (Q := fun w d => (C.nullish w = true → look d.attrs (true, domName T.ns n) = none) ∧
      (C.nullish w = false → ∃ s, C.toStr w = .ok s ∧ look d.attrs (true, domName T.ns n) = some s)) ha
    (by rw [hr]; exact nofun)
    (fun w d d' h1 => by
      rw [hr] at h1
      unfold apply at h1
      dsimp only at h1
      split at h1
      · rename_i hn; cases ok_eq h1; simp [hn]
      · rename_i hn
        obtain ⟨t, h2, h1⟩ := E.bind_ok h1
        cases ok_eq h1; exact ⟨fun h => absurd h hn, fun _ => ⟨t, h2, by simp⟩⟩)
    (fun w d d' h1 h2 => by
      dsimp only at h2 ⊢
      rw [show look d'.attrs _ = look d.attrs _ from h1 _ (List.mem_singleton_self _)]; exact h2) h

/-- A static attribute of an SVG or MathML element with a name that the HTML parser puts in the XLink namespace
    has that namespace (attr.runtime.xlink); with `static_attr`. -/
theorem xlink_static {n : String} (hf : I.foreign n = true) (ht : T.ns ≠ .html) :
    templateKey I T n = (true, n) := by
  simp [templateKey, hf, domName, ht]

/-! ## Boolean attributes (attr.runtime.boolean) -/

theorem boolean_route (ht : T.ns = .html) (hc : T.custom = false) {n : String} {v : AVal}
    (hv : isStatic v = false) (hb : n.toLower ∈ booleanNames) : route T (n, v) ≠ .value := by
  rw [(alias_case ht hc hv (List.mem_append_left _ hb)).2]
  have key : ∀ b ∈ booleanNames, (aliases.lookup b).getD b ≠ "value" := by decide
  have h := key _ hb
  unfold routeOf
  simp only [h, ↓reduceIte]
  repeat' split
  all_goals exact nofun

/-- **A boolean attribute is applied through its property** (attr.runtime.boolean): on an element in the HTML
    namespace that is not a custom element, for an attribute whose value is not static and whose lowercased name
    is a boolean attribute name, the property (`aliases`) is assigned the value, whatever its type, after
    creation and after every update. When the property reflects a boolean content attribute, this attribute is
    present if and only if the value is truthy. (`autofocus` and `selected` have steps of their own: `autofocus`,
    `selected_shows`.) -/
theorem boolean_current (HL : Laws C) (ht : T.ns = .html) (hc : T.custom = false) {n : String} {v : AVal}
    (hv : isStatic v = false) (hb : n.toLower ∈ booleanNames) (hn : n.toLower ≠ "autofocus" ∧ n.toLower ≠ "selected")
    {p : String} (hp : p = (aliases.lookup n.toLower).getD n.toLower)
    (ha : Alone I T items (n, v) (propSlots I T p)) (h : Reach C I T items text (propSlots I T p) sc L) :
    ∃ w, attrValue C.toRCtx sc v = .ok w ∧ Reflects C I T p w L.dom ∧
      ∀ a, I.kind T.ns T.name p = .bool a → ((look L.dom.attrs (false, a)).isSome = true ↔ C.truthy w = true) := by
  subst hp
  obtain ⟨w, hw, hr⟩ := current HL (Q := Reflects C I T _) ha (boolean_route ht hc hv hb)
    (fun w d d' h1 => setProp_reflects (((boolean_apply C I ht hc hv hb hn w d).1).symm.trans h1))
    (reflects_local _) h
  refine ⟨w, hw, hr, fun a hk => ?_⟩
  simp only [Reflects, hk] at hr
  rw [hr]

/-- `required={''}` produces no attribute, while the text-only `required=""` produces one
    (attr.runtime.boolean, attr.runtime.static): for every boolean attribute that is not one of the exact names,
    written in lower case, on an element whose property reflects it. -/
theorem boolean_empty (HL : Laws C) (ht : T.ns = .html) (hc : T.custom = false) {n : String} {e : Js}
    (hb : n ∈ booleanNames) (hn : n ≠ "autofocus" ∧ n ≠ "muted" ∧ n ≠ "selected") (hl : n.toLower = n)
    (hk : I.kind T.ns T.name ((aliases.lookup n).getD n) = .bool n) (he : C.eval sc e = .ok (C.ofString "")) :
    (∀ L, create C I T [(n, .expr e)] text sc = .ok L → look L.dom.attrs (false, n) = none) ∧
      (∀ L, create C I T [(n, .text "")] text sc = .ok L → look L.dom.attrs (false, n) = some "") := by
  have key : ∀ b ∈ booleanNames, b ≠ "autofocus" ∧ b ≠ "muted" ∧ b ≠ "selected" →
      b ∉ exactNames ∧ b ≠ "value" ∧ b ≠ "defaultvalue" ∧ (aliases.lookup b).getD b ≠ "class" ∧
        (aliases.lookup b).getD b ≠ "style" ∧ (aliases.lookup b).getD b ≠ "value" := by decide
  obtain ⟨k1, k2, k3, k4, k5, k6⟩ := key n hb hn
  have hrn : runName T.ns n = (aliases.lookup n).getD n := by simp [runName, ht, hl]
  have hb' : n.toLower ∈ booleanNames := by rw [hl]; exact hb
  have hn' : n.toLower ≠ "autofocus" ∧ n.toLower ≠ "selected" := by rw [hl]; exact ⟨hn.1, hn.2.2⟩
  constructor
  · intro L h
    have hd := (boolean_apply C I ht hc (n := n) (v := .expr e) rfl hb' hn' (C.ofString "") {}).2.1
    obtain ⟨w, hw, -, h2⟩ := boolean_current (I := I) HL ht hc (n := n) (v := .expr e) rfl hb' hn' (by rw [hl])
      ⟨hd, [], [], rfl, by simp⟩ (.create h)
    have : w = C.ofString "" := by
      have h3 : C.eval sc e = .ok w := hw
      rw [he] at h3; exact (Except.ok.inj h3).symm
    have h2 := h2 n hk
    rw [this, HL.truthy_ofString] at h2
    cases hx : look L.dom.attrs (false, n) with
    | none => rfl
    | some s => rw [hx] at h2; simp at h2
  · intro L h
    have hr : route T (n, .text "") = .template := by
      refine (static_name_exact rfl hc (by rw [hrn]; exact ⟨k4, k5⟩)).mpr ?_
      simp only [exactNames, List.mem_cons, List.not_mem_nil, or_false, not_or] at k1
      rw [hrn, hl]
      simp [k1, k3, k6]
    have hk' : templateKey I T n = (false, n) := by simp [templateKey, ht, domName, hl]
    have hs := static_attr (C := C) (I := I) (pre := []) (post := []) (n := n) (v := .text "") rfl hr
      (by simp) (by intro j hj hd; rw [List.mem_singleton.mp hj, hr] at hd; cases hd) (.create h)
    rw [hk'] at hs; exact hs

/-! ## Updates (attr.runtime.update) -/

theorem steps_slot {s : Slot} : ∀ {is : List Item} {olds vs : List V} {d d' : Dom V},
    steps C I T sc is olds d = .ok (vs, d') →
    (∀ (j : Nat) (i : Item) (v : V), is[j]? = some i → vs[j]? = some v → kept C (route T i) olds[j]? v = false →
      s ∉ slots I T (route T i)) → Same s d d'
  | [], _, _, _, _, h, _ => by cases ok_eq h; exact .refl _ _
  | i :: is, olds, vs, d, d', h, hs => by
    obtain ⟨v, e, vs', -, h1, h2, rfl⟩ := steps_cons h
    have h3 : Same s d e := by
      rcases h1 with ⟨-, rfl⟩ | ⟨hu, h1⟩
      · exact .refl _ _
      · refine apply_frame h1 (hs 0 i v rfl rfl ?_)
        cases olds <;> exact hu
    refine h3.trans (steps_slot h2 fun j k w hk hw hu => hs (j + 1) k w hk hw ?_)
    cases olds <;> simpa using hu

theorem steps_val : ∀ {is : List Item} {olds vs : List V} {d d' : Dom V},
    steps C I T sc is olds d = .ok (vs, d') →
    ∀ (j : Nat) (i : Item) (v : V), is[j]? = some i → vs[j]? = some v → attrValue C.toRCtx sc i.2 = .ok v
  | [], _, _, _, _, _, j, i, v, h1, _ => by simp at h1
  | i :: is, olds, vs, d, d', h, j, i', v', h1, h2 => by
    obtain ⟨v, e, vs', hv, -, hr, rfl⟩ := steps_cons h
    cases j with
    | zero => cases h1; cases h2; exact hv
    | succ j => exact steps_val hr j i' v' (by simpa using h1) (by simpa using h2)

theorem steps_same : ∀ {is : List Item} {olds vs : List V} {d d' : Dom V},
    steps C I T sc is olds d = .ok (vs, d') →
    (∀ (j : Nat) (v : V), vs[j]? = some v → unchanged C olds[j]? v = true) → d' = d
  | [], _, _, _, _, h, _ => by cases ok_eq h; rfl
  | i :: is, olds, vs, d, d', h, hs => by
    obtain ⟨v, e, vs', -, h1, h2, rfl⟩ := steps_cons h
    have h3 : e = d := by
      rcases h1 with ⟨-, h1⟩ | ⟨hu, -⟩
      · exact h1
      · have := hs 0 v rfl
        have e : olds[0]? = olds.head? := by cases olds <;> rfl
        rw [e] at this; simp [kept, this] at hu
    subst h3
    refine steps_same h2 fun j w hw => ?_
    have := hs (j + 1) w hw
    cases olds <;> simpa using this

/-- **Unchanged values are not applied again** (attr.runtime.update): an update of an element in any state
    (whatever the user or a script did to it since) leaves the element as it is when each evaluated value is
    SameValue to the previous evaluated value of the attribute. -/
theorem update_unchanged {L' : Live V} (h : update C I T items sc L = .ok L')
    (hs : ∀ (j : Nat) (v : V), L'.vals[j]? = some v → ∃ o, L.vals[j]? = some o ∧ C.sameValue o v = true) :
    L'.dom = L.dom :=
  steps_same (update_eq h) fun j v hv => by
    obtain ⟨o, ho, hs⟩ := hs j v hv
    rw [ho]; exact hs

/-- **Only the attributes whose value changed are applied** (attr.runtime.update): a content attribute or a
    property that differs after an update is one that an attribute with a changed value can set. So an attribute
    whose value is SameValue to the previous one is not re-applied because another attribute changed. -/
theorem update_changed_only {L' : Live V} (h : update C I T items sc L = .ok L') {s : Slot}
    (hs : ¬ Same s L.dom L'.dom) :
    ∃ (j : Nat) (i : Item) (v : V), (dyn T items)[j]? = some i ∧ L'.vals[j]? = some v ∧
      (∀ o, L.vals[j]? = some o → C.sameValue o v = false) ∧ s ∈ slots I T (route T i) := by
  refine Classical.byContradiction fun hc => hs (steps_slot (update_eq h) fun j i v h1 h2 h3 h4 => hc ?_)
  refine ⟨j, i, v, h1, h2, fun o ho => ?_, h4⟩
  rw [ho] at h3; simp only [kept, Bool.or_eq_false_iff] at h3; exact h3.1

/-- The function of the `render` effect of an attribute value (sec-attribute-runtime-client): it evaluates the
    value, with the reads of its expressions (`site`). -/
def valueRd (C : RCtx V) (site : Js → Rd V (R V V)) : AVal → Rd V (R V V)
  | .bool => .pure (.ok C.true_)
  | .text s => .pure (.ok (C.ofString s))
  | .expr e => site e
  | .concat ps => Pkg02Markup08.rdBind (Pkg02Markup08.runRd C.text site ps) fun r => .pure (r.map C.ofString)

theorem valueRd_eval (C : RCtx V) (site : Js → Rd V (R V V)) (sc : Scope V)
    (o : SvelteReactivity.Sig → V) (v : AVal) :
    (valueRd C site v).eval o = attrValue (withEval C fun _ e => (site e).eval o) sc v := by
  cases v with
  | bool => rfl
  | text s => rfl
  | expr e => rfl
  | concat ps =>
    simp only [valueRd, Pkg02Markup08.rdBind_eval, Pkg02Markup08.runRd_eval C site sc o ps, attrValue]
    cases textRun (withEval C fun _ e => (site e).eval o) sc ps <;> rfl

/-- **After a flush the value of an attribute is that of the current state** (attr.runtime.update): let effect
    `x` be the `render` effect of the attribute value `v`. When a flush of a reachable state of the reactivity
    machine ends normally, whatever was written before it, the value that the last run of `x` computed is
    EvaluateAttributeValue with the current values of the signals. So a change of the state that changes the value
    makes the effect run in this flush; `plain_current`, `boolean_current` and the other theorems say what the
    element shows for the value of the run. -/
theorem value_effect [Inhabited V] [DecidableEq V] {G : SvelteReactivity.Graph V} (hg : G.Acyclic) (hrm : G.Std)
    (C : RCtx V) (site : Js → Rd V (R V V)) (sc : Scope V) (v : AVal) {st st' : SvelteReactivity.St V}
    (hr : SvelteReactivity.Reachable G st) (n : Nat) (hf : SvelteReactivity.flush G n st = .ok st') {x : Nat}
    (hx : x < G.nEff) (he : G.eff x = (valueRd C site v).toEff) (hs : served st' x = true) :
    (valueRd C site v).eval (SvelteReactivity.oracle (st'.effDeps x)) =
      attrValue (withEval C fun _ e => (site e).eval (SvelteReactivity.trueVal G st'.src)) sc v := by
  rw [effect_output_current hg hrm hr n hf hx he hs, valueRd_eval]

end SvelteRender.Pkg02Markup09
