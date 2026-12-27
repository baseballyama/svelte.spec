/-
  Annex D.6 (SvelteRender), work package 02-markup-11: the requirements of sec-class-attribute and
  sec-style-attribute on the client, for all JavaScript operations (`Vals`, `Laws`), every namespace and every
  state that an element reaches by its creation or hydration and any number of updates (`Reach`).

  `HasValue C sc items n w` says that `w` is the value of the attribute `n` of the start tag in the scope `sc`:
  EvaluateAttributeValue of the attribute, or, with a spread attribute, the last value of the name in the merged
  object. `Converted` says that the class value is converted with ToClassValue. The elements have no `class:` and
  `style:` directives and no scoping class (`Pkg14ElementDirectives03`, `Pkg14ElementDirectives04`).
-/
import SvelteRender.Pkg02Markup11Clsx

namespace SvelteRender.Pkg02Markup11

open SvelteCore
open SvelteRender.Lower (avalOf)
open SvelteRender.BindEventsExt.Markup (lastOf)
open SvelteRender.Pkg14ElementDirectives03 (ClassEl writeOf written writes setClass toClass)
open SvelteRender.Pkg14ElementDirectives04 (Css StyleEl setStyle rewrite declarations baseDecls blockOf)

variable {V : Type} {C : Vals V} {css : Css} {ns : Ns} {items : List AttrItem} {sc : Scope V} {el : El}

/-! ## The invariant -/

/-- The attributes of an element are those of its start tag in the scope `sc`, and the runtime remembers them,
    except for the attributes of the template. -/
structure Now (C : Vals V) (css : Css) (items : List AttrItem) (sc : Scope V) (el : El) : Prop where
  cls : ∃ c, classOf C sc items = .ok c ∧ el.cls.attr = c ∧ (inTemplate "class" items = true ∨ el.cls.cache = some c)
  sty : ∃ s, styleOf C sc items = .ok s ∧ el.sty.attr = rewrite css s [] ∧
    (inTemplate "style" items = true ∨ el.sty.cache = some (s, []))

/-- The class String of an attribute of the template does not depend on the scope. -/
theorem class_template (h : inTemplate "class" items = true) (sc sc' : Scope V) :
    classOf C sc items = classOf C sc' items := by
  unfold inTemplate at h
  simp only [Bool.and_eq_true, Bool.not_eq_true'] at h
  unfold classOf
  rw [h.1]
  cases ha : attrNamed "class" items with
  | none => rfl
  | some a =>
    have h2 := h.2
    simp only [ha, isStatic] at h2
    simp only [Bool.false_eq_true, ite_false, classAttr]
    cases hv : avalOf a <;> rw [hv] at h2 <;> first | rfl | cases h2

/-- The style String of an attribute of the template does not depend on the scope. -/
theorem style_template (h : inTemplate "style" items = true) (sc sc' : Scope V) :
    styleOf C sc items = styleOf C sc' items := by
  unfold inTemplate at h
  simp only [Bool.and_eq_true, Bool.not_eq_true'] at h
  unfold styleOf
  rw [h.1]
  cases ha : attrNamed "style" items with
  | none => rfl
  | some a =>
    have h2 := h.2
    simp only [ha, isStatic] at h2
    simp only [Bool.false_eq_true, ite_false, styleAttr]
    cases hv : avalOf a <;> rw [hv] at h2 <;> first | rfl | cases h2

theorem writeClass_attr (el : ClassEl) (c : Option String) (h : ∀ c', el.cache = some c' → el.attr = c') :
    (writeClass el c).attr = c ∧ (writeClass el c).cache = some c := by
  unfold writeClass
  split
  · rename_i hc; exact ⟨h c hc, hc⟩
  · cases c with
    | none => exact ⟨rfl, rfl⟩
    | some s => exact ⟨writes el.ns el.attr s, rfl⟩

theorem setStyle_attr (st : StyleEl) (s : Option String)
    (h : ∀ b ds, st.cache = some (b, ds) → ds = [] ∧ st.attr = rewrite css b []) :
    (setStyle css st s []).attr = rewrite css s [] ∧ (setStyle css st s []).cache = some (s, []) := by
  unfold setStyle
  cases hc : st.cache with
  | none => exact ⟨rfl, rfl⟩
  | some p =>
    obtain ⟨b, ds⟩ := p
    obtain ⟨rfl, ha⟩ := h b ds hc
    dsimp only
    split
    · rename_i hb
      subst hb
      refine ⟨?_, rfl⟩
      simp only [List.filter_nil, List.append_nil, List.foldl_nil]
      rw [← ha]
      cases st.attr <;> simp
    · exact ⟨rfl, rfl⟩

/-- **Every run brings the element to the values of its start tag** in the scope of the run. -/
theorem reach_now (h : Reach C css ns items sc el) : Now C css items sc el := by
  induction h with
  | create h =>
    obtain ⟨c, h1, h⟩ := bind_ok h
    obtain ⟨s, h2, h⟩ := bind_ok h
    cases h
    refine ⟨⟨c, h1, ?_⟩, ⟨s, h2, ?_⟩⟩
    · dsimp only
      split
      · rename_i ht; exact ⟨rfl, .inl ht⟩
      · have := writeClass_attr (classFrom ns none) c (fun _ h => by cases h)
        exact ⟨this.1, .inr this.2⟩
    · dsimp only
      split
      · rename_i ht; exact ⟨rfl, .inl ht⟩
      · have := setStyle_attr (css := css) {} s (fun _ _ h => by cases h)
        exact ⟨this.1, .inr this.2⟩
  | @hydrate _ a b _ ha hb h =>
    obtain ⟨c, h1, h⟩ := bind_ok h
    obtain ⟨s, h2, h⟩ := bind_ok h
    cases h
    refine ⟨⟨c, h1, ?_⟩, ⟨s, h2, ?_⟩⟩
    · dsimp only
      split
      · rename_i ht
        have := ha ht
        rw [h1] at this; cases this
        exact ⟨rfl, .inl ht⟩
      · split
        · rename_i hc; exact ⟨hc, .inr rfl⟩
        · have := writeClass_attr (classFrom ns a) c (fun _ h => by cases h)
          exact ⟨this.1, .inr this.2⟩
    · dsimp only
      split
      · rename_i ht
        have := hb ht
        rw [h2] at this; cases this
        exact ⟨rfl, .inl ht⟩
      · split
        · rename_i hc; subst hc; exact ⟨rfl, .inr rfl⟩
        · have := setStyle_attr (css := css) (styleFrom css b) s (fun _ _ h => by cases h)
          exact ⟨this.1, .inr this.2⟩
  | @update sc sc' el el' _ h ih =>
    obtain ⟨c, h1, h⟩ := bind_ok h
    obtain ⟨s, h2, h⟩ := bind_ok h
    cases h
    obtain ⟨⟨c0, i1, i2, i3⟩, ⟨s0, j1, j2, j3⟩⟩ := ih
    refine ⟨⟨c, h1, ?_⟩, ⟨s, h2, ?_⟩⟩
    · dsimp only
      split
      · rename_i ht
        rw [class_template ht sc sc', h1] at i1; cases i1
        exact ⟨i2, .inl ht⟩
      · rename_i ht
        have hc := i3.resolve_left ht
        have := writeClass_attr el.cls c (fun c' h => by rw [hc] at h; cases h; exact i2)
        exact ⟨this.1, .inr this.2⟩
    · dsimp only
      split
      · rename_i ht
        rw [style_template ht sc sc', h2] at j1; cases j1
        exact ⟨j2, .inl ht⟩
      · rename_i ht
        have hc := j3.resolve_left ht
        have := setStyle_attr (css := css) el.sty s (fun b ds h => by rw [hc] at h; cases h; exact ⟨rfl, j2⟩)
        exact ⟨this.1, .inr this.2⟩

/-- One write is a run of `setClass` (`Pkg14ElementDirectives03`) without directives and without a scoping class,
    for a class String that is not empty. -/
theorem writeClass_setClass (el : ClassEl) (hp : el.prev = []) {c : Option String} (hc : c ≠ some "") :
    writeClass el c = setClass el c none [] := by
  unfold writeClass setClass
  have ht : toClass c none [] = c := by
    unfold toClass
    cases c with
    | none => rfl
    | some s =>
      have hs : s ≠ "" := fun h => hc (by rw [h])
      have : s.toList ≠ [] := fun h => hs (by simpa using h)
      simp [Pkg14ElementDirectives03.withHash, this]
  split
  · obtain ⟨n, a, k, p⟩ := el; cases hp; rfl
  · rw [ht, hp.symm]
    cases c <;> rfl

/-! ## The value of an attribute -/

/-- `w` is the value of the attribute `n` of the start tag in the scope `sc` (sec-evaluateattributevalue,
    sec-applyspreadattributes steps 1 to 3). An attribute without a value has none, but true next to a spread
    attribute. -/
def HasValue (C : Vals V) (sc : Scope V) (items : List AttrItem) (n : String) (w : V) : Prop :=
  if items.any isSpread then ∃ ps, merged C sc items = .ok ps ∧ lastOf ps n = some w
  else ∃ a, attrNamed n items = some a ∧ avalOf a ≠ .bool ∧ attrValue C.toRCtx sc (avalOf a) = .ok w

/-- Whether the class value is converted with ToClassValue (sec-toclassattribute): always with a spread attribute,
    and otherwise by `converts`. -/
def Converted (C : Vals V) (items : List AttrItem) : Bool :=
  items.any isSpread || (match attrNamed "class" items with
    | some a => converts C a
    | none => false)

theorem classString_text (HL : Laws C) (conv : Bool) (s : String) : classString C conv (C.ofString s) = .ok s := by
  unfold classString
  rw [HL.shape_ofString]
  exact HL.str_string _ _ (HL.string_ofString s)

/-- **The class attribute is ToClassAttribute of the value** (sec-toclassattribute), in every reached state. -/
theorem class_of_value (HL : Laws C) (h : Reach C css ns items sc el) {w : V} (hv : HasValue C sc items "class" w) :
    ∃ s, classString C (Converted C items) w = .ok s ∧ el.cls.attr = attrOf s := by
  obtain ⟨c, h1, h2, -⟩ := (reach_now h).cls
  rw [h2]
  unfold classOf at h1
  unfold HasValue at hv
  unfold Converted
  split at h1
  · rename_i hs
    rw [ite_eq_left hs] at hv
    obtain ⟨ps, h3, h4⟩ := hv
    obtain ⟨ps', h3', h1⟩ := bind_ok h1
    rw [h3] at h3'; cases h3'
    rw [h4] at h1
    obtain ⟨s, h5, h1⟩ := bind_ok h1
    cases h1
    rw [hs]; exact ⟨s, h5, rfl⟩
  · rename_i hs
    rw [ite_eq_right hs] at hv
    obtain ⟨a, h3, h4, h5⟩ := hv
    rw [h3] at h1 ⊢
    have hs' : items.any isSpread = false := by simpa using hs
    simp only [hs', Bool.false_or]
    dsimp only [classAttr] at h1
    cases ha : avalOf a with
    | bool => exact absurd ha h4
    | text s =>
      rw [ha] at h1 h5
      cases h1; cases h5
      exact ⟨s, classString_text HL _ s, rfl⟩
    | expr e =>
      rw [ha] at h1 h5
      obtain ⟨w', hw, h1⟩ := bind_ok h1
      rw [h5] at hw; cases hw
      obtain ⟨s, h6, h1⟩ := bind_ok h1
      cases h1; exact ⟨s, h6, rfl⟩
    | concat ps =>
      rw [ha] at h1 h5
      obtain ⟨w', hw, h1⟩ := bind_ok h1
      rw [h5] at hw; cases hw
      obtain ⟨s, h6, h1⟩ := bind_ok h1
      cases h1; exact ⟨s, h6, rfl⟩

/-! ## The class attribute -/

theorem attrOf_ne {s : String} (h : s ≠ "") : attrOf s = some s := ite_eq_right h

/-- **attr.class.string**: a class value that is a String, from a static text, an expression, several chunks or a
    spread property, is the class attribute of the element, unchanged. (The empty String is no attribute,
    attr.class.nullish.) -/
theorem class_string (HL : Laws C) (h : Reach C css ns items sc el) {w : V} (hv : HasValue C sc items "class" w)
    {s : String} (hs : C.string? w = some s) (hne : s ≠ "") : el.cls.attr = some s := by
  obtain ⟨t, h1, h2⟩ := class_of_value HL h hv
  unfold classString at h1
  rw [HL.shape_string w s hs] at h1
  have h1 : C.str w = .ok t := h1
  rw [HL.str_string w s hs] at h1; cases h1
  rw [h2, attrOf_ne hne]

/-- **attr.class.string, the written forms**: a static text gives itself, and several chunks give the
    concatenation of the texts and the Strings of the expressions. -/
theorem class_string_forms (HL : Laws C) (h : Reach C css ns items sc el) (hs : items.any isSpread = false)
    {a : AttrValue} (ha : attrNamed "class" items = some a) :
    (∀ s, avalOf a = .text s → s ≠ "" → el.cls.attr = some s) ∧
    (∀ ps s, avalOf a = .concat ps → textRun C.toRCtx sc ps = .ok s → s ≠ "" → el.cls.attr = some s) := by
  have key : ∀ s, avalOf a ≠ .bool → attrValue C.toRCtx sc (avalOf a) = .ok (C.ofString s) → s ≠ "" →
      el.cls.attr = some s := fun s h1 h2 h3 =>
    class_string HL h (w := C.ofString s) (by unfold HasValue; rw [hs]; exact ⟨a, ha, h1, h2⟩)
      (HL.string_ofString s) h3
  constructor
  · intro s h1 h2
    exact key s (by rw [h1]; intro h; cases h) (by rw [h1]; rfl) h2
  · intro ps s h1 h2 h3
    refine key s (by rw [h1]; intro h; cases h) ?_ h3
    rw [h1]
    simp only [attrValue, h2]; rfl

theorem merged_append : ∀ {pre post : List AttrItem} {ps : List (String × V)}, merged C sc (pre ++ post) = .ok ps →
    ∃ qs rs, merged C sc post = .ok rs ∧ ps = qs ++ rs
  | [], _, ps, h => ⟨[], ps, h, rfl⟩
  | i :: pre, post, ps, h => by
    have key : ∀ {l : List (String × V)} {rest : List (String × V)}, merged C sc (pre ++ post) = .ok rest →
        ps = l ++ rest → ∃ qs rs, merged C sc post = .ok rs ∧ ps = qs ++ rs := by
      intro l rest h1 h2
      obtain ⟨qs, rs, h3, h4⟩ := merged_append h1
      exact ⟨l ++ qs, rs, h3, by rw [h2, h4, List.append_assoc]⟩
    rw [List.cons_append] at h
    unfold merged at h
    split at h
    · cases ‹_ :: _ = []›
    · rename_i a is he
      cases he
      obtain ⟨v, -, h⟩ := bind_ok h
      obtain ⟨rest, h1, h⟩ := bind_ok h
      cases h
      exact key (l := [(a.name, v)]) h1 rfl
    · rename_i e sp is he
      cases he
      obtain ⟨v, -, h⟩ := bind_ok h
      obtain ⟨os, -, h⟩ := bind_ok h
      obtain ⟨rest, h1, h⟩ := bind_ok h
      cases h
      exact key h1 rfl
    · rename_i i' is _ _ he
      cases he
      exact key (l := []) h rfl

/-- **An attribute without a value has the value true in the merged object** (sec-applyspreadattributes step 2.b,
    attr.spread.merge), when no later attribute or spread property has its name. -/
theorem merged_bare {pre post : List AttrItem} {a : Attribute} (ha : avalOf a.value = .bool)
    {ps : List (String × V)} (h : merged C sc (pre ++ .attribute a :: post) = .ok ps)
    (hp : ∀ qs, merged C sc post = .ok qs → ∀ p ∈ qs, p.1 ≠ a.name) : lastOf ps a.name = some C.true_ := by
  obtain ⟨qs, rs, h1, rfl⟩ := merged_append h
  unfold merged at h1
  rw [ha] at h1
  obtain ⟨v, h2, h1⟩ := bind_ok h1
  cases h2
  obtain ⟨rest, h3, h1⟩ := bind_ok h1
  cases h1
  have hl : ∀ (l : List (String × V)) (r : Option V), (∀ p ∈ l, p.1 ≠ a.name) →
      l.foldl (fun r p => if p.1 == a.name then some p.2 else r) r = r := by
    intro l
    induction l with
    | nil => intro r _; rfl
    | cons p l ih =>
      intro r h
      rw [List.foldl_cons, ite_eq_right (by simpa using h p (by simp)), ih r fun q hq => h q (by simp [hq])]
  unfold lastOf
  rw [List.foldl_append, List.foldl_cons, ite_eq_left (by simp)]
  exact hl rest _ (hp rest h3)

/-- **attr.class.static-empty, on the client**: `class=""` gives no class attribute, and `class` without a value an
    empty one, whatever the scope and the updates are. With a spread attribute the last `class` of the merged object
    counts: `class=""` gives none too, and an attribute without a value, whose value is true (`merged_bare`), the class
    `true`. -/
theorem class_static_empty (HL : Laws C) (h : Reach C css ns items sc el) :
    (items.any isSpread = false → ∀ a, attrNamed "class" items = some a →
      (avalOf a = .text "" → el.cls.attr = none) ∧ (avalOf a = .bool → el.cls.attr = some "")) ∧
    (items.any isSpread = true → ∀ ps, merged C sc items = .ok ps →
      (lastOf ps "class" = some (C.ofString "") → el.cls.attr = none) ∧
      (lastOf ps "class" = some C.true_ → el.cls.attr = some "true")) := by
  obtain ⟨c, h1, h2, -⟩ := (reach_now h).cls
  constructor
  · intro hs a ha
    unfold classOf at h1
    rw [hs, ha] at h1
    simp only [Bool.false_eq_true, ite_false, classAttr] at h1
    refine ⟨fun hv => ?_, fun hv => ?_⟩ <;> rw [hv] at h1 <;> cases h1 <;> exact h2
  · intro hs ps hp
    refine ⟨fun hl => ?_, fun hl => ?_⟩
    · obtain ⟨s, h3, h4⟩ := class_of_value HL h (w := C.ofString "") (by
        unfold HasValue; rw [hs]; exact ⟨ps, hp, hl⟩)
      rw [classString_text HL] at h3; cases h3
      rw [h4]; rfl
    · obtain ⟨s, h3, h4⟩ := class_of_value HL h (w := C.true_) (by
        unfold HasValue; rw [hs]; exact ⟨ps, hp, hl⟩)
      unfold classString at h3
      rw [HL.shape_true] at h3
      have h3 : C.str C.true_ = .ok s := h3
      rw [HL.str_true] at h3; cases h3
      rw [h4]; rfl

/-- **attr.class.nullish**: an element that was created, hydrated from any server output, or updated from any state
    has no class attribute when its class String is null: the value is undefined or null, its String (after
    ToClassValue) is empty, or there is no `class`. -/
theorem class_nullish (HL : Laws C) (h : Reach C css ns items sc el) :
    (∀ w, HasValue C sc items "class" w → C.nullish w = true → el.cls.attr = none) ∧
    (∀ w, HasValue C sc items "class" w → classString C (Converted C items) w = .ok "" → el.cls.attr = none) ∧
    (classOf C sc items = .ok none → el.cls.attr = none) := by
  have h2 : ∀ w, HasValue C sc items "class" w → classString C (Converted C items) w = .ok "" →
      el.cls.attr = none := by
    intro w hv hs
    obtain ⟨s, h1, h2⟩ := class_of_value HL h hv
    rw [hs] at h1; cases h1; exact h2
  refine ⟨fun w hv hn => ?_, h2, fun h0 => ?_⟩
  · obtain ⟨s, h3, h4⟩ := class_of_value HL h hv
    unfold classString at h3
    obtain ⟨sh, h5, h3⟩ := bind_ok h3
    cases (HL.nullish_shape w sh h5).mp hn
    cases h3; exact h4
  · obtain ⟨c, h1, h2, -⟩ := (reach_now h).cls
    rw [h0] at h1; cases h1; exact h2

/-- **attr.class.nullish, on update**: an element that has a class attribute loses it in the run in which the value
    becomes undefined or null, or a value with an empty class String. -/
theorem class_removed (HL : Laws C) (h : Reach C css ns items sc el) {t : String} (_ : el.cls.attr = some t)
    {sc' : Scope V} {el' : El} (hu : update C css sc' items el = .ok el') {w : V}
    (hv : HasValue C sc' items "class" w)
    (hn : C.nullish w = true ∨ classString C (Converted C items) w = .ok "") : el'.cls.attr = none :=
  hn.elim ((class_nullish HL (.update h hu)).1 w hv) ((class_nullish HL (.update h hu)).2.1 w hv)

theorem classString_clsx {w : V} {s : String} (h : classString C true w = .ok s)
    (hw : (∃ xs, C.shape w = .ok (.arr xs)) ∨ ∃ es, C.shape w = .ok (.obj es)) : Clsx C w s := by
  unfold classString at h
  obtain ⟨sh, h1, h⟩ := bind_ok h
  rcases hw with ⟨xs, hw⟩ | ⟨es, hw⟩ <;> (rw [h1] at hw; cases hw; exact clsx_sound _ _ _ h)

/-- **Which object values are converted** (sec-toclassattribute): an array or another object is converted with
    ToClassValue in every form of the attribute but one, the quoted single expression without a spread attribute
    (`hq`, attr.class.quoted-expression). `hd` says that a literal, a template literal or a binary expression does not
    evaluate to this value; it holds in ECMA-262 for all of them except a regular expression literal, whose object
    sec-toclassattribute does not convert. -/
theorem converted_object (HL : Laws C) {w : V} (hv : HasValue C sc items "class" w)
    (hw : (∃ xs, C.shape w = .ok (.arr xs)) ∨ ∃ es, C.shape w = .ok (.obj es))
    (hq : items.any isSpread = false → ∀ q e sp, attrNamed "class" items ≠ some (.chunks q [.expression e sp]))
    (hd : ∀ e, C.direct e = true → C.eval sc e ≠ .ok w) : Converted C items = true := by
  unfold Converted
  unfold HasValue at hv
  cases hs : items.any isSpread with
  | true => rfl
  | false =>
    rw [ite_eq_right (by simp [hs])] at hv
    obtain ⟨a, h3, h4, h5⟩ := hv
    have hq := hq hs
    rw [h3] at hq ⊢
    have hstr : ∀ s, w ≠ C.ofString s := by
      intro s h
      subst h
      rcases hw with ⟨xs, hw⟩ | ⟨es, hw⟩ <;> (rw [HL.shape_ofString] at hw; cases hw)
    cases ha : avalOf a with
    | bool => exact absurd ha h4
    | text s => rw [ha] at h5; cases h5; exact absurd rfl (hstr s)
    | concat ps =>
      rw [ha] at h5
      obtain ⟨t, -, h5⟩ := bind_ok h5
      cases h5; exact absurd rfl (hstr t)
    | expr e =>
      rw [ha] at h5
      cases a with
      | boolean => cases ha
      | expression e' b sp =>
        cases ha
        simp only [Bool.false_or, converts]
        cases hx : C.direct e with
        | false => rfl
        | true => exact absurd h5 (hd e hx)
      | chunks q cs =>
        rcases cs with _ | ⟨c1, _ | ⟨c2, cs⟩⟩
        · cases ha
        · cases c1 with
          | text r d sp => cases ha
          | expression e' sp => exact absurd rfl (hq q e' sp)
        · cases c1 <;> cases ha

/-- **attr.class.object**: the class of an object value (no array and no function) consists of the keys whose values
    are truthy, in property order, separated by single spaces, where the empty keys before the first other key are left
    out (Clsx step 3.b.i); there is no attribute if that String is empty. -/
theorem class_object (HL : Laws C) (h : Reach C css ns items sc el) {w : V} (hv : HasValue C sc items "class" w)
    (hc : Converted C items = true) {es : List (String × V)} (hs : C.shape w = .ok (.obj es)) :
    el.cls.attr = attrOf (" ".intercalate (((es.filter fun e => C.truthy e.2).map (·.1)).dropWhile (· == ""))) := by
  obtain ⟨s, h1, h2⟩ := class_of_value HL h hv
  rw [hc] at h1
  rw [h2, (clsx_obj hs s).mp (classString_clsx h1 (.inr ⟨es, hs⟩)), (keysText_eq _).1]
  rfl

/-- **attr.class.array**: the class of an array value is the parts of its elements separated by single spaces, where
    `Parts` skips a falsy element and gives for a truthy one the String of its own conversion: `clsx_text` for a
    String or a Number, `clsx_arr` for an array, by recursion, and `clsx_obj` for an object. There is one such
    list of parts, and it does not depend on the bound of the computation (`clsx_complete`, `clsx_unique`). -/
theorem class_array (HL : Laws C) (h : Reach C css ns items sc el) {w : V} (hv : HasValue C sc items "class" w)
    (hc : Converted C items = true) {xs : List V} (hs : C.shape w = .ok (.arr xs)) :
    ∃ ps, Parts C xs ps ∧ (∀ qs, Parts C xs qs → joined qs = joined ps) ∧
      el.cls.attr = attrOf (" ".intercalate ps) := by
  obtain ⟨s, h1, h2⟩ := class_of_value HL h hv
  rw [hc] at h1
  obtain ⟨ps, h3, rfl⟩ := (clsx_arr hs s).mp (classString_clsx h1 (.inl ⟨xs, hs⟩))
  exact ⟨ps, h3, fun qs hq => clsx_unique (.arr hs hq) (.arr hs h3), h2⟩

/-- **attr.class.quoted-expression**: a quoted value that is a single expression, on an element without a spread
    attribute, is not converted with Clsx: the class is `'' + v` for every value that is not undefined or null, so
    also for an array or an object. -/
theorem class_quoted (HL : Laws C) (h : Reach C css ns items sc el) (hs : items.any isSpread = false)
    {q : Quote} {e : Js} {sp : Span} (ha : attrNamed "class" items = some (.chunks q [.expression e sp])) :
    ∃ w, C.eval sc e = .ok w ∧ (C.nullish w = true → el.cls.attr = none) ∧
      (C.nullish w = false → ∃ s, C.str w = .ok s ∧ el.cls.attr = attrOf s) := by
  obtain ⟨c, h1, -⟩ := (reach_now h).cls
  unfold classOf at h1
  rw [hs, ha] at h1
  obtain ⟨w, h2, h1⟩ := bind_ok h1
  have hv : HasValue C sc items "class" w := by
    unfold HasValue; rw [hs]; exact ⟨_, ha, (fun h => by cases h), h2⟩
  refine ⟨w, h2, (class_nullish HL h).1 w hv, fun hn => ?_⟩
  obtain ⟨s, h3, h4⟩ := class_of_value HL h hv
  have hc : Converted C items = false := by unfold Converted; rw [hs, ha]; rfl
  rw [hc] at h3
  refine ⟨s, ?_, h4⟩
  unfold classString at h3
  obtain ⟨sh, h5, h3⟩ := bind_ok h3
  have hx := HL.nullish_shape w sh h5
  cases sh with
  | nullish => rw [hx.mpr rfl] at hn; cases hn
  | _ => exact h3

/-- **attr.class.falsy-primitive**: a primitive value that is not undefined or null, such as `false` or `0`, gives the
    class ToString of it, whether the value is converted with ToClassValue or not. -/
theorem class_primitive (HL : Laws C) (h : Reach C css ns items sc el) {w : V} (hv : HasValue C sc items "class" w)
    (hs : C.shape w = .ok .prim ∨ C.shape w = .ok .text) :
    ∃ s, C.str w = .ok s ∧ el.cls.attr = attrOf s := by
  obtain ⟨s, h1, h2⟩ := class_of_value HL h hv
  refine ⟨s, ?_, h2⟩
  unfold classString at h1
  rcases hs with hs | hs <;> (rw [hs] at h1; exact h1)

/-- **attr.class.update**: a run of the effect in a new scope, from any reached state, recomputes the class attribute
    from the new value; it is the attribute that an element created in this scope has. -/
theorem class_update (HL : Laws C) (h : Reach C css ns items sc el) {sc' : Scope V} {el' : El}
    (hu : update C css sc' items el = .ok el') :
    (∀ w, HasValue C sc' items "class" w →
      ∃ s, classString C (Converted C items) w = .ok s ∧ el'.cls.attr = attrOf s) ∧
    ∀ ns' new, create C css ns' sc' items = .ok new → el'.cls.attr = new.cls.attr := by
  refine ⟨fun w hv => class_of_value HL (.update h hu) hv, fun ns' new hn => ?_⟩
  obtain ⟨c, h1, h2, -⟩ := (reach_now (.update h hu)).cls
  obtain ⟨c', h3, h4, -⟩ := (reach_now (.create hn : Reach C css ns' items sc' new)).cls
  rw [h1] at h3; cases h3
  rw [h2, h4]

theorem writeClass_ns (el : ClassEl) (c : Option String) : (writeClass el c).ns = el.ns := by
  unfold writeClass; split <;> rfl

/-- An element stays in its namespace. -/
theorem reach_ns (h : Reach C css ns items sc el) : el.cls.ns = ns := by
  induction h with
  | create h =>
    obtain ⟨c, -, h⟩ := bind_ok h
    obtain ⟨s, -, h⟩ := bind_ok h
    cases h
    dsimp only
    split
    · rfl
    · exact writeClass_ns _ _
  | hydrate _ _ h =>
    obtain ⟨c, -, h⟩ := bind_ok h
    obtain ⟨s, -, h⟩ := bind_ok h
    cases h
    dsimp only
    split
    · rfl
    · split
      · rfl
      · exact writeClass_ns _ _
  | update _ h ih =>
    obtain ⟨c, -, h⟩ := bind_ok h
    obtain ⟨s, -, h⟩ := bind_ok h
    cases h
    dsimp only
    split
    · exact ih
    · exact (writeClass_ns _ _).trans ih

/-- **attr.class.svg**: the runtime writes the class of an SVG or MathML element with setAttribute (`writeOf`), and in
    every reached state its class content attribute is the class String of the start tag, the same as that of an
    HTML element with this start tag. An assignment to `className` would leave the attribute of an SVG element as it
    was (`written`), so with it the second part would not hold. -/
theorem class_svg (hn : ns ≠ .html) (h : Reach C css ns items sc el) :
    writeOf el.cls.ns = .attribute ∧ (∃ c, classOf C sc items = .ok c ∧ el.cls.attr = c) ∧
    (∀ el0, Reach C css .html items sc el0 → el.cls.attr = el0.cls.attr) ∧
    ∀ a s, written .svg .className a s = a := by
  obtain ⟨c, h1, h2, -⟩ := (reach_now h).cls
  refine ⟨?_, ⟨c, h1, h2⟩, fun el0 h0 => ?_, fun _ _ => rfl⟩
  · rw [reach_ns h]; cases ns <;> first | rfl | exact absurd rfl hn
  · obtain ⟨c', h3, h4, -⟩ := (reach_now h0).cls
    rw [h1] at h3; cases h3
    rw [h2, h4]

/-! ## The style attribute -/

theorem declarations_nil (b : Option String) : declarations css b [] = baseDecls css b := by
  unfold declarations Pkg14ElementDirectives04.dirDecls
  simp

/-- The inline style is that of the style String. -/
theorem style_of (h : Reach C css ns items sc el) : ∃ s, styleOf C sc items = .ok s ∧
    el.sty.attr = s.map fun t => blockOf css (baseDecls css (some t)) := by
  obtain ⟨s, h1, h2, -⟩ := (reach_now h).sty
  refine ⟨s, h1, ?_⟩
  rw [h2]
  unfold rewrite
  rw [declarations_nil]
  cases s with
  | none => rfl
  | some t => simp

theorem ofString_nullish (HL : Laws C) (s : String) : C.nullish (C.ofString s) = false := by
  have := HL.nullish_shape _ _ (HL.shape_ofString s)
  cases h : C.nullish (C.ofString s) with
  | false => rfl
  | true => cases this.mp h

/-- The style String of a start tag is that of the value of its `style` attribute. -/
theorem styleOf_value (HL : Laws C) {w : V} (hv : HasValue C sc items "style" w) :
    styleOf C sc items = styleBaseV C.toRCtx w := by
  have htext : ∀ t, styleBaseV C.toRCtx (C.ofString t) = .ok (some t) := by
    intro t
    unfold styleBaseV
    rw [ofString_nullish HL t, HL.text_string _ _ (HL.string_ofString t)]
    rfl
  unfold styleOf
  unfold HasValue at hv
  split
  · rename_i hs
    rw [ite_eq_left hs] at hv
    obtain ⟨ps, h3, h4⟩ := hv
    rw [h3]
    show mergedStyle C (lastOf ps "style") = _
    rw [h4]; rfl
  · rename_i hs
    rw [ite_eq_right hs] at hv
    obtain ⟨a, h3, h4, h5⟩ := hv
    rw [h3]
    dsimp only [styleAttr]
    cases ha : avalOf a with
    | bool => exact absurd ha h4
    | text t => rw [ha] at h5; cases h5; exact (htext t).symm
    | expr e =>
      rw [ha] at h5
      show (C.eval sc e >>= _) = _
      rw [show C.eval sc e = .ok w from h5]; rfl
    | concat ps =>
      rw [ha] at h5
      obtain ⟨t, h6, h5⟩ := bind_ok h5
      cases h5
      show (textRun C.toRCtx sc ps >>= _) = _
      rw [h6, htext t]; rfl

/-- The inline style is that of the String of the value. -/
theorem style_value (HL : Laws C) (h : Reach C css ns items sc el) {w : V} (hv : HasValue C sc items "style" w) :
    ∃ s, styleBaseV C.toRCtx w = .ok s ∧ el.sty.attr = s.map fun t => blockOf css (baseDecls css (some t)) := by
  obtain ⟨s, h1, h2⟩ := style_of h
  exact ⟨s, by rw [← styleOf_value HL hv]; exact h1, h2⟩

/-- **attr.style.string**: the inline style of the element is the String of the value parsed as a declaration block, as
    by setting `cssText`: each property has the value and the priority that wins among the declarations of the
    String that CSS accepts, and no other property is set. -/
theorem style_string (HL : Laws C) (h : Reach C css ns items sc el) {w : V} (hv : HasValue C sc items "style" w)
    (hn : C.nullish w = false) :
    ∃ s, C.text w = .ok s ∧ el.sty.attr = some (blockOf css (baseDecls css (some s))) ∧
      ∀ n, el.sty.get n = Pkg14ElementDirectives04.winner n none ((baseDecls css (some s)).filter css.keeps) := by
  obtain ⟨s, h1, h2⟩ := style_value HL h hv
  unfold styleBaseV at h1
  rw [hn] at h1
  obtain ⟨t, h3, h1⟩ := bind_ok h1
  cases h1
  refine ⟨t, h3, h2, fun n => ?_⟩
  unfold StyleEl.get
  rw [h2]
  exact Pkg14ElementDirectives04.lookup_blockOf css _ n

/-- **attr.style.nullish**: an element whose `style` value is undefined or null has no `style` attribute, also when a
    server output or an earlier value gave it one. -/
theorem style_nullish (HL : Laws C) (h : Reach C css ns items sc el) {w : V} (hv : HasValue C sc items "style" w)
    (hn : C.nullish w = true) : el.sty.attr = none := by
  obtain ⟨s, h1, h2⟩ := style_value HL h hv
  unfold styleBaseV at h1
  rw [hn] at h1
  cases h1; exact h2

/-- **attr.style.nullish, on update**: the attribute is removed in the run in which the value becomes undefined or
    null. -/
theorem style_removed (HL : Laws C) (h : Reach C css ns items sc el) {b : Pkg14ElementDirectives04.Block}
    (_ : el.sty.attr = some b) {sc' : Scope V} {el' : El} (hu : update C css sc' items el = .ok el') {w : V}
    (hv : HasValue C sc' items "style" w) (hn : C.nullish w = true) : el'.sty.attr = none :=
  style_nullish HL (.update h hu) hv hn

/-- **attr.style.update**: a run in a new scope, from any reached state, replaces the whole inline style by that of the
    new value: no declaration of an earlier value stays, and the element is as if it were created in this scope. -/
theorem style_update (h : Reach C css ns items sc el) {sc' : Scope V} {el' : El}
    (hu : update C css sc' items el = .ok el') :
    (∃ s, styleOf C sc' items = .ok s ∧ el'.sty.attr = s.map fun t => blockOf css (baseDecls css (some t))) ∧
    ∀ ns' new, create C css ns' sc' items = .ok new → el'.sty.attr = new.sty.attr := by
  refine ⟨style_of (.update h hu), fun ns' new hn => ?_⟩
  obtain ⟨s, h1, h2⟩ := style_of (.update h hu)
  obtain ⟨s', h3, h4⟩ := style_of (.create hn : Reach C css ns' items sc' new)
  rw [h1] at h3; cases h3
  rw [h2, h4]

end SvelteRender.Pkg02Markup11
