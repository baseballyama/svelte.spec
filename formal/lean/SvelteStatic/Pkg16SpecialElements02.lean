/-
  Annex D.3 (SvelteStatic), package 16-special-elements-02: the attributes and directives that
  `svelte:window`, `svelte:document`, `svelte:body`, `svelte:head`, `svelte:boundary` and title
  elements accept, the content of title elements, and the `this` attribute of `svelte:element`,
  stated for `check`, the function that the subcommand `check` of `svelte-model` runs. Every theorem
  holds for every component, all options (so both modes) and all answers of the oracles.

  * svelte-window.attributes, svelte-document.attributes: `window_document_attributes_iff`,
    `window_document_attributes_at_iff`
  * svelte-body.attributes: `body_attributes_iff`, `body_attributes_at_iff`
  * svelte-head.attributes: `head_attributes_iff`, `head_attributes_at_iff`
  * svelte-head.title.attributes, svelte-head.title.content: `title_attributes_iff`,
    `title_content_iff` and the same with `_at`
  * svelte-head.title.regular-elsewhere: `title_elsewhere`, `title_elsewhere_regular`
  * svelte-element.missing-this: `missing_this_iff`, `missing_this_at_iff`
  * svelte-element.invalid-this-warning, svelte-element.expression-no-warning: `invalid_this_iff`,
    `invalid_this_at_iff`, `invalid_this_forms`, `expression_no_warning`
  * svelte-boundary.invalid-attribute, svelte-boundary.invalid-attribute-value:
    `boundary_attribute_iff`, `boundary_value_iff` and the same with `_at`

  The complete statement is `mem_check_iff`. The requirements that say what is accepted are in
  `Pkg16SpecialElements02Accept.lean`.
-/
import SvelteStatic.Pkg16SpecialElements02Walk
import SvelteStatic.Pkg16SpecialElements02Clean
import SvelteStatic.Pkg14ElementDirectives01

namespace SvelteStatic.Pkg16SpecialElements02

open SvelteCore
open SvelteStatic.Pkg14ElementDirectives01 (SingleExpression HasText singleExpression_iff
  isNone_iff_notSingle notSingle_iff)
open SvelteStatic.Pkg15Components02 (form_beq find_attribute mem_ite mem_attrs)

/-! ## The notions of the requirements -/

/-- "The name of attribute starts with the two code points `on`" (IsEventAttribute step 1,
    sec-iseventattribute). The name `on` itself does. -/
def OnName (n : String) : Prop := ∃ rest, n.toList = 'o' :: 'n' :: rest

/-- IsEventAttribute(attribute) is true (sec-iseventattribute): the name starts with `on` and the
    value is a single expression. -/
def EventAttribute (a : Attribute) : Prop := OnName a.name ∧ SingleExpression a.value

/-- The model of IsEventAttribute (`Ctx.isEventAttribute`) decides `EventAttribute`. -/
theorem isEventAttribute_iff (a : Attribute) :
    Ctx.isEventAttribute a = true ↔ EventAttribute a := by
  unfold Ctx.isEventAttribute EventAttribute OnName
  rw [Bool.and_eq_true, String.startsWith_string_iff]
  refine and_congr ?_ ?_
  · constructor
    · rintro ⟨t, h⟩; exact ⟨t, h.symm⟩
    · rintro ⟨t, h⟩; exact ⟨t, h.symm⟩
  · have h := isNone_iff_notSingle a.value
    cases hs : a.value.singleExpression? with
    | none => rw [hs] at h; simpa using h
    | some ex => rw [hs] at h; simpa using h

/-- The three ways to write an event attribute (svelte-window.event-attributes-allowed): the value
    is written `{e}` or is that of a shorthand `{onkeydown}` (`shorthand`), or it is a quoted
    `"{e}"` or unquoted value whose only chunk is `{e}`. -/
theorem singleExpression_forms (v : AttrValue) :
    SingleExpression v ↔ ∃ ex, (∃ shorthand sp, v = .expression ex shorthand sp) ∨
      ∃ q sp, v = .chunks q [.expression ex sp] := by
  unfold SingleExpression
  cases v with
  | boolean => simp [AttrValue.chunkList]
  | expression e s p => simp [AttrValue.chunkList]
  | chunks q cs => simp [AttrValue.chunkList]

/-- The values that are not a single expression, for a value that a source text can have (a list of
    chunks is not empty, sec-attributes-syntax): "no value, a text value, or a value with several
    chunks" (svelte-window.attributes, svelte-boundary.invalid-attribute-value). -/
theorem notSingle_forms (v : AttrValue) (hv : ∀ q, v ≠ .chunks q []) :
    ¬ SingleExpression v ↔ v = .boolean ∨ (∃ raw data sp, v.chunkList = [.text raw data sp]) ∨
      v.chunkList.length > 1 := by
  unfold SingleExpression
  cases v with
  | boolean => simp [AttrValue.chunkList]
  | expression e s p => simp [AttrValue.chunkList]
  | chunks q cs =>
    match cs with
    | [] => exact absurd rfl (hv q)
    | [.text r d sp] => simp [AttrValue.chunkList]
    | [.expression e sp] => simp [AttrValue.chunkList]
    | a :: b :: l => simp [AttrValue.chunkList]

/-- "has a spread attribute, or an attribute that is not an event attribute"
    (svelte-window.attributes, svelte-document.attributes, svelte-body.attributes). -/
def HasIllegalAttribute (e : Element) : Prop :=
  (∃ ex sp, .spread ex sp ∈ e.attributes) ∨ ∃ a, .attribute a ∈ e.attributes ∧ ¬ EventAttribute a

/-! ### Title elements

The abstract syntax gives regular elements, slot elements and title elements the same form
(`ElementForm.regular`); ClassifyElement (sec-classifyelement) tells them apart by their names and
ancestors, and the class of an ancestor depends on its own ancestors. `Reg a outer` below stands for
"the ancestor `a`, whose own ancestors are `outer`, is a regular element". `Classifies Reg` is what
ClassifyElement says about it, `regular_classifies` that `Regular` satisfies it, and
`regular_unique` that nothing else does. -/

/-- An ancestor that decides whether a `title` is a title element (sec-svelte-head-title): "a
    regular element, a component or `svelte:head`". Blocks, snippet blocks and the other special
    elements do not. -/
def Decisive (Reg : Anc → List Anc → Prop) (a : Anc) (outer : List Anc) : Prop :=
  Reg a outer ∨ (∃ n as, a = .element .component n as) ∨ ∃ n as, a = .element (.special .head) n as

/-- None of the ancestors `inner`, which are inside `outer`, is decisive
    (sec-svelte-head-title). -/
def PassedThrough (Reg : Anc → List Anc → Prop) (inner outer : List Anc) : Prop :=
  ∀ l a r, inner = l ++ a :: r → ¬ Decisive Reg a (r ++ outer)

/-- "The nearest of its ancestors that is a regular element, a component or `svelte:head` is a
    `svelte:head` element" (sec-svelte-head-title). `anc` are the ancestors, innermost first. -/
def NearestHead (Reg : Anc → List Anc → Prop) (anc : List Anc) : Prop :=
  ∃ inner n as outer, anc = inner ++ .element (.special .head) n as :: outer ∧
    PassedThrough Reg inner (.element (.special .head) n as :: outer)

/-- Some ancestor "is a regular element with an attribute named `shadowrootmode`"
    (sec-classifyelement step 4). -/
def InShadow (Reg : Anc → List Anc → Prop) (anc : List Anc) : Prop :=
  ∃ l n as r, anc = l ++ .element .regular n as :: r ∧ "shadowrootmode" ∈ as ∧
    Reg (.element .regular n as) r

/-- ClassifyElement (sec-classifyelement) steps 3 to 5, for the elements that are neither special
    elements nor components: an element is a regular element unless it is a title element (named
    `title`, the nearest decisive ancestor is `svelte:head`) or a slot element (named `slot`, no
    ancestor is a regular element with an attribute `shadowrootmode`). -/
def Classifies (Reg : Anc → List Anc → Prop) : Prop :=
  ∀ a outer, Reg a outer ↔ ∃ n as, a = .element .regular n as ∧
    ¬ (n = "title" ∧ NearestHead Reg outer) ∧ ¬ (n = "slot" ∧ ¬ InShadow Reg outer)

/-- The ancestor `a` with the ancestors `outer` is a **regular element**, computed by the model
    (`Ctx.enclosing`); `regular_classifies` and `regular_unique` characterize it by
    ClassifyElement (sec-classifyelement). -/
def Regular (a : Anc) (outer : List Anc) : Prop :=
  ∃ n as, a = .element .regular n as ∧ ¬ (n = "title" ∧ (Ctx.enclosing outer).2 = true) ∧
    ¬ (n = "slot" ∧ ¬ (Ctx.enclosing outer).1 = true)

/-- **Title element** (sec-svelte-head-title): an element whose tag name is exactly `title` and
    for which the nearest ancestor that is a regular element, a component or `svelte:head` is a
    `svelte:head`. -/
def TitleElement (anc : List Anc) (e : Element) : Prop :=
  e.form = .regular ∧ e.name = "title" ∧ NearestHead Regular anc

/-- "text [or] an expression tag" (svelte-head.title.content). -/
def TitleNode (n : Node) : Prop := (∃ t, n = .text t) ∨ ∃ t, n = .expressionTag t

/-- `a` is the **`this` attribute** of a `svelte:element`: "its first attribute (not a directive)
    named `this`" (sec-svelte-element-static-semantics). -/
def ThisAttribute (e : Element) (a : Attribute) : Prop :=
  ∃ l r, e.attributes = l ++ .attribute a :: r ∧ a.name = "this" ∧
    ∀ a', .attribute a' ∈ l → a'.name ≠ "this"

/-- "no attribute named `this`, or its `this` attribute has no value"
    (svelte-element.missing-this). -/
def MissingThis (e : Element) : Prop :=
  (∀ a, .attribute a ∈ e.attributes → a.name ≠ "this") ∨
    ∃ a, ThisAttribute e a ∧ a.value = .boolean

/-- "exactly `onerror`, `failed` or `pending`" (svelte-boundary.invalid-attribute). -/
def BoundaryName (n : String) : Prop := n = "onerror" ∨ n = "failed" ∨ n = "pending"

/-- "a spread attribute, a directive, an attachment, or an attribute whose name is not exactly
    `onerror`, `failed` or `pending`" (svelte-boundary.invalid-attribute). -/
def HasForeignItem (e : Element) : Prop :=
  (∃ ex sp, .spread ex sp ∈ e.attributes) ∨ (∃ d, .directive d ∈ e.attributes) ∨
    (∃ ex sp, .attach ex sp ∈ e.attributes) ∨
    ∃ a, .attribute a ∈ e.attributes ∧ ¬ BoundaryName a.name

/-- The nodes that svelte-head.title.content excludes: "an element, a comment, a block, or a
    special tag". -/
theorem not_titleNode_iff (n : Node) :
    ¬ TitleNode n ↔ (∃ e, n = .element e) ∨ (∃ c, n = .comment c) ∨
      ((∃ b, n = .ifBlock b) ∨ (∃ b, n = .eachBlock b) ∨ (∃ b, n = .awaitBlock b) ∨
        (∃ b, n = .keyBlock b) ∨ ∃ b, n = .snippetBlock b) ∨
      ((∃ t, n = .htmlTag t) ∨ (∃ t, n = .constTag t) ∨ (∃ t, n = .declarationTag t) ∨
        (∃ t, n = .debugTag t) ∨ ∃ t, n = .renderTag t) := by
  cases n <;> simp [TitleNode]

/-! ## The model decides these notions -/

theorem illegalAttribute_iff {e : Element} {f : AttrItem → Bool}
    (h1 : ∀ ex sp, f (.spread ex sp) = true) (h2 : ∀ a, f (.attribute a) = !Ctx.isEventAttribute a)
    (h3 : ∀ d, f (.directive d) = false) (h4 : ∀ ex sp, f (.attach ex sp) = false) :
    e.attributes.any f = true ↔ HasIllegalAttribute e := by
  rw [List.any_eq_true]
  constructor
  · rintro ⟨i, hi, h⟩
    cases i with
    | spread ex sp => exact .inl ⟨_, _, hi⟩
    | «attribute» a =>
      rw [h2, Bool.not_eq_true', ← Bool.not_eq_true, isEventAttribute_iff] at h
      exact .inr ⟨a, hi, h⟩
    | directive d => rw [h3] at h; cases h
    | attach ex sp => rw [h4] at h; cases h
  · rintro (⟨ex, sp, h⟩ | ⟨a, ha, h⟩)
    · exact ⟨_, h, h1 _ _⟩
    · refine ⟨_, ha, ?_⟩
      rw [h2, Bool.not_eq_true', ← Bool.not_eq_true, isEventAttribute_iff]; exact h

theorem passedThrough_nil (Reg : Anc → List Anc → Prop) (outer : List Anc) :
    PassedThrough Reg [] outer := by
  intro l a r h; cases l <;> cases h

theorem passedThrough_cons (Reg : Anc → List Anc → Prop) (b : Anc) (l outer : List Anc) :
    PassedThrough Reg (b :: l) outer ↔ ¬ Decisive Reg b (l ++ outer) ∧ PassedThrough Reg l outer := by
  constructor
  · intro h
    exact ⟨h [] b l rfl, fun l' a r hl => h (b :: l') a r (by rw [hl]; rfl)⟩
  · rintro ⟨h1, h2⟩ l' a r hl
    cases l' with
    | nil => cases hl; exact h1
    | cons c l' => cases hl; exact h2 l' a r rfl

theorem nearestHead_nil (Reg : Anc → List Anc → Prop) : ¬ NearestHead Reg [] := by
  rintro ⟨l, n, as, r, h, -⟩; cases l <;> cases h

/-- The definition, one ancestor at a time (sec-svelte-head-title). -/
theorem nearestHead_cons (Reg : Anc → List Anc → Prop) (a : Anc) (l : List Anc) :
    NearestHead Reg (a :: l) ↔ (∃ n as, a = .element (.special .head) n as) ∨
      ¬ Decisive Reg a l ∧ NearestHead Reg l := by
  constructor
  · rintro ⟨inner, n, as, outer, h, hp⟩
    cases inner with
    | nil => cases h; exact .inl ⟨n, as, rfl⟩
    | cons b inner =>
      cases h
      obtain ⟨h1, h2⟩ := (passedThrough_cons _ _ _ _).mp hp
      exact .inr ⟨h1, inner, n, as, outer, rfl, h2⟩
  · rintro (⟨n, as, rfl⟩ | ⟨h1, inner, n, as, outer, rfl, h2⟩)
    · exact ⟨[], n, as, l, rfl, passedThrough_nil _ _⟩
    · exact ⟨a :: inner, n, as, outer, rfl, (passedThrough_cons _ _ _ _).mpr ⟨h1, h2⟩⟩

theorem inShadow_cons (Reg : Anc → List Anc → Prop) (a : Anc) (l : List Anc) :
    InShadow Reg (a :: l) ↔ (∃ n as, a = .element .regular n as ∧ "shadowrootmode" ∈ as ∧
      Reg (.element .regular n as) l) ∨ InShadow Reg l := by
  constructor
  · rintro ⟨inner, n, as, outer, h, h1, h2⟩
    cases inner with
    | nil => cases h; exact .inl ⟨n, as, rfl, h1, h2⟩
    | cons b inner => cases h; exact .inr ⟨inner, n, as, outer, rfl, h1, h2⟩
  · rintro (⟨n, as, rfl, h1, h2⟩ | ⟨inner, n, as, outer, rfl, h1, h2⟩)
    · exact ⟨[], n, as, l, rfl, h1, h2⟩
    · exact ⟨a :: inner, n, as, outer, rfl, h1, h2⟩

/-- One step of the model (`Ctx.enclosing`), with the notions of the definition
    (sec-classifyelement). -/
theorem enclosing_cons (a : Anc) (l : List Anc) :
    ((Ctx.enclosing (a :: l)).1 = true ↔ (∃ n as, a = .element .regular n as ∧
      "shadowrootmode" ∈ as ∧ Regular (.element .regular n as) l) ∨ (Ctx.enclosing l).1 = true) ∧
    ((Ctx.enclosing (a :: l)).2 = true ↔ (∃ n as, a = .element (.special .head) n as) ∨
      ¬ Decisive Regular a l ∧ (Ctx.enclosing l).2 = true) := by
  cases a with
  | block k => simp [Ctx.enclosing, Decisive, Regular]
  | element f n as =>
    have hR : Regular (.element .regular n as) l ↔
        ¬ (n == "slot" && !(Ctx.enclosing l).1 || n == "title" && (Ctx.enclosing l).2) = true := by
      constructor
      · rintro ⟨_, _, h, h1, h2⟩ hc
        cases h
        simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq, Bool.not_eq_true'] at hc
        rcases hc with ⟨hn, h⟩ | h
        · exact h2 ⟨hn, by simp [h]⟩
        · exact h1 h
      · intro hc
        simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq, Bool.not_eq_true', not_or] at hc
        exact ⟨n, as, rfl, hc.2, fun h => hc.1 ⟨h.1, by simpa using h.2⟩⟩
    have he : Ctx.enclosing (.element f n as :: l) =
        if (f == .regular) = true then
          if (n == "slot" && !(Ctx.enclosing l).1 || n == "title" && (Ctx.enclosing l).2) = true then
            Ctx.enclosing l
          else (as.contains "shadowrootmode" || (Ctx.enclosing l).1, false)
        else if (f == .component) = true then ((Ctx.enclosing l).1, false)
        else if (f == .special .head) = true then ((Ctx.enclosing l).1, true)
        else Ctx.enclosing l := by rw [Ctx.enclosing]
    rw [he]
    by_cases h3 : f = .regular
    · subst h3
      have hex : (∃ n' as', Anc.element .regular n as = .element .regular n' as' ∧
          "shadowrootmode" ∈ as' ∧ Regular (.element .regular n' as') l) ↔
          "shadowrootmode" ∈ as ∧ Regular (.element .regular n as) l :=
        ⟨fun ⟨_, _, h, h'⟩ => by cases h; exact h', fun h => ⟨_, _, rfl, h⟩⟩
      rw [ite_eq_left (by decide), hex]
      split
      · rename_i h
        have hn : ¬ Regular (.element .regular n as) l := fun hr => hR.mp hr h
        simp [Decisive, hn]
      · rename_i h
        have hr := hR.mpr h
        simp [Decisive, hr]
    · have hn : ¬ Regular (.element f n as) l := by
        rintro ⟨_, _, h, -⟩; cases h; exact h3 rfl
      rw [ite_eq_right (by rw [form_beq]; exact h3)]
      by_cases h2 : f = .component
      · subst h2
        rw [ite_eq_left (by decide)]
        simp [Decisive]
      rw [ite_eq_right (by rw [form_beq]; exact h2)]
      by_cases h1 : f = .special .head
      · subst h1
        rw [ite_eq_left (by decide)]
        simp
      rw [ite_eq_right (by rw [form_beq]; exact h1)]
      simp [Decisive, hn, h1, h2, h3]

theorem decisive_congr {R R' : Anc → List Anc → Prop} {a : Anc} {l : List Anc}
    (h : R a l ↔ R' a l) : Decisive R a l ↔ Decisive R' a l := or_congr h Iff.rfl

/-- `Regular` and any other relation that classifies as ClassifyElement does agree, and so the model
    computes both questions about the ancestors (sec-classifyelement). -/
theorem enclosing_iff {R : Anc → List Anc → Prop}
    (hR : ∀ l, (InShadow R l ↔ (Ctx.enclosing l).1 = true) →
      (NearestHead R l ↔ (Ctx.enclosing l).2 = true) → ∀ a, R a l ↔ Regular a l) :
    ∀ l, (InShadow R l ↔ (Ctx.enclosing l).1 = true) ∧
      (NearestHead R l ↔ (Ctx.enclosing l).2 = true) := by
  intro l
  induction l with
  | nil =>
    refine ⟨iff_of_false ?_ (by decide), iff_of_false (nearestHead_nil _) (by decide)⟩
    rintro ⟨l, _, _, _, h, -⟩; cases l <;> cases h
  | cons a l ih =>
    have h := hR l ih.1 ih.2
    rw [inShadow_cons, nearestHead_cons, (enclosing_cons a l).1, (enclosing_cons a l).2, ih.1, ih.2,
      decisive_congr (h a)]
    exact ⟨by simp only [h], Iff.rfl⟩

/-- `Regular` satisfies ClassifyElement (sec-classifyelement). -/
theorem regular_classifies : Classifies Regular := by
  intro a l
  have h := enclosing_iff (R := Regular) (fun _ _ _ _ => Iff.rfl) l
  rw [h.1, h.2]
  exact Iff.rfl

/-- ClassifyElement determines which ancestors are regular elements (sec-classifyelement), so
    `TitleElement` does not depend on how `Regular` is defined. -/
theorem regular_unique {R : Anc → List Anc → Prop} (hR : Classifies R) (a : Anc) (l : List Anc) :
    R a l ↔ Regular a l := by
  have h1 : ∀ l, (InShadow R l ↔ (Ctx.enclosing l).1 = true) →
      (NearestHead R l ↔ (Ctx.enclosing l).2 = true) → ∀ a, R a l ↔ Regular a l := by
    intro l h h' a
    rw [hR, h, h']
    exact Iff.rfl
  have h := enclosing_iff h1 l
  exact h1 l h.1 h.2 a

/-- **The model of the definition of a title element** (`Ctx.isTitleElement`) decides
    `TitleElement` (sec-svelte-head-title, svelte-head.title.regular-elsewhere). -/
theorem isTitleElement_iff (anc : List Anc) (e : Element) :
    Ctx.isTitleElement anc e = true ↔ TitleElement anc e := by
  unfold Ctx.isTitleElement TitleElement
  rw [Bool.and_eq_true, Bool.and_eq_true, form_beq, beq_iff_eq, and_assoc,
    (enclosing_iff (R := Regular) (fun _ _ _ _ => Iff.rfl) anc).2]

theorem titleContent_iff {ns : List Node} {f : Node → Bool} (h1 : ∀ t, f (.text t) = true)
    (h2 : ∀ t, f (.expressionTag t) = true) (h3 : ∀ n, ¬ TitleNode n → f n = false) :
    ¬ ns.all f = true ↔ ∃ n ∈ ns, ¬ TitleNode n := by
  have key : ∀ n, f n = true ↔ TitleNode n := by
    intro n
    constructor
    · intro h
      exact Classical.byContradiction fun hc => by rw [h3 n hc] at h; cases h
    · rintro (⟨t, rfl⟩ | ⟨t, rfl⟩)
      · exact h1 t
      · exact h2 t
  simp only [List.all_eq_true, key, Classical.not_forall, exists_prop]

theorem find_this (e : Element) (a : Attribute) :
    (e.attributes.filterMap (fun | .attribute a => some a | _ => none)).find? (·.name == "this") =
      some a ↔ ThisAttribute e a := by
  refine (find_attribute _ a _).trans ?_
  simp only [ThisAttribute, beq_iff_eq, beq_eq_false_iff_ne, ne_eq]

theorem find_this_none (e : Element) :
    (e.attributes.filterMap (fun | .attribute a => some a | _ => none)).find? (·.name == "this") =
      none ↔ ∀ a, .attribute a ∈ e.attributes → a.name ≠ "this" := by
  rw [List.find?_eq_none]
  constructor
  · intro h a ha hn; exact h a (mem_attrs.mpr ha) (by simp [hn])
  · intro h a ha hn; exact h a (mem_attrs.mp ha) (by simpa using hn)

/-- There is one `this` attribute at most (sec-svelte-element-static-semantics). -/
theorem ThisAttribute.unique {e : Element} {a a' : Attribute} (h : ThisAttribute e a)
    (h' : ThisAttribute e a') : a = a' := by
  have h := (find_this e a).mpr h
  rw [(find_this e a').mpr h'] at h
  cases h; rfl

/-- A `svelte:element` with an attribute named `this` has a `this` attribute
    (sec-svelte-element-static-semantics). -/
theorem thisAttribute_exists {e : Element} (h : ∃ a, .attribute a ∈ e.attributes ∧ a.name = "this") :
    ∃ a, ThisAttribute e a := by
  obtain ⟨a, ha, hn⟩ := h
  cases hf : (e.attributes.filterMap (fun | .attribute a => some a | _ => none)).find?
      (·.name == "this") with
  | none => exact absurd hn ((find_this_none e).mp hf a ha)
  | some a => exact ⟨a, (find_this e a).mp hf⟩

theorem boundaryName_iff (n : String) :
    (n == "onerror" || n == "failed" || n == "pending") = true ↔ BoundaryName n := by
  simp only [Bool.or_eq_true, beq_iff_eq, or_assoc, BoundaryName]

theorem foreign_iff {e : Element} {f : AttrItem → Bool}
    (h1 : ∀ a, f (.attribute a) = !(a.name == "onerror" || a.name == "failed" || a.name == "pending"))
    (h2 : ∀ i, (∀ a, i ≠ .attribute a) → f i = true) :
    e.attributes.any f = true ↔ HasForeignItem e := by
  rw [List.any_eq_true]
  constructor
  · rintro ⟨i, hi, h⟩
    cases i with
    | spread ex sp => exact .inl ⟨_, _, hi⟩
    | directive d => exact .inr (.inl ⟨d, hi⟩)
    | attach ex sp => exact .inr (.inr (.inl ⟨_, _, hi⟩))
    | «attribute» a =>
      rw [h1, Bool.not_eq_true', ← Bool.not_eq_true, boundaryName_iff] at h
      exact .inr (.inr (.inr ⟨a, hi, h⟩))
  · rintro (⟨ex, sp, h⟩ | ⟨d, h⟩ | ⟨ex, sp, h⟩ | ⟨a, ha, h⟩)
    · exact ⟨_, h, h2 _ (fun _ h => by cases h)⟩
    · exact ⟨_, h, h2 _ (fun _ h => by cases h)⟩
    · exact ⟨_, h, h2 _ (fun _ h => by cases h)⟩
    · refine ⟨_, ha, ?_⟩
      rw [h1, Bool.not_eq_true', ← Bool.not_eq_true, boundaryName_iff]; exact h

theorem badValue_iff (e : Element) :
    (e.attributes.filterMap (fun | .attribute a => some a | _ => none)).any
      (fun a => a.value.singleExpression?.isNone) = true ↔
      ∃ a, .attribute a ∈ e.attributes ∧ ¬ SingleExpression a.value := by
  simp only [List.any_eq_true, isNone_iff_notSingle]
  exact exists_congr fun a => and_congr_left fun _ => mem_attrs

/-! ## The rules of one element -/

/-- The diagnostics with a watched code that the rules give for the element `e` below the
    ancestors `anc`. -/
inductive Reported (anc : List Anc) (e : Element) : Diagnostic → Prop where
  /-- svelte-window.attributes, svelte-document.attributes -/
  | window : e.form = .special .window ∨ e.form = .special .document → HasIllegalAttribute e →
      Reported anc e (diag .illegal_element_attribute e.span)
  /-- svelte-body.attributes -/
  | body : e.form = .special .body → HasIllegalAttribute e →
      Reported anc e (diag .svelte_body_illegal_attribute e.span)
  /-- svelte-head.attributes -/
  | head : e.form = .special .head → e.attributes ≠ [] →
      Reported anc e (diag .svelte_head_illegal_attribute e.span)
  /-- svelte-head.title.attributes -/
  | titleAttribute : TitleElement anc e → e.attributes ≠ [] →
      Reported anc e (diag .title_illegal_attribute e.span)
  /-- svelte-head.title.content -/
  | titleContent : TitleElement anc e → (∃ n ∈ e.children, ¬ TitleNode n) →
      Reported anc e (diag .title_invalid_content e.span)
  /-- svelte-element.missing-this -/
  | missingThis : e.form = .special .element → MissingThis e →
      Reported anc e (diag .svelte_element_missing_this e.span)
  /-- svelte-element.invalid-this-warning -/
  | invalidThis {a : Attribute} : e.form = .special .element → ThisAttribute e a →
      a.value ≠ .boolean → ¬ SingleExpression a.value →
      Reported anc e (diag .svelte_element_invalid_this e.span)
  /-- svelte-boundary.invalid-attribute -/
  | boundaryAttribute : e.form = .special .boundary → HasForeignItem e →
      Reported anc e (diag .svelte_boundary_invalid_attribute e.span)
  /-- svelte-boundary.invalid-attribute-value -/
  | boundaryValue : e.form = .special .boundary →
      (∃ a, .attribute a ∈ e.attributes ∧ ¬ SingleExpression a.value) →
      Reported anc e (diag .svelte_boundary_invalid_attribute_value e.span)

theorem mem_ite' {p : Prop} [Decidable p] {d a : Diagnostic} :
    d ∈ (if p then [] else [a]) ↔ ¬ p ∧ d = a := by
  split <;> simp_all

theorem ite_eq_left' {p : Prop} [Decidable p] {α : Type} {a b : α} (h : p) :
    (if p then a else b) = a := by simp [h]

/-- **The rules of one element, both directions**: a diagnostic with a watched code is among those
    of `Ctx.elementDiags` exactly when `Reported` gives it. -/
theorem mem_elementDiags_iff (x : Ctx) (v : FragVisit) (ign : List String) (e : Element)
    (d : Diagnostic) (hw : watched d.code = true) :
    d ∈ x.elementDiags v ign e ↔ Reported v.ancestors e d := by
  have no : ∀ {l : List Diagnostic}, Clean l → d ∈ l → False := fun h hd => by
    have := h d hd; rw [hw] at this; cases this
  have hdir := clean_directiveDiags e
  have hleg := clean_legacyElementDiags x v ign e
  unfold Ctx.elementDiags
  dsimp only
  constructor
  · intro hd
    iterate 10
      rcases List.mem_append.mp hd with hd | hd
      rotate_left
      · exact (no (by clean1602) hd).elim
    rcases List.mem_append.mp hd with hd | hd
    · rcases List.mem_append.mp hd with hd | hd
      · -- the restrictions of each special element
        split at hd
        case h_1 hf =>
          rcases List.mem_append.mp hd with hd | hd
          · obtain ⟨hc, rfl⟩ := mem_ite.mp hd
            exact .window (.inl hf) ((illegalAttribute_iff (fun _ _ => rfl) (fun _ => rfl)
              (fun _ => rfl) (fun _ _ => rfl)).mp hc)
          · exact (no (by clean1602) hd).elim
        case h_2 hf =>
          rcases List.mem_append.mp hd with hd | hd
          · obtain ⟨hc, rfl⟩ := mem_ite.mp hd
            exact .window (.inr hf) ((illegalAttribute_iff (fun _ _ => rfl) (fun _ => rfl)
              (fun _ => rfl) (fun _ _ => rfl)).mp hc)
          · exact (no (by clean1602) hd).elim
        case h_3 hf =>
          rcases List.mem_append.mp hd with hd | hd
          · obtain ⟨hc, rfl⟩ := mem_ite.mp hd
            exact .body hf ((illegalAttribute_iff (fun _ _ => rfl) (fun _ => rfl)
              (fun _ => rfl) (fun _ _ => rfl)).mp hc)
          · exact (no (by clean1602) hd).elim
        case h_4 hf =>
          obtain ⟨hc, rfl⟩ := mem_ite'.mp hd
          exact .head hf (by simpa using hc)
        case h_5 hf =>
          rcases List.mem_append.mp hd with hd | hd
          · obtain ⟨hc, rfl⟩ := mem_ite.mp hd
            exact .boundaryAttribute hf ((foreign_iff (fun _ => rfl)
              (fun i hi => by cases i <;> first | rfl | exact absurd rfl (hi _))).mp hc)
          · obtain ⟨hc, rfl⟩ := mem_ite.mp hd
            exact .boundaryValue hf ((badValue_iff e).mp hc)
        case h_6 hf =>
          split at hd
          · rename_i a ha
            have ha := (find_this e a).mp ha
            split at hd
            · rename_i hv
              cases List.mem_singleton.mp hd
              exact .missingThis hf (.inr ⟨a, ha, hv⟩)
            · rename_i hv
              obtain ⟨hc, rfl⟩ := mem_ite.mp hd
              exact .invalidThis hf ha hv ((isNone_iff_notSingle _).mp hc)
          · rename_i ha
            cases List.mem_singleton.mp hd
            exact .missingThis hf (.inl ((find_this_none e).mp ha))
        all_goals exact (no (by clean1602) hd).elim
      · exact (no (by clean1602) hd).elim
    · -- title elements
      split at hd
      · rename_i ht
        rw [isTitleElement_iff] at ht
        rcases List.mem_append.mp hd with hd | hd
        · obtain ⟨hc, rfl⟩ := mem_ite'.mp hd
          exact .titleAttribute ht (by simpa using hc)
        · obtain ⟨hc, rfl⟩ := mem_ite'.mp hd
          exact .titleContent ht ((titleContent_iff (fun _ => rfl) (fun _ => rfl)
            (fun n hn => by cases n <;> first | rfl | exact absurd (by simp [TitleNode]) hn)).mp hc)
      · cases hd
  · intro h
    iterate 10 refine List.mem_append_left _ ?_
    cases h with
    | window hf hc =>
      refine List.mem_append_left _ (List.mem_append_left _ ?_)
      rcases hf with hf | hf <;> rw [hf] <;>
        exact List.mem_append_left _ (mem_ite.mpr ⟨(illegalAttribute_iff (fun _ _ => rfl)
          (fun _ => rfl) (fun _ => rfl) (fun _ _ => rfl)).mpr hc, rfl⟩)
    | body hf hc =>
      refine List.mem_append_left _ (List.mem_append_left _ ?_)
      rw [hf]
      exact List.mem_append_left _ (mem_ite.mpr ⟨(illegalAttribute_iff (fun _ _ => rfl)
        (fun _ => rfl) (fun _ => rfl) (fun _ _ => rfl)).mpr hc, rfl⟩)
    | head hf hc =>
      refine List.mem_append_left _ (List.mem_append_left _ ?_)
      rw [hf]; exact mem_ite'.mpr ⟨by simpa using hc, rfl⟩
    | boundaryAttribute hf hc =>
      refine List.mem_append_left _ (List.mem_append_left _ ?_)
      rw [hf]
      exact List.mem_append_left _ (mem_ite.mpr ⟨(foreign_iff (fun _ => rfl)
        (fun i hi => by cases i <;> first | rfl | exact absurd rfl (hi _))).mpr hc, rfl⟩)
    | boundaryValue hf hc =>
      refine List.mem_append_left _ (List.mem_append_left _ ?_)
      rw [hf]
      exact List.mem_append_right _ (mem_ite.mpr ⟨(badValue_iff e).mpr hc, rfl⟩)
    | missingThis hf hc =>
      refine List.mem_append_left _ (List.mem_append_left _ ?_)
      rw [hf]
      rcases hc with hc | ⟨a, ha, hv⟩
      · dsimp only
        generalize hq : List.find? _ (List.filterMap _ e.attributes) = q
        cases hq.symm.trans ((find_this_none e).mpr hc)
        exact List.mem_singleton.mpr rfl
      · dsimp only
        generalize hq : List.find? _ (List.filterMap _ e.attributes) = q
        cases hq.symm.trans ((find_this e a).mpr ha)
        dsimp only; rw [hv]
        exact List.mem_singleton.mpr rfl
    | @invalidThis a hf ha hv hc =>
      refine List.mem_append_left _ (List.mem_append_left _ ?_)
      rw [hf]
      dsimp only
      generalize hq : List.find? _ (List.filterMap _ e.attributes) = q
      cases hq.symm.trans ((find_this e a).mpr ha)
      dsimp only
      split
      · rename_i h; exact absurd h hv
      · exact mem_ite.mpr ⟨(isNone_iff_notSingle _).mpr hc, rfl⟩
    | titleAttribute ht hc =>
      refine List.mem_append_right _ ?_
      rw [ite_eq_left' ((isTitleElement_iff _ _).mpr ht)]
      exact List.mem_append_left _ (mem_ite'.mpr ⟨by simpa using hc, rfl⟩)
    | titleContent ht hc =>
      refine List.mem_append_right _ ?_
      rw [ite_eq_left' ((isTitleElement_iff _ _).mpr ht)]
      exact List.mem_append_right _ (mem_ite'.mpr ⟨(titleContent_iff (fun _ => rfl) (fun _ => rfl)
        (fun n hn => by cases n <;> first | rfl | exact absurd (by simp [TitleNode]) hn)).mpr hc,
        rfl⟩)

/-! ## From the rules to `check` -/

/-- The groups of rules (`Ctx.base`) give a watched code only by the rules of the elements of the
    visited fragments (sec-diagnostic-codes). -/
theorem mem_base_iff (x : Ctx) (d : Diagnostic) (hw : watched d.code = true) :
    d ∈ x.base ↔ ∃ v ∈ x.visits, ∃ e, Node.element e ∈ v.nodes ∧ Reported v.ancestors e d := by
  have no : ∀ {l : List Diagnostic}, Clean l → d ∈ l → False := fun h hd => by
    have := h d hd; rw [hw] at this; cases this
  have h1 : d ∈ x.base ↔ d ∈ x.visits.flatMap x.fragmentDiags := by
    simp only [Ctx.base, Ctx.checkTemplate, List.mem_append]
    constructor
    · intro h
      rcases h with (((((((((((((((((h | h) | h) | h) | h) | h) | h) | h) | h) | h) | h) | h) | h) |
        (h | h)) | h) | h) | h) | h) | h
      · exact (no (clean_checkDuplicates x) h).elim
      · exact (no (clean_checkDollarNames x) h).elim
      · exact (no (clean_checkGlobalRefs x) h).elim
      · exact (no (clean_checkArguments x) h).elim
      · exact (no (clean_checkStores x) h).elim
      · exact (no (clean_checkDollarSnippets x) h).elim
      · exact (no (clean_checkImportsExports x) h).elim
      · exact (no (clean_checkMode x) h).elim
      · exact (no (clean_checkBinds x) h).elim
      · exact (no (clean_checkAwait x) h).elim
      · exact (no (clean_checkRunes x) h).elim
      · exact (no (clean_checkProps x) h).elim
      · exact (no (clean_checkAssignments x) h).elim
      · exact h
      · exact (no (clean_checkComponentWide x) h).elim
      · exact (no (clean_checkScriptWarnings x) h).elim
      · exact (no (clean_checkNonReactive x) h).elim
      · exact (no (clean_checkLegacy x) h).elim
      · exact (no (clean_checkAttributeDuplicates x) h).elim
      · exact (no (clean_checkOptionsElement x) h).elim
    · intro h; simp only [h, true_or, or_true]
  rw [h1]
  simp only [List.mem_flatMap]
  constructor
  · rintro ⟨v, hv, h⟩
    refine ⟨v, hv, ?_⟩
    unfold Ctx.fragmentDiags at h
    dsimp only at h
    rcases List.mem_append.mp h with h | h
    · obtain ⟨⟨n, i⟩, hn, h⟩ := List.mem_flatMap.mp h
      have hn' : n ∈ v.nodes := (List.mem_zipIdx' hn).2 ▸ List.getElem_mem _
      cases n with
      | element e => exact ⟨e, hn', (mem_elementDiags_iff x v _ e d hw).mp h⟩
      | _ => exact (no (by dsimp only; clean1602) h).elim
    · exact (no (by clean1602) h).elim
  · rintro ⟨v, hv, e, he, h⟩
    refine ⟨v, hv, ?_⟩
    unfold Ctx.fragmentDiags
    refine List.mem_append_left _ (List.mem_flatMap.mpr ?_)
    obtain ⟨i, hi, hg⟩ := List.mem_iff_getElem.mp he
    refine ⟨(.element e, i), ?_, (mem_elementDiags_iff x v _ e d hw).mpr h⟩
    rw [List.mem_zipIdx_iff_getElem?]
    simp only [List.getElem?_eq_getElem hi, hg]

/-- The watched codes are errors, except `svelte_element_invalid_this`
    (sec-diagnostic-codes-compile-errors, svelte-element.invalid-this-warning). -/
theorem severity_of_watched {d : Diagnostic} (hw : watched d.code = true) :
    d.severity = if d.code = .svelte_element_invalid_this then .warning else .error := by
  unfold Diagnostic.severity
  cases h : d.code <;> rw [h] at hw <;> first | rfl | (cases hw; done)

/-- No `svelte-ignore` comment removes a watched code: the warning `svelte_element_invalid_this` is
    emitted while the source text is parsed (markup.ignore.parse-warnings). -/
theorem suppressed_watched (x : Ctx) (d : Diagnostic) (hw : watched d.code = true) :
    x.suppressed d = false := by
  unfold Ctx.suppressed
  have h : (d.severity == .warning && !Ctx.parseWarning d.code) = false := by
    unfold Diagnostic.severity
    cases h : d.code <;> rw [h] at hw <;> first | rfl | (cases hw; done)
  rw [h]; rfl

/-- The rules for the name of a class expression (scope.dollar.class-expression) give a watched
    code only if the groups of rules give it: the rules of this package depend neither on the
    references of the component nor on its mode. -/
theorem mem_checkClassNames (x : Ctx) (d : Diagnostic) (hw : watched d.code = true)
    (h : d ∈ x.checkClassNames) : d ∈ x.base := by
  unfold Ctx.checkClassNames at h
  obtain ⟨r, -, h⟩ := List.mem_flatMap.mp h
  unfold Ctx.classNameDiags at h
  dsimp only at h
  split at h
  · simp only [List.mem_singleton] at h
    subst h; cases hw
  · have h := (List.mem_filter.mp h).1
    rw [mem_base_iff _ d hw] at h
    rw [mem_base_iff _ d hw]
    exact h

/-- **The nine codes, both directions and for the whole of `check`**: `check` reports one of them
    exactly when `Reported` gives it for an element that occurs in the template, below its
    ancestors. -/
theorem mem_check_iff (syn : JsSyntax) (st : JsStatic) (o : CheckOptions) (c : Component)
    (d : Diagnostic) (hw : watched d.code = true) :
    d ∈ check syn st o c ↔ ∃ e a, Placed c e a ∧ Reported a e d := by
  have h1 : d ∈ check syn st o c ↔ d ∈ (mkCtx syn st o c).base := by
    have : d ∈ check syn st o c ↔
        d ∈ (mkCtx syn st o c).base ∨ d ∈ (mkCtx syn st o c).checkClassNames := by
      simp [check, suppressed_watched _ d hw]
    rw [this]
    exact ⟨fun h => h.elim id (mem_checkClassNames _ d hw), .inl⟩
  rw [h1, mem_base_iff _ d hw]
  constructor
  · rintro ⟨v, hv, e, he, h⟩
    exact ⟨e, _, (mem_fragVisits_iff st c e _).mp ⟨v, hv, he, rfl⟩, h⟩
  · rintro ⟨e, a, hp, h⟩
    obtain ⟨v, hv, he, rfl⟩ := (mem_fragVisits_iff st c e a).mpr hp
    exact ⟨v, hv, e, he, h⟩

/-! ## The requirements that reject or warn -/

section
variable (syn : JsSyntax) (st : JsStatic) (o : CheckOptions) (c : Component)

/-- Two occurrences of elements with the same span are the same element below the same ancestors, as
    in every abstract syntax that comes from a source text. `check` reports a code at the span of
    an element, so a statement about one element needs this; the theorems about the component do
    not. -/
def DistinctPlaces (c : Component) : Prop :=
  ∀ e a e' a', Placed c e a → Placed c e' a' → e.span = e'.span → e = e' ∧ a = a'

/-- From a code at a span to the code in the component: the form of the theorems below. -/
theorem code_iff {code : Code} (hw : watched code = true) {P : List Anc → Element → Prop}
    (h : ∀ a e sp, Reported a e (diag code sp) ↔ e.span = sp ∧ P a e) :
    (∃ d ∈ check syn st o c, d.code = code) ↔ ∃ e a, Placed c e a ∧ P a e := by
  constructor
  · rintro ⟨⟨k, sp⟩, hd, rfl⟩
    obtain ⟨e, a, hp, hr⟩ := (mem_check_iff syn st o c _ hw).mp hd
    exact ⟨e, a, hp, ((h a e sp).mp hr).2⟩
  · rintro ⟨e, a, hp, hr⟩
    exact ⟨diag code e.span, (mem_check_iff syn st o c _ hw).mpr ⟨e, a, hp, (h a e _).mpr ⟨rfl, hr⟩⟩,
      rfl⟩

/-- The same for one element. -/
theorem code_at_iff {code : Code} (hw : watched code = true) {P : List Anc → Element → Prop}
    (h : ∀ a e sp, Reported a e (diag code sp) ↔ e.span = sp ∧ P a e) (hd : DistinctPlaces c)
    {e : Element} {a : List Anc} (hp : Placed c e a) :
    diag code e.span ∈ check syn st o c ↔ P a e := by
  rw [mem_check_iff syn st o c _ hw]
  constructor
  · rintro ⟨e', a', hp', hr⟩
    obtain ⟨hs, hP⟩ := (h a' e' _).mp hr
    obtain ⟨rfl, rfl⟩ := hd _ _ _ _ hp' hp hs
    exact hP
  · intro hP; exact ⟨e, a, hp, (h a e _).mpr ⟨rfl, hP⟩⟩

/-- Reads off which constructor of `Reported` gives a code. -/
local macro "reported" : tactic => `(tactic| (
  intro a e sp
  constructor
  · intro h
    generalize hd : diag _ sp = d at h
    cases h <;> cases hd
    all_goals first
      | exact ⟨rfl, ‹_›, ‹_›⟩
      | exact ⟨rfl, ‹_›, _, ‹_›, ‹_›, ‹_›⟩))

theorem reported_window : ∀ a e sp, Reported a e (diag .illegal_element_attribute sp) ↔
    e.span = sp ∧ (e.form = .special .window ∨ e.form = .special .document) ∧
      HasIllegalAttribute e := by
  reported
  rintro ⟨rfl, h1, h2⟩; exact .window h1 h2

theorem reported_body : ∀ a e sp, Reported a e (diag .svelte_body_illegal_attribute sp) ↔
    e.span = sp ∧ e.form = .special .body ∧ HasIllegalAttribute e := by
  reported
  rintro ⟨rfl, h1, h2⟩; exact .body h1 h2

theorem reported_head : ∀ a e sp, Reported a e (diag .svelte_head_illegal_attribute sp) ↔
    e.span = sp ∧ e.form = .special .head ∧ e.attributes ≠ [] := by
  reported
  rintro ⟨rfl, h1, h2⟩; exact .head h1 h2

theorem reported_titleAttribute : ∀ a e sp, Reported a e (diag .title_illegal_attribute sp) ↔
    e.span = sp ∧ TitleElement a e ∧ e.attributes ≠ [] := by
  reported
  rintro ⟨rfl, h1, h2⟩; exact .titleAttribute h1 h2

theorem reported_titleContent : ∀ a e sp, Reported a e (diag .title_invalid_content sp) ↔
    e.span = sp ∧ TitleElement a e ∧ ∃ n ∈ e.children, ¬ TitleNode n := by
  reported
  rintro ⟨rfl, h1, h2⟩; exact .titleContent h1 h2

theorem reported_missingThis : ∀ a e sp, Reported a e (diag .svelte_element_missing_this sp) ↔
    e.span = sp ∧ e.form = .special .element ∧ MissingThis e := by
  reported
  rintro ⟨rfl, h1, h2⟩; exact .missingThis h1 h2

theorem reported_invalidThis : ∀ a e sp, Reported a e (diag .svelte_element_invalid_this sp) ↔
    e.span = sp ∧ e.form = .special .element ∧
      ∃ t, ThisAttribute e t ∧ t.value ≠ .boolean ∧ ¬ SingleExpression t.value := by
  reported
  rintro ⟨rfl, h1, t, h2, h3, h4⟩; exact .invalidThis h1 h2 h3 h4

theorem reported_boundaryAttribute :
    ∀ a e sp, Reported a e (diag .svelte_boundary_invalid_attribute sp) ↔
      e.span = sp ∧ e.form = .special .boundary ∧ HasForeignItem e := by
  reported
  rintro ⟨rfl, h1, h2⟩; exact .boundaryAttribute h1 h2

theorem reported_boundaryValue :
    ∀ a e sp, Reported a e (diag .svelte_boundary_invalid_attribute_value sp) ↔
      e.span = sp ∧ e.form = .special .boundary ∧
        ∃ a, .attribute a ∈ e.attributes ∧ ¬ SingleExpression a.value := by
  reported
  rintro ⟨rfl, h1, h2⟩; exact .boundaryValue h1 h2

/-- **svelte-window.attributes, svelte-document.attributes**: `check` reports
    `illegal_element_attribute` exactly when a `svelte:window` or a `svelte:document` of the
    template, wherever it is, has a spread attribute or an attribute that is not an event attribute
    (`isEventAttribute_iff`, `notSingle_forms`). -/
theorem window_document_attributes_iff :
    (∃ d ∈ check syn st o c, d.code = .illegal_element_attribute) ↔
      ∃ e a, Placed c e a ∧ (e.form = .special .window ∨ e.form = .special .document) ∧
        HasIllegalAttribute e :=
  code_iff syn st o c rfl reported_window

/-- **svelte-window.attributes, svelte-document.attributes, for one element**: a `svelte:window`
    or `svelte:document` has the error exactly when it has a spread attribute or an attribute
    that is not an event attribute, whatever directives and attachments it has. -/
theorem window_document_attributes_at_iff (hd : DistinctPlaces c) {e : Element} {a : List Anc}
    (hp : Placed c e a) (hf : e.form = .special .window ∨ e.form = .special .document) :
    diag .illegal_element_attribute e.span ∈ check syn st o c ↔ HasIllegalAttribute e :=
  (code_at_iff syn st o c rfl reported_window hd hp).trans ⟨And.right, .intro hf⟩

/-- **svelte-body.attributes**: `check` reports `svelte_body_illegal_attribute` exactly when a
    `svelte:body` of the template has a spread attribute or an attribute that is not an event
    attribute. -/
theorem body_attributes_iff :
    (∃ d ∈ check syn st o c, d.code = .svelte_body_illegal_attribute) ↔
      ∃ e a, Placed c e a ∧ e.form = .special .body ∧ HasIllegalAttribute e :=
  code_iff syn st o c rfl reported_body

/-- **svelte-body.attributes, for one element**. -/
theorem body_attributes_at_iff (hd : DistinctPlaces c) {e : Element} {a : List Anc}
    (hp : Placed c e a) (hf : e.form = .special .body) :
    diag .svelte_body_illegal_attribute e.span ∈ check syn st o c ↔ HasIllegalAttribute e :=
  (code_at_iff syn st o c rfl reported_body hd hp).trans ⟨And.right, .intro hf⟩

/-- **svelte-head.attributes**: `check` reports `svelte_head_illegal_attribute` exactly when a
    `svelte:head` of the template has an item in its start tag: an attribute, a spread attribute, a
    directive or an attachment (`AttrItem` has these four forms). -/
theorem head_attributes_iff :
    (∃ d ∈ check syn st o c, d.code = .svelte_head_illegal_attribute) ↔
      ∃ e a, Placed c e a ∧ e.form = .special .head ∧ e.attributes ≠ [] :=
  code_iff syn st o c rfl reported_head

/-- **svelte-head.attributes, for one element**. -/
theorem head_attributes_at_iff (hd : DistinctPlaces c) {e : Element} {a : List Anc}
    (hp : Placed c e a) (hf : e.form = .special .head) :
    diag .svelte_head_illegal_attribute e.span ∈ check syn st o c ↔ e.attributes ≠ [] :=
  (code_at_iff syn st o c rfl reported_head hd hp).trans ⟨And.right, .intro hf⟩

/-- **svelte-head.title.attributes**: `check` reports `title_illegal_attribute` exactly when a title
    element (`TitleElement`) has an attribute, a spread attribute, a directive or an attachment. -/
theorem title_attributes_iff :
    (∃ d ∈ check syn st o c, d.code = .title_illegal_attribute) ↔
      ∃ e a, Placed c e a ∧ TitleElement a e ∧ e.attributes ≠ [] :=
  code_iff syn st o c rfl reported_titleAttribute

/-- **svelte-head.title.attributes, for one element**: also the "only if" for an element that is
    not a title element (svelte-head.title.regular-elsewhere). -/
theorem title_attributes_at_iff (hd : DistinctPlaces c) {e : Element} {a : List Anc}
    (hp : Placed c e a) :
    diag .title_illegal_attribute e.span ∈ check syn st o c ↔
      TitleElement a e ∧ e.attributes ≠ [] :=
  code_at_iff syn st o c rfl reported_titleAttribute hd hp

/-- **svelte-head.title.content**: `check` reports `title_invalid_content` exactly when the content
    of a title element has a node that is neither text nor an expression tag
    (`not_titleNode_iff`: an element, a comment, a block or a special tag). -/
theorem title_content_iff :
    (∃ d ∈ check syn st o c, d.code = .title_invalid_content) ↔
      ∃ e a, Placed c e a ∧ TitleElement a e ∧ ∃ n ∈ e.children, ¬ TitleNode n :=
  code_iff syn st o c rfl reported_titleContent

/-- **svelte-head.title.content, for one element**. -/
theorem title_content_at_iff (hd : DistinctPlaces c) {e : Element} {a : List Anc}
    (hp : Placed c e a) :
    diag .title_invalid_content e.span ∈ check syn st o c ↔
      TitleElement a e ∧ ∃ n ∈ e.children, ¬ TitleNode n :=
  code_at_iff syn st o c rfl reported_titleContent hd hp

/-- **svelte-element.missing-this**: `check` reports `svelte_element_missing_this` exactly when a
    `svelte:element` of the template has no attribute named `this`, or its `this` attribute has no
    value. A directive `bind:this` is not an attribute named `this`. -/
theorem missing_this_iff :
    (∃ d ∈ check syn st o c, d.code = .svelte_element_missing_this) ↔
      ∃ e a, Placed c e a ∧ e.form = .special .element ∧ MissingThis e :=
  code_iff syn st o c rfl reported_missingThis

/-- **svelte-element.missing-this, for one element**. -/
theorem missing_this_at_iff (hd : DistinctPlaces c) {e : Element} {a : List Anc}
    (hp : Placed c e a) (hf : e.form = .special .element) :
    diag .svelte_element_missing_this e.span ∈ check syn st o c ↔ MissingThis e :=
  (code_at_iff syn st o c rfl reported_missingThis hd hp).trans ⟨And.right, .intro hf⟩

/-- **svelte-element.invalid-this-warning, svelte-element.expression-no-warning**: `check` emits
    the warning `svelte_element_invalid_this` exactly when the `this` attribute of a
    `svelte:element` of the template has a value that is not a single expression. No
    `svelte-ignore` comment is mentioned: none removes this warning (`suppressed_watched`). -/
theorem invalid_this_iff :
    (∃ d ∈ warnings (check syn st o c), d.code = .svelte_element_invalid_this) ↔
      ∃ e a, Placed c e a ∧ e.form = .special .element ∧
        ∃ t, ThisAttribute e t ∧ t.value ≠ .boolean ∧ ¬ SingleExpression t.value := by
  rw [← code_iff syn st o c rfl reported_invalidThis]
  refine exists_congr fun d => and_congr_left fun hc => ?_
  unfold warnings
  rw [List.mem_filter]
  refine and_iff_left ?_
  unfold Diagnostic.severity; rw [hc]; rfl

/-- **svelte-element.invalid-this-warning, svelte-element.expression-no-warning, for one
    element** with the `this` attribute `t`. -/
theorem invalid_this_at_iff (hd : DistinctPlaces c) {e : Element} {a : List Anc}
    (hp : Placed c e a) (hf : e.form = .special .element) {t : Attribute} (ht : ThisAttribute e t) :
    diag .svelte_element_invalid_this e.span ∈ warnings (check syn st o c) ↔
      t.value ≠ .boolean ∧ ¬ SingleExpression t.value := by
  unfold warnings
  rw [List.mem_filter, code_at_iff syn st o c rfl reported_invalidThis hd hp]
  constructor
  · rintro ⟨⟨-, t', ht', h⟩, -⟩; cases ht.unique ht'; exact h
  · intro h; exact ⟨⟨hf, t, ht, h⟩, rfl⟩

/-- **svelte-element.expression-no-warning**: a `svelte:element` whose `this` attribute is written
    `this={ex}` or `this="{ex}"` has neither the warning nor the error, whatever `ex` is. -/
theorem expression_no_warning (hd : DistinctPlaces c) {e : Element} {a : List Anc}
    (hp : Placed c e a) (hf : e.form = .special .element) {t : Attribute} (ht : ThisAttribute e t)
    {ex : Js} (hv : (∃ shorthand sp, t.value = .expression ex shorthand sp) ∨
      ∃ q sp, t.value = .chunks q [.expression ex sp]) :
    diag .svelte_element_invalid_this e.span ∉ warnings (check syn st o c) ∧
      diag .svelte_element_missing_this e.span ∉ check syn st o c := by
  have hs : SingleExpression t.value := (singleExpression_forms _).mpr ⟨ex, hv⟩
  refine ⟨fun h => ((invalid_this_at_iff syn st o c hd hp hf ht).mp h).2 hs, fun h => ?_⟩
  rcases (missing_this_at_iff syn st o c hd hp hf).mp h with h | ⟨t', ht', hb⟩
  · obtain ⟨l, r, hl, hn, -⟩ := ht
    exact h t (by simp [hl]) hn
  · cases ht.unique ht'
    rw [hb] at hs; obtain ⟨_, _, hs⟩ := hs; cases hs

/-- **svelte-element.invalid-this-warning, the values that it names** ("including a quoted text
    value such as `this="div"` and an empty value `this=""`"): for a value that is a list of
    chunks, quoted or not, there is a warning exactly when the list is not one expression chunk; so
    there is one for every single text chunk (also the empty text of `this=""`), and for every list
    of two or more chunks (`this="h{level}"`, `this={a}{b}`). -/
theorem invalid_this_forms (hd : DistinctPlaces c) {e : Element} {a : List Anc}
    (hp : Placed c e a) (hf : e.form = .special .element) {t : Attribute} (ht : ThisAttribute e t)
    {q : Quote} {cs : List Chunk} (hv : t.value = .chunks q cs)
    (hc : (∃ raw data sp, cs = [.text raw data sp]) ∨ cs.length > 1) :
    diag .svelte_element_invalid_this e.span ∈ warnings (check syn st o c) := by
  rw [invalid_this_at_iff syn st o c hd hp hf ht, hv]
  refine ⟨by simp, ?_⟩
  rintro ⟨ex, sp, h⟩
  simp only [AttrValue.chunkList] at h
  subst h
  rcases hc with ⟨_, _, _, h⟩ | h
  · cases h
  · simp at h

/-- **svelte-boundary.invalid-attribute**: `check` reports `svelte_boundary_invalid_attribute`
    exactly when a boundary of the template has a spread attribute, a directive, an attachment, or
    an attribute whose name is not `onerror`, `failed` or `pending`; names are compared as Strings,
    so `onError` is another name. -/
theorem boundary_attribute_iff :
    (∃ d ∈ check syn st o c, d.code = .svelte_boundary_invalid_attribute) ↔
      ∃ e a, Placed c e a ∧ e.form = .special .boundary ∧ HasForeignItem e :=
  code_iff syn st o c rfl reported_boundaryAttribute

/-- **svelte-boundary.invalid-attribute, for one element**. -/
theorem boundary_attribute_at_iff (hd : DistinctPlaces c) {e : Element} {a : List Anc}
    (hp : Placed c e a) (hf : e.form = .special .boundary) :
    diag .svelte_boundary_invalid_attribute e.span ∈ check syn st o c ↔ HasForeignItem e :=
  (code_at_iff syn st o c rfl reported_boundaryAttribute hd hp).trans ⟨And.right, .intro hf⟩

/-- **svelte-boundary.invalid-attribute-value**: `check` reports
    `svelte_boundary_invalid_attribute_value` exactly when an attribute of a boundary of the
    template has a value that is not a single expression, unquoted or quoted
    (`singleExpression_forms`; `notSingle_forms`: no value, a text value, or more than one
    chunk). -/
theorem boundary_value_iff :
    (∃ d ∈ check syn st o c, d.code = .svelte_boundary_invalid_attribute_value) ↔
      ∃ e a, Placed c e a ∧ e.form = .special .boundary ∧
        ∃ a, .attribute a ∈ e.attributes ∧ ¬ SingleExpression a.value :=
  code_iff syn st o c rfl reported_boundaryValue

/-- **svelte-boundary.invalid-attribute-value, for one element**. -/
theorem boundary_value_at_iff (hd : DistinctPlaces c) {e : Element} {a : List Anc}
    (hp : Placed c e a) (hf : e.form = .special .boundary) :
    diag .svelte_boundary_invalid_attribute_value e.span ∈ check syn st o c ↔
      ∃ a, .attribute a ∈ e.attributes ∧ ¬ SingleExpression a.value :=
  (code_at_iff syn st o c rfl reported_boundaryValue hd hp).trans ⟨And.right, .intro hf⟩

/-! ## svelte-head.title.regular-elsewhere -/

/-- **svelte-head.title.regular-elsewhere, the two rules**: an element that is not a title element
    has neither of the two errors, whatever its attributes and content are. -/
theorem title_elsewhere (hd : DistinctPlaces c) {e : Element} {a : List Anc} (hp : Placed c e a)
    (ht : ¬ TitleElement a e) :
    diag .title_illegal_attribute e.span ∉ check syn st o c ∧
      diag .title_invalid_content e.span ∉ check syn st o c :=
  ⟨fun h => ht ((title_attributes_at_iff syn st o c hd hp).mp h).1,
    fun h => ht ((title_content_at_iff syn st o c hd hp).mp h).1⟩

/-- Where a `title` is not a title element (svelte-head.title.regular-elsewhere, "a `title` element
    anywhere else, for example inside an `svg` element in `svelte:head` or outside `svelte:head`"):
    exactly when none of its ancestors is decisive, or the nearest decisive one is a component or a
    regular element. -/
theorem not_titleElement_iff {anc : List Anc} {e : Element} (hf : e.form = .regular)
    (hn : e.name = "title") :
    ¬ TitleElement anc e ↔ PassedThrough Regular anc [] ∨
      ∃ inner a outer, anc = inner ++ a :: outer ∧
        (Regular a outer ∨ ∃ n as, a = .element .component n as) ∧
        PassedThrough Regular inner (a :: outer) := by
  have h0 : TitleElement anc e ↔ NearestHead Regular anc :=
    ⟨fun h => h.2.2, fun h => ⟨hf, hn, h⟩⟩
  rw [h0]
  clear h0
  induction anc with
  | nil => exact ⟨fun _ => .inl (passedThrough_nil _ _), fun _ => nearestHead_nil _⟩
  | cons a l ih =>
    rw [nearestHead_cons, passedThrough_cons, List.append_nil]
    by_cases hd : Decisive Regular a l
    · constructor
      · intro h
        rcases hd with h1 | h1 | h1
        · exact .inr ⟨[], a, l, rfl, .inl h1, passedThrough_nil _ _⟩
        · exact .inr ⟨[], a, l, rfl, .inr h1, passedThrough_nil _ _⟩
        · exact absurd (.inl h1) h
      · rintro (h | ⟨inner, b, outer, h, hk, hp⟩)
        · exact absurd hd h.1
        · cases inner with
          | nil =>
            cases h
            rintro (⟨_, _, rfl⟩ | h)
            · rcases hk with ⟨_, _, h, -⟩ | ⟨_, _, h⟩ <;> cases h
            · exact h.1 hd
          | cons b inner =>
            cases h; exact absurd hd ((passedThrough_cons _ _ _ _).mp hp).1
    · have hh : ¬ ∃ n as, a = .element (.special .head) n as := fun h => hd (.inr (.inr h))
      simp only [hh, hd, false_or, not_false_eq_true, true_and]
      refine ih.trans (or_congr Iff.rfl ⟨?_, ?_⟩)
      · rintro ⟨inner, b, outer, rfl, hk, hp⟩
        exact ⟨a :: inner, b, outer, rfl, hk, (passedThrough_cons _ _ _ _).mpr ⟨hd, hp⟩⟩
      · rintro ⟨inner, b, outer, h, hk, hp⟩
        cases inner with
        | nil => cases h; exact absurd (hk.elim .inl (.inr ∘ .inl)) hd
        | cons c inner =>
          cases h
          exact ⟨inner, b, outer, rfl, hk, ((passedThrough_cons _ _ _ _).mp hp).2⟩

/-- **svelte-head.title.regular-elsewhere, "it is a regular element"**: the rules of elements give a
    `title` that is not a title element exactly the diagnostics that they give the same element with
    any other tag name that has no rules of its own (`slot`, `textarea`, and `title` itself, are the
    names with such rules): the rules for regular elements. In every context, so for every
    component. -/
theorem title_elsewhere_regular (x : Ctx) (v : FragVisit) (ign : List String) (e : Element)
    (hf : e.form = .regular) (hn : e.name = "title") (ht : ¬ TitleElement v.ancestors e)
    (n : String) (h1 : n ≠ "title") (h2 : n ≠ "slot") (h3 : n ≠ "textarea") :
    x.elementDiags v ign e = x.elementDiags v ign { e with name := n } := by
  have ht' : Ctx.isTitleElement v.ancestors e = false := by
    rw [← Bool.not_eq_true, isTitleElement_iff]; exact ht
  obtain ⟨form, name, nsp, attrs, children, ending, sp⟩ := e
  simp only at hf hn
  subst hf; subst hn
  have h4 : Ctx.isTitleElement v.ancestors ⟨.regular, n, nsp, attrs, children, ending, sp⟩ = false := by
    simp [Ctx.isTitleElement, h1]
  have h5 : Ctx.isSlotElement v.ancestors ⟨.regular, n, nsp, attrs, children, ending, sp⟩ = false := by
    simp [Ctx.isSlotElement, h2]
  have h6 : Ctx.isSlotElement v.ancestors ⟨.regular, "title", nsp, attrs, children, ending, sp⟩ =
      false := by
    simp [Ctx.isSlotElement]
  have h7 : (n == "textarea") = false := by simpa using h3
  unfold Ctx.elementDiags Ctx.legacyElementDiags
  simp only [ht', h4, h5, h6, h7]
  rfl
end

end SvelteStatic.Pkg16SpecialElements02
