/-
  Annex D.3 (SvelteStatic), package 91-annex-b-legacy-02: the notions of the early errors and
  warnings of slot elements, `slot` attributes, `svelte:fragment`, `svelte:component` and
  `svelte:self` (sec-slot-element-early-errors, sec-slot-element-warnings,
  sec-slot-attribute-early-errors, sec-legacy-svelte-fragment, sec-legacy-dynamic-components), in
  the words of the requirements, and the rules of one element.

  The conditions are stated on the place of an element (`Pkg91AnnexBLegacy02Walk.lean`): its parent,
  its ancestors and its siblings are nodes of the template. `Reported` lists the conditions, one
  constructor for each code. `mem_elementDiags_iff` proves that `Ctx.elementDiags`, the rules of
  one element in `check`, gives the codes of the package exactly under these conditions. The
  theorems about `check` are in `Pkg91AnnexBLegacy02Check.lean`.
-/
import SvelteStatic.Pkg15Components02
import SvelteStatic.Pkg16SpecialElements02
import SvelteStatic.Pkg91AnnexBLegacy02Clean
import SvelteStatic.Pkg91AnnexBLegacy02Walk

namespace SvelteStatic.Pkg91AnnexBLegacy02

open SvelteCore
open SvelteStatic.Pkg15Components02 (ComponentLike form_beq mem_ite)

/-! ## The notions of the requirements -/

/-- The start tag of `e` has an attribute named `n` (sec-attributes-syntax). -/
def HasAttr (e : Element) (n : String) : Prop := ∃ a, .attribute a ∈ e.attributes ∧ a.name = n

/-- `v` is the value of the attribute named `n` of `e`: the first one, because a second attribute
    with the same name is an early error of its own or, for `this`, an attribute like any other
    (attr.duplicate). -/
def AttrIs (e : Element) (n : String) (v : AttrValue) : Prop :=
  ∃ l a r, e.attributes = l ++ .attribute a :: r ∧ a.name = n ∧ a.value = v ∧
    ∀ a', .attribute a' ∈ l → a'.name ≠ n

/-- `t` is the text of the chunks: every chunk is a text (sec-attributes-syntax). -/
inductive TextChunks : List Chunk → String → Prop
  | nil : TextChunks [] ""
  | cons {raw data t : String} {sp : Span} {cs : List Chunk} : TextChunks cs t →
      TextChunks (.text raw data sp :: cs) (data ++ t)

/-- The value is the text `t`. The other values are "no value or a value that is not text": a
    boolean attribute, an expression value, and a value with an expression chunk, quoted or not
    (legacy.slot.early.name, legacy.slot-attr.early.static). -/
def IsText (v : AttrValue) (t : String) : Prop := ∃ q cs, v = .chunks q cs ∧ TextChunks cs t

/-- The element `o`, which the nodes `outer` contain, is a **regular element**: ClassifyElement
    (sec-classifyelement) does not make it a slot element, a title element, a component or a special
    element. `Pkg16SpecialElements02.regular_unique` proves that this is the only relation that
    satisfies ClassifyElement. -/
def RegularElement (o : Element) (outer : List Node) : Prop :=
  Pkg16SpecialElements02.Regular (ancOf (.element o)) (outer.map ancOf)

/-- One of the nodes around the element is a regular element with an attribute named
    `shadowrootmode` (sec-slot-element). A slot element with that attribute is not one
    (sec-classifyelement). -/
def InShadowRoot (around : List Node) : Prop :=
  ∃ inner o outer, around = inner ++ .element o :: outer ∧ RegularElement o outer ∧
    HasAttr o "shadowrootmode"

/-- A **slot element** (sec-slot-element): a `slot` element that is not inside a regular element with
    an attribute named `shadowrootmode`. `around` are the nodes that contain it. -/
def SlotElement (around : List Node) (e : Element) : Prop :=
  e.form = .regular ∧ e.name = "slot" ∧ ¬ InShadowRoot around

/-- The parent satisfies `P` (`around` is innermost first). -/
def ParentIs (around : List Node) (P : Node → Prop) : Prop := ∃ n rest, around = n :: rest ∧ P n

/-- A component, `svelte:component` or `svelte:self` (sec-slot-attribute: a component element). -/
def ComponentNode (n : Node) : Prop := ∃ e, n = .element e ∧ ComponentLike e

/-- A snippet block (sec-snippet-block). -/
def SnippetNode (n : Node) : Prop := ∃ b, n = .snippetBlock b

/-- "a regular element, `svelte:element`, component, `svelte:component`, `svelte:self` or
    `svelte:fragment`" (sec-slot-attribute-early-errors). -/
def TakesSlot (e : Element) : Prop :=
  e.form = .regular ∨ e.form = .special .element ∨ ComponentLike e ∨ e.form = .special .fragment

/-- An ancestor that can be the owner of a `slot` attribute: "a component, `svelte:component`,
    `svelte:self`, `svelte:element` or a custom element (a regular element whose name contains a
    hyphen or that has an `is` attribute)" (sec-slot-attribute-early-errors). -/
def CanOwn (e : Element) : Prop :=
  ComponentLike e ∨ e.form = .special .element ∨
    e.form = .regular ∧ ('-' ∈ e.name.toList ∨ HasAttr e "is")

/-- `o` is the **owner**: the nearest ancestor that can own a `slot` attribute. `near` are the
    ancestors before it, so `near = []` says that `o` is the parent
    (sec-slot-attribute-early-errors). -/
def Owner (around near : List Node) (o : Element) : Prop :=
  ∃ far, around = near ++ .element o :: far ∧ CanOwn o ∧ ∀ e, .element e ∈ near → ¬ CanOwn e

/-- "if owner does not exist, or if owner is a component, `svelte:component` or `svelte:self` that is
    not the parent" (legacy.slot-attr.early.placement). -/
def Misplaced (around : List Node) : Prop :=
  (¬ ∃ near o, Owner around near o) ∨ ∃ near o, Owner around near o ∧ ComponentLike o ∧ near ≠ []

/-- A node is an element, other than a slot element, whose `slot` attribute is the text `t`.
    `around` are the nodes that contain it (legacy.slot-attr.early.duplicate,
    legacy.slot-attr.slot-element). -/
def SlotText (around : List Node) (n : Node) (t : String) (sp : Span) : Prop :=
  ∃ e v, n = .element e ∧ ¬ SlotElement around e ∧ AttrIs e "slot" v ∧ IsText v t ∧ e.span = sp

/-- "an item other than an attribute, a spread attribute or a `let:` directive"
    (legacy.slot.early.attribute). -/
def BadSlotItem (i : AttrItem) : Prop :=
  (∀ a, i ≠ .attribute a) ∧ (∀ ex sp, i ≠ .spread ex sp) ∧ ∀ d, i = .directive d → d.kind ≠ .let_

/-- "an item other than an attribute or a `let:` directive" (legacy.fragment.early.attribute). -/
def BadFragmentItem (i : AttrItem) : Prop :=
  (∀ a, i ≠ .attribute a) ∧ ∀ d, i = .directive d → d.kind ≠ .let_

/-- An if block, an each block, a snippet block or a component element
    (legacy.svelte-self.early.placement). -/
def SelfOk (n : Node) : Prop :=
  (∃ b, n = .ifBlock b) ∨ (∃ b, n = .eachBlock b) ∨ SnippetNode n ∨ ComponentNode n

/-- "a single expression": written `{e}`, `"{e}"` or `'{e}'`, or an attribute shorthand
    (legacy.svelte-component.early.invalid-this). -/
def OneExpression (v : AttrValue) : Prop :=
  (∃ e sh sp, v = .expression e sh sp) ∨ ∃ q e sp, v = .chunks q [.expression e sp]

/-- The conditions of the requirements, for an element `e` in the nodes `around`; `runes` says that
    the component is in runes mode, `custom` that it is a custom element, and `sup` which warnings
    the `svelte-ignore` comments of the template suppress for `e`. The conditions of
    `slot_snippet_conflict` (about the whole component) and `slot_default_duplicate` are in
    `Pkg91AnnexBLegacy02Check.lean`. -/
inductive Reported (runes custom : Prop) (sup : Code → Prop) (around : List Node) (e : Element) :
    Diagnostic → Prop
  /-- legacy.slot.early.name -/
  | name {v : AttrValue} : SlotElement around e → AttrIs e "name" v → (¬ ∃ t, IsText v t) →
      Reported runes custom sup around e (diag .slot_element_invalid_name e.span)
  /-- legacy.slot.early.name-default -/
  | nameDefault {v : AttrValue} : SlotElement around e → AttrIs e "name" v → IsText v "default" →
      Reported runes custom sup around e (diag .slot_element_invalid_name_default e.span)
  /-- legacy.slot.early.attribute -/
  | item {i : AttrItem} : SlotElement around e → i ∈ e.attributes → BadSlotItem i →
      Reported runes custom sup around e (diag .slot_element_invalid_attribute e.span)
  /-- legacy.slot.deprecated -/
  | slotDeprecated : runes → ¬ custom → SlotElement around e → ¬ sup .slot_element_deprecated →
      Reported runes custom sup around e (diag .slot_element_deprecated e.span)
  /-- legacy.slot-attr.early.static -/
  | slotStatic {v : AttrValue} : TakesSlot e → ¬ SlotElement around e →
      ParentIs around (fun n => ComponentNode n ∨ SnippetNode n) → AttrIs e "slot" v →
      (¬ ∃ t, IsText v t) → Reported runes custom sup around e (diag .slot_attribute_invalid e.span)
  /-- the rule of `check` for legacy.slot-attr.early.placement, which does not except
      `svelte:component` and `svelte:self` (`placements` does) -/
  | slotPlacement : TakesSlot e → ¬ SlotElement around e → e.form ≠ .component →
      ¬ ParentIs around SnippetNode → HasAttr e "slot" → Misplaced around →
      Reported runes custom sup around e (diag .slot_attribute_invalid_placement e.span)
  /-- legacy.slot-attr.early.duplicate, at the later child -/
  | slotDuplicate {l m r : List Node} {n n' : Node} {t : String} {sp sp' : Span} :
      ComponentLike e → e.children = l ++ n :: (m ++ n' :: r) →
      SlotText (.element e :: around) n t sp → SlotText (.element e :: around) n' t sp' →
      Reported runes custom sup around e (diag .slot_attribute_duplicate sp')
  /-- legacy.fragment.early.placement -/
  | fragmentPlacement : e.form = .special .fragment →
      (¬ ParentIs around (fun n => ∃ p, n = .element p ∧
        (p.form = .component ∨ p.form = .special .component))) →
      Reported runes custom sup around e (diag .svelte_fragment_invalid_placement e.span)
  /-- legacy.fragment.early.attribute -/
  | fragmentItem {i : AttrItem} : e.form = .special .fragment → i ∈ e.attributes →
      BadFragmentItem i →
      Reported runes custom sup around e (diag .svelte_fragment_invalid_attribute e.span)
  /-- legacy.svelte-component.early.missing-this -/
  | missingThis : e.form = .special .component → ¬ HasAttr e "this" →
      Reported runes custom sup around e (diag .svelte_component_missing_this e.span)
  /-- legacy.svelte-component.early.invalid-this -/
  | invalidThis {v : AttrValue} : e.form = .special .component → AttrIs e "this" v →
      ¬ OneExpression v →
      Reported runes custom sup around e (diag .svelte_component_invalid_this e.span)
  /-- legacy.svelte-component.deprecated -/
  | componentDeprecated : runes → e.form = .special .component →
      ¬ sup .svelte_component_deprecated →
      Reported runes custom sup around e (diag .svelte_component_deprecated e.span)
  /-- legacy.svelte-self.early.placement -/
  | selfPlacement : e.form = .special .self → (∀ n ∈ around, ¬ SelfOk n) →
      Reported runes custom sup around e (diag .svelte_self_invalid_placement e.span)
  /-- legacy.svelte-self.deprecated -/
  | selfDeprecated : runes → e.form = .special .self → ¬ sup .svelte_self_deprecated →
      Reported runes custom sup around e (diag .svelte_self_deprecated e.span)

/-! ## The functions of the model compute these notions -/

theorem attrValueOf_eq_some {e : Element} {n : String} {v : AttrValue} :
    Ctx.attrValueOf e.attributes n = some v ↔ AttrIs e n v := by
  unfold AttrIs
  generalize e.attributes = items
  induction items with
  | nil => simp [Ctx.attrValueOf]
  | cons i items ih =>
    by_cases h : ∃ a, i = .attribute a ∧ a.name = n
    · obtain ⟨a, rfl, h⟩ := h
      have hv : Ctx.attrValueOf (.attribute a :: items) n = some a.value := by
        simp [Ctx.attrValueOf, h]
      rw [hv, Option.some.injEq]
      constructor
      · intro hv; exact ⟨[], a, items, rfl, h, hv, by simp⟩
      · rintro ⟨l, b, r, hl, h1, h2, h3⟩
        cases l with
        | nil => cases hl; exact h2
        | cons j l => cases hl; exact absurd h (h3 a List.mem_cons_self)
    · have hi : Ctx.attrValueOf (i :: items) n = Ctx.attrValueOf items n := by
        cases i with
        | «attribute» a =>
          have : a.name ≠ n := fun h' => h ⟨a, rfl, h'⟩
          simp [Ctx.attrValueOf, this]
        | _ => simp [Ctx.attrValueOf]
      rw [hi, ih]
      constructor
      · rintro ⟨l, a, r, rfl, h1, h2, h3⟩
        refine ⟨i :: l, a, r, rfl, h1, h2, ?_⟩
        intro a' ha'
        rcases List.mem_cons.mp ha' with rfl | ha'
        · intro h'; exact h ⟨a', rfl, h'⟩
        · exact h3 a' ha'
      · rintro ⟨l, a, r, hl, h1, h2, h3⟩
        cases l with
        | nil => cases hl; exact absurd ⟨a, rfl, h1⟩ h
        | cons j l =>
          cases hl
          exact ⟨l, a, r, rfl, h1, h2, fun a' ha' => h3 a' (List.mem_cons_of_mem _ ha')⟩

theorem attrIs_unique {e : Element} {n : String} {v w : AttrValue} (h : AttrIs e n v)
    (h' : AttrIs e n w) : v = w := by
  rw [← attrValueOf_eq_some] at h h'; rw [h] at h'; exact Option.some.inj h'

theorem hasAttr_iff_exists {e : Element} {n : String} : HasAttr e n ↔ ∃ v, AttrIs e n v := by
  constructor
  · rintro ⟨a, ha, h⟩
    have : Ctx.attrValueOf e.attributes n ≠ none := by
      unfold Ctx.attrValueOf
      intro hn
      rw [List.findSome?_eq_none_iff] at hn
      have := hn _ ha
      simp [h] at this
    obtain ⟨v, hv⟩ := Option.ne_none_iff_exists'.mp this
    exact ⟨v, attrValueOf_eq_some.mp hv⟩
  · rintro ⟨v, l, a, r, h, h1, _⟩
    exact ⟨a, by rw [h]; simp, h1⟩

theorem attrValueOf_eq_none {e : Element} {n : String} :
    Ctx.attrValueOf e.attributes n = none ↔ ¬ HasAttr e n := by
  rw [hasAttr_iff_exists, ← Option.not_isSome_iff_eq_none, Option.isSome_iff_exists]
  simp only [attrValueOf_eq_some]

theorem attrNames_contains {items : List AttrItem} {n : String} (hn : n ≠ defaultSlotMark) :
    (attrNames items).contains n = true ↔ ∃ a, .attribute a ∈ items ∧ a.name = n := by
  unfold attrNames
  simp only [List.contains_iff_mem, List.mem_append, List.mem_filterMap]
  constructor
  · rintro (⟨i, hi, h⟩ | ⟨i, hi, h⟩)
    · split at h
      · cases h; exact ⟨_, hi, rfl⟩
      · cases h
    · split at h
      · split at h
        · cases h; exact absurd rfl hn
        · cases h
      · cases h
  · rintro ⟨a, ha, h⟩; exact .inl ⟨_, ha, by simp [h]⟩

theorem textChunks_iff {cs : List Chunk} {t : String} : TextChunks cs t ↔
    (∀ c ∈ cs, ∃ raw d sp, c = .text raw d sp) ∧
      t = String.join (cs.filterMap (fun | .text _ d _ => some d | _ => none)) := by
  induction cs generalizing t with
  | nil =>
    constructor
    · intro h; cases h; exact ⟨by simp, rfl⟩
    · rintro ⟨_, rfl⟩; exact .nil
  | cons c cs ih =>
    constructor
    · intro h
      cases h with
      | cons h =>
        obtain ⟨h1, rfl⟩ := ih.mp h
        refine ⟨?_, by simp [String.join_cons]⟩
        intro c hc
        rcases List.mem_cons.mp hc with rfl | hc
        · exact ⟨_, _, _, rfl⟩
        · exact h1 c hc
    · rintro ⟨h, rfl⟩
      obtain ⟨raw, d, sp, rfl⟩ := h c List.mem_cons_self
      have := TextChunks.cons (raw := raw) (data := d) (sp := sp)
        (ih.mpr ⟨fun c hc => h c (List.mem_cons_of_mem _ hc), rfl⟩)
      simpa [String.join_cons] using this

theorem valueText_iff {v : AttrValue} {t : String} : Ctx.valueText? v = some t ↔ IsText v t := by
  unfold Ctx.valueText? IsText
  cases v with
  | boolean => simp
  | expression => simp
  | chunks q cs =>
    simp only [AttrValue.chunks.injEq]
    have hall : cs.all (fun | .text .. => true | _ => false) = true ↔
        ∀ c ∈ cs, ∃ raw d sp, c = .text raw d sp := by
      rw [List.all_eq_true]
      refine forall_congr' fun c => imp_congr_right fun _ => ?_
      cases c <;> simp
    constructor
    · intro h
      split at h
      · rename_i ha
        exact ⟨q, cs, ⟨rfl, rfl⟩, textChunks_iff.mpr ⟨hall.mp ha, (Option.some.inj h).symm⟩⟩
      · cases h
    · rintro ⟨_, _, ⟨rfl, rfl⟩, h⟩
      obtain ⟨h1, rfl⟩ := textChunks_iff.mp h
      exact ite_eq_left (hall.mpr h1)

theorem valueText_none {v : AttrValue} : Ctx.valueText? v = none ↔ ¬ ∃ t, IsText v t := by
  rw [← Option.not_isSome_iff_eq_none, Option.isSome_iff_exists]
  simp only [valueText_iff]

theorem isText_unique {v : AttrValue} {t t' : String} (h : IsText v t) (h' : IsText v t') :
    t = t' := by
  rw [← valueText_iff] at h h'; rw [h] at h'; exact Option.some.inj h'

theorem oneExpression_iff (v : AttrValue) : v.singleExpression?.isSome = true ↔ OneExpression v := by
  unfold OneExpression AttrValue.singleExpression?
  constructor
  · intro h
    split at h
    · exact .inl ⟨_, _, _, rfl⟩
    · exact .inr ⟨_, _, _, rfl⟩
    · cases h
  · rintro (⟨_, _, _, rfl⟩ | ⟨_, _, _, rfl⟩) <;> rfl

theorem oneExpression_none (v : AttrValue) :
    v.singleExpression?.isNone = true ↔ ¬ OneExpression v := by
  rw [← oneExpression_iff]; cases v.singleExpression? <;> simp

theorem mem_ite_nil {c : Prop} [Decidable c] {l : List Diagnostic} {d : Diagnostic} :
    d ∈ (if c then [] else l) ↔ ¬ c ∧ d ∈ l := by
  split <;> simp_all

theorem componentForm_iff (e : Element) : Ctx.isComponentForm e.form = true ↔ ComponentLike e := by
  simp only [Ctx.isComponentForm, ComponentLike, Bool.or_eq_true, form_beq, or_assoc]

theorem inShadowRoot_iff (around : List Node) :
    (Ctx.enclosing (around.map ancOf)).1 = true ↔ InShadowRoot around := by
  rw [← (Pkg16SpecialElements02.enclosing_iff (R := Pkg16SpecialElements02.Regular)
    (fun _ _ _ _ => Iff.rfl) _).1]
  constructor
  · rintro ⟨l, n, as, r, h, hs, hr⟩
    obtain ⟨inner, rest, rfl, -, h2⟩ := List.map_eq_append_iff.mp h
    obtain ⟨o, outer, rfl, ho, rfl⟩ := List.map_eq_cons_iff.mp h2
    cases o with
    | element o =>
      refine ⟨inner, o, outer, rfl, ?_, ?_⟩
      · unfold RegularElement; rw [ho]; exact hr
      · simp only [ancOf, Anc.element.injEq] at ho
        refine (attrNames_contains (by decide)).mp ?_
        rw [ho.2.2]; exact List.contains_iff_mem.mpr hs
    | _ => simp [ancOf] at ho
  · rintro ⟨inner, o, outer, rfl, hr, hs⟩
    obtain ⟨n, as, h, -⟩ := id hr
    refine ⟨inner.map ancOf, n, as, outer.map ancOf, ?_, ?_, ?_⟩
    · rw [List.map_append, List.map_cons, h]
    · simp only [ancOf, Anc.element.injEq] at h
      rw [← h.2.2]
      exact List.contains_iff_mem.mp ((attrNames_contains (by decide)).mpr hs)
    · rw [← h]; exact hr

theorem slotElement_iff {around : List Node} {e : Element} :
    Ctx.isSlotElement (around.map ancOf) e = true ↔ SlotElement around e := by
  unfold Ctx.isSlotElement SlotElement
  rw [Bool.and_eq_true, Bool.and_eq_true, form_beq, beq_iff_eq, Bool.not_eq_true',
    ← Bool.not_eq_true, and_assoc, inShadowRoot_iff]

theorem kind_snippet (k : FragKind) : (k == .snippetBody) = true ↔ k = .snippetBody := by
  cases k <;> first | exact ⟨fun _ => rfl, fun _ => rfl⟩ | exact ⟨(fun h => by cases h), (fun h => by cases h)⟩

/-- What the walk knows about the parent when it is an element. -/
theorem parent_form {up : List Step} {v : FragVisit} (hk : Knows up v) (p : ElementForm → Bool) :
    (match v.kind with | .children f _ _ => some f | _ => none).any p = true ↔
      ∃ o rest, nodesOf up = .element o :: rest ∧ p o.form = true := by
  have h := hk.parent
  cases hn : nodesOf up with
  | nil => rw [hn] at h; simp only at h; rw [h]; simp
  | cons n rest =>
    rw [hn] at h
    simp only at h
    cases n with
    | element o => simp only [KindOf] at h; rw [h]; simp
    | snippetBlock b => simp only [KindOf] at h; rw [h]; simp
    | _ =>
      simp only [KindOf] at h
      cases hv : v.kind with
      | children f nm s => exact absurd hv (h.1 f nm s)
      | _ => simp

theorem parent_component {up : List Step} {v : FragVisit} (hk : Knows up v) :
    (match v.kind with | .children f _ _ => some f | _ => none).any Ctx.isComponentForm = true ↔
      ParentIs (nodesOf up) ComponentNode := by
  rw [parent_form hk]
  constructor
  · rintro ⟨o, rest, h, h'⟩; exact ⟨_, rest, h, o, rfl, (componentForm_iff o).mp h'⟩
  · rintro ⟨_, rest, h, o, rfl, h'⟩; exact ⟨o, rest, h, (componentForm_iff o).mpr h'⟩

theorem parent_snippet {up : List Step} {v : FragVisit} (hk : Knows up v) :
    (v.kind == .snippetBody) = true ↔ ParentIs (nodesOf up) SnippetNode := by
  rw [kind_snippet]
  have h := hk.parent
  cases hn : nodesOf up with
  | nil =>
    rw [hn] at h; simp only at h; rw [h]
    exact ⟨(fun h => by cases h), (by rintro ⟨n, r, h, _⟩; cases h)⟩
  | cons n rest =>
    rw [hn] at h
    simp only at h
    have hs : ParentIs (n :: rest) SnippetNode ↔ SnippetNode n := by
      constructor
      · rintro ⟨_, _, h, h'⟩; cases h; exact h'
      · exact fun h => ⟨_, _, rfl, h⟩
    rw [hs]
    cases n with
    | snippetBlock b => exact ⟨fun _ => ⟨b, rfl⟩, fun _ => h⟩
    | element o =>
      simp only [KindOf] at h; rw [h]
      exact ⟨fun h => (by cases h), by rintro ⟨_, h⟩; cases h⟩
    | _ => exact ⟨fun h' => absurd h' h.2, by rintro ⟨_, h⟩; cases h⟩

/-- `isOwner` of the model, on the ancestors that the walk records. -/
def ownerAnc : Anc → Bool
  | .element f n attrs => Ctx.isComponentForm f || f == .special .element ||
      (f == .regular && (n.contains '-' || attrs.contains "is"))
  | _ => false

theorem ownerAnc_element (e : Element) : ownerAnc (ancOf (.element e)) = true ↔ CanOwn e := by
  simp only [ownerAnc, ancOf, CanOwn, Bool.or_eq_true, Bool.and_eq_true, componentForm_iff,
    form_beq, String.contains_char_eq, decide_eq_true_eq, or_assoc]
  rw [attrNames_contains (by decide)]
  rfl

theorem ownerAnc_node {n : Node} (h : ownerAnc (ancOf n) = true) : ∃ o, n = .element o := by
  cases n <;> first | exact ⟨_, rfl⟩ | cases h

/-- The owner is what `find?` finds in the ancestors of the walk. -/
theorem owner_iff {around : List Node} {a : Anc} :
    (around.map ancOf).find? ownerAnc = some a ↔
      ∃ near o, Owner around near o ∧ a = ancOf (.element o) := by
  rw [List.find?_eq_some_iff_append]
  constructor
  · rintro ⟨h1, as, bs, h2, h3⟩
    obtain ⟨near, r, rfl, rfl, h4⟩ := List.map_eq_append_iff.mp h2
    obtain ⟨n, far, rfl, rfl, rfl⟩ := List.map_eq_cons_iff.mp h4
    obtain ⟨o, rfl⟩ := ownerAnc_node h1
    refine ⟨near, o, ⟨far, rfl, (ownerAnc_element o).mp h1, ?_⟩, rfl⟩
    intro e he hc
    have := h3 _ (List.mem_map.mpr ⟨_, he, rfl⟩)
    rw [(ownerAnc_element e).mpr hc] at this; cases this
  · rintro ⟨near, o, ⟨far, rfl, h1, h2⟩, rfl⟩
    refine ⟨(ownerAnc_element o).mpr h1, near.map ancOf, far.map ancOf, by simp, ?_⟩
    intro a ha
    obtain ⟨n, hn, rfl⟩ := List.mem_map.mp ha
    rw [Bool.not_eq_true', ← Bool.not_eq_true]
    intro h
    obtain ⟨e, rfl⟩ := ownerAnc_node h
    exact h2 e hn ((ownerAnc_element e).mp h)

theorem owner_unique {around near near' : List Node} {o o' : Element} (h : Owner around near o)
    (h' : Owner around near' o') : near = near' ∧ o = o' := by
  obtain ⟨far, h1, h2, h3⟩ := h
  obtain ⟨far', h1', h2', h3'⟩ := h'
  rw [h1] at h1'
  rcases List.append_eq_append_iff.mp h1' with ⟨as, rfl, h⟩ | ⟨as, rfl, h⟩
  · cases as with
    | nil => simp at h; exact ⟨by simp, h.1⟩
    | cons a as => cases h; exact absurd h2 (h3' o (by simp))
  · cases as with
    | nil => simp at h; exact ⟨by simp, h.1.symm⟩
    | cons a as => cases h; exact absurd h2' (h3 o' (by simp))

/-- The rule of the model for the owner is the condition of legacy.slot-attr.early.placement. -/
theorem misplaced_iff {up : List Step} {v : FragVisit} (hk : Knows up v) (dg d : Diagnostic) :
    d ∈ (match v.ancestors.find? ownerAnc with
      | none => [dg]
      | some (.element f _ _) =>
        if Ctx.isComponentForm f &&
          !((match v.kind with | .children f _ _ => some f | _ => none).isSome &&
            v.ancestors.head?.any ownerAnc) then [dg] else []
      | some _ => []) ↔ Misplaced (nodesOf up) ∧ d = dg := by
  rw [hk.ancestors]
  cases hf : ((nodesOf up).map ancOf).find? ownerAnc with
  | none =>
    have : ¬ ∃ near o, Owner (nodesOf up) near o := by
      rintro ⟨near, o, h⟩
      rw [owner_iff.mpr ⟨near, o, h, rfl⟩] at hf; cases hf
    simp [Misplaced, this]
  | some a =>
    obtain ⟨near, o, ho, rfl⟩ := owner_iff.mp hf
    have hpar : ((match v.kind with | .children f _ _ => some f | _ => none).isSome &&
        ((nodesOf up).map ancOf).head?.any ownerAnc) = true ↔ near = [] := by
      obtain ⟨far, h1, h2, h3⟩ := ho
      have hp := parent_form hk (fun _ => true)
      have hs : ∀ q : Option ElementForm, q.any (fun _ => true) = q.isSome := by
        intro q; cases q <;> rfl
      rw [hs] at hp
      rw [Bool.and_eq_true, hp, h1]
      cases near with
      | nil =>
        simp only [List.nil_append, List.cons.injEq, List.map_cons, List.head?_cons, iff_true]
        exact ⟨⟨o, far, ⟨rfl, rfl⟩, trivial⟩, (ownerAnc_element o).mpr h2⟩
      | cons n near =>
        simp only [List.cons_append, List.map_cons, List.head?_cons, Option.any_some, reduceCtorEq,
          iff_false]
        rintro ⟨_, h⟩
        obtain ⟨e, rfl⟩ := ownerAnc_node h
        exact h3 e List.mem_cons_self ((ownerAnc_element e).mp h)
    have hm : Misplaced (nodesOf up) ↔ ComponentLike o ∧ near ≠ [] := by
      constructor
      · rintro (h | ⟨near', o', h, h1, h2⟩)
        · exact absurd ⟨near, o, ho⟩ h
        · obtain ⟨rfl, rfl⟩ := owner_unique h ho; exact ⟨h1, h2⟩
      · rintro ⟨h1, h2⟩; exact .inr ⟨near, o, ho, h1, h2⟩
    simp only [ancOf]
    rw [mem_ite, Bool.and_eq_true, componentForm_iff, Bool.not_eq_true', ← Bool.not_eq_true, hm]
    exact and_congr_left' (and_congr_right fun _ => not_congr hpar)

/-- `dups` of the model reports the second of two children with the same text. -/
theorem mem_dups {d : Diagnostic} : ∀ (l : List (String × Span)) (seen : List String),
    d ∈ Ctx.legacyElementDiags.dups l seen ↔ ∃ a t sp b, l = a ++ (t, sp) :: b ∧
      (t ∈ seen ∨ ∃ sp', (t, sp') ∈ a) ∧ d = diag .slot_attribute_duplicate sp
  | [], seen => by simp [Ctx.legacyElementDiags.dups]
  | (t, s) :: rest, seen => by
    rw [Ctx.legacyElementDiags.dups, List.mem_append, mem_dups rest, mem_ite, List.contains_iff_mem]
    constructor
    · rintro (⟨h, hd⟩ | ⟨a, t', sp, b, rfl, h, hd⟩)
      · exact ⟨[], t, s, rest, rfl, .inl h, hd⟩
      · refine ⟨(t, s) :: a, t', sp, b, rfl, ?_, hd⟩
        rcases h with h | ⟨sp', h⟩
        · rcases List.mem_cons.mp h with rfl | h
          · exact .inr ⟨s, List.mem_cons_self⟩
          · exact .inl h
        · exact .inr ⟨sp', List.mem_cons_of_mem _ h⟩
    · rintro ⟨a, t', sp, b, hl, h, hd⟩
      cases a with
      | nil => cases hl; exact .inl ⟨h.resolve_right (by simp), hd⟩
      | cons p a =>
        cases hl
        refine .inr ⟨a, t', sp, b, rfl, ?_, hd⟩
        rcases h with h | ⟨sp', h⟩
        · exact .inl (List.mem_cons_of_mem _ h)
        · rcases List.mem_cons.mp h with h | h
          · cases h; exact .inl List.mem_cons_self
          · exact .inr ⟨sp', h⟩

theorem childSlotText_iff {around : List Node} {n : Node} {t : String} {sp : Span} :
    Ctx.childSlotText (around.map ancOf) n = some (t, sp) ↔ SlotText around n t sp := by
  unfold SlotText
  cases n with
  | element ch =>
    simp only [Ctx.childSlotText, Node.element.injEq]
    by_cases hs : Ctx.isSlotElement (around.map ancOf) ch = true
    · rw [ite_eq_left hs]
      constructor
      · intro h; cases h
      · rintro ⟨e, v, rfl, h, _⟩; exact absurd (slotElement_iff.mp hs) h
    · rw [ite_eq_right hs]
      cases ha : Ctx.attrValueOf ch.attributes "slot" with
      | none =>
        constructor
        · intro h; cases h
        · rintro ⟨e, v, rfl, _, h, _⟩; rw [attrValueOf_eq_some.mpr h] at ha; cases ha
      | some v =>
        simp only [Option.map_eq_some_iff, Prod.mk.injEq]
        constructor
        · rintro ⟨_, h, rfl, rfl⟩
          exact ⟨ch, v, rfl, fun h => hs (slotElement_iff.mpr h), attrValueOf_eq_some.mp ha,
            valueText_iff.mp h, rfl⟩
        · rintro ⟨e, w, rfl, _, h1, h2, rfl⟩
          rw [attrValueOf_eq_some.mpr h1] at ha; cases ha
          exact ⟨t, valueText_iff.mpr h2, rfl, rfl⟩
  | _ =>
    simp only [Ctx.childSlotText, reduceCtorEq, false_and, exists_false]

/-- The later of two children with the same text in their `slot` attributes. -/
theorem duplicate_iff {around : List Node} {ns : List Node} {d : Diagnostic} :
    d ∈ Ctx.legacyElementDiags.dups (ns.filterMap (Ctx.childSlotText (around.map ancOf))) [] ↔
      ∃ l n m n' r t sp sp', ns = l ++ n :: (m ++ n' :: r) ∧ SlotText around n t sp ∧
        SlotText around n' t sp' ∧ d = diag .slot_attribute_duplicate sp' := by
  rw [mem_dups]
  constructor
  · rintro ⟨a, t, sp', b, h, h1, rfl⟩
    obtain ⟨p, r, rfl, rfl, h2⟩ := List.filterMap_eq_append_iff.mp h
    obtain ⟨m, n', r', rfl, _, h3, _⟩ := List.filterMap_eq_cons_iff.mp h2
    obtain ⟨sp, h1⟩ := h1.resolve_left (by simp)
    obtain ⟨n, hn, h4⟩ := List.mem_filterMap.mp h1
    obtain ⟨l, q, rfl⟩ := List.append_of_mem hn
    exact ⟨l, n, q ++ m, n', r', t, sp, sp', by simp, childSlotText_iff.mp h4,
      childSlotText_iff.mp h3, rfl⟩
  · rintro ⟨l, n, m, n', r, t, sp, sp', rfl, h1, h2, rfl⟩
    rw [← childSlotText_iff] at h1 h2
    refine ⟨(l ++ n :: m).filterMap (Ctx.childSlotText (around.map ancOf)), t, sp',
      r.filterMap (Ctx.childSlotText (around.map ancOf)), ?_, .inr ⟨sp, ?_⟩, rfl⟩
    · have : l ++ n :: (m ++ n' :: r) = (l ++ n :: m) ++ n' :: r := by simp
      rw [this, List.filterMap_append, List.filterMap_cons_some h2]
    · exact List.mem_filterMap.mpr ⟨n, by simp, h1⟩

/-! ## The rules of one element -/

theorem takesSlot_iff (e : Element) :
    (e.form == .regular || e.form == .special .element || e.form == .component ||
      e.form == .special .component || e.form == .special .self ||
      e.form == .special .fragment) = true ↔ TakesSlot e := by
  simp only [TakesSlot, ComponentLike, Bool.or_eq_true, form_beq, or_assoc]

theorem kind_bne (a b : DirectiveKind) : (a != b) = true ↔ a ≠ b := by
  cases a <;> cases b <;> decide

theorem badSlotItem_iff (items : List AttrItem) :
    items.any (fun | .attribute _ | .spread .. => false
                   | .directive d => d.kind != .let_ | .attach .. => true) = true ↔
      ∃ i ∈ items, BadSlotItem i := by
  rw [List.any_eq_true]
  refine exists_congr fun i => and_congr_right fun _ => ?_
  cases i <;> simp [BadSlotItem, kind_bne]

theorem badFragmentItem_iff (items : List AttrItem) :
    items.any (fun | .attribute _ => false | .directive d => d.kind != .let_ | _ => true) = true ↔
      ∃ i ∈ items, BadFragmentItem i := by
  rw [List.any_eq_true]
  refine exists_congr fun i => and_congr_right fun _ => ?_
  cases i <;> simp [BadFragmentItem, kind_bne]

theorem selfOk_iff (around : List Node) :
    (around.map ancOf).any (fun
      | .block k => k == .if_ || k == .each || k == .snippet
      | .element f _ _ => Ctx.isComponentForm f) = true ↔ ∃ n ∈ around, SelfOk n := by
  rw [List.any_eq_true]
  constructor
  · rintro ⟨_, h, h'⟩
    obtain ⟨n, hn, rfl⟩ := List.mem_map.mp h
    refine ⟨n, hn, ?_⟩
    cases n with
    | element e => exact .inr (.inr (.inr ⟨e, rfl, (componentForm_iff e).mp h'⟩))
    | ifBlock b => exact .inl ⟨b, rfl⟩
    | eachBlock b => exact .inr (.inl ⟨b, rfl⟩)
    | snippetBlock b => exact .inr (.inr (.inl ⟨b, rfl⟩))
    | _ => cases h'
  · rintro ⟨n, hn, h⟩
    refine ⟨_, List.mem_map.mpr ⟨n, hn, rfl⟩, ?_⟩
    rcases h with ⟨b, rfl⟩ | ⟨b, rfl⟩ | ⟨b, rfl⟩ | ⟨e, rfl, h⟩
    · rfl
    · rfl
    · rfl
    · exact (componentForm_iff e).mpr h

theorem mem_warn {ign : List String} {code : Code} {sp : Span} {d : Diagnostic} :
    d ∈ Ctx.warn ign code sp ↔ code.name ∉ ign ∧ d = diag code sp := by
  unfold Ctx.warn
  by_cases h : code.name ∈ ign <;> simp [h]

theorem fragment_not_slot {around : List Node} {e : Element} {k : SpecialKind}
    (h : e.form = .special k) : ¬ SlotElement around e := by
  rintro ⟨h', _⟩; rw [h] at h'; cases h'

/-- The rules of Annex B for one element, both directions, for the codes of the package that
    `Ctx.legacyElementDiags` gives. -/
theorem mem_legacyElementDiags_iff (x : Ctx) {up : List Step} {v : FragVisit} (hk : Knows up v)
    (ign : List String) (e : Element) (d : Diagnostic) (hw : watched d.code = true) :
    d ∈ x.legacyElementDiags v ign e ↔
      Reported (x.runes = true) (x.isCustomElement = true) (fun c => c.name ∈ ign) (nodesOf up) e d ∧
        d.code ≠ .svelte_component_deprecated ∧ d.code ≠ .svelte_self_deprecated := by
  have no : ∀ {l : List Diagnostic}, Clean l → d ∈ l → False := fun h hd => by
    have := h d hd; rw [hw] at this; cases this
  have hsl : Ctx.isSlotElement v.ancestors e = true ↔ SlotElement (nodesOf up) e := by
    rw [hk.ancestors]; exact slotElement_iff
  unfold Ctx.legacyElementDiags
  dsimp only
  simp only [List.mem_append, or_assoc]
  constructor
  · rintro (hd | hd | hd | hd | hd | hd | hd | hd)
    · -- slot elements
      split at hd
      · cases hd
      rename_i hs
      have hs := hsl.mp (by simpa using hs)
      simp only [List.mem_append, or_assoc] at hd
      rcases hd with hd | hd | hd
      · split at hd
        · rename_i val hv
          have hv := attrValueOf_eq_some.mp hv
          split at hd
          · rename_i ht
            obtain rfl := List.mem_singleton.mp hd
            exact ⟨.name hs hv (valueText_none.mp ht), by simp [diag], by simp [diag]⟩
          · rename_i t ht
            obtain ⟨h1, rfl⟩ := mem_ite.mp hd
            rw [beq_iff_eq] at h1; subst h1
            exact ⟨.nameDefault hs hv (valueText_iff.mp ht), by simp [diag], by simp [diag]⟩
        · cases hd
      · obtain ⟨h1, rfl⟩ := mem_ite.mp hd
        obtain ⟨i, hi, h1⟩ := (badSlotItem_iff _).mp h1
        exact ⟨.item hs hi h1, by simp [diag], by simp [diag]⟩
      · split at hd
        · rename_i h
          rw [Bool.and_eq_true, Bool.not_eq_true', ← Bool.not_eq_true] at h
          obtain ⟨h1, rfl⟩ := mem_warn.mp hd
          exact ⟨.slotDeprecated h.1 h.2 hs h1, by simp [diag], by simp [diag]⟩
        · cases hd
    · -- the slot attribute
      split at hd
      · cases hd
      rename_i hs
      have hs := fun h => hs (hsl.mpr h)
      split at hd
      · cases hd
      rename_i ht
      rw [Bool.not_eq_true', ← Bool.not_eq_true, Decidable.not_not, takesSlot_iff] at ht
      split at hd
      · cases hd
      rename_i val hv
      have hv := attrValueOf_eq_some.mp hv
      rcases List.mem_append.mp hd with hd | hd
      · obtain ⟨h1, rfl⟩ := mem_ite.mp hd
        rw [Bool.and_eq_true, Bool.or_eq_true, Option.isNone_iff_eq_none, valueText_none] at h1
        refine ⟨.slotStatic ht hs ?_ hv h1.2, by simp [diag], by simp [diag]⟩
        rcases h1.1 with h | h
        · obtain ⟨n, r, h2, h3⟩ := (parent_component hk).mp h; exact ⟨n, r, h2, .inl h3⟩
        · obtain ⟨n, r, h2, h3⟩ := (parent_snippet hk).mp h; exact ⟨n, r, h2, .inr h3⟩
      · split at hd
        · cases hd
        rename_i h1
        rw [Bool.or_eq_true, form_beq, not_or] at h1
        obtain ⟨h2, rfl⟩ := (misplaced_iff hk _ d).mp hd
        exact ⟨.slotPlacement ht hs h1.1 (fun h => h1.2 ((parent_snippet hk).mpr h))
          (hasAttr_iff_exists.mpr ⟨_, hv⟩) h2, by simp [diag], by simp [diag]⟩
    · -- the children of a component element
      split at hd
      · cases hd
      rename_i hc
      have hc := (componentForm_iff e).mp (by simpa using hc)
      rcases List.mem_append.mp hd with hd | hd
      · have hd : d ∈ Ctx.legacyElementDiags.dups (e.children.filterMap
            (Ctx.childSlotText ((Node.element e :: nodesOf up).map ancOf))) [] := by
          rw [hk.ancestors] at hd; exact hd
        obtain ⟨l, n, m, n', r, t, sp, sp', h1, h2, h3, rfl⟩ := duplicate_iff.mp hd
        exact ⟨.slotDuplicate hc h1 h2 h3, by simp [diag], by simp [diag]⟩
      · obtain ⟨_, rfl⟩ := mem_ite.mp hd; cases hw
    · -- svelte:fragment
      split at hd
      · cases hd
      rename_i hf
      rw [bne, Bool.not_eq_true', ← Bool.not_eq_true, Decidable.not_not, form_beq] at hf
      rcases List.mem_append.mp hd with hd | hd
      · obtain ⟨hp, hd⟩ := mem_ite_nil.mp hd
        obtain rfl := List.mem_singleton.mp hd
        refine ⟨.fragmentPlacement hf ?_, by simp [diag], by simp [diag]⟩
        rintro ⟨n, r, h1, p, rfl, h2⟩
        exact hp ((parent_form hk (fun f => f == .component || f == .special .component)).mpr
          ⟨p, r, h1, by simpa only [Bool.or_eq_true, form_beq] using h2⟩)
      · obtain ⟨h1, rfl⟩ := mem_ite.mp hd
        obtain ⟨i, hi, h1⟩ := (badFragmentItem_iff _).mp h1
        exact ⟨.fragmentItem hf hi h1, by simp [diag], by simp [diag]⟩
    · exact (no (by clean92) hd).elim
    · exact (no (by clean92) hd).elim
    · -- svelte:component
      split at hd
      · cases hd
      rename_i hf
      rw [bne, Bool.not_eq_true', ← Bool.not_eq_true, Decidable.not_not, form_beq] at hf
      split at hd
      · rename_i hv
        obtain rfl := List.mem_singleton.mp hd
        exact ⟨.missingThis hf (attrValueOf_eq_none.mp hv), by simp [diag], by simp [diag]⟩
      · rename_i val hv
        obtain ⟨h1, rfl⟩ := mem_ite.mp hd
        refine ⟨.invalidThis hf (attrValueOf_eq_some.mp hv) ?_, by simp [diag], by simp [diag]⟩
        exact (oneExpression_none val).mp h1
    · -- svelte:self
      obtain ⟨h1, rfl⟩ := mem_ite.mp hd
      rw [Bool.and_eq_true, form_beq, Bool.not_eq_true', ← Bool.not_eq_true, hk.ancestors] at h1
      exact ⟨.selfPlacement h1.1 (fun n hn h => h1.2 ((selfOk_iff _).mpr ⟨n, hn, h⟩)),
        by simp [diag], by simp [diag]⟩
  · rintro ⟨h, h1, h2⟩
    cases h with
    | name hs hv ht =>
      refine .inl ?_
      rw [ite_eq_right (by simpa using hsl.mpr hs)]
      refine List.mem_append_left _ (List.mem_append_left _ ?_)
      rw [attrValueOf_eq_some.mpr hv]; simp only
      rw [valueText_none.mpr ht]
      exact List.mem_singleton.mpr rfl
    | nameDefault hs hv ht =>
      refine .inl ?_
      rw [ite_eq_right (by simpa using hsl.mpr hs)]
      refine List.mem_append_left _ (List.mem_append_left _ ?_)
      rw [attrValueOf_eq_some.mpr hv]; simp only
      rw [valueText_iff.mpr ht]
      exact mem_ite.mpr ⟨rfl, rfl⟩
    | item hs hi h =>
      refine .inl ?_
      rw [ite_eq_right (by simpa using hsl.mpr hs)]
      exact List.mem_append_left _ (List.mem_append_right _
        (mem_ite.mpr ⟨(badSlotItem_iff _).mpr ⟨_, hi, h⟩, rfl⟩))
    | slotDeprecated hr hc hs hn =>
      refine .inl ?_
      rw [ite_eq_right (by simpa using hsl.mpr hs)]
      refine List.mem_append_right _ ?_
      rw [ite_eq_left (by simp [hr, hc])]
      exact mem_warn.mpr ⟨hn, rfl⟩
    | @slotStatic val ht hs hp hv hn =>
      refine .inr (.inl ?_)
      rw [ite_eq_right (fun h => hs (hsl.mp h)),
        ite_eq_right (by rw [(takesSlot_iff e).mpr ht]; decide), attrValueOf_eq_some.mpr hv]
      refine List.mem_append_left _ (mem_ite.mpr ⟨?_, rfl⟩)
      rw [Bool.and_eq_true, Bool.or_eq_true, Option.isNone_iff_eq_none, valueText_none]
      refine ⟨?_, hn⟩
      obtain ⟨n, r, h3, h4 | h4⟩ := hp
      · exact .inl ((parent_component hk).mpr ⟨n, r, h3, h4⟩)
      · exact .inr ((parent_snippet hk).mpr ⟨n, r, h3, h4⟩)
    | slotPlacement ht hs hf hp hv hm =>
      refine .inr (.inl ?_)
      obtain ⟨val, hv⟩ := hasAttr_iff_exists.mp hv
      rw [ite_eq_right (fun h => hs (hsl.mp h)),
        ite_eq_right (by rw [(takesSlot_iff e).mpr ht]; decide), attrValueOf_eq_some.mpr hv]
      refine List.mem_append_right _ ?_
      rw [ite_eq_right (by
        rw [Bool.or_eq_true, form_beq]
        exact fun h => h.elim hf (fun h => hp ((parent_snippet hk).mp h)))]
      exact (misplaced_iff hk _ _).mpr ⟨hm, rfl⟩
    | @slotDuplicate l m r n n' t sp sp' hc hch h3 h4 =>
      refine .inr (.inr (.inl ?_))
      rw [ite_eq_right (by simpa using (componentForm_iff e).mpr hc)]
      refine List.mem_append_left _ ?_
      have hd := duplicate_iff.mpr ⟨l, n, m, n', r, t, sp, sp', hch, h3, h4, rfl⟩
      rw [hk.ancestors]; exact hd
    | fragmentPlacement hf hp =>
      refine .inr (.inr (.inr (.inl ?_)))
      rw [ite_eq_right (by rw [hf]; decide)]
      refine List.mem_append_left _ ?_
      rw [ite_eq_right (fun h => by
        obtain ⟨p, r, h3, h4⟩ :=
          (parent_form hk (fun f => f == .component || f == .special .component)).mp h
        exact hp ⟨_, r, h3, p, rfl, by simpa only [Bool.or_eq_true, form_beq] using h4⟩)]
      exact List.mem_singleton.mpr rfl
    | fragmentItem hf hi h =>
      refine .inr (.inr (.inr (.inl ?_)))
      rw [ite_eq_right (by rw [hf]; decide)]
      exact List.mem_append_right _ (mem_ite.mpr ⟨(badFragmentItem_iff _).mpr ⟨_, hi, h⟩, rfl⟩)
    | missingThis hf hn =>
      refine .inr (.inr (.inr (.inr (.inr (.inr (.inl ?_))))))
      rw [ite_eq_right (by rw [hf]; decide), attrValueOf_eq_none.mpr hn]
      exact List.mem_singleton.mpr rfl
    | invalidThis hf hv hn =>
      refine .inr (.inr (.inr (.inr (.inr (.inr (.inl ?_))))))
      rw [ite_eq_right (by rw [hf]; decide), attrValueOf_eq_some.mpr hv]
      exact mem_ite.mpr ⟨(oneExpression_none _).mpr hn, rfl⟩
    | selfPlacement hf hn =>
      refine .inr (.inr (.inr (.inr (.inr (.inr (.inr ?_))))))
      refine mem_ite.mpr ⟨?_, rfl⟩
      rw [Bool.and_eq_true, form_beq, Bool.not_eq_true', ← Bool.not_eq_true, hk.ancestors]
      refine ⟨hf, fun h => ?_⟩
      obtain ⟨n, h3, h4⟩ := (selfOk_iff _).mp h
      exact hn n h3 h4
    | componentDeprecated => exact absurd rfl h1
    | selfDeprecated => exact absurd rfl h2

/-- **The rules of one element, both directions**: a diagnostic with one of the watched codes is
    among those of `Ctx.elementDiags` exactly when `Reported` gives it. -/
theorem mem_elementDiags_iff (x : Ctx) {up : List Step} {v : FragVisit} (hk : Knows up v)
    (ign : List String) (e : Element) (d : Diagnostic) (hw : watched d.code = true) :
    d ∈ x.elementDiags v ign e ↔
      Reported (x.runes = true) (x.isCustomElement = true) (fun c => c.name ∈ ign) (nodesOf up) e d := by
  have no : ∀ {l : List Diagnostic}, Clean l → d ∈ l → False := fun h hd => by
    have := h d hd; rw [hw] at this; cases this
  have hl := mem_legacyElementDiags_iff x hk ign e d hw
  have hdir : Clean (Ctx.directiveDiags e) := by unfold Ctx.directiveDiags; clean92
  unfold Ctx.elementDiags
  dsimp only
  constructor
  · intro hd
    rcases List.mem_append.mp hd with hd | hd
    rotate_left
    · exact (hl.mp hd).1
    rcases List.mem_append.mp hd with hd | hd
    rotate_left
    · exact (no hdir hd).elim
    iterate 9
      rcases List.mem_append.mp hd with hd | hd
      rotate_left
      · exact (no (by clean92) hd).elim
    rcases List.mem_append.mp hd with hd | hd
    rotate_left
    · exact (no (by clean92) hd).elim
    split at hd
    any_goals (refine (no ?_ hd).elim; clean92; done)
    · rename_i hf
      split at hd
      · rename_i hr
        obtain ⟨h1, rfl⟩ := mem_warn.mp hd
        exact .componentDeprecated hr hf h1
      · cases hd
    · rename_i hf
      split at hd
      · rename_i hr
        obtain ⟨h1, rfl⟩ := mem_warn.mp hd
        exact .selfDeprecated hr hf h1
      · cases hd
  · intro h
    by_cases h1 : d.code = .svelte_component_deprecated
    · cases h <;> try cases h1
      rename_i hr hf hn
      iterate 12 refine List.mem_append_left _ ?_
      rw [hf]; dsimp only
      rw [ite_eq_left hr]; exact mem_warn.mpr ⟨hn, rfl⟩
    by_cases h2 : d.code = .svelte_self_deprecated
    · cases h <;> try cases h2
      rename_i hr hf hn
      iterate 12 refine List.mem_append_left _ ?_
      rw [hf]; dsimp only
      rw [ite_eq_left hr]; exact mem_warn.mpr ⟨hn, rfl⟩
    exact List.mem_append_right _ (hl.mpr ⟨h, h1, h2⟩)

end SvelteStatic.Pkg91AnnexBLegacy02
