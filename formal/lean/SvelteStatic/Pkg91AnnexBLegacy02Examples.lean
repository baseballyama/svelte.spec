/-
  Annex D.3 (SvelteStatic), package 91-annex-b-legacy-02: the hypotheses of the theorems can be
  satisfied together. Every example applies a theorem of the package to the component

      <C><slot name="Default" slot="default" /><D slot="default" /><p slot={h} /></C>{@render h()}

  which has two of the errors of the package (`slot_attribute_invalid` and `slot_default_duplicate`)
  and, unless it is a custom element, `slot_snippet_conflict`.
-/
import SvelteStatic.Pkg91AnnexBLegacy02Slots

namespace SvelteStatic.Pkg91AnnexBLegacy02.Examples

open SvelteCore
open SvelteStatic.Pkg15Components02 (ComponentLike)

def js (a b : Nat) (t : String) : Js := ⟨.expression, ⟨a, b⟩, t⟩

/-- Every expression is the identifier with its text. -/
def syn : JsSyntax where
  external _ _ _ _ := none
  shape f := .identifier f.text
  declarations _ := []
  references f := [⟨f.text, f.span, .read, 0, false⟩]
  topLevelAwait _ := false
  topLevel _ := []

def st : JsStatic where
  boundNames f := [⟨f.text, f.span⟩]
  site _ := ⟨[], .root, false, false⟩

/-- An attribute with a quoted text value. -/
def textAttr (n t : String) (a : Nat) : AttrItem :=
  .attribute ⟨n, ⟨a, a⟩, .chunks .double [.text t t ⟨a, a⟩], ⟨a, a⟩⟩

def el (f : ElementForm) (n : String) (as : List AttrItem) (cs : List Node) (a b : Nat) : Element :=
  ⟨f, n, ⟨a, a⟩, as, cs, .selfClosing, ⟨a, b⟩⟩

def slotE : Element := el .regular "slot" [textAttr "name" "Default" 9, textAttr "slot" "default" 24] [] 3 41
def childD : Element := el .component "D" [textAttr "slot" "default" 44] [] 41 61
def childP : Element :=
  el .regular "p" [.attribute ⟨"slot", ⟨64, 68⟩, .expression (js 70 71 "h") false ⟨69, 72⟩, ⟨64, 72⟩⟩] [] 61 75
def parent : Element := el .component "C" [] [.element slotE, .element childD, .element childP] 0 79
def render : RenderTag := ⟨js 88 91 "h", ⟨79, 94⟩⟩

def comp : Component where
  source := ""
  ts := false
  scripts := []
  styles := []
  options := []
  fragment := [.element parent, .renderTag render]

/-- The places of the component: the root, the content of `C`, and three empty contents. -/
theorem places {up : List Step} {ns : List Node} (h : FragAt comp up ns) :
    (up = [] ∧ ns = comp.fragment) ∨ (up = [⟨[], .element parent⟩] ∧ ns = parent.children) ∨ ns = [] := by
  induction h with
  | root => exact .inl ⟨rfl, rfl⟩
  | @nested up l r ms n _ hm ih =>
    rcases ih with ⟨rfl, hf⟩ | ⟨rfl, hf⟩ | hf
    · refine .inr ?_
      match l, hf with
      | [], hf => cases hf; obtain rfl := List.mem_singleton.mp hm; exact .inl ⟨rfl, rfl⟩
      | [_], hf => cases hf; cases hm
      | _ :: _ :: l, hf => simp [comp] at hf
    · refine .inr (.inr ?_)
      match l, hf with
      | [], hf => cases hf; exact List.mem_singleton.mp hm
      | [_], hf => cases hf; exact List.mem_singleton.mp hm
      | [_, _], hf => cases hf; exact List.mem_singleton.mp hm
      | _ :: _ :: _ :: l, hf => simp [parent, el] at hf
    · simp at hf

/-- The elements of the component, with their places. -/
theorem elements {up : List Step} {l : List Node} {e : Element} (h : Occurs comp up l e) :
    (up = [] ∧ l = [] ∧ e = parent) ∨ up = [⟨[], .element parent⟩] ∧
      ((l = [] ∧ e = slotE) ∨ (l = [.element slotE] ∧ e = childD) ∨
        (l = [.element slotE, .element childD] ∧ e = childP)) := by
  obtain ⟨r, h⟩ := h
  rcases places h with ⟨rfl, hf⟩ | ⟨rfl, hf⟩ | hf
  · match l, hf with
    | [], hf => cases hf; exact .inl ⟨rfl, rfl, rfl⟩
    | [_], hf => cases hf
    | _ :: _ :: l, hf => simp [comp] at hf
  · refine .inr ⟨rfl, ?_⟩
    match l, hf with
    | [], hf => cases hf; exact .inl ⟨rfl, rfl⟩
    | [_], hf => cases hf; exact .inr (.inl ⟨rfl, rfl⟩)
    | [_, _], hf => cases hf; exact .inr (.inr ⟨rfl, rfl⟩)
    | _ :: _ :: _ :: l, hf => simp [parent, el] at hf
  · simp at hf

theorem distinct : DistinctElements comp := by
  intro up l e up' l' e' h h' hs
  rcases elements h with ⟨rfl, rfl, rfl⟩ | ⟨rfl, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩ <;>
    rcases elements h' with ⟨rfl, rfl, rfl⟩ | ⟨rfl, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩ <;>
    first
      | exact ⟨rfl, rfl, rfl⟩
      | exact absurd hs (by decide)

theorem occ_parent : Occurs comp [] [] parent := ⟨_, .root⟩
def up1 : List Step := [⟨[], .element parent⟩]
theorem occ_slot : Occurs comp up1 [] slotE := occ_parent.child rfl
theorem occ_p : Occurs comp up1 [.element slotE, .element childD] childP := occ_parent.child rfl

theorem no_shadow : ¬ InShadowRoot (.element parent :: ([] : List Node)) := by
  rw [← inShadowRoot_iff]; decide

theorem slot_is : SlotElement (nodesOf up1) slotE := ⟨rfl, rfl, no_shadow⟩

/-- The slot element with the name `Default` and `slot="default"` has none of the errors, in both
    modes. -/
example (o : CheckOptions) :
    diag .slot_element_invalid_name_default slotE.span ∉ checkSlots syn st o comp ∧
      diag .slot_attribute_duplicate slotE.span ∉ checkSlots syn st o comp := by
  refine ⟨(slot_name_valid syn st o comp distinct occ_slot ?_).2,
    (slot_element_free syn st o comp distinct occ_slot slot_is).2.2.1⟩
  intro v hv
  have h : AttrIs slotE "name" (.chunks .double [.text "Default" "Default" ⟨9, 9⟩]) :=
    ⟨[], _, _, rfl, rfl, rfl, by simp⟩
  obtain rfl := attrIs_unique hv h
  exact ⟨"Default", ⟨_, _, rfl, .cons .nil⟩, by decide⟩

/-- The warning for the slot element is reported in runes mode and not in legacy mode. -/
example : diag .slot_element_deprecated slotE.span ∈ check syn st { runes := some true } comp ∧
    diag .slot_element_deprecated slotE.span ∉ check syn st { runes := some false } comp := by
  constructor
  · refine (slot_deprecated_iff syn st _ comp _).mpr ⟨rfl, ?_, _, _, _, occ_slot, rfl, slot_is, ?_⟩
    · rintro (h | ⟨oe, h, _⟩)
      · cases h
      · cases h
    · rintro (⟨x, h | ⟨s, hs, h⟩, _⟩ | h)
      · exact ignoreData_nil x h
      · cases List.mem_singleton.mp hs; exact ignoreData_nil x h
      · cases h
  · intro h; cases ((slot_deprecated_iff syn st _ comp _).mp h).1

/-- `<p slot={h}>` in a component is `slot_attribute_invalid`. -/
example (o : CheckOptions) : diag .slot_attribute_invalid childP.span ∈ check syn st o comp := by
  refine (slot_static_iff syn st o comp _).mpr ⟨up1, _, childP, .expression (js 70 71 "h") false ⟨69, 72⟩,
    occ_p, rfl, .inl rfl, ?_, ⟨_, _, rfl, .inl ⟨_, rfl, .inl rfl⟩⟩, ⟨[], _, _, rfl, rfl, rfl, by simp⟩, ?_⟩
  · rintro ⟨_, h, _⟩; exact absurd h (by decide)
  · rintro ⟨t, q, cs, h, _⟩; cases h

/-- `<D slot="default">` next to a slot element with `slot="default"` is `slot_default_duplicate`:
    the slot element is not a child with `slot="default"`, but it is another child. -/
example (o : CheckOptions) : diag .slot_default_duplicate parent.span ∈ checkSlots syn st o comp := by
  refine (slot_default_duplicate_iff syn st o comp _).mpr ⟨[], [], parent, occ_parent, rfl, .inl rfl,
    [.element slotE], .element childD, [.element childP], .element slotE, childD.span, rfl, ?_,
    by simp, ?_⟩
  · refine ⟨childD, .chunks .double [.text "default" "default" ⟨44, 44⟩], rfl, ?_,
      ⟨[], _, _, rfl, rfl, rfl, by simp⟩, ⟨_, _, rfl, .cons .nil⟩, rfl⟩
    rintro ⟨h, _⟩; cases h
  · exact defaultContent_forms _ _ (.inr (.inr (.inr (.inr (.inr (.inr ⟨slotE, rfl, .inr (.inr (.inl slot_is))⟩))))))

/-- The component has no reference to `$$slots`. -/
theorem no_ref (r : RefOcc) (h : r ∈ refOccs syn st comp) : r.name ≠ "$$slots" := by
  have : ∀ r ∈ (refOccs syn st comp).map RefOcc.name, r ≠ "$$slots" := by decide +kernel
  exact this _ (List.mem_map.mpr ⟨r, h, rfl⟩)

/-- The render tag and the slot element conflict unless the component is a custom element. -/
example (o : CheckOptions) :
    (∃ sp, diag .slot_snippet_conflict sp ∈ check syn st o comp) ↔ o.customElement = false := by
  have ha : ClassNamesApart syn st comp := by
    intro r hr
    simp [classRefOccs, st] at hr
  rw [conflict_iff syn st o comp ha]
  have hc : CustomElement syn o comp ↔ o.customElement = true := by
    constructor
    · rintro (h | ⟨oe, h, _⟩)
      · exact h
      · cases h
    · exact .inl
  constructor
  · rintro ⟨_, ⟨r, hr, hn, _⟩ | ⟨h, _⟩⟩
    · exact absurd hn (no_ref r hr)
    · rw [hc] at h; simpa using h
  · intro h
    exact ⟨⟨render, [], _, .root, by simp [comp]⟩, .inr ⟨by rw [hc, h]; simp, _, _, _, occ_slot, slot_is⟩⟩

/-- The hypotheses of `deprecated_each` hold for the slot element of the component. -/
example : diag .slot_element_deprecated slotE.span ∈ check syn st { runes := some true } comp := by
  refine (deprecated_each syn st _ comp rfl ?_ occ_slot rfl (by simp [comp])).1 ?_ slot_is
  · rintro cm ⟨up, ns, hf, hn⟩
    rcases places hf with ⟨_, rfl⟩ | ⟨_, rfl⟩ | rfl
    · simp [comp] at hn
    · simp [parent, el] at hn
    · cases hn
  · rintro (h | ⟨oe, h, _⟩)
    · cases h
    · cases h

/-- `<svelte:component this={h} slot="a" />` and `<p slot="a" />` at the top level. -/
def topC : Element := el (.special .component) "svelte:component"
  [textAttr "slot" "a" 5, .attribute ⟨"this", ⟨1, 2⟩, .expression (js 3 4 "h") false ⟨3, 4⟩, ⟨1, 4⟩⟩] [] 0 9
def topP : Element := el .regular "p" [textAttr "slot" "a" 11] [] 10 20
def top : Component := { comp with fragment := [.element topC, .element topP] }

theorem places_top {up : List Step} {ns : List Node} (h : FragAt top up ns) :
    ns = top.fragment ∨ ns = [] := by
  induction h with
  | root => exact .inl rfl
  | @nested up l r ms n _ hm ih =>
    rcases ih with ih | ih
    · match l, ih with
      | [], ih => cases ih; exact .inr (List.mem_singleton.mp hm)
      | [_], ih => cases ih; exact .inr (List.mem_singleton.mp hm)
      | _ :: _ :: l, ih => simp [top] at ih
    · simp at ih

/-- The `slot` attribute is an error on `<p>` and not on `svelte:component`, for which `check` alone
    reports it too. -/
example (o : CheckOptions) :
    diag .slot_attribute_invalid_placement topP.span ∈ checkSlots syn st o top ∧
      diag .slot_attribute_invalid_placement topC.span ∉ checkSlots syn st o top ∧
      diag .slot_attribute_invalid_placement topC.span ∈ check syn st o top := by
  have hm : Misplaced (nodesOf []) := .inl (by
    rintro ⟨near, o, far, h, _⟩; cases near <;> cases h)
  have hsn : ¬ ParentIs (nodesOf []) SnippetNode := by rintro ⟨_, _, h, _⟩; cases h
  have hP : Occurs top [] [.element topC] topP := ⟨[], .root⟩
  have hC : Occurs top [] [] topC := ⟨[.element topP], .root⟩
  refine ⟨(slot_placement_iff ..).mpr ⟨_, _, _, hP, rfl, .inl rfl, ?_, ?_, hsn, ?_, hm⟩, ?_,
    (check_placement_iff ..).mpr ⟨_, _, _, hC, rfl, .inr (.inr (.inl (.inr (.inl rfl)))),
      fragment_not_slot rfl, ?_, hsn, ⟨_, List.mem_cons_self, rfl⟩, hm⟩⟩
  · rintro ⟨_, h, _⟩; exact absurd h (by decide)
  · rintro (h | h | h) <;> cases h
  · exact ⟨_, List.mem_singleton.mpr rfl, rfl⟩
  · rw [slot_placement_iff]
    rintro ⟨up, l, e, ⟨r, hf⟩, hs, _, _, hc, _⟩
    rcases places_top hf with h | h
    · match l, h with
      | [], h => cases h; exact hc (.inr (.inl rfl))
      | [_], h => cases h; exact absurd hs (by decide)
      | _ :: _ :: l, h => simp [top] at h
    · simp at h
  · intro h; cases h

end SvelteStatic.Pkg91AnnexBLegacy02.Examples
