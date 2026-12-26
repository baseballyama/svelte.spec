/-
  Annex D.12 (SvelteElements), package 01-source-text-09: the hypotheses of the theorems of the
  package can be satisfied. The component of the examples is

    <svelte:options runes="true" foo customElement="x-a" customRenderer="r" accessors /><div><svelte:options /></div>

  (with a duplicate, a misplaced element and errors of attributes); `good` is the same without the
  second element, `runes="true"` and `foo`.
-/
import SvelteElements.Pkg01SourceText09Command

namespace SvelteElements.Pkg01SourceText09.Examples

open SvelteCore SvelteStatic SvelteStatic.Unified SvelteStatic.Pkg08Async01
open SvelteStatic.Pkg01SourceText09
open SvelteStatic.Pkg16SpecialElements01 (OptionsAt MoreThanOneOptions ElemAt DistinctSpans elemAt_iff
  subFragments)
open SvelteElements.Pkg22CustomRenderers01 (optAttr)

/-- An attribute with a text value, or without a value. -/
def attr (name : String) (value : Option String) (a b : Nat) : Attribute :=
  { name, nameSpan := ⟨a, a + name.length⟩, span := ⟨a, b⟩
    value := match value with
      | some s => .chunks .double [.text s s ⟨a + name.length + 2, b - 1⟩]
      | none => .boolean }

def options (attributes : List AttrItem) (a b : Nat) : Element :=
  { form := .options, name := "svelte:options", nameSpan := ⟨a + 1, a + 15⟩, attributes
    children := [], ending := .selfClosing, span := ⟨a, b⟩ }

def aRunes := attr "runes" (some "true") 16 28
def aFoo := attr "foo" none 29 32
def aElement := attr "customElement" (some "x-a") 33 52
def aRenderer := attr "customRenderer" (some "r") 53 71
def aAccessors := attr "accessors" none 72 81

def o1 : Element := options
  [.attribute aRunes, .attribute aFoo, .attribute aElement, .attribute aRenderer, .attribute aAccessors] 0 84
def o2 : Element := options [] 89 107
def box : Element :=
  { form := .regular, name := "div", nameSpan := ⟨85, 88⟩, attributes := []
    children := [.element o2], ending := .endTag, span := ⟨84, 113⟩ }

def comp (os : List Element) (fragment : List Node) : Component :=
  { source := "", ts := false, scripts := [], styles := [], options := os, fragment }

def bad : Component := comp [o1] [.element box]
def good : Component := comp [options [.attribute aElement, .attribute aAccessors] 0 84] []

/-- An input with the compile options `co`. -/
def input (co : List OptProp) (filtered : List String := []) : UInput :=
  { «syntax» := { externals := [], fragments := [] }, «static» := { bound := [], sites := [] },
    codes := ({} : CodesTable).toJsCodes, compileOptions := .object co, filtered }

/-! ## The hypotheses about positions -/

example : DistinctItems bad := by
  intro e he e' he' it hi it' hi' hs
  simp only [bad, comp, List.mem_singleton] at he he'
  subst he; subst he'
  simp only [o1, options, List.mem_cons, List.not_mem_nil, or_false] at hi hi'
  rcases hi with rfl | rfl | rfl | rfl | rfl <;> rcases hi' with rfl | rfl | rfl | rfl | rfl <;>
    first | rfl | (exact absurd hs (by decide))

example : NoDuplicateNames o1 := by unfold NoDuplicateNames; decide +kernel

theorem bad_positions {p : List Nat} {e : Element} (h : ElemAt bad.fragment p e) :
    (p = [0] ∧ e = box) ∨ (p = [0, 0, 0] ∧ e = o2) := by
  rcases elemAt_iff.mp h with ⟨i, rfl, hg⟩ | ⟨i, n, q, rfl, h1, k, fs, p, rfl, h2, h3⟩
  · cases i with
    | zero => exact .inl ⟨rfl, by simpa [bad, comp, eq_comm] using hg⟩
    | succ => simp [bad, comp] at hg
  · cases i with
    | succ => cases h1
    | zero =>
      cases h1
      cases k with
      | succ => cases h2
      | zero =>
        cases h2
        rcases elemAt_iff.mp h3 with ⟨i, rfl, hg⟩ | ⟨i, n, q, rfl, h1, k, fs, p, rfl, h2, h3⟩
        · cases i with
          | zero => cases hg; exact .inr ⟨rfl, rfl⟩
          | succ => cases hg
        · cases i with
          | succ => cases h1
          | zero =>
            cases h1
            cases k with
            | succ => cases h2
            | zero =>
              cases h2
              cases h3 with
              | here h => simp [o2, options] at h
              | nested h9 => simp [o2, options] at h9

theorem bad_distinct : DistinctSpans bad := by
  constructor
  · intro p q e e' h h' hs
    rcases bad_positions h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
      rcases bad_positions h' with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
      first | rfl | (exact absurd hs (by decide))
  · intro p e h e' he'
    simp only [bad, comp, List.mem_singleton] at he'
    subst he'
    rcases bad_positions h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> decide

/-- The two `<svelte:options>` elements, at the top level and in the `div`. -/
example : OptionsAt bad (.inl 0) o1 ∧ OptionsAt bad (.inr [0, 0, 0]) o2 ∧ MoreThanOneOptions bad := by
  have h1 : OptionsAt bad (.inl 0) o1 := rfl
  have h2 : OptionsAt bad (.inr [0, 0, 0]) o2 := ⟨.nested (n := .element box) rfl rfl (.here rfl), rfl⟩
  exact ⟨h1, h2, _, _, _, _, (by simp), h1, h2⟩

/-- `content_iff`: different elements at the top level have different positions. -/
example : ∀ e ∈ bad.options, ∀ e' ∈ bad.options, e.span = e'.span → e = e' := by
  intro e he e' he' _
  simp only [bad, comp, List.mem_singleton] at he he'
  rw [he, he']

/-! ## The values -/

/-- The accepted values of `customRenderer`, and one that is not accepted. -/
example (syn : JsSyntax) (e : Js) (sp : Span) (h : syn.bareShape e = .literal .null) :
    RendererValue syn (.expression e false sp) none ∧ RendererValue syn aRenderer.value (some "r") ∧
      ∀ r, ¬RendererValue syn .boolean r := by
  refine ⟨.null rfl h, .text rfl, fun r h => ?_⟩
  cases h with
  | text h => cases h
  | string h => cases h
  | null h => cases h

/-- `runes="true"` has the value `"true"`, and `accessors` has the value **true**. -/
example (syn : JsSyntax) : StaticValue syn aRunes.value (.string "true") ∧
    StaticValue syn aAccessors.value (.boolean true) := ⟨.text rfl, .noValue⟩

/-- `customElement="x-a"` is an accepted value. -/
example (syn : JsSyntax) : Pkg00Front07.ValidValue syn aElement.value :=
  .tag rfl ((Pkg00Front07.validateTagName_iff "x-a").mp (by decide +kernel))

/-! ## The options -/

example : optAttr bad "customRenderer" = some aRenderer := by decide +kernel
example : effectiveOption (.object []) = some false := rfl
example : aAccessors.span ≠ noSpan := by decide
/-- The empty String is accepted as the value of the option and is not set. -/
example : Options.accepts .customRenderer (.string "") = true ∧ (OptValue.string "").truthy = false :=
  ⟨by decide +kernel, by decide +kernel⟩

/-! ## What the subcommand gives -/

def codes (u : UInput) (c : Component) : List String := (diagnostics u c).map (·.code.name)
def first (u : UInput) (c : Component) : Option String := (optionsError u c).map (fun d => (UDiag.ofX d).code.name)

-- every error of `bad`, and the one it is rejected with
#guard ["svelte_meta_duplicate", "svelte_meta_invalid_placement", "svelte_options_unknown_attribute",
  "svelte_options_invalid_attribute_value", "svelte_options_customrenderer_disabled",
  "options_missing_custom_element"].all (codes (input []) bad).contains
#guard first (input []) bad == some "svelte_meta_duplicate"
-- the first error in source order: `runes="true"` before `foo`
#guard first (input []) (comp [o1] []) == some "svelte_options_invalid_attribute_value"
#guard first (input []) (comp [{ o1 with attributes := o1.attributes.reverse }] []) ==
  some "svelte_options_unknown_attribute"
-- the warnings (`accessors_iff`, `missing_custom_element_iff`): runes mode, the option, `warningFilter`
#guard codes (input [⟨"runes", .bool true⟩]) good ==
  ["options_deprecated_accessors", "options_missing_custom_element"]
#guard codes (input []) good == ["options_missing_custom_element"]
#guard codes (input [⟨"customElement", .bool true⟩]) good == []
#guard codes (input [] ["options_missing_custom_element"]) good == []
#guard first (input []) good == none

end SvelteElements.Pkg01SourceText09.Examples
