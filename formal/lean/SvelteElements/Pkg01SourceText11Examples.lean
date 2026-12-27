/-
  Annex D.12 (SvelteElements), work package 01-source-text-11: the hypotheses of the theorems can be satisfied, and
  what the functions of the subcommand give for small inputs. The components are

    <svelte:options css="injected" customRenderer="r" customElement="x-a" namespace="svg" accessors preserveWhitespace />

  (`full`) and a component without `<svelte:options>` (`empty`).
-/
import SvelteElements.Pkg01SourceText11Combine
import SvelteElements.Pkg01SourceText11Command

namespace SvelteElements.Pkg01SourceText11.Examples

open SvelteCore SvelteStatic SvelteStatic.Unified SvelteStatic.Pkg01SourceText11
open SvelteStatic.Pkg01SourceText09 (StaticValue)
open SvelteElements.Pkg22CustomRenderers01 (callArg optAttr)

/-- An attribute with a text value, or without a value. -/
def attr (name : String) (value : Option String) (a b : Nat) : Attribute :=
  { name, nameSpan := ⟨a, a + name.length⟩, span := ⟨a, b⟩
    value := match value with
      | some s => .chunks .double [.text s s ⟨a + name.length + 2, b - 1⟩]
      | none => .boolean }

def aCss := attr "css" (some "injected") 16 30
def aRenderer := attr "customRenderer" (some "r") 31 49
def aElement := attr "customElement" (some "x-a") 50 69
def aNamespace := attr "namespace" (some "svg") 70 85
def aAccessors := attr "accessors" none 86 95
def aSpace := attr "preserveWhitespace" none 96 114

def element : Element :=
  { form := .options, name := "svelte:options", nameSpan := ⟨1, 15⟩
    attributes := [.attribute aCss, .attribute aRenderer, .attribute aElement, .attribute aNamespace,
      .attribute aAccessors, .attribute aSpace]
    children := [], ending := .selfClosing, span := ⟨0, 117⟩ }

def comp (os : List Element) : Component :=
  { source := "", ts := false, scripts := [], styles := [], options := os, fragment := [] }
def full : Component := comp [element]
def empty : Component := comp []

def input (options : PVal) : Input :=
  { u := { «syntax» := { externals := [], fragments := [] }, «static» := { bound := [], sites := [] },
           codes := ({} : CodesTable).toJsCodes, compileOptions := .undefined }
    options, filename := "main.svelte" }

def opts (ps : List (String × PVal)) : PVal := .object (ps.map fun p => ⟨p.1, p.2⟩)
def val (v : OptValue) : PVal := .value v

/-! ## Faults -/

/-- `Valid`: an object without properties, and one with functions. -/
example : Valid (input (opts [])) := (validate_ok_iff _).mp ⟨_, rfl⟩
example (f g h : OptValue → OptValue) : Valid (input (opts [("css", .fn f), ("customElement", .fn g),
    ("experimental", .object [⟨"customRenderer", .fn h⟩])])) := (validate_ok_iff _).mp ⟨_, rfl⟩

/-- `UnknownName`: at the top level, in `experimental` and in `compatibility`, also with the value undefined. -/
example : UnknownName component (opts [("dev", val (.bool true)), ("foo", val .undefined)]) :=
  .top rfl (k := "foo") (by simp) (by decide) (by decide)
example : UnknownName module (opts [("experimental", .object [⟨"foo", val .null⟩])]) :=
  .experimental rfl (k := "foo") (by simp) (by decide) (by decide)
example : UnknownName component (opts [("compatibility", val (.object [⟨"foo", .null⟩]))]) :=
  .compatibility rfl rfl (k := "foo") (by simp) (by decide) (by decide)

/-- `BadOption`: null is no Boolean, and an object that is an array. -/
example : BadOption (validated component) (input (opts [("hmr", val .null)])).object :=
  .boolean (k := "hmr") (by decide) (by decide) (fun h => nomatch h) (fun _ h => nomatch h)
example : BadOption (validated module) (input (val .array)).object := .notObject fun _ h => nomatch h

/-- `BadRenderer`: `false`, and a relative path; `.r` is not one. -/
example : BadRenderer (.bool false) := ⟨nofun, nofun, nofun, nofun⟩
example : BadRenderer (.string "./r") :=
  ⟨nofun, nofun, nofun, fun _ h => by cases h; exact .inl ⟨"r", by decide⟩⟩
example : ¬BadRenderer (.string ".r") := fun h =>
  absurd ((relative_iff ".r").mpr (h.2.2.2 _ rfl)) (by decide +kernel)

/-- One fault only, so that the code of the rejection is determined (`Rejects`). -/
example : ∀ k, Fault component (input (opts [("tag", val .null)])).object k → k = .options_removed := by
  intro k h
  have rows : ∀ k' a, (k', a) ∈ component.rows → (input (opts [("tag", val .null)])).object.get k' = .undefined := by
    intro k' a hr
    refine oget_cons_ne (k := "tag") ?_ _ []
    rintro rfl
    have hm : "tag" ∈ Options.topRows.map (·.1) := List.mem_map_of_mem (f := (·.1)) hr
    exact absurd hm (by decide)
  cases h with
  | removed => rfl
  | notObject h => exact absurd rfl (h _)
  | @unrecognised ps p h hp hn =>
    cases h
    have hp : p ∈ [(⟨"tag", .null⟩ : OptProp)] := hp
    rw [List.mem_singleton] at hp
    subst hp; exact absurd (by decide) hn
  | value hr _ hd | nested hr _ hd => exact absurd (rows _ _ hr) hd

/-! ## Attributes and functions -/

example : optAttr full "css" = some aCss ∧ optAttr full "customRenderer" = some aRenderer ∧
    optAttr empty "css" = none := by decide +kernel
example (syn : JsSyntax) : StaticValue syn aNamespace.value (.string "svg") ∧
    StaticValue syn aAccessors.value (.boolean true) := ⟨.text rfl, .noValue⟩
example (syn : JsSyntax) : Plain syn full "accessors" ∧ Plain syn full "immutable" := by
  constructor <;> intro a h
  · cases show some aAccessors = some a by rw [← h]; decide +kernel
    exact ⟨true, rfl⟩
  · cases show none = some a by rw [← h]; decide +kernel
example : Distinct element.attributes := by
  simp [Distinct, element, attr, aCss, aRenderer, aElement, aNamespace, aAccessors, aSpace]

def call (f : OptValue → OptValue) : PVal := .fn f

/-- `CssBad`, `CeBad` and `RendererBad`, and the negations that `custom_element_function` and `renderer_function` need. -/
example : CssBad (opts [("css", call fun _ => .bool true)]) (callArg "a") empty ∧
    ¬CssBad (opts [("css", call fun _ => .bool true)]) (callArg "a") full ∧
    CeBad (opts [("customElement", call fun _ => .string "yes")]) (callArg "a") ∧
    ¬CeBad (opts []) (callArg "a") ∧
    RendererBad (opts [("experimental", .object [⟨"customRenderer", call fun _ => .undefined⟩])]) (callArg "a")
      empty := by
  refine ⟨⟨rfl, rfl⟩, fun h => ?_, rfl, fun h => (nomatch h), ⟨rfl, _, rfl, nofun, nofun⟩⟩
  exact absurd h.1 (by decide +kernel)

/-- A compilation that gets the record of ResolveComponentOptions, with the values of the element. -/
example : ∃ e, (compile (input (opts [("namespace", val (.string "mathml")),
    ("css", call fun _ => .bool true)])) full).effective = some e := ⟨_, rfl⟩

/-- `calls_filename`: a compilation with a call, with the option `filename` and without it. -/
example : ((compile (inputOf (input (opts [])).u (opts [("filename", val (.string "a.svelte")),
      ("css", call fun _ => .string "external")]) fun _ => []) empty).calls.map (·.arg),
    (compile (inputOf (input (opts [])).u (opts [("css", call fun _ => .string "external")]) fun _ => [])
      empty).calls.map (·.arg)) =
    ([.object [⟨"filename", .string "a.svelte"⟩]], [.object [⟨"filename", .string "(unknown)"⟩]]) := rfl

/-- `rejected_only`: a valid options object with a function whose result is not accepted. -/
example : Valid (input (opts [("css", call fun _ => .bool true)])) ∧
    Invalid (input (opts [("css", call fun _ => .bool true)])) empty := by
  have h : Valid (input (opts [("css", call fun _ => .bool true)])) := (validate_ok_iff _).mp ⟨_, rfl⟩
  exact ⟨h, (invalid_iff _ _ h).mpr (.inl ⟨rfl, rfl⟩)⟩

/-- `css_effective`: the value of the attribute. -/
example (syn : JsSyntax) : StaticValue syn aCss.value (.string "injected") := .text rfl

/-! ## What the subcommand gives -/

/-- The codes of all warnings, with one selector that is not used. -/
def warned (o : PVal) (c : Component) : List String :=
  let x : Selectors := { spans := [⟨0, 1⟩] }
  ((compileSource (input o) x c).warnings (fun _ => []) x).map (·.1)

#guard warned (opts [("hydratable", val .null)]) empty == ["options_removed_hydratable", "css_unused_selector"]
#guard warned (opts [("hydratable", val .null),
  ("warningFilter", call (byCode [("css_unused_selector", .null)] (.bool true)))]) empty == ["options_removed_hydratable"]
#guard warned (opts [("hydratable", val .null), ("css", val .null)]) empty == ["options_removed_hydratable"]

def codes (o : PVal) (c : Component) : List String := (compile (input o) c).diagnostics.map (·.code.name)
def called (o : PVal) (c : Component) : List String := (compile (input o) c).calls.map (·.option)

#guard codes (opts [("foo", val .null)]) empty == ["options_unrecognised"]
#guard codes (opts [("css", call fun _ => .bool true)]) empty == ["options_invalid_value"]
#guard called (opts [("customElement", call fun _ => .bool true), ("css", call fun _ => .string "external")]) empty ==
  ["css", "customElement"]
#guard called (opts [("customElement", call fun _ => .bool true), ("css", call fun _ => .string "external"),
  ("experimental", .object [⟨"customRenderer", call fun _ => .undefined⟩])]) full == ["customElement"]
#guard codes (opts [("accessors", val (.bool false)), ("hydratable", val .null),
  ("warningFilter", call (byCode [("options_removed_hydratable", .number "0")] (.string "x")))]) empty ==
  ["options_deprecated_accessors"]

end SvelteElements.Pkg01SourceText11.Examples
