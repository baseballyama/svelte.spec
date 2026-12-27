/-
  Annex D.12 (SvelteElements), package 00-front-12: the compile errors of a component that depend on
  the compile options, the structure of the component, the HTML structure, the template tags, the
  attributes, custom renderers, TypeScript and the style sheets, with the conditions of the clauses
  (conformance.compiler.reject, conformance.compiler.error-code).

  The theorems are about codes: positions are implementation-defined (sec-diagnostic-codes).
-/
import SvelteStatic.Pkg00Front12Runes
import SvelteStatic.Pkg00Front12Rules
import SvelteStatic.Pkg11Bindings03
import SvelteStatic.Pkg10TemplateTags03Rules
import SvelteStatic.Pkg02Markup06Rules
import SvelteStatic.Pkg02Markup07Reqs
import SvelteStatic.Pkg12Events06
import SvelteStatic.Pkg08Async01
import SvelteStatic.Pkg04State01Usage
import SvelteStatic.Pkg01SourceText11
import SvelteStyle.Pkg17Styling03Source
import SvelteElements.Pkg01SourceText10
import SvelteElements.Pkg22CustomRenderers02Restrict

namespace SvelteElements.Pkg00Front12

open SvelteCore SvelteStatic SvelteStatic.Unified SvelteStatic.Es
open SvelteStatic.Pkg06Props01 (xctx)

/-- The code `k` is among the diagnostics `ds`, at any position. -/
def Has (ds : List UDiag) (k : UCode) : Prop := ∃ s, (⟨k, s⟩ : UDiag) ∈ ds

/-- `Has` for the diagnostics of the extended model. -/
theorem has_ofX {l : List XDiagnostic} {k : XCode} :
    Has (l.map UDiag.ofX) (.ext k) ↔ ∃ s, xdiag k s ∈ l := by
  unfold Has
  refine exists_congr fun s => ?_
  rw [List.mem_map]
  constructor
  · rintro ⟨⟨a, sp⟩, h1, h2⟩
    cases a <;> simp only [UDiag.ofX] at h2 <;> cases h2
    exact h1
  · intro h; exact ⟨_, h, rfl⟩

/-- `Has` for the diagnostics of `check`. -/
theorem has_ofBase {l : List Diagnostic} {k : Code} :
    Has (l.map UDiag.ofBase) (.base k) ↔ ∃ s, diag k s ∈ l := by
  unfold Has
  refine exists_congr fun s => ?_
  rw [List.mem_map]
  constructor
  · rintro ⟨⟨a, sp⟩, h1, h2⟩; cases h2; exact h1
  · intro h; exact ⟨_, h, rfl⟩

variable (u : UInput) (c : Component)

/-! ## The structure of the component (sec-component-structure-early-errors) -/

/-- What sec-component-structure-early-errors rejects. -/
inductive StructureErr (c : Component) : XCode → Prop
  /-- source.script.duplicate: a second module script or a second instance script -/
  | script {l r : List Script} {s s' : Script} : c.scripts = l ++ s :: r → s' ∈ l →
      scriptIsModule s' = scriptIsModule s → StructureErr c .script_duplicate
  /-- source.script.module-value -/
  | moduleValue {s : Script} {a : StaticAttribute} {v : String} : s ∈ c.scripts → a ∈ s.attributes →
      a.name = "module" → a.value = some v → StructureErr c .script_invalid_attribute_value
  /-- source.script.context-value -/
  | contextValue {s : Script} {a : StaticAttribute} : s ∈ c.scripts → a ∈ s.attributes →
      a.name = "context" → a.value ≠ some "module" → StructureErr c .script_invalid_context
  /-- source.script.reserved-attribute -/
  | reserved {s : Script} {a : StaticAttribute} : s ∈ c.scripts → a ∈ s.attributes →
      a.name ∈ ["server", "client", "worker", "test", "default"] →
      StructureErr c .script_reserved_attribute
  /-- source.style.duplicate -/
  | style : 1 < c.styles.length → StructureErr c .style_duplicate

theorem mem_drop_one_filter {α : Type} {p : α → Bool} {x : α} : ∀ {l : List α},
    x ∈ (l.filter p).drop 1 ↔ ∃ a b y, l = a ++ x :: b ∧ y ∈ a ∧ p y = true ∧ p x = true := by
  intro l
  rw [Pkg06Props02.mem_drop_one]
  constructor
  · rintro ⟨y, h⟩
    have hx : p x = true := (List.mem_filter.mp (h.subset (by simp))).2
    have hy : p y = true := (List.mem_filter.mp (h.subset (by simp))).2
    have h2 : [y, x].Sublist l := h.trans List.filter_sublist
    obtain ⟨a, b, rfl, h3, h4⟩ := List.append_sublist_iff.mp (show ([y] ++ [x]).Sublist l from h2)
    obtain ⟨b1, b2, rfl⟩ := List.append_of_mem (List.singleton_sublist.mp h4)
    exact ⟨a ++ b1, b2, y, by simp, List.mem_append_left _ (List.singleton_sublist.mp h3), hy, hx⟩
  · rintro ⟨a, b, y, rfl, h1, hy, hx⟩
    refine ⟨y, ?_⟩
    rw [List.filter_append, List.filter_cons_of_pos hx]
    have h3 : [y].Sublist (a.filter p) := List.singleton_sublist.mpr (List.mem_filter.mpr ⟨h1, hy⟩)
    exact h3.append (List.singleton_sublist.mpr (List.mem_cons_self ..))

theorem structure_iff (y : XCtx) (k : XCode) :
    (∃ s, xdiag k s ∈ y.checkStructure) ↔ StructureErr y.x.c k := by
  unfold XCtx.checkStructure
  constructor
  · rintro ⟨sp, h⟩
    rcases List.mem_append.mp h with h | h
    · rcases List.mem_append.mp h with h | h
      · obtain ⟨s, h', h2⟩ := List.mem_map.mp h
        cases h2
        rcases List.mem_append.mp h' with h | h <;>
          obtain ⟨a, b, s', h1, h2, h3, h4⟩ := mem_drop_one_filter.mp h
        · exact .script h1 h2 (by simp_all)
        · exact .script h1 h2 (h3.trans h4.symm)
      · obtain ⟨s, hs, h⟩ := List.mem_flatMap.mp h
        obtain ⟨a, ha, h⟩ := List.mem_flatMap.mp h
        rcases List.mem_append.mp h with h | h
        · rcases List.mem_append.mp h with h | h
          · split at h
            · rename_i hc
              rw [Bool.and_eq_true, beq_iff_eq, Option.isSome_iff_exists] at hc
              obtain ⟨h1, v, h2⟩ := hc
              rw [List.mem_singleton] at h; cases h
              exact .moduleValue hs ha h1 h2
            · cases h
          · split at h
            · rename_i hc
              rw [Bool.and_eq_true, beq_iff_eq, bne_iff_ne] at hc
              rw [List.mem_singleton] at h; cases h
              exact .contextValue hs ha hc.1 hc.2
            · cases h
        · split at h
          · rename_i hc
            rw [List.mem_singleton] at h; cases h
            exact .reserved hs ha (List.contains_iff_mem.mp hc)
          · cases h
    · obtain ⟨s, h, h2⟩ := List.mem_map.mp h
      cases h2
      refine .style ?_
      cases hl : y.x.c.styles with
      | nil => rw [hl] at h; cases h
      | cons a l => rw [hl] at h; cases l with
        | nil => cases h
        | cons => simp
  · intro h
    cases h with
    | @script l r s s' h1 h2 h3 =>
      refine ⟨s.span, List.mem_append_left _ (List.mem_append_left _ (List.mem_map.mpr ⟨s, ?_, rfl⟩))⟩
      rw [List.mem_append, mem_drop_one_filter, mem_drop_one_filter]
      cases hm : scriptIsModule s with
      | true => exact .inr ⟨l, r, s', h1, h2, h3.trans hm, rfl⟩
      | false => exact .inl ⟨l, r, s', h1, h2, by simp [h3, hm], by simp⟩
    | @moduleValue _ a _ h1 h2 h3 h4 =>
      refine ⟨a.span, List.mem_append_left _ (List.mem_append_right _ (List.mem_flatMap.mpr ⟨_, h1,
        List.mem_flatMap.mpr ⟨_, h2, List.mem_append_left _ (List.mem_append_left _ ?_)⟩⟩))⟩
      rw [ite_eq_left (by simp [h3, h4])]; exact List.mem_singleton.mpr rfl
    | @contextValue _ a h1 h2 h3 h4 =>
      refine ⟨a.span, List.mem_append_left _ (List.mem_append_right _ (List.mem_flatMap.mpr ⟨_, h1,
        List.mem_flatMap.mpr ⟨_, h2, List.mem_append_left _ (List.mem_append_right _ ?_)⟩⟩))⟩
      rw [ite_eq_left (by simp [h3, h4])]; exact List.mem_singleton.mpr rfl
    | @reserved _ a h1 h2 h3 =>
      refine ⟨a.span, List.mem_append_left _ (List.mem_append_right _ (List.mem_flatMap.mpr ⟨_, h1,
        List.mem_flatMap.mpr ⟨_, h2, List.mem_append_right _ ?_⟩⟩))⟩
      rw [ite_eq_left (List.contains_iff_mem.mpr h3)]; exact List.mem_singleton.mpr rfl
    | style h =>
      cases hl : y.x.c.styles with
      | nil => rw [hl] at h; simp at h
      | cons a l => cases l with
        | nil => rw [hl] at h; simp at h
        | cons b l =>
          exact ⟨b.span, List.mem_append_right _ (List.mem_map.mpr ⟨b, by simp, rfl⟩)⟩

/-! ## `<svelte:options>` and the compile options -/

/-- The errors of the `customElement` and `customRenderer` attributes of `<svelte:options>`
    (sec-svelte-options-custom-element, options.element.custom-renderer-disabled). -/
inductive AttributeErr (y : XCtx) : XCode → Prop
  /-- options.ce.*: ReadCustomElementOption throws -/
  | element {a : Attribute} {k : XCode} : y.optionsAttr "customElement" = some a →
      Pkg01SourceText10.ValueError y.x.syn a.value k → AttributeErr y k
  /-- options.element.custom-renderer-disabled -/
  | renderer {a : Attribute} : y.optionsAttr "customRenderer" = some a →
      ((y.co.get "experimental").get "customRenderer").truthy = false →
      AttributeErr y .svelte_options_customrenderer_disabled

theorem attribute_iff (y : XCtx) (k : XCode) (hk : k.severity = .error) :
    (∃ s, xdiag k s ∈ y.checkOptionsAttributes) ↔ AttributeErr y k := by
  unfold XCtx.checkOptionsAttributes
  constructor
  · rintro ⟨s, h⟩
    rcases List.mem_append.mp h with h | h
    · split at h
      · rename_i a ha
        split at h
        · rename_i e he
          rw [List.mem_singleton] at h; cases h
          exact .element ha ((Pkg01SourceText10.readCustomElement_error_iff y a _).mp he)
        · split at h
          · rw [List.mem_singleton] at h; cases h; cases hk
          · cases h
      · cases h
    · split at h
      · rename_i a ha
        split at h
        · cases h
        · rename_i ht
          rw [List.mem_singleton] at h; cases h
          exact .renderer ha (by simpa using ht)
      · cases h
  · intro h
    cases h with
    | @element a k h1 h2 =>
      refine ⟨a.span, List.mem_append_left _ ?_⟩
      simp only [h1, (Pkg01SourceText10.readCustomElement_error_iff y _ _).mpr h2]
      exact List.mem_singleton.mpr rfl
    | @renderer a h1 h2 =>
      refine ⟨a.span, List.mem_append_right _ ?_⟩
      simp only [h1, h2, Bool.false_eq_true, ↓reduceIte]
      exact List.mem_singleton.mpr rfl

/-- The value that a function option gives, or the value itself (sec-evaluatefunctionoption). -/
def result : OptValue → OptValue
  | .function r => r
  | v => v

/-- What the clauses of the compile options reject (sec-compile-options-errors,
    sec-evaluatefunctionoption, sec-componentrenderermodule). -/
inductive OptionErr (y : XCtx) : XCode → Prop
  /-- a fault of the options object: an unknown, removed or invalid option -/
  | fault {k : XCode} : Pkg01SourceText11.Fault Pkg01SourceText11.component y.co k → OptionErr y k
  /-- options.compile.css: a function with another result, where no attribute gives the option -/
  | css : y.optionsAttr "css" = none → y.co.get "css" ≠ .undefined →
      result (y.co.get "css") ≠ .string "external" → result (y.co.get "css") ≠ .string "injected" →
      OptionErr y .options_invalid_value
  /-- options.compile.custom-element: a function whose result is not a Boolean -/
  | customElement : y.co.get "customElement" ≠ .undefined →
      (∀ b, result (y.co.get "customElement") ≠ .bool b) → OptionErr y .options_invalid_value
  /-- a `customRenderer` function whose result is neither a String nor `null` -/
  | customRenderer {r : OptValue} : y.optionsAttr "customRenderer" = none →
      (y.co.get "experimental").get "customRenderer" = .function r → (∀ s, r ≠ .string s) →
      r ≠ .null → OptionErr y .options_invalid_value

/-- Whether the `css` option has a usable value. -/
def cssOk (v : OptValue) : Bool := match v with
  | .undefined => true
  | v => match result v with
    | .string s => s == "external" || s == "injected"
    | _ => false

/-- Whether the `customElement` option has a usable value. -/
def elementOk (v : OptValue) : Bool := match v with
  | .undefined => true
  | v => match result v with
    | .bool _ => true
    | _ => false

/-- Whether the `customRenderer` option has a usable value. -/
def rendererOk : OptValue → Bool
  | .function (.string _) | .function .null => true
  | .function _ => false
  | _ => true

/-- The errors of the compile options: ValidateCompileOptions (the first fault), and the results of
    the options that are functions. -/
def optionErrors (y : XCtx) : List XCode :=
  match Options.validate y.co with
  | .error e => [e]
  | .ok _ =>
    if ((y.optionsAttr "css").isSome || cssOk (y.co.get "css")) &&
        elementOk (y.co.get "customElement") &&
        ((y.optionsAttr "customRenderer").isSome ||
          rendererOk ((y.co.get "experimental").get "customRenderer")) then []
    else [.options_invalid_value]

theorem cssOk_iff (v : OptValue) : cssOk v = false ↔
    v ≠ .undefined ∧ result v ≠ .string "external" ∧ result v ≠ .string "injected" := by
  have key : ∀ r : OptValue, (match r with
      | .string s => s == "external" || s == "injected"
      | _ => false) = false ↔ r ≠ .string "external" ∧ r ≠ .string "injected" := by
    intro r; cases r <;> simp
  cases v <;> simp [cssOk, result, key]

theorem elementOk_iff (v : OptValue) : elementOk v = false ↔
    v ≠ .undefined ∧ ∀ b, result v ≠ .bool b := by
  have key : ∀ r : OptValue, (match r with
      | .bool _ => true
      | _ => false) = false ↔ ∀ b, r ≠ .bool b := by
    intro r; cases r <;> simp
  cases v <;> simp [elementOk, result, key]

theorem rendererOk_iff (v : OptValue) : rendererOk v = false ↔
    ∃ r, v = .function r ∧ (∀ s, r ≠ .string s) ∧ r ≠ .null := by
  cases v with
  | function r => cases r <;> simp [rendererOk]
  | _ => simp [rendererOk]

/-- Every error of the compile options is one that the clauses require. -/
theorem option_sound {y : XCtx} {k : XCode} (h : k ∈ optionErrors y) : OptionErr y k := by
  unfold optionErrors at h
  split at h
  · rename_i e he
    rw [List.mem_singleton] at h; subst h
    exact .fault (Pkg01SourceText11.validate_error he)
  · split at h
    · cases h
    · rename_i hc
      rw [List.mem_singleton] at h; subst h
      have hc := Bool.eq_false_iff.mpr hc
      simp only [Bool.and_eq_false_iff, Bool.or_eq_false_iff, Option.isSome_eq_false_iff,
        Option.isNone_iff_eq_none] at hc
      rcases hc with (⟨h1, h2⟩ | h2) | ⟨h1, h2⟩
      · obtain ⟨h3, h4, h5⟩ := (cssOk_iff _).mp h2
        exact .css h1 h3 h4 h5
      · obtain ⟨h3, h4⟩ := (elementOk_iff _).mp h2
        exact .customElement h3 h4
      · obtain ⟨r, h3, h4, h5⟩ := (rendererOk_iff _).mp h2
        exact .customRenderer h1 h3 h4 h5

/-- Compile options that the clauses reject give an error. -/
theorem option_complete {y : XCtx} {k : XCode} (h : OptionErr y k) : optionErrors y ≠ [] := by
  unfold optionErrors
  split
  · simp
  · rename_i ws he
    have hv := Pkg01SourceText11.validate_spec y.co
    rw [he] at hv
    rw [ite_eq_right]
    · simp
    · intro hc
      simp only [Bool.and_eq_true, Bool.or_eq_true] at hc
      cases h with
      | fault h => exact hv.1 _ h
      | css h1 h2 h3 h4 =>
        have := (cssOk_iff _).mpr ⟨h2, h3, h4⟩
        simp [h1, this] at hc
      | customElement h1 h2 =>
        have := (elementOk_iff _).mpr ⟨h1, h2⟩
        simp [this] at hc
      | customRenderer h1 h2 h3 h4 =>
        have := (rendererOk_iff _).mpr ⟨_, h2, h3, h4⟩
        simp [h1, this] at hc

/-! ## The template tags (sec-render-tag-early-errors, sec-debug-tags, sec-const-tag-early-errors) -/

section Tags

open SvelteStatic.Pkg10TemplateTags03
open SvelteStatic.Pkg91AnnexBLegacy02 (FragAt InTree nodesOf)

/-- The codes of the template tags. -/
def tagCode : UCode → Bool
  | .ext .render_tag_invalid_expression | .ext .render_tag_invalid_spread_argument
  | .ext .render_tag_invalid_call_expression | .ext .debug_tag_invalid_arguments
  | .base .const_tag_invalid_placement | .ext .const_tag_invalid_expression
  | .ext .const_tag_cycle | .ext .snippet_invalid_rest_parameter => true
  | _ => false

/-- What the clauses of the template tags reject. -/
inductive TagErr : UCode → Prop
  /-- render.invalid-expression -/
  | render {t : RenderTag} : InTree c (.renderTag t) →
      (¬ ∃ callee args, CallOf (uSyn u.groups u.syntax) t.expr callee args) →
      TagErr (.ext .render_tag_invalid_expression)
  /-- render.spread-argument -/
  | spread {t : RenderTag} {callee : Js} {args : List Js} {a : Js} : InTree c (.renderTag t) →
      CallOf (uSyn u.groups u.syntax) t.expr callee args → a ∈ args →
      IsSpread (uSyn u.groups u.syntax) a → TagErr (.ext .render_tag_invalid_spread_argument)
  /-- render.call-apply-bind -/
  | method {t : RenderTag} {callee : Js} {args : List Js} : InTree c (.renderTag t) →
      CallOf (uSyn u.groups u.syntax) t.expr callee args →
      MethodCallee (uSyn u.groups u.syntax) callee → TagErr (.ext .render_tag_invalid_call_expression)
  /-- debug.invalid-arguments -/
  | debug {t : DebugTag} {e a : Js} : InTree c (.debugTag t) → t.expr = some e →
      DebugArgument (uSyn u.groups u.syntax) e a → ¬ IsIdentifier (uSyn u.groups u.syntax) a →
      TagErr (.ext .debug_tag_invalid_arguments)
  /-- const.placement -/
  | constPlace {up ns} {t : ConstTag} : FragAt c up ns → .constTag t ∈ ns →
      ¬ InConstHome (nodesOf up) → TagErr (.base .const_tag_invalid_placement)
  /-- const.sequence -/
  | constSequence {t : ConstTag} {ops : List Js} : InTree c (.constTag t) →
      (uSyn u.groups u.syntax).shape t.init = .sequence ops →
      TagErr (.ext .const_tag_invalid_expression)
  /-- const.cycle -/
  | constCycle {up ns} : (u.ctx c).mode = .legacy → FragAt c up ns →
      Cyclic (uSyn u.groups u.syntax) (uSt u.groups u.syntax u.static) ns →
      TagErr (.ext .const_tag_cycle)
  /-- snippet.rest-parameter -/
  | snippetRest {b : SnippetBlock} {before : List Bool} : InTree c (.snippetBlock b) →
      u.codes.paramRests b.parameters = before ++ [true] →
      TagErr (.ext .snippet_invalid_rest_parameter)

theorem tag_iff {k : UCode} (hk : tagCode k = true) :
    Has (checkTemplateTags u c) k ↔ TagErr u c k := by
  unfold tagCode at hk
  unfold Has
  split at hk
  · simp only [render_invalid_expression_iff]
    exact ⟨fun ⟨_, t, h1, _, h2⟩ => .render h1 h2, fun h => by cases h with | render h1 h2 => exact ⟨_, _, h1, rfl, h2⟩⟩
  · simp only [render_spread_argument_iff]
    exact ⟨fun ⟨_, t, h1, _, _, _, h2, _, h3, h4⟩ => .spread h1 h2 h3 h4,
      fun h => by cases h with | spread h1 h2 h3 h4 => exact ⟨_, _, h1, rfl, _, _, h2, _, h3, h4⟩⟩
  · simp only [render_call_apply_bind_iff]
    exact ⟨fun ⟨_, t, h1, _, _, _, h2, h3⟩ => .method h1 h2 h3,
      fun h => by cases h with | method h1 h2 h3 => exact ⟨_, _, h1, rfl, _, _, h2, h3⟩⟩
  · simp only [debug_invalid_arguments_iff]
    exact ⟨fun ⟨_, t, e, a, h1, _, h2, h3, h4⟩ => .debug h1 h2 h3 h4,
      fun h => by cases h with | debug h1 h2 h3 h4 => exact ⟨_, _, _, _, h1, rfl, h2, h3, h4⟩⟩
  · simp only [const_placement_iff]
    exact ⟨fun ⟨_, up, ns, t, h1, h2, _, h3⟩ => .constPlace h1 h2 h3,
      fun h => by cases h with | constPlace h1 h2 h3 => exact ⟨_, _, _, _, h1, h2, rfl, h3⟩⟩
  · simp only [other_iff _ _ ⟨.ext .const_tag_invalid_expression, _⟩ rfl, const_sequence_iff]
    exact ⟨fun ⟨_, t, h1, _, _, h2⟩ => .constSequence h1 h2,
      fun h => by cases h with | constSequence h1 h2 => exact ⟨_, _, h1, rfl, _, h2⟩⟩
  · simp only [other_iff _ _ ⟨.ext .const_tag_cycle, _⟩ rfl, const_cycle_iff]
    exact ⟨fun ⟨h1, _, _, h2, h3⟩ => .constCycle h1 h2 h3,
      fun h => by cases h with | constCycle h1 h2 h3 => exact ⟨h1, _, _, h2, h3⟩⟩
  · simp only [other_iff _ _ ⟨.ext .snippet_invalid_rest_parameter, _⟩ rfl, snippet_rest_parameter_iff]
    exact ⟨fun ⟨_, b, h1, _, _, h2⟩ => .snippetRest h1 h2,
      fun h => by cases h with | snippetRest h1 h2 => exact ⟨_, _, h1, rfl, _, h2⟩⟩
  · cases hk

end Tags

/-! ## Elements and attributes (sec-attributes, sec-elements), and the HTML structure -/

section Markup

open SvelteStatic.Pkg02Markup07
open SvelteStatic.Pkg02Markup06 (checked)

/-- The error codes of the package 02-markup-07. -/
def attrCode : UCode → Bool
  | .base .attribute_unquoted_sequence | .base .attribute_invalid_sequence_expression
  | .base .textarea_invalid_content | .ext .attribute_invalid_name | .ext .svelte_meta_invalid_tag => true
  | _ => false

/-- The diagnostics of the elements and attributes. -/
def attrDiags : List UDiag :=
  (checkMarkup (uSyn u.groups u.syntax) (uSt u.groups u.syntax u.static) u.codes u.compileOptions
    u.filtered c).map UDiag.ofX

/-- An element of the template has a **finding** with the code `k` (`Pkg02Markup07.Finding`):
    attr.name.invalid, markup.classify.special, attr.unquoted-sequence, attr.sequence-expression,
    component.attr.sequence-expression, markup.textarea.value-conflict. A custom renderer component
    is exempt from the rule of `textarea` (renderer.static.textarea). -/
def AttrFinding (k : AnyCode) : Prop :=
  ((xctx u c).isCustomRenderer = true → XCtx.rendererExempt k = false) ∧
    ∃ v ∈ fragVisits (uSt u.groups u.syntax u.static) c, ∃ e, .element e ∈ v.nodes ∧
      ∃ s, Finding (xctx u c) v.ancestors v.env e k s

/-- What the clauses of the elements and attributes reject. -/
inductive AttrErr : UCode → Prop
  | base {k : Code} : AttrFinding u c (.base k) → AttrErr (.base k)
  | ext {k : XCode} : AttrFinding u c (.ext k) → AttrErr (.ext k)

theorem attr_finding {k : AnyCode} (hk : markupCode k = true) (he : k.severity = .error) :
    (∃ s, (⟨k, s⟩ : XDiagnostic) ∈ checkMarkup (uSyn u.groups u.syntax)
      (uSt u.groups u.syntax u.static) u.codes u.compileOptions u.filtered c) ↔ AttrFinding u c k := by
  simp only [mem_checkMarkup _ _ _ _ _ _ hk]
  unfold Allowed Shown
  constructor
  · rintro ⟨s, ⟨h1, _⟩, v, hv, i, e, hi, h2, _⟩
    exact ⟨h1, v, hv, e, List.mem_of_getElem? hi, s, h2⟩
  · rintro ⟨h1, v, hv, e, hi, s, h2⟩
    obtain ⟨i, hi⟩ := List.getElem?_of_mem hi
    exact ⟨s, ⟨h1, fun h => by rw [he] at h; cases h⟩, v, hv, i, e, hi, h2,
      fun h => by rw [he] at h; cases h⟩

theorem attr_iff {k : UCode} (hk : attrCode k = true) : Has (attrDiags u c) k ↔ AttrErr u c k := by
  unfold Has attrDiags
  have key : ∀ (a : AnyCode) (k : UCode), (∀ s, UDiag.ofX ⟨a, s⟩ = ⟨k, s⟩) →
      ((∃ s, (⟨k, s⟩ : UDiag) ∈ (checkMarkup (uSyn u.groups u.syntax)
        (uSt u.groups u.syntax u.static) u.codes u.compileOptions u.filtered c).map UDiag.ofX) ↔
      ∃ s, (⟨a, s⟩ : XDiagnostic) ∈ checkMarkup (uSyn u.groups u.syntax)
        (uSt u.groups u.syntax u.static) u.codes u.compileOptions u.filtered c) := by
    intro a k h
    refine exists_congr fun s => ?_
    rw [List.mem_map]
    constructor
    · rintro ⟨⟨b, sp⟩, h1, h2⟩
      rw [← h s] at h2
      cases a <;> cases b <;> cases h2 <;> exact h1
    · intro h1; exact ⟨_, h1, h s⟩
  unfold attrCode at hk
  split at hk
  iterate 3
    · rw [key (.base _) _ (fun _ => rfl), attr_finding u c rfl rfl]
      exact ⟨.base, fun h => by cases h with | base h => exact h⟩
  iterate 2
    · rw [key (.ext _) _ (fun _ => rfl), attr_finding u c rfl rfl]
      exact ⟨.ext, fun h => by cases h with | ext h => exact h⟩
  · cases hk

/-- html.placement.*: outside custom renderer components, a node stands where the HTML parser of
    sec-html-structure would move or drop it. -/
def PlacementErr : Prop :=
  (xctx u c).isCustomRenderer = false ∧
    ∃ anc l n s, Pkg02Markup06.FragAt c anc l ∧ n ∈ l ∧ Pkg02Markup06.Misplaced anc n s

/-- The diagnostics of the placement of elements and text. -/
def placementDiags : List UDiag :=
  (checkAll (uSyn u.groups u.syntax) (uSt u.groups u.syntax u.static) u.codes u.compileOptions
    u.filtered c).map UDiag.ofX

theorem placement_iff :
    Has (placementDiags u c) (.ext .node_invalid_placement) ↔ PlacementErr u c := by
  unfold placementDiags PlacementErr
  rw [has_ofX]
  simp only [Pkg02Markup06.node_invalid_placement_iff]
  constructor
  · rintro ⟨s, h, anc, l, n, h2⟩; exact ⟨h, anc, l, n, s, h2⟩
  · rintro ⟨h, anc, l, n, s, h2⟩; exact ⟨s, h, anc, l, n, h2⟩

end Markup

/-! ## Event attributes (sec-event-attributes-early-errors) -/

section Events

open SvelteStatic.Pkg12Events06
open SvelteStatic.Pkg91AnnexBLegacy02 (nodesOf Occurs OneExpression)

/-- The diagnostics of the event attributes. -/
def eventDiags : List UDiag :=
  (checkEvents (uSyn u.groups u.syntax) (uSt u.groups u.syntax u.static)
    (CheckOptions.ofCompile u.compileOptions) c).map UDiag.ofBase

/-- The codes of the event attributes. -/
def eventCode : UCode → Bool
  | .base .attribute_invalid_event_handler | .base .mixed_event_handler_syntaxes => true
  | _ => false

/-- What sec-event-attributes-early-errors rejects. -/
inductive EventErr : UCode → Prop
  /-- event.value -/
  | handler {up l e a t} : Occurs c up l e → PlainElement (nodesOf up) e → .attribute a ∈ e.attributes →
      OnName a.name t → t ≠ [] → ¬ OneExpression a.value →
      ¬ (determineMode (uSyn u.groups u.syntax) (uSt u.groups u.syntax u.static)
        (CheckOptions.ofCompile u.compileOptions) c = .runes ∧ UnquotedSequence a.value) →
      EventErr (.base .attribute_invalid_event_handler)
  /-- event.mixed -/
  | mixed {sp : Span} : HasEventAttribute c → OnDirectiveAt c sp →
      EventErr (.base .mixed_event_handler_syntaxes)

theorem event_iff {k : UCode} (hk : eventCode k = true) :
    Has (eventDiags u c) k ↔ EventErr u c k := by
  unfold eventCode at hk
  unfold eventDiags
  split at hk
  · rw [has_ofBase]
    simp only [invalid_handler_iff]
    exact ⟨fun ⟨_, up, l, e, a, h1, h2, h3, _, ⟨t, h4, h5⟩, h6, h7⟩ => .handler h1 h2 h3 h4 h5 h6 h7,
      fun h => by cases h with
        | handler h1 h2 h3 h4 h5 h6 h7 => exact ⟨_, _, _, _, _, h1, h2, h3, rfl, ⟨_, h4, h5⟩, h6, h7⟩⟩
  · rw [has_ofBase, mixed_iff]
    exact ⟨fun ⟨h1, _, h2⟩ => .mixed h1 h2,
      fun h => by cases h with | mixed h1 h2 => exact ⟨h1, _, h2⟩⟩
  · cases hk

end Events

/-! ## `await` (sec-experimental-async-early-errors) -/

section Async

open SvelteStatic.Pkg08Async01
open SvelteStatic.Pkg06Props01 (At)

/-- The codes of `await`. -/
def asyncCode : UCode → Bool
  | .base .experimental_async | .base .legacy_await_invalid | .base .illegal_await_expression => true
  | _ => false

/-- What the clauses of asynchronous components reject. -/
inductive AsyncErr : UCode → Prop
  /-- async.enable.experimental -/
  | experimental {sp : Span} : ¬ asyncOn u c → Suspends u c sp → AsyncErr (.base .experimental_async)
  /-- async.enable.runes-only -/
  | legacy {sp : Span} : asyncOn u c → (u.ctx c).mode ≠ .runes → Suspends u c sp →
      AsyncErr (.base .legacy_await_invalid)
  /-- async.enable.illegal-directive -/
  | illegal {v n js k e p a asp} : asyncOn u c → v ∈ fragVisits (u.ctx c).st c → n ∈ v.nodes →
      Position n js k → k ≠ .allowed → e ∈ (treesOf u.groups).tmpl js → At e p (.await a asp) →
      InTemplateExpr (k == .binding) p → (∀ q ∈ p, ¬ RuneArg (runesOf (u.ctx c)) "$derived" q) →
      ¬ IsBindTarget k p → AsyncErr (.base .illegal_await_expression)

/-- The diagnostics of `await`. -/
def asyncDiags : List UDiag :=
  awaitDiags (asyncOption u.compileOptions) (decide ((u.ctx c).mode = .legacy))
    (runesOf (u.ctx c)) (srcsOf u c)

theorem await_iff {k : Code} (hk : awaitCodes.contains (UCode.base k).name = true) (sp : Span) :
    (⟨.base k, sp⟩ : UDiag) ∈ asyncDiags u c ↔ (⟨.base k, sp⟩ : UDiag) ∈ checkAsync u c :=
  (checkAsync_await u c ⟨.base k, sp⟩ hk).symm

theorem asyncDiags_code {d : UDiag} (h : d ∈ asyncDiags u c) :
    d.code = .base .experimental_async ∨ d.code = .base .legacy_await_invalid ∨
      d.code = .base .illegal_await_expression := by
  unfold asyncDiags awaitDiags at h
  split at h
  · rcases List.mem_append.mp h with h | h
    · split at h
      · obtain ⟨s, _, rfl⟩ := List.mem_map.mp h; exact .inr (.inl rfl)
      · cases h
    · obtain ⟨s, _, rfl⟩ := List.mem_map.mp h; exact .inr (.inr rfl)
  · obtain ⟨s, _, rfl⟩ := List.mem_map.mp h; exact .inl rfl

/-- A statement about the name of a diagnostic of `checkAsync` is one about its code. -/
theorem async_name {k : Code} (hk : awaitCodes.contains (UCode.base k).name = true) (n : String)
    (hn : (UCode.base k).name = n)
    (hinj : ∀ k' : Code, (k' = .experimental_async ∨ k' = .legacy_await_invalid ∨
      k' = .illegal_await_expression) → (UCode.base k').name = n → k' = k) (sp : Span) :
    (⟨.base k, sp⟩ : UDiag) ∈ asyncDiags u c ↔
      ∃ d ∈ checkAsync u c, d.code.name = n ∧ d.span = sp := by
  rw [await_iff u c hk]
  constructor
  · intro h; exact ⟨_, h, hn, rfl⟩
  · rintro ⟨d, hd, h1, rfl⟩
    have ha : isAwaitDiag d = true := by unfold isAwaitDiag; rw [h1, ← hn]; exact hk
    have hc := asyncDiags_code u c ((checkAsync_await u c d ha).mp hd)
    obtain ⟨code, span⟩ := d
    dsimp only at *
    rcases hc with rfl | rfl | rfl <;>
      · rw [← hinj _ (by simp) h1]; exact hd

theorem async_iff {k : UCode} (hk : asyncCode k = true) :
    Has (asyncDiags u c) k ↔ AsyncErr u c k := by
  have e1 := name_experimental
  have e2 := name_legacy
  have e3 := name_illegal
  unfold asyncCode at hk
  unfold Has
  split at hk
  · refine Iff.trans (exists_congr fun sp => async_name u c (by rw [e1]; decide) _ e1 (by
      rintro k' (rfl | rfl | rfl) h <;> first | rfl | (first | rw [e2] at h | rw [e3] at h) <;> exact absurd h (by decide)) sp) ?_
    simp only [experimental_iff]
    exact ⟨fun ⟨_, h1, h2⟩ => .experimental h1 h2,
      fun h => by cases h with | experimental h1 h2 => exact ⟨_, h1, h2⟩⟩
  · refine Iff.trans (exists_congr fun sp => async_name u c (by rw [e2]; decide) _ e2 (by
      rintro k' (rfl | rfl | rfl) h <;> first | rfl | (first | rw [e1] at h | rw [e3] at h) <;> exact absurd h (by decide)) sp) ?_
    simp only [runes_only_iff]
    exact ⟨fun ⟨_, h1, h2, h3⟩ => .legacy h1 h2 h3,
      fun h => by cases h with | legacy h1 h2 h3 => exact ⟨_, h1, h2, h3⟩⟩
  · refine Iff.trans (exists_congr fun sp => async_name u c (by rw [e3]; decide) _ e3 (by
      rintro k' (rfl | rfl | rfl) h <;> first | rfl | (first | rw [e1] at h | rw [e2] at h) <;> exact absurd h (by decide)) sp) ?_
    simp only [illegal_iff]
    constructor
    · rintro ⟨_, h1, v, h2, n, h3, js, k, h4, h5, _, e, h6, p, a, asp, h7, h8, h9, h10⟩
      exact .illegal h1 h2 h3 h4 h5 h6 h7 h8 h9 h10
    · intro h
      cases h with
      | illegal h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 =>
        exact ⟨_, h1, _, h2, _, h3, _, _, h4, h5, rfl, _, h6, _, _, _, h7, h8, h9, h10⟩
  · cases hk

end Async

/-! ## The targets of `bind:` (sec-bind-targets-early-errors) -/

/-- What the tables of bind targets reject (`Pkg11Bindings03.Violates`): an element has the binding `d`
    whose name, or an attribute that it needs, is not one that the element allows. -/
def TargetErr (k : XCode) : Prop :=
  ∃ v ∈ (xctx u c).x.visits, ∃ e, Node.element e ∈ v.nodes ∧
    ∃ d, .directive d ∈ e.attributes ∧ d.kind = .bind ∧
      ∃ en, Pkg11Bindings03.ElementName e en ∧ Pkg11Bindings03.Violates d.name en e.attributes k

theorem target_iff {k : XCode} (hk : k ∈ Pkg11Bindings03.targetCodes) :
    (∃ s, xdiag k s ∈ (xctx u c).checkBindings) ↔ TargetErr u c k := by
  simp only [Pkg11Bindings03.mem_checkBindings_iff _ hk]
  constructor
  · rintro ⟨_, v, hv, e, he, d, hd, h1, _, h2⟩; exact ⟨v, hv, e, he, d, hd, h1, h2⟩
  · rintro ⟨v, hv, e, he, d, hd, h1, h2⟩; exact ⟨_, v, hv, e, he, d, hd, h1, rfl, h2⟩

/-! ## Custom renderers (sec-custom-renderers-static) -/

/-- renderer.static.*, html-tag.custom-renderer: a custom renderer component has one of the
    constructs that need a DOM. -/
def RendererErr : Prop :=
  (xctx u c).isCustomRenderer = true ∧ ∃ s, Pkg22CustomRenderers02.Restricted c s

theorem renderer_iff :
    (∃ s, xdiag .incompatible_with_custom_renderer s ∈ (xctx u c).rules) ↔ RendererErr u c := by
  have h := fun s => Pkg22CustomRenderers02.mem_rules_iff (uSyn u.groups u.syntax)
    (uSt u.groups u.syntax u.static) u.codes u.compileOptions c s
  constructor
  · rintro ⟨s, hs⟩; have := (h s).mp hs; exact ⟨this.1, s, this.2⟩
  · rintro ⟨h1, s, h2⟩; exact ⟨s, (h s).mpr ⟨h1, h2⟩⟩

/-! ## Rune declarations of a legacy module script, and TypeScript -/

/-- runes.legacy.module-script: a component in legacy mode has a declaration with `$state`, `$derived`
    or `$props` in its module script. -/
def UsageErr : Prop :=
  (u.ctx c).mode = .legacy ∧
    ∃ r ∈ refOccs (uSyn u.groups u.syntax) (uSt u.groups u.syntax u.static) c,
      Pkg04State01.UsageDecl (u.ctx c) r ∧ r.occ.place = .moduleScript

theorem usage_iff :
    (∃ s, xdiag .rune_invalid_usage s ∈ (xctx u c).checkRuneUsage) ↔ UsageErr u c := by
  have h := fun s => Pkg04State01.mem_checkRuneUsage (syn := uSyn u.groups u.syntax)
    (st := uSt u.groups u.syntax u.static) (o := CheckOptions.ofCompile u.compileOptions) (c := c)
    (jc := u.codes) (co := u.compileOptions) (s := s)
  constructor
  · rintro ⟨s, hs⟩
    obtain ⟨h1, r, h2, _, h3⟩ := (h s).mp hs
    exact ⟨h1, r, h2, h3⟩
  · rintro ⟨h1, r, h2, h3⟩
    exact ⟨_, (h _).mpr ⟨h1, r, h2, rfl, h3⟩⟩

/-- sec-typescript-early-errors: the constructs `all` of a fragment have one that has code at run time
    (ts.invalid.enum, ts.invalid.parameter-property, ts.invalid.decorator, ts.invalid.accessor), or a
    namespace without `declare` that does not hold types only (ts.invalid.namespace), and the
    construct is not ambient. -/
def InvalidConstruct (all : List TsConstruct) : Prop :=
  ∃ t ∈ all, t.ambient = false ∧ ∀ declared ms, t.kind = .namespace declared ms →
    declared = false ∧ XCtx.nsTypesOnly all (all.length + 1) ms = false

theorem invalidConstruct_iff (all : List TsConstruct) :
    all.filter (XCtx.tsInvalid all) ≠ [] ↔ InvalidConstruct all := by
  have key : ∀ t, XCtx.tsInvalid all t = true ↔ t.ambient = false ∧
      ∀ declared ms, t.kind = .namespace declared ms → declared = false ∧
        XCtx.nsTypesOnly all (all.length + 1) ms = false := by
    intro t
    unfold XCtx.tsInvalid
    cases hk : t.kind <;> cases t.ambient <;> simp
  rw [← List.isEmpty_eq_false_iff, List.isEmpty_eq_false_iff_exists_mem]
  simp only [List.mem_filter, key]
  rfl

/-- A script or a template expression has an invalid construct (sec-typescript-early-errors). -/
def TypeScriptErr : Prop := ∃ f ∈ (u.ctx c).frags, InvalidConstruct (u.codes.tsConstructs f.js)

theorem typescript_iff :
    (∃ s, xdiag .typescript_invalid_feature s ∈ (xctx u c).checkTypeScript) ↔ TypeScriptErr u c := by
  unfold XCtx.checkTypeScript TypeScriptErr
  simp only [← invalidConstruct_iff, List.mem_flatMap, List.mem_map]
  constructor
  · rintro ⟨s, f, hf, t, ht, _⟩; exact ⟨f, hf, List.ne_nil_of_mem ht⟩
  · rintro ⟨f, hf, h⟩
    obtain ⟨t, ht⟩ := List.exists_mem_of_ne_nil _ h
    exact ⟨_, f, hf, t, ht, rfl⟩

/-! ## Style sheets (sec-style-early-errors-list) -/

section Css

open SvelteStyle.Pkg17Styling03 (Reports distinctNesting)
open SvelteStyle.Pkg17Styling01 (ofSheet)

/-- What sec-style-early-errors-list rejects. -/
def StyleErr (k : XCode) : Prop := ∃ s ∈ c.styles, SvelteStyle.Pkg17Styling03.Violates (ofSheet s.sheet) k

/-- The error codes of a style sheet. -/
def styleCode : XCode → Bool
  | .css_global_block_invalid_combinator | .css_global_block_invalid_declaration
  | .css_global_block_invalid_list | .css_global_block_invalid_modifier
  | .css_global_block_invalid_modifier_start | .css_global_block_invalid_placement
  | .css_global_invalid_placement | .css_global_invalid_selector
  | .css_global_invalid_selector_list | .css_nesting_selector_invalid_placement
  | .css_selector_invalid | .css_type_selector_invalid_placement => true
  | _ => false

theorem sheet_iff (s : StyleSheet) (hd : distinctNesting s = true) {k : XCode} (hk : styleCode k = true) :
    Reports s k ↔ SvelteStyle.Pkg17Styling03.Violates (ofSheet s) k := by
  unfold styleCode at hk
  split at hk
  · rw [SvelteStyle.Pkg17Styling03.reports_combinator]
    exact ⟨.combinator, fun h => by cases h; assumption⟩
  · rw [SvelteStyle.Pkg17Styling03.reports_declaration]
    exact ⟨.declaration, fun h => by cases h; assumption⟩
  · rw [SvelteStyle.Pkg17Styling03.reports_list]
    exact ⟨fun h => h.elim .list .listMixed, fun h => by
      cases h
      · exact .inl (by assumption)
      · exact .inr (by assumption)⟩
  · rw [SvelteStyle.Pkg17Styling03.reports_modifier]
    exact ⟨.modifier, fun h => by cases h; assumption⟩
  · rw [SvelteStyle.Pkg17Styling03.reports_modifier_start]
    exact ⟨fun h => h.elim .modifierStart .nestedStart, fun h => by
      cases h
      · exact .inl (by assumption)
      · exact .inr (by assumption)⟩
  · rw [SvelteStyle.Pkg17Styling03.reports_block_placement]
    exact ⟨.blockPlacement, fun h => by cases h; assumption⟩
  · rw [SvelteStyle.Pkg17Styling03.reports_global_placement]
    exact ⟨.globalPlacement, fun h => by cases h; assumption⟩
  · rw [SvelteStyle.Pkg17Styling03.reports_selector]
    exact ⟨.selector, fun h => by cases h; assumption⟩
  · rw [SvelteStyle.Pkg17Styling03.reports_selector_list]
    exact ⟨.selectorList, fun h => by cases h; assumption⟩
  · rw [SvelteStyle.Pkg17Styling03.reports_nesting _ hd]
    exact ⟨.nesting, fun h => by cases h; assumption⟩
  · rw [SvelteStyle.Pkg17Styling03.reports_leading]
    exact ⟨.leading, fun h => by cases h; assumption⟩
  · rw [SvelteStyle.Pkg17Styling03.reports_type_after]
    exact ⟨.typeAfter, fun h => by cases h; assumption⟩
  · cases hk

/-- The diagnostics of the style sheets. -/
def styleDiags : List XDiagnostic := c.styles.flatMap (fun s => Css.sheetDiags s.sheet)

theorem style_iff (hd : ∀ s ∈ c.styles, distinctNesting s.sheet = true) {k : XCode}
    (hk : styleCode k = true) : (∃ s, xdiag k s ∈ styleDiags c) ↔ StyleErr c k := by
  unfold styleDiags StyleErr
  simp only [List.mem_flatMap]
  constructor
  · rintro ⟨sp, s, hs, h⟩; exact ⟨s, hs, (sheet_iff _ (hd s hs) hk).mp ⟨sp, h⟩⟩
  · rintro ⟨s, hs, h⟩
    obtain ⟨sp, h⟩ := (sheet_iff _ (hd s hs) hk).mpr h
    exact ⟨sp, s, hs, h⟩

end Css

/-! ## Names -/

/-- markup.name.invalid: an element whose name is neither a valid element name nor a component name. -/
def ElementNameErr : Prop :=
  ∃ v ∈ (u.ctx c).visits, ∃ e, Node.element e ∈ v.nodes ∧
    ¬ ValidName e.name.toList ∧ ¬ ComponentName u.side.uni e.name.toList

theorem elementName_iff : (tagInvalidSpans u.side.uni (u.ctx c)) ≠ [] ↔ ElementNameErr u c := by
  rw [← List.isEmpty_eq_false_iff, List.isEmpty_eq_false_iff_exists_mem]
  simp only [tagInvalid_iff]
  constructor
  · rintro ⟨_, v, hv, e, he, _, h⟩; exact ⟨v, hv, e, he, h⟩
  · rintro ⟨v, hv, e, he, h⟩; exact ⟨_, v, hv, e, he, rfl, h⟩

/-- async.const.reference: with `experimental.async`, a reference to a `{@const}` name outside its
    fragment (`Rows.Violation`). -/
def ConstReferenceErr : Prop :=
  Pkg08Async01.asyncOn u c ∧
    ∃ s, Rows.Violation (uSyn u.groups u.syntax) (uSt u.groups u.syntax u.static) c s

/-- The spans of the references of async.const.reference. -/
def constReferenceSpans : List Span :=
  if Pkg08Async01.asyncOption u.compileOptions then
    Rows.constRefSpans (uSyn u.groups u.syntax) (uSt u.groups u.syntax u.static)
      { CheckOptions.ofCompile u.compileOptions with experimentalAsync := true } c else []

theorem constReference_iff : constReferenceSpans u c ≠ [] ↔ ConstReferenceErr u c := by
  unfold constReferenceSpans ConstReferenceErr Pkg08Async01.asyncOn
  split
  · rename_i h
    rw [← List.isEmpty_eq_false_iff, List.isEmpty_eq_false_iff_exists_mem]
    simp only [Rows.constRefSpans_iff, h, true_and]
  · rename_i h; simp [h]

end SvelteElements.Pkg00Front12
