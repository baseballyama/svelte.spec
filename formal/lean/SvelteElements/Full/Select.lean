/-
  Annex D.12 (SvelteElements), custom renderers: the selection of the renderer of a component
  (sec-custom-renderer-selection: the `experimental.customRenderer` compile option, the
  `customRenderer` attribute of `<svelte:options>`, ComponentRendererModule) and the static
  semantics of custom renderer components (sec-custom-renderer-static-semantics: the constructs
  rejected with `incompatible_with_custom_renderer`, the validations that do not apply, and the
  injection of styles).
  See spec/93-annex-d-formal/12-elements.md (sec-annex-d-elements-full).
-/
import SvelteElements.Crossing

namespace SvelteElements.Full

/-- What a function given as `experimental.customRenderer` returns for a filename
    (sec-custom-renderer-option): a String, null, or any other value (undefined, a Boolean, a
    number, an object). -/
inductive FnResult where
  | str (s : String)
  | null
  | other
deriving DecidableEq, Repr

/-- The value of the `experimental.customRenderer` compile option (sec-custom-renderer-option):
    absent or undefined, `true`, `false`, a String, a function (modelled by what it returns for
    each filename), or any other value. -/
inductive RendererOption where
  | absent
  | tru
  | fls
  | str (s : String)
  | fn (f : String → FnResult)
  | other

/-- The value of the `customRenderer` attribute of `<svelte:options>`
    (sec-custom-renderer-attribute): absent, a String, or null. -/
inductive RendererAttr where
  | absent
  | str (s : String)
  | null
deriving DecidableEq, Repr

/-- Whether a String is a relative path in the sense of options.compile.custom-renderer-value:
    it begins with `./`, `../`, `.\` or `..\`, or is exactly `.` or `..`. -/
def isRelative (s : String) : Bool :=
  s.startsWith "./" || s.startsWith "../" || s.startsWith ".\\" || s.startsWith "..\\" ||
    s == "." || s == ".."

/-- The compile errors of the selection: `options_invalid_value`
    (options.compile.custom-renderer-value, renderer.select.function-invalid) and
    `svelte_options_customrenderer_disabled` (options.element.custom-renderer-disabled). -/
inductive SelectError where
  | optionsInvalidValue
  | attributeDisabled
deriving DecidableEq, Repr

/-- The renderer module of a component (sec-custom-renderers-terms): unset (the feature is
    disabled), null (a DOM component), or a module specifier (a custom renderer component). -/
inductive RendererModule where
  | unset
  | dom
  | module (s : String)
deriving DecidableEq, Repr

/-- The validation of the compile option (options.compile.custom-renderer-value): `true`, a String
    that is not a relative path, or a function; absent disables the feature. -/
def validOption : RendererOption → Bool
  | .absent => true
  | .tru => true
  | .str s => !isRelative s
  | .fn _ => true
  | .fls => false
  | .other => false

/-- ComponentRendererModule(component, options) (sec-componentrenderermodule), preceded by the
    validation of the option (options.compile.custom-renderer-value) and of the attribute, which
    is an error without the option (options.element.custom-renderer-disabled). The empty String as
    the option is not modelled (Annex E). -/
def componentRendererModule (opt : RendererOption) (attr : RendererAttr) (filename : String) :
    Except SelectError RendererModule :=
  if !validOption opt then .error .optionsInvalidValue
  else match opt, attr with
  | .absent, .absent => .ok .unset
  | .absent, _ => .error .attributeDisabled
  | _, .str s => .ok (.module s)
  | _, .null => .ok .dom
  | .tru, .absent => .ok .dom
  | .str s, .absent => .ok (.module s)
  | .fn f, .absent =>
    match f filename with
    | .str s => .ok (.module s)
    | .null => .ok .dom
    | .other => .error .optionsInvalidValue
  | _, .absent => .error .optionsInvalidValue

/-- renderer.select.true: with the option `true`, a component without the attribute is a DOM
    component. -/
theorem select_true (fn : String) : componentRendererModule .tru .absent fn = .ok .dom := rfl

/-- renderer.select.string: with a String option (not a relative path), a component without the
    attribute has that String as its renderer module. -/
theorem select_string (s fn : String) (hr : isRelative s = false) :
    componentRendererModule (.str s) .absent fn = .ok (.module s) := by
  simp [componentRendererModule, validOption, hr]

/-- renderer.select.function, renderer.select.function-invalid: with a function option, a
    component without the attribute gets what the function returns for its filename: a String is
    its renderer module, null makes it a DOM component, and any other value (undefined included)
    is the error `options_invalid_value`. -/
theorem select_function (f : String → FnResult) (fn : String) :
    componentRendererModule (.fn f) .absent fn =
      match f fn with
      | .str s => .ok (.module s)
      | .null => .ok .dom
      | .other => .error .optionsInvalidValue := by
  simp [componentRendererModule, validOption]

/-- renderer.select.attribute, renderer.select.attribute-null,
    options.compile.custom-renderer-function: whatever valid option is set, the attribute decides:
    a String is the renderer module, null a DOM component; a function option is not called (its
    result is not validated). -/
theorem select_attribute (opt : RendererOption) (hv : validOption opt = true)
    (hna : opt ≠ .absent) (a : RendererAttr) (ha : a ≠ .absent) (fn : String) :
    componentRendererModule opt a fn =
      .ok (match a with | .str s => .module s | _ => .dom) := by
  unfold componentRendererModule
  simp only [hv, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
  cases opt <;> cases a <;> first | exact absurd rfl hna | exact absurd rfl ha | rfl |
    simp [validOption] at hv

/-- options.compile.custom-renderer-value: a String option that is a relative path is rejected,
    whatever the component. -/
theorem select_relative_rejected (s : String) (hr : isRelative s = true) (a : RendererAttr)
    (fn : String) : componentRendererModule (.str s) a fn = .error .optionsInvalidValue := by
  simp [componentRendererModule, validOption, hr]

/-! ## Static semantics -/

/-- The constructs of a component that the static semantics of custom renderer components
    inspect (sec-custom-renderer-early-errors, renderer.restrict.allowed). -/
inductive Construct where
  | bindElement
  | bindSvelteElement
  | bindThisElement
  | transition
  | inDir
  | outDir
  | animate
  | onDirective
  | svelteHead
  | svelteWindow
  | svelteDocument
  | svelteBody
  | htmlTag
  | bindComponent
  | useDirective
  | attachment
  | classDirective
  | styleDirective
  | svelteElement
  | svelteBoundary
  | block
  | snippet
  | component
  | constTag
  | plainElement
deriving DecidableEq, Repr

/-- The constructs rejected in a custom renderer component with `incompatible_with_custom_renderer`
    (sec-custom-renderer-early-errors: renderer.restrict.bind-element,
    renderer.restrict.transition, renderer.restrict.animate, renderer.restrict.on-directive,
    renderer.restrict.special-elements, html-tag.custom-renderer). -/
def Construct.restricted : Construct → Bool
  | .bindElement | .bindSvelteElement | .bindThisElement | .transition | .inDir | .outDir
  | .animate | .onDirective | .svelteHead | .svelteWindow | .svelteDocument | .svelteBody
  | .htmlTag => true
  | _ => false

/-- The early errors of sec-custom-renderer-early-errors: a custom renderer component is rejected
    with `incompatible_with_custom_renderer` when its `<svelte:options>` has a `css` attribute
    (renderer.restrict.css-injected) or it contains a rejected construct; a DOM component never
    is (renderer.restrict.dom-components). -/
def rendererEarlyError (isCustom : Bool) (cssAttr : Bool) (cs : List Construct) : Bool :=
  isCustom && (cssAttr || cs.any Construct.restricted)

/-- renderer.restrict.dom-components: a DOM component is never rejected with
    `incompatible_with_custom_renderer`, whatever it contains. -/
theorem dom_never_rejected (cssAttr : Bool) (cs : List Construct) :
    rendererEarlyError false cssAttr cs = false := rfl

/-- sec-custom-renderer-early-errors: a custom renderer component is rejected exactly when it has
    the `css` attribute or one of the rejected constructs. -/
theorem custom_rejected_iff (cssAttr : Bool) (cs : List Construct) :
    rendererEarlyError true cssAttr cs = true ↔ cssAttr = true ∨ ∃ c ∈ cs, c.restricted = true := by
  simp [rendererEarlyError, List.any_eq_true]

/-- renderer.restrict.allowed: a custom renderer component made of the allowed constructs (`bind:`
    on components, `use:`, attachments, `class:` and `style:`, `<svelte:element>`,
    `<svelte:boundary>`, blocks, snippets, components, `{@const}`, plain elements) is not
    rejected. -/
theorem allowed_accepted (cs : List Construct)
    (h : ∀ c ∈ cs, c ∈ [.bindComponent, .useDirective, .attachment, .classDirective,
      .styleDirective, .svelteElement, .svelteBoundary, .block, .snippet, .component, .constTag,
      .plainElement]) :
    rendererEarlyError true false cs = false := by
  unfold rendererEarlyError
  simp only [Bool.true_and, Bool.false_or, List.any_eq_false]
  intro c hc
  have := h c hc
  simp at this
  rcases this with e | e | e | e | e | e | e | e | e | e | e | e <;> subst e <;> simp [Construct.restricted]

/-- The validations that encode rules of HTML (sec-custom-renderer-relaxed-validation):
    accessibility warnings, the HTML content model, self-closing tags, attribute names and the
    content of `textarea`. -/
inductive HtmlRule where
  | a11y
  | placement
  | selfClosing
  | attributeNames
  | textarea
deriving DecidableEq, Repr

/-- Which HTML validations apply to a component (sec-custom-renderer-relaxed-validation): all of
    them to a DOM component, none to a custom renderer component. -/
def htmlRules (isCustom : Bool) : List HtmlRule :=
  if isCustom then [] else [.a11y, .placement, .selfClosing, .attributeNames, .textarea]

/-- renderer.static.no-a11y, renderer.static.no-placement, renderer.static.no-self-closing-warning,
    renderer.static.no-attribute-name-warnings, renderer.static.textarea: none of the HTML
    validations applies to a custom renderer component. Restates the definition. -/
theorem custom_no_html_rules (r : HtmlRule) : r ∉ htmlRules true := by simp [htmlRules]

/-- Whether the compiled component injects its styles (renderer.css.not-injected,
    ce.compile.css-injected, options.css.injected): a custom renderer component never does; a
    custom element component always does; another component when `css` is `"injected"`. -/
def injectsStyles (isCustomRenderer isCustomElement cssInjected : Bool) : Bool :=
  !isCustomRenderer && (isCustomElement || cssInjected)

/-- renderer.css.not-injected: the styles of a custom renderer component are not injected, also
    when it is compiled as a custom element or with `css: "injected"`. -/
theorem custom_renderer_not_injected (ce css : Bool) : injectsStyles true ce css = false := rfl

end SvelteElements.Full
