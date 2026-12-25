/-
  Annex D.3 (SvelteStatic): the conditions and hypotheses of the package
  92-annex-c-diagnostics-01 are satisfiable, and refutable: small elements, decided by the kernel.
-/
import SvelteStatic.Pkg92AnnexCDiagnostics01Dynamic

namespace SvelteStatic.Pkg92AnnexCDiagnostics01

open SvelteCore SvelteStatic.A11y

/-- An attribute without value. -/
def exBoolean (n : String) : AttrItem := .attribute ⟨n, sp0, .boolean, sp0⟩

/-- An attribute with the value `{x}`. -/
def exDyn (n : String) (e : Js := default) : AttrItem := .attribute ⟨n, sp0, .expression e false sp0, sp0⟩

/-- An oracle that answers as ECMA-262 for the strings of the examples: ASCII lowercase, the
    split at white space, and four numbers. -/
def exEs : JsText :=
  { TextTable.toJsText
      { numbers := [("2", .number true .pos), ("1.5", .number false .pos), ("-1", .number true .neg),
          ("0", .number true .zero)] } with
    splitWs := splitRuns isEsSpace }

/-- The codes that the checks of an element emit. -/
def exCodes (name : String) (attrs : List AttrItem) : List A11yCode :=
  (elementWarnings exEs (exElem name attrs)).map (·.1.code)

/-- The hypothesis of `tokenlist_split` and `tokenlist_leading_space`. -/
theorem example_splitsAsEs (s : String) : SplitsAsEs exEs s := rfl

/-- The hypothesis on the renderer of `OncePerAttribute`: it holds for every component compiled
    without `experimental.customRenderer`. -/
theorem example_renderer (syn : JsSyntax) (c : Component) :
    ∀ m, rendererModule syn .unset c ≠ .module m := by simp [rendererModule]

/-- a11y.aria-attributes, a11y.misplaced-role: `<meta aria-label="a" ARIA-BUSY="true" role="bogus">`
    and the same attributes on `div`. -/
theorem example_invisible :
    exCodes "meta" [exAttr "aria-label" "a", exAttr "ARIA-BUSY" "true", exAttr "role" "bogus"] =
      [.a11y_aria_attributes, .a11y_aria_attributes, .a11y_misplaced_role, .a11y_unknown_role] ∧
    exCodes "div" [exAttr "aria-label" "a", exAttr "ARIA-BUSY" "true"] = [] := by decide +kernel

/-- a11y.unknown-aria-attribute: `aria-labeledby` and `aria-` alone. -/
theorem example_unknown :
    exCodes "div" [exAttr "aria-labeledby" "a", exAttr "aria-" "b", exAttr "aria" "c"] =
      [.a11y_unknown_aria_attribute, .a11y_unknown_aria_attribute] := by decide +kernel

/-- a11y.hidden: `aria-hidden` on `h1`, with a static value, without value and dynamic. -/
theorem example_hidden :
    exCodes "h1" [exAttr "aria-label" "l", exAttr "aria-hidden" "false"] = [.a11y_hidden] ∧
    exCodes "h1" [exAttr "aria-label" "l", exDyn "aria-hidden"] = [.a11y_hidden] ∧
    exCodes "h1" [exAttr "aria-label" "l", exBoolean "aria-hidden"] =
      [.a11y_hidden, .a11y_incorrect_aria_attribute_type_boolean] := by decide +kernel

/-- a11y.aria-activedescendant: reported on `div`, and not with `tabindex`, with a spread or on an
    interactive element. -/
theorem example_activedescendant :
    exCodes "div" [exAttr "aria-activedescendant" "a"] =
      [.a11y_aria_activedescendant_has_tabindex] ∧
    exCodes "div" [exAttr "aria-activedescendant" "a", exAttr "tabindex" "-1"] = [] ∧
    exCodes "div" [exAttr "aria-activedescendant" "a", .spread default sp0] = [] ∧
    exCodes "input" [exAttr "aria-activedescendant" "a"] = [] := by decide +kernel

/-- sec-a11y-aria-value: an invalid and a valid value of each type. -/
theorem example_values :
    exCodes "div" [exAttr "aria-details" "", exBoolean "aria-label", exAttr "aria-valuemax" "abc"] =
      [.a11y_incorrect_aria_attribute_type, .a11y_incorrect_aria_attribute_type,
       .a11y_incorrect_aria_attribute_type] ∧
    exCodes "div" [exAttr "aria-details" " ", exAttr "aria-valuemax" "1.5"] = [] ∧
    exCodes "div" [exAttr "aria-busy" "TRUE", exAttr "aria-atomic" "false"] =
      [.a11y_incorrect_aria_attribute_type_boolean] ∧
    exCodes "div" [exAttr "aria-owns" "", exAttr "aria-controls" " "] =
      [.a11y_incorrect_aria_attribute_type_idlist] ∧
    exCodes "div" [exAttr "aria-level" "1.5", exAttr "aria-colcount" "-1", exAttr "aria-setsize" ""] =
      [.a11y_incorrect_aria_attribute_type_integer, .a11y_incorrect_aria_attribute_type_integer] ∧
    exCodes "div" [exAttr "aria-live" "loud", exAttr "aria-current" "PAGE"] =
      [.a11y_incorrect_aria_attribute_type_token] ∧
    exCodes "div" [exAttr "aria-relevant" " text", exAttr "aria-dropeffect" "copy\t MOVE"] =
      [.a11y_incorrect_aria_attribute_type_tokenlist] ∧
    exCodes "div" [exAttr "aria-checked" "MIXED", exAttr "aria-pressed" "mixed"] =
      [.a11y_incorrect_aria_attribute_type_tristate] := by decide +kernel

/-- a11y.accesskey, a11y.misplaced-scope, a11y.positive-tabindex. -/
theorem example_other :
    exCodes "span" [exDyn "ACCESSKEY", exAttr "scope" "row"] = [.a11y_accesskey, .a11y_misplaced_scope] ∧
    exCodes "th" [exAttr "scope" "row"] = [] ∧
    exCodes "button" [exAttr "aria-label" "l", exBoolean "tabindex"] = [.a11y_positive_tabindex] ∧
    exCodes "button" [exAttr "aria-label" "l", exAttr "tabindex" "2"] = [.a11y_positive_tabindex] ∧
    exCodes "button" [exAttr "aria-label" "l", exAttr "tabindex" "0"] = [] ∧
    exCodes "button" [exAttr "aria-label" "l", exDyn "tabindex"] = [] := by decide +kernel

/-- a11y.supports-props.explicit and a11y.supports-props.implicit: an explicit role, an implicit
    one, an abstract one, `none`, and a name in upper case. -/
theorem example_supports :
    exCodes "div" [exAttr "role" "article", exAttr "aria-checked" "true"] =
      [.a11y_role_supports_aria_props] ∧
    exCodes "li" [exAttr "aria-checked" "true", exAttr "aria-level" "2", exAttr "ARIA-PRESSED" "true"] =
      [.a11y_role_supports_aria_props_implicit] ∧
    exCodes "div" [exAttr "role" "none", exAttr "aria-label" "x"] = [.a11y_role_supports_aria_props] ∧
    exCodes "div" [exAttr "aria-checked" "true"] = [] := by decide +kernel

/-- `EffectiveRoleIs` and `ImplicitRoleIs` have both answers. -/
theorem example_roles :
    EffectiveRoleIs (exElem "div" [exAttr "role" "switch checkbox"]) "switch" ∧
    (∀ r, ¬EffectiveRoleIs (exElem "div" [exDyn "role"]) r) ∧
    ImplicitRoleIs (exElem "input" [exAttr "type" "text", exAttr "list" "l"]) "combobox" ∧
    ImplicitRoleIs (exElem "input" [exAttr "type" "text"]) "textbox" ∧
    (∀ r, ¬ImplicitRoleIs (exElem "div" []) r) := by
  simp only [← effectiveRole_iff, ← implicitRole_iff]
  refine ⟨by decide +kernel, fun r => ?_, by decide +kernel, by decide +kernel, fun r => ?_⟩
  · rw [show effectiveRole (exElem "div" [exDyn "role"]) = none by decide +kernel]; simp
  · rw [show implicitRole (exElem "div" []) = none by decide +kernel]; simp

/-- a11y.attr.dynamic: the hypotheses of `elementWarnings_dynamic` for `<li aria-level={x}>` and
    `<li aria-level="a{y}">`, and of `dynamic_of_null`. -/
theorem example_dynamic (x y : Js) :
    let a : Attribute := ⟨"aria-level", sp0, .expression x false sp0, sp0⟩
    let v : AttrValue := .chunks .double [.text "a" "a" sp0, .expression y sp0]
    Dynamic a ∧ Dynamic { a with value := v } ∧
      staticValue (some { a with value := v }) = .null ∧
      Ctx.isEventAttribute a = Ctx.isEventAttribute { a with value := v } ∧
      (∀ q, a.value ≠ .chunks q []) ∧
      (∀ pre t1 d1 s1 t2 d2 s2 post,
        a.value.chunkList ≠ pre ++ Chunk.text t1 d1 s1 :: Chunk.text t2 d2 s2 :: post) := by
  refine ⟨⟨x, sp0, by simp [AttrValue.chunkList]⟩, ⟨y, sp0, by simp [AttrValue.chunkList]⟩, rfl, ?_,
    by simp, ?_⟩
  · have hn : ¬"on".toList <+: "aria-level".toList := by decide +kernel
    rw [isEvent_of_name _ hn, isEvent_of_name _ hn]
  · intro pre t1 d1 s1 t2 d2 s2 post h
    have := congrArg List.length h
    simp [AttrValue.chunkList] at this
    omega

/-- The hypothesis of `a11yRaw_static` for an element inside a block: `{#if t}<li aria-level={x}>{/if}`
    and `{#if t}<li aria-level="a{y}">{/if}`. -/
theorem example_dynamic_block (t x y : Js) :
    let li (v : AttrValue) : Node :=
      .element ⟨.regular, "li", sp0, [.attribute ⟨"aria-level", sp0, v, sp0⟩], [], .endTag, sp0⟩
    let block (v : AttrValue) : Node := .ifBlock ⟨[⟨t, [li v], sp0⟩], none, sp0⟩
    NodesSim [block (.expression x false sp0)]
      [block (.chunks .double [.text "a" "a" sp0, .expression y sp0])] := by
  have hn : ¬"on".toList <+: "aria-level".toList := by decide +kernel
  refine .cons (.ifBlock (.cons (.cons (.element (.cons (.attr ⟨rfl, rfl, ?_⟩) .nil) .nil) .nil) .nil)
    .none) .nil
  rw [isEvent_of_name _ hn, isEvent_of_name _ hn]

end SvelteStatic.Pkg92AnnexCDiagnostics01
