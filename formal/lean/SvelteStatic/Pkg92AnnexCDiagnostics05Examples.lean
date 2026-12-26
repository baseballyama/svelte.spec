/-
  Annex D.3 (SvelteStatic): the conditions and hypotheses of the package
  92-annex-c-diagnostics-05 are satisfiable, and refutable: small components, decided by the kernel.
-/
import SvelteStatic.Pkg92AnnexCDiagnostics05Full

namespace SvelteStatic.Pkg92AnnexCDiagnostics05

open SvelteCore SvelteStatic.A11y SvelteStatic.Unified SvelteStatic.Pkg02Markup05

/-- An `img` without attributes. -/
def exImg : Node := exNode "img" []

/-- A comment that ignores `a11y_missing_attribute`. -/
def exIgn : Node := exIgnore "a11y_missing_attribute"

/-- The codes of the accessibility warnings of a component with the given template. -/
def exCodes (runes : Bool) (f : Fragment) : List A11yCode :=
  (a11yWarnings runes exOrc .unset (exComponent f)).map (·.code)

/-- An await block with its three fragments. -/
def exAwait (p t c : List Node) : Node :=
  .awaitBlock ⟨default, some p, some ⟨none, t, false, sp0⟩, some ⟨none, c, false, sp0⟩, sp0⟩

/-- a11y.ignore: a comment applies to the next element, over text and other comments, and to what is
    inside that element; it does not apply to a sibling after it, to an element in another branch
    of a block, or to an element after its fragment. -/
theorem example_ignore (runes : Bool) :
    exCodes runes [exImg] = [.a11y_missing_attribute] ∧
    exCodes runes [exIgn, exText " x ", .comment ⟨"c", sp0⟩, exImg] = [] ∧
    exCodes runes [exIgn, exNode "div" [exNode "p" [exImg]]] = [] ∧
    exCodes runes [exIgn, exNode "b" [], exImg] = [.a11y_missing_attribute] ∧
    exCodes runes [exNode "p" [exIgn], exImg] = [.a11y_missing_attribute] ∧
    exCodes runes [exImg, exIgn] = [.a11y_missing_attribute] ∧
    exCodes runes [exIgn, .ifBlock ⟨[⟨default, [exImg], sp0⟩], some [exImg], sp0⟩] = [] ∧
    exCodes runes [.ifBlock ⟨[⟨default, [exIgn, exImg], sp0⟩], some [exImg], sp0⟩] =
      [.a11y_missing_attribute] ∧
    exCodes runes [exAwait [exIgn, exImg] [exImg] [exIgn, exImg]] = [.a11y_missing_attribute] := by
  cases runes <;> decide +kernel

/-- `Occurs`, with an element in the else branch of a block after a comment: the codes of the comment
    before the block apply, those of the comment in the first branch do not. -/
example (e : Element) : Occurs [] [] [exIgn, .ifBlock ⟨[⟨default, [exIgnore "a11y_hidden"], sp0⟩],
    some [.element e], sp0⟩] e [.block .if_] [" svelte-ignore a11y_missing_attribute "] := by
  have h := Occurs.inside (anc := []) (inh := []) [exIgn] (post := [])
    (n := .ifBlock ⟨[⟨default, [exIgnore "a11y_hidden"], sp0⟩], some [.element e], sp0⟩)
    (.ifElse _ rfl) (.here [] e [])
  exact h

/-- The hypotheses of `ignore_figcaption` hold for a `figure` whose `figcaption` is in the middle, with a
    comment that ignores the code directly before it; and the conclusion fails without `hi`. -/
example (runes : Bool) :
    elementHolds exOrc ⟨⟨.regular, "figure", sp0, [], [exNode "p" []] ++ [exNode "figcaption" [],
      exNode "p" []], .endTag, sp0⟩, []⟩ .figcaptionIndex = true ∧
    (∀ data, AppliesTo [exText "x"] data →
      "a11y_figcaption_index" ∉ Ctx.ignoreCodes runes data) ∧
    AppliesTo [exIgnore "a11y_figcaption_index"] " svelte-ignore a11y_figcaption_index " ∧
    "a11y_figcaption_index" ∈ Ctx.ignoreCodes runes " svelte-ignore a11y_figcaption_index " := by
  refine ⟨by decide +kernel, fun data h => ?_, mem_applyingIgnores.mp (by decide +kernel), ?_⟩
  · have := mem_applyingIgnores.mpr h
    have hn : applyingIgnores [exText "x"] = [] := by decide +kernel
    rw [hn] at this
    cases this
  · cases runes <;> decide +kernel

/-! ## svelte:element and the custom renderer -/

/-- A `svelte:element` with attributes. -/
def exDynamic (attrs : List AttrItem) (children : List Node := []) : Elem :=
  ⟨⟨.special .element, "svelte:element", sp0, attrs, children, .endTag, sp0⟩, []⟩

/-- a11y.scope.svelte-element: with `this="img"` no `alt` is missing, `accesskey` is reported, and
    `scope` is reported for a regular element that is no `th` only. -/
theorem example_svelteElement :
    exRules (exDynamic [exAttr "this" "img"]) = [] ∧
    exRules (exElem "img" []) = [.missingRequired] ∧
    exRules (exDynamic [exAttr "this" "img", exAttr "accesskey" "a"]) = [.accesskey] ∧
    exRules (exDynamic [exAttr "this" "p", exAttr "scope" "row"]) = [] ∧
    exRules (named (exDynamic [exAttr "this" "p", exAttr "scope" "row"])) = [.misplacedScope] := by
  decide +kernel

/-- The hypotheses of `svelteElement_this`. -/
example : exOrc.toLowerCase "this" = "this" ∧ (exDynamic []).e.form = .special .element :=
  ⟨by decide +kernel, rfl⟩

/-- A component whose `<svelte:options>` has the given attributes. -/
def exOptions (as : List AttrItem) (f : Fragment) : Component :=
  ⟨"", false, [], [], [⟨.options, "svelte:options", sp0, as, [], .endTag, sp0⟩], f⟩

/-- An oracle of JavaScript whose expressions all have the given form. -/
def exSyn (s : ExprShape) : JsSyntax :=
  ⟨fun _ _ _ _ => none, fun _ => s, fun _ => [], fun _ => [], fun _ => false, fun _ => []⟩

/-- An attribute with an expression in braces. -/
def exExpr (n : String) : AttrItem := .attribute ⟨n, sp0, .expression default false sp0, sp0⟩

/-- `Selects`: the attribute with a text, a string and `null`, over an option that names a module. -/
example (syn : JsSyntax) (f : Fragment) :
    Selects syn .true_ (exOptions [exAttr "customRenderer" "r"] f) (.module "r") ∧
    Selects (exSyn (.literal (.string "r"))) .true_ (exOptions [exExpr "customRenderer"] f)
      (.module "r") ∧
    Selects (exSyn (.literal .null)) (.module "m") (exOptions [exExpr "customRenderer"] f) .null ∧
    Selects syn (.function (some "m")) (exComponent f) (.module "m") ∧
    ¬ NoCustom (exOptions [exExpr "customRenderer"] f) := by
  have nc : NoCustom (exComponent f) := fun e he => by cases he
  refine ⟨.attribute (by simp) rfl ⟨[], [], rfl, rfl, fun b hb => by cases hb⟩ (.text rfl),
    .attribute (by simp) rfl ⟨[], [], rfl, rfl, fun b hb => by cases hb⟩ (.string rfl rfl),
    .attribute (by simp) rfl ⟨[], [], rfl, rfl, fun b hb => by cases hb⟩ (.null rfl rfl),
    .returnsString "m" nc, fun h => ?_⟩
  exact h _ (.head _) _ (.head _) rfl

/-! ## The full check -/

/-- An input of the full check. -/
def exInput (runes : Bool) (filtered : List String) (r : RendererOption := .unset) : UInput :=
  { «syntax» := default, «static» := default, codes := {}, filtered, renderer := r,
    compileOptions := .object [⟨"runes", .bool runes⟩, ⟨"dev", .bool runes⟩] }

/-- `ToDom` holds without the option and with a function that returns null, and not for a renderer
    module. -/
example : ToDom (exInput true []) (exComponent [exImg]) ∧
    ToDom (exInput true [] (.function none)) (exComponent [exImg]) ∧
    ¬ ToDom (exInput true [] (.module "r")) (exComponent [exImg]) := by
  have nc : NoCustom (exComponent [exImg]) := fun e he => by cases he
  refine ⟨fun m h => ?_, fun m h => ?_, fun h => h "r" (selects_sound (.string "r" nc))⟩
  · have h' := (selects_sound (.unset _)).symm.trans h
    cases h'
  · have h' := (selects_sound (.returnsNull nc)).symm.trans h
    cases h'

/-- a11y.mode-independent, a11y.warning-filter: a comment with a dashed code suppresses in legacy mode
    only, though the warning before suppression is the same; the filter removes the code that it
    rejects. -/
theorem example_modes (runes : Bool) :
    (a11yRaw exOrc (exComponent [exIgnore "a11y-missing-attribute", exImg])).map
      (fun w => (w.rule.code, ignored runes w.ignores w.rule.code)) =
        [(.a11y_missing_attribute, !runes)] := by
  cases runes <;> decide +kernel

/-- The accessibility codes that the full check reports for the component of `example_modes`. -/
def exFull (runes : Bool) (filtered : List String) (r : RendererOption := .unset) : List String :=
  (a11yOf (unifiedLate (exInput runes filtered r)
    (exComponent [exIgnore "a11y-missing-attribute", exImg]))).map (·.code.name)

#guard exFull true [] == ["a11y_missing_attribute"]
#guard exFull false [] == []
#guard exFull true ["a11y_missing_attribute"] == []
#guard exFull true ["a11y_hidden"] == ["a11y_missing_attribute"]
#guard exFull true [] (.module "r") == []
#guard runesOf (exInput true []) (exComponent []) && !runesOf (exInput false []) (exComponent [])

/-! ## The check with the comments (`checkIgnores`) -/

/-- A `figure` at 10 to 60 with a text, a comment and a `figcaption` between other nodes, after a comment. -/
def exFigure (before inner : String) : Component :=
  exComponent [.comment ⟨before, ⟨0, 10⟩⟩, .element ⟨.regular, "figure", ⟨11, 17⟩, [],
    [.element ⟨.regular, "b", ⟨20, 21⟩, [], [], .endTag, ⟨19, 25⟩⟩, .comment ⟨inner, ⟨25, 35⟩⟩,
     .element ⟨.regular, "figcaption", ⟨36, 40⟩, [], [], .endTag, ⟨35, 45⟩⟩,
     .element ⟨.regular, "b", ⟨46, 47⟩, [], [], .endTag, ⟨45, 50⟩⟩], .endTag, ⟨10, 60⟩⟩]

/-- The accessibility codes that `check-ignores` reports. -/
def exChecked (runes : Bool) (before inner : String) (filtered : List String := []) : List String :=
  (a11yOf (checkIgnores (exInput runes filtered) {} (exFigure before inner))).map (·.code.name)

/-! a11y.ignore, the last sentence: the comment before the `figure` suppresses, the one before the
`figcaption` does not. -/

#guard exChecked true "c" "c" == ["a11y_figcaption_index"]
#guard exChecked true "svelte-ignore a11y_figcaption_index" "c" == []
#guard exChecked true "c" "svelte-ignore a11y_figcaption_index" == ["a11y_figcaption_index"]
#guard exChecked false "svelte-ignore a11y-figcaption-index" "c" == []
#guard exChecked true "svelte-ignore a11y-figcaption-index" "c" == ["a11y_figcaption_index"]
#guard exChecked true "c" "c" ["a11y_figcaption_index"] == []

/-- The hypotheses of `check_ignore` about the spans hold for this component, and its `figure` emits the
    rule. -/
example (before inner : String) : SpansNested (exFigure before inner) ∧
    (∀ n ∈ JsFacts.targets {}, ¬ Within ⟨10, 60⟩ n) ∧ (exFigure before inner).scripts = [] ∧
    ToDom (exInput true []) (exFigure before inner) := by
  refine ⟨(spansNested_iff (exInput true []).static.toJsStatic _).mp ?_, fun n hn => (by cases hn), rfl,
    fun m h => ?_⟩
  · rfl
  · have nc : NoCustom (exFigure before inner) := fun e he => by cases he
    have h' := (selects_sound (.unset _)).symm.trans h
    cases h'

end SvelteStatic.Pkg92AnnexCDiagnostics05
