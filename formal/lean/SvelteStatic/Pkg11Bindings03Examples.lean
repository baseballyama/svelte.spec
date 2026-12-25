/-
  Annex D.5 (SvelteStatic), package 11-bindings-03: the hypotheses of the theorems of
  `Pkg11Bindings03.lean` and `Pkg11Bindings03Accept.lean` can be satisfied. Each example applies the
  theorem to a component whose template is one element with a `bind:` directive, so it also shows what
  the theorem decides, for all options and all answers of the oracles.
-/
import SvelteStatic.Pkg11Bindings03Whole
import SvelteStatic.Pkg15Components02Examples
import SvelteStatic.Pkg16SpecialElements02Examples

namespace SvelteStatic.Pkg11Bindings03.Examples

open SvelteCore
open SvelteStatic.Pkg15Components02 (InTemplate DistinctItems itemSpan)
open SvelteStatic.Pkg15Components02.Examples (single)

/-- `bind:n={h}` at the position 100 (sec-bind-directive-syntax). -/
def bind (n : String) : Directive :=
  ⟨.bind, n, [], some Pkg16SpecialElements02.Examples.exprH, ⟨105, 106⟩, ⟨100, 110⟩⟩

/-- An attribute at the position 10 (sec-attributes-syntax). -/
def attr (n : String) (v : AttrValue) : Attribute := ⟨n, ⟨10, 11⟩, v, ⟨10, 20⟩⟩

/-- The static value `t` (sec-bind-targets-early-errors). -/
def text (t : String) : AttrValue := .chunks .double [.text t t ⟨12, 13⟩]

/-- An element with the attributes `as` and the directive `bind n` (sec-bind-targets). -/
def elem (f : ElementForm) (tag : String) (as : List AttrItem) (n : String) : Element :=
  ⟨f, tag, ⟨1, 6⟩, as ++ [.directive (bind n)], [], .void, ⟨0, 143⟩⟩

/-- The component whose template is `e` (sec-component-structure). -/
def comp (e : Element) : Component :=
  { source := "", ts := false, scripts := [], styles := [], options := [], fragment := [.element e] }

theorem inT (f : ElementForm) (tag : String) (as : List AttrItem) (n : String) :
    InTemplate (comp (elem f tag as n)) (elem f tag as n) := (single rfl rfl _).mpr rfl

theorem hasBind (f : ElementForm) (tag : String) (as : List AttrItem) (n : String) :
    .directive (bind n) ∈ (elem f tag as n).attributes := by simp [elem]

theorem distinct0 (f : ElementForm) (tag : String) (n : String) :
    DistinctItems (comp (elem f tag [] n)) := by
  intro e e' he he' i hi i' hi' _
  cases (single rfl rfl _).mp he; cases (single rfl rfl _).mp he'
  cases List.mem_singleton.mp hi; cases List.mem_singleton.mp hi'
  exact ⟨rfl, rfl⟩

theorem distinct1 (f : ElementForm) (tag : String) (a : String) (v : AttrValue) (n : String) :
    DistinctItems (comp (elem f tag [.attribute (attr a v)] n)) := by
  intro e e' he he' i hi i' hi' hs
  cases (single rfl rfl _).mp he; cases (single rfl rfl _).mp he'
  simp only [elem, List.cons_append, List.nil_append, List.mem_cons, List.not_mem_nil, or_false] at hi hi'
  rcases hi with rfl | rfl <;> rcases hi' with rfl | rfl <;>
    first | exact ⟨rfl, rfl⟩ | exact absurd hs (by simp [itemSpan, attr, bind])

theorem first1 (f : ElementForm) (tag a : String) (v : AttrValue) (n : String) :
    First (elem f tag [.attribute (attr a v)] n).attributes a (attr a v) :=
  ⟨[], [.directive (bind n)], rfl, rfl, fun _ h => by cases h⟩

theorem absent0 (f : ElementForm) (tag n m : String) : Absent (elem f tag [] n).attributes m :=
  fun a h => by cases List.mem_singleton.mp h

theorem absent1 (f : ElementForm) (tag a : String) (v : AttrValue) (n m : String) (h : a ≠ m) :
    Absent (elem f tag [.attribute (attr a v)] n).attributes m := by
  intro b hb
  simp only [elem, List.cons_append, List.nil_append, List.mem_cons, List.not_mem_nil, or_false,
    AttrItem.attribute.injEq, reduceCtorEq] at hb
  subst hb; exact h

theorem static (t : String) : StaticText (text t) t := ⟨_, [(t, t, ⟨12, 13⟩)], rfl, by simp⟩
theorem dyn : Dynamic Pkg16SpecialElements02.Examples.exprH := ⟨_, _, List.mem_singleton.mpr rfl⟩

section
variable (syn : JsSyntax) (st : JsStatic) (jc : JsCodes) (co : OptValue) (fl : List String)

/-- bind.target.unknown-name: `<div bind:clientwidth={h}>` and `<div bind:value:x={h}>`. -/
example : Reports syn st jc co fl (comp (elem .regular "div" [] "clientwidth")) .bind_invalid_name
    ⟨100, 110⟩ :=
  case_sensitive syn st jc co fl _ (distinct0 _ _ _) (inT _ _ _ _) (hasBind _ _ _ _) rfl (.regular rfl)
    (m := "clientWidth") (.inr (.inl (.inr (by decide)))) (by decide) (by decide +kernel)
example : Reports syn st jc co fl (comp (elem .regular "div" [] "value:x")) .bind_invalid_name
    ⟨100, 110⟩ :=
  further_colon syn st jc co fl _ (distinct0 _ _ _) (inT _ _ _ _) (hasBind _ _ _ _) rfl (.regular rfl)
    (by decide +kernel)

/-- bind.target.valid-elements: `bind:value` on `svelte:element`. -/
example : Reports syn st jc co fl (comp (elem (.special .element) "svelte:element" [] "value"))
    .bind_invalid_target ⟨100, 110⟩ :=
  (valid_elements syn st jc co fl _ (distinct0 _ _ _) (inT _ _ _ _) (hasBind _ _ _ _) rfl (.element rfl)
    .value).1 (by decide)

/-- bind.target.invalid-elements: `bind:clientWidth` on `svelte:window`, and not on `svelte:body`. -/
example : Reports syn st jc co fl (comp (elem (.special .window) "svelte:window" [] "clientWidth"))
    .bind_invalid_name ⟨100, 110⟩ :=
  (invalid_elements_iff syn st jc co fl _ (distinct0 _ _ _) (inT _ _ _ _) (hasBind _ _ _ _) rfl (.window rfl)
    (.inr (by decide))).mpr (.inl rfl)

/-- bind.target.general: `bind:clientWidth` on `svelte:body` and on a custom element. -/
example : ∀ k ∈ targetCodes, ¬ Reports syn st jc co fl
    (comp (elem (.special .body) "svelte:body" [] "clientWidth")) k ⟨100, 110⟩ := fun _ hk =>
  general_accepted syn st jc co fl _ (distinct0 _ _ _) (inT _ _ _ _) (hasBind _ _ _ _) rfl (.body rfl)
    (.inl ⟨.inr (by decide), by decide⟩) (by decide) (by decide) (by decide) (by decide) hk
example : ∀ k ∈ targetCodes, ¬ Reports syn st jc co fl
    (comp (elem .regular "my-element" [] "clientWidth")) k ⟨100, 110⟩ := fun _ hk =>
  general_accepted syn st jc co fl _ (distinct0 _ _ _) (inT _ _ _ _) (hasBind _ _ _ _) rfl (.regular rfl)
    (.inl ⟨.inr (by decide), by decide⟩) (by decide) (by decide) (by decide) (by decide) hk

/-- bind.target.input-type: `<input type bind:value={h}>`. -/
example : Reports syn st jc co fl (comp (elem .regular "input" [.attribute (attr "type" .boolean)]
    "value")) .attribute_invalid_type ⟨100, 110⟩ :=
  (input_type_value syn st jc co fl _ (distinct1 _ _ _ _ _) (inT _ _ _ _) (hasBind _ _ _ _) rfl (.regular rfl) rfl
    rfl).mpr ⟨_, first1 _ _ _ _ _, rfl⟩

/-- bind.target.checked-type: `<input type="radio" bind:checked={h}>`. -/
example : Reports syn st jc co fl (comp (elem .regular "input"
    [.attribute (attr "type" (text "radio"))] "checked")) .bind_invalid_target ⟨100, 110⟩ :=
  (checked_type_iff syn st jc co fl _ (distinct1 _ _ _ _ _) (inT _ _ _ _) (hasBind _ _ _ _) rfl (.regular rfl) rfl
    rfl).mpr (.inr ⟨_, _, first1 _ _ _ _ _, static _, by decide⟩)

/-- bind.target.files-type: `<input bind:files={h}>`. -/
example : Reports syn st jc co fl (comp (elem .regular "input" [] "files")) .bind_invalid_target
    ⟨100, 110⟩ :=
  (files_type_iff syn st jc co fl _ (distinct0 _ _ _) (inT _ _ _ _) (hasBind _ _ _ _) rfl (.regular rfl) rfl
    rfl).mpr (.inl (absent0 _ _ _ _))

/-- bind.target.select-multiple: `<select multiple={h} bind:value={h}>`. -/
example : Reports syn st jc co fl (comp (elem .regular "select"
    [.attribute (attr "multiple" Pkg16SpecialElements02.Examples.exprH)] "value"))
    .attribute_invalid_multiple ⟨100, 110⟩ :=
  (select_multiple_iff syn st jc co fl _ (distinct1 _ _ _ _ _) (inT _ _ _ _) (hasBind _ _ _ _) rfl
    (.regular rfl)).mpr ⟨.inl ⟨_, .value, by decide⟩, rfl, by decide, _, first1 _ _ _ _ _, dyn⟩

/-- bind.target.svg-offset-width: `rect` is rejected for `offsetWidth` and accepted for
    `offsetHeight`. -/
example : Reports syn st jc co fl (comp (elem .regular "rect" [] "offsetWidth")) .bind_invalid_target
    ⟨100, 110⟩ :=
  (offset_width_iff syn st jc co fl _ (distinct0 _ _ _) (inT _ _ _ _) (hasBind _ _ _ _) rfl (.regular rfl)
    rfl).mpr (by decide)
example : ∀ k ∈ targetCodes, ¬ Reports syn st jc co fl
    (comp (elem .regular "rect" [] "offsetHeight")) k ⟨100, 110⟩ := fun _ hk =>
  other_dimensions syn st jc co fl _ (distinct0 _ _ _) (inT _ _ _ _) (hasBind _ _ _ _) rfl (.regular rfl)
    (by decide) (by decide) hk

theorem notInput {n en : String} {items : List AttrItem} (h : en ≠ "input") : ¬ BadType n en items :=
  fun h' => h h'.1
theorem notSelect {n en : String} {items : List AttrItem} (h : en ≠ "select") :
    ¬ BadMultiple n en items := fun h' => h h'.1

/-- bind.target.contenteditable: no attribute, a dynamic one, and the static text `false`. -/
example : Reports syn st jc co fl (comp (elem .regular "div" [] "innerHTML"))
    .attribute_contenteditable_missing ⟨100, 110⟩ :=
  (contenteditable_missing_iff syn st jc co fl _ (distinct0 _ _ _) (inT _ _ _ _) (hasBind _ _ _ _) rfl
    (.regular rfl) (by decide) (by decide) (notInput (by decide)) (notSelect (by decide))).mpr
    (absent0 _ _ _ _)
example : Reports syn st jc co fl (comp (elem .regular "div"
    [.attribute (attr "contenteditable" Pkg16SpecialElements02.Examples.exprH)] "innerHTML"))
    .attribute_contenteditable_dynamic ⟨100, 110⟩ :=
  (contenteditable_dynamic_iff syn st jc co fl _ (distinct1 _ _ _ _ _) (inT _ _ _ _) (hasBind _ _ _ _) rfl
    (.regular rfl) (by decide) (by decide) (notInput (by decide)) (notSelect (by decide))).mpr
    ⟨_, first1 _ _ _ _ _, dyn⟩
example : ∀ k ∈ targetCodes, ¬ Reports syn st jc co fl (comp (elem .regular "div"
    [.attribute (attr "contenteditable" (text "false"))] "innerHTML")) k ⟨100, 110⟩ := fun _ hk =>
  contenteditable_static syn st jc co fl _ (distinct1 _ _ _ _ _) (inT _ _ _ _) (hasBind _ _ _ _) rfl
    (.regular rfl) (by decide) (by decide) (notInput (by decide)) (notSelect (by decide))
    (first1 _ _ _ _ _) (.inr ⟨_, static _⟩) hk

/-- bind.target.attribute-names: `<input TYPE="checkbox" bind:checked={h}>` is rejected, and has the
    codes of `<input bind:checked={h}>`. -/
example : Reports syn st jc co fl (comp (elem .regular "input"
    [.attribute (attr "TYPE" (text "checkbox"))] "checked")) .bind_invalid_target ⟨100, 110⟩ :=
  uppercase_type syn st jc co fl _ (distinct1 _ _ _ _ _) (inT _ _ _ _) (hasBind _ _ _ _) rfl rfl rfl rfl
    (absent1 _ _ _ _ _ _ (by decide))
example (v : AttrValue) : ∀ k ∈ targetCodes, (Reports syn st jc co fl (comp (elem .regular "input"
    [.attribute (attr "TYPE" v)] "checked")) k ⟨100, 110⟩ ↔
      Reports syn st jc co fl (comp (elem .regular "input" [] "checked")) k ⟨100, 110⟩) := fun _ hk =>
  ignored_item syn syn st st jc jc co co fl fl (distinct1 _ _ _ _ _) (distinct0 _ _ _) (inT _ _ _ _) (inT _ _ _ _)
    (hasBind _ _ _ _) (hasBind _ _ _ _) rfl rfl rfl (l := []) (r := [.directive (bind "checked")])
    (ignored_case (n := "type") (by decide) (by simp [attr]) (by simp only [attr]; decide +kernel)) rfl rfl rfl rfl hk

/-- bind.target.component: every name, on a component element. -/
example (n : String) : ∀ k ∈ targetCodes, ¬ Reports syn st jc co fl
    (comp (elem .component "Child" [] n)) k ⟨100, 110⟩ := fun _ hk =>
  component_never syn st jc co fl _ (distinct0 _ _ _) (inT _ _ _ _) (hasBind _ _ _ _) (.inl rfl) hk

end

/-! ## `component_accepted` -/

open SvelteStatic.Pkg16SpecialElements02 (PlainTag TargetOk)
open SvelteStatic.Pkg16SpecialElements02.Examples (js bindW plain targetW)

/-- `bind:n={o.w}` (sec-bind-component-props). -/
def member (n : String) : Directive := { bindW with name := n }

/-- `<Child bind:n={o.w} />` (sec-bind-component-props). -/
def child (n : String) : Element :=
  ⟨.component, "Child", ⟨1, 6⟩, bindItems [member n], [], .void, ⟨0, 143⟩⟩

theorem child_plain (n : String) : PlainTag Pkg16SpecialElements02.Examples.syn
    Pkg16SpecialElements02.Examples.st (child n) where
  children := rfl
  exprs i hi f hf := by
    cases List.mem_singleton.mp hi
    cases List.mem_singleton.mp hf
    exact plain _ _ _ (.inr rfl)
  names d hd m hm := by
    cases List.mem_singleton.mp hd
    rcases hm with ⟨h, -⟩ | ⟨-, h, -⟩
    · rcases h with h | h | h | h | h <;> cases h
    · cases h
  arrows d _ _ := Pkg16SpecialElements02.Examples.no_arrow d
  tag _ := by
    show Pkg91AnnexBLegacy01.PlainName (firstSegment "Child")
    constructor <;> decide +kernel
  lets := rfl
  attrs := by
    show Ctx.laterDuplicates ([AttrItem.directive (member n)].filterMap Ctx.attrKey) = []
    rw [List.filterMap_cons]
    cases Ctx.attrKey (.directive (member n)) <;> rfl

theorem member_ok (n : String) : TargetOk Pkg16SpecialElements02.Examples.syn
    Pkg16SpecialElements02.Examples.st (member n) := by
  obtain ⟨ex, h, h'⟩ := targetW
  refine ⟨ex, h, ?_⟩
  rcases h' with ⟨h', _⟩ | h' | ⟨_, f, g, h'⟩
  · exact absurd h' (by decide)
  · exact .inr (.inl h')
  · obtain rfl : js 0 3 "o.w" = ex := by simpa [bindW, AttrValue.singleExpression?] using h
    rw [Pkg16SpecialElements02.Examples.erase] at h'; cases h'

/-- **bind.target.component**: `<Child bind:n={o.w} />` has no compile error for every non-empty name
    `n` and all options. -/
example (jc : JsCodes) (co : OptValue) (fl : List String) (n : String) (hn : n ≠ "") :
    errors (check Pkg16SpecialElements02.Examples.syn Pkg16SpecialElements02.Examples.st
      (CheckOptions.ofCompile co) (Pkg91AnnexBLegacy01.Site.top.component "" false (child n))) = [] :=
  (component_accepted _ _ jc co fl (p := .top) (child_plain n) trivial rfl [member n] rfl
    (fun d h => by cases List.mem_singleton.mp h; rfl)
    (fun d h => by cases List.mem_singleton.mp h; exact hn)
    (fun d h => by cases List.mem_singleton.mp h; exact member_ok n)).1

/-! ## `whole_errors`, `general_whole` and `component_whole` -/

open SvelteStatic.Pkg91AnnexBLegacy01 (Site HostElement)

/-- `<tag bind:n={o.w} />`, an element of the form `f` (sec-bind-targets). -/
def memberElem (f : ElementForm) (tag n : String) (as : List AttrItem) : Element :=
  ⟨f, tag, ⟨1, 6⟩, as ++ [.directive (member n)], [], .void, ⟨0, 143⟩⟩

theorem member_plain (f : ElementForm) (tag n : String) (ht : f = .component → tag = "Child") :
    PlainTag Pkg16SpecialElements02.Examples.syn Pkg16SpecialElements02.Examples.st
      (memberElem f tag n []) where
  children := rfl
  exprs := (child_plain n).exprs
  names := (child_plain n).names
  arrows := (child_plain n).arrows
  tag h := by
    show Pkg91AnnexBLegacy01.PlainName (firstSegment tag)
    rw [ht h]; exact (child_plain n).tag rfl
  lets := by
    cases f with
    | special k => cases k <;> rfl
    | _ => rfl
  attrs := (child_plain n).attrs

theorem member_codes {jc : JsCodes} (hj : ∀ f, jc.tsConstructs f = []) (f : ElementForm)
    (tag n : String) : PlainCodes jc (memberElem f tag n []) where
  ts _ _ _ _ := hj _
  names a h := by cases List.mem_singleton.mp h
  lets d h := by cases List.mem_singleton.mp h; intro h; cases h

theorem member_binds (f : ElementForm) (tag : String) {n : String} (hn : n ≠ "") :
    ∀ d, .directive d ∈ (memberElem f tag n []).attributes → d.kind = .bind →
      d.name ≠ "" ∧ TargetOk Pkg16SpecialElements02.Examples.syn Pkg16SpecialElements02.Examples.st d := by
  intro d h _; cases List.mem_singleton.mp h; exact ⟨hn, member_ok n⟩

/-- An if block around the element. -/
def inIf : Site := .inIf (js 0 1 "h") ⟨0, 0⟩ ⟨0, 200⟩

theorem inIf_plain : inIf.Plain Pkg16SpecialElements02.Examples.syn
    Pkg16SpecialElements02.Examples.st "" :=
  ⟨plain _ _ _ (.inl rfl), by decide +kernel⟩

section
variable (jc : JsCodes) (hj : ∀ f, jc.tsConstructs f = []) (fl : List String)
include hj

/-- **bind.target.general**: `<g bind:focused={o.w} />`, `<my-element bind:offsetWidth={o.w} />` and
    `<svelte:body bind:clientWidth={o.w} />` have no compile error, of any code, except those of the
    compile options. (That there are none for `{}` cannot be proved: the equality of option values is
    an opaque function in Lean.) -/
example : ∀ q ∈ [(ElementForm.regular, "g", "focused"), (.regular, "my-element", "offsetWidth"),
      (.special .body, "svelte:body", "clientWidth"), (.special .window, "svelte:window", "focused"),
      (.regular, "input", "this")], ∀ D ∈ checkAllScoped Pkg16SpecialElements02.Examples.syn
        Pkg16SpecialElements02.Examples.st jc (.object []) fl
        (Site.top.component "" false (memberElem q.1 q.2.1 q.2.2 [])), D.severity = .error →
      D ∈ (codesCtx Pkg16SpecialElements02.Examples.syn Pkg16SpecialElements02.Examples.st jc (.object [])
        (Site.top.component "" false (memberElem q.1 q.2.1 q.2.2 []))).checkCompileOptions := by
  intro q hq D hD hs
  have key : ∀ (f : ElementForm) (tag n en : String), n ≠ "" → (f = .component → tag = "Child") →
      ((f = .regular ∧ tag ≠ "slot") ∨ HostElement (memberElem f tag n [])) →
      ElementName (memberElem f tag n []) en →
      ((NotOnWindow n ∧ ¬ WindowOrDocument en) ∨ OnAny n) → ¬ Content n →
      (n = "offsetWidth" → en ∉ svgElementNames) →
      D ∈ checkAllScoped Pkg16SpecialElements02.Examples.syn Pkg16SpecialElements02.Examples.st jc
        (.object []) fl (Site.top.component "" false (memberElem f tag n [])) →
      D ∈ (codesCtx Pkg16SpecialElements02.Examples.syn Pkg16SpecialElements02.Examples.st jc (.object [])
        (Site.top.component "" false (memberElem f tag n []))).checkCompileOptions := by
    intro f tag n en hn ht hf hen hg hc hsvg hD
    refine (general_whole (.object []) fl (p := .top) (member_plain f tag n ht) trivial ?_ ?_
      (member_codes hj f tag n) trivial (member_binds f tag hn) (rest_accepted rfl ?_) ?_ hen ?_ hs).mp
      hD
    · exact fun _ => .inl fun a h => by cases List.mem_singleton.mp h
    · exact hf.elim .inl fun h => .inr (.inr (.inl h))
    · exact hf.elim .inl fun h => .inr (.inr (.inl ⟨h, rfl⟩))
    · rfl
    · intro d hd _
      cases List.mem_singleton.mp hd
      refine ⟨hg, ?_, ?_, hsvg, fun h => absurd h hc⟩
      · rintro ⟨_, _, a, ⟨l, r, h, _⟩, _⟩
        cases l with
        | nil => cases h
        | cons _ l => cases l <;> cases h
      · rintro ⟨_, _, a, ⟨l, r, h, _⟩, _⟩
        cases l with
        | nil => cases h
        | cons _ l => cases l <;> cases h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl
  · exact key _ _ _ "g" (by decide) (by simp) (.inl ⟨rfl, by decide⟩) (.regular rfl) (by decide)
      (by decide) (by decide) hD
  · exact key _ _ _ "my-element" (by decide) (by simp) (.inl ⟨rfl, by decide⟩) (.regular rfl)
      (by decide) (by decide) (by decide) hD
  · exact key _ _ _ _ (by decide) (by simp) (.inr (.inr (.inr rfl))) (.body rfl) (by decide)
      (by decide) (by decide) hD
  · exact key _ _ _ _ (by decide) (by simp) (.inr (.inl rfl)) (.window rfl) (by decide)
      (by decide) (by decide) hD
  · exact key _ _ _ "input" (by decide) (by simp) (.inl ⟨rfl, by decide⟩) (.regular rfl) (by decide)
      (by decide) (by decide) hD

/-- **bind.target.component**: `<Child bind:n={o.w} />` and `{#if h}<svelte:self bind:n={o.w} />{/if}`
    have no compile error, of any code, for every non-empty name `n`, except those of the options. -/
example (n : String) (hn : n ≠ "") :
    (∀ D ∈ checkAllScoped Pkg16SpecialElements02.Examples.syn Pkg16SpecialElements02.Examples.st jc
      (.object []) fl (Site.top.component "" false (memberElem .component "Child" n [])),
      D.severity = .error → D ∈ (codesCtx Pkg16SpecialElements02.Examples.syn
        Pkg16SpecialElements02.Examples.st jc (.object []) (Site.top.component "" false
          (memberElem .component "Child" n []))).checkCompileOptions) ∧
    ∀ D ∈ checkAllScoped Pkg16SpecialElements02.Examples.syn Pkg16SpecialElements02.Examples.st jc
      (.object []) fl (inIf.component "" false (memberElem (.special .self) "svelte:self" n [])),
      D.severity = .error → D ∈ (codesCtx Pkg16SpecialElements02.Examples.syn
        Pkg16SpecialElements02.Examples.st jc (.object []) (inIf.component "" false
          (memberElem (.special .self) "svelte:self" n []))).checkCompileOptions := by
  constructor
  · intro D hD hs
    exact (component_whole (.object []) fl (p := .top) (member_plain _ _ n fun _ => rfl) trivial
      (.inl rfl) (member_codes hj _ _ n) trivial (member_binds _ _ hn)
      (rest_accepted rfl (.inr (.inl rfl))) rfl hs).mp hD
  · intro D hD hs
    exact (component_whole (.object []) fl (p := inIf)
      (member_plain _ _ n fun h => by cases h) inIf_plain (.inr (.inr rfl)) (member_codes hj _ _ n)
      (hj _) (member_binds _ _ hn)
      (rest_accepted rfl (.inr (.inr (.inr ⟨rfl, fun h => by cases h⟩)))) rfl hs).mp hD

end

end SvelteStatic.Pkg11Bindings03.Examples
