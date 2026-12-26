/-
  Annex D.5 (SvelteStatic), work package 92-annex-c-diagnostics-05, part 2: the checks of
  `svelte:element` (a11y.scope.svelte-element) and of a component compiled for a custom renderer
  (a11y.scope.custom-renderer, sec-componentrenderermodule).

  `svelteElement_warnings` says what the two terms of a11y.scope.svelte-element mean for every rule: the
  warnings of a `svelte:element` are those of a regular element whose tag name is the string
  `svelte:element`, without the five rules that are not for dynamic elements. `svelteElement_this`:
  they do not change with the value of `this`.

  `Selects` is ComponentRendererModule as a relation, one constructor for each way of the algorithm
  to a result, and `custom_renderer` states the requirement with it.
-/
import SvelteStatic.Pkg92AnnexCDiagnostics05

namespace SvelteStatic.Pkg92AnnexCDiagnostics05

open SvelteCore SvelteStatic.A11y

/-! ## a11y.scope.svelte-element -/

/-- The rules whose clause says "*E* is not a dynamic element": a11y.aria-activedescendant,
    a11y.misplaced-scope, a11y.required-props, a11y.click-events and
    a11y.noninteractive-tabindex. -/
def notForDynamic : List Rule :=
  [.ariaActivedescendant, .misplacedScope, .requiredProps, .clickEvents, .noninteractiveTabindex]

/-- The regular element with the same attributes, content and ancestors as `E` and the tag name
    `svelte:element`. (No source text has such an element: it is used to say what the tag name of a
    `svelte:element` is for the checks, a11y.scope.svelte-element.) -/
def named (E : Elem) : Elem := ⟨{ E.e with form := .regular, name := "svelte:element" }, E.anc⟩

section
variable {E : Elem} (hE : E.e.form = .special .element)
include hE

theorem dynamic_true : E.dynamic = true := by
  simp only [Elem.dynamic, hE]; decide

theorem tag_eq : E.tag = "svelte:element" := by
  simp [Elem.tag, dynamic_true hE]

omit hE in
theorem named_dynamic : (named E).dynamic = false := by
  show (ElementForm.regular == ElementForm.special SpecialKind.element) = false
  decide

omit hE in
theorem named_tag : (named E).tag = "svelte:element" := by
  simp only [Elem.tag, named_dynamic]; rfl

theorem named_attr (orc : JsText) (r : Rule) (a : Attribute) :
    attrHolds orc E r a = (attrHolds orc (named E) r a && !notForDynamic.contains r) := by
  have ht : (named E).tag = E.tag := by rw [named_tag, tag_eq hE]
  have hi : implicitRole (named E) = implicitRole E := by unfold implicitRole; rw [ht]; rfl
  have hr : roleName (named E) = roleName E := by unfold roleName; rw [hi]; rfl
  have hc : (named E).has = E.has := rfl
  have hw : closestAncestorIn (named E) = closestAncestorIn E := rfl
  cases r <;>
    simp only [attrHolds, ht, hr, hc, hw, named_dynamic, dynamic_true hE, notForDynamic] <;>
    simp

theorem named_token (r : Rule) (t : String) :
    tokenHolds E r t = (tokenHolds (named E) r t && !notForDynamic.contains r) := by
  have ht : (named E).tag = E.tag := by rw [named_tag, tag_eq hE]
  have hi : implicitRole (named E) = implicitRole E := by unfold implicitRole; rw [ht]; rfl
  have hv : interactivity (named E) = interactivity E := by unfold interactivity; rw [ht]; rfl
  have hc : (named E).has = E.has := rfl
  have hs : (named E).hasSpread = E.hasSpread := rfl
  have hd : hasDisabled (named E) = hasDisabled E := rfl
  have hh : isHidden (named E) = isHidden E := rfl
  have hl : (named E).handles = E.handles := rfl
  have hw : closestAncestorIn (named E) = closestAncestorIn E := rfl
  cases r <;>
    simp only [tokenHolds, ht, hi, hv, hc, hs, hd, hh, hl, hw, dynamic_true hE, notForDynamic] <;>
    simp

theorem named_element (orc : JsText) (r : Rule) :
    elementHolds orc E r = (elementHolds orc (named E) r && !notForDynamic.contains r) := by
  have ht : (named E).tag = E.tag := by rw [named_tag, tag_eq hE]
  have hv : interactivity (named E) = interactivity E := by unfold interactivity; rw [ht]; rfl
  have he : effectiveRole (named E) = effectiveRole E := rfl
  have hc : (named E).has = E.has := rfl
  have hs : (named E).hasSpread = E.hasSpread := rfl
  have hh : isHidden (named E) = isHidden E := rfl
  have hl : (named E).handles = E.handles := rfl
  have hls : (named E).handlers = E.handlers := rfl
  have h1 : headingElements.contains "svelte:element" = false := by decide +kernel
  have h2 : requiredAttributes.lookup "svelte:element" = none := by decide +kernel
  cases r <;>
    simp only [elementHolds, ht, hv, he, hc, hs, hh, hl, hls, tag_eq hE, dynamic_true hE, h1, h2,
      notForDynamic] <;>
    simp

end

theorem filterMap_guard {α β : Type} (p q k : α → Bool) (f : α → β) (g : β → Bool)
    (hk : ∀ x, g (f x) = k x) (hp : ∀ x, p x = (q x && k x)) : ∀ l : List α,
    l.filterMap (fun x => if p x then some (f x) else none) =
      (l.filterMap (fun x => if q x then some (f x) else none)).filter g
  | [] => rfl
  | x :: l => by
    have ih := filterMap_guard p q k f g hk hp l
    simp only [List.filterMap_cons, hp x]
    cases hq : q x <;> cases hx : k x <;> simp_all

theorem filter_flatMap {α β : Type} (f : α → List β) (g : β → Bool) :
    ∀ l : List α, (l.flatMap f).filter g = l.flatMap (fun a => (f a).filter g)
  | [] => rfl
  | a :: l => by simp [List.filter_append, filter_flatMap f g l]

/-- **a11y.scope.svelte-element**: the checks are performed for every `svelte:element`, wherever it
    is (`isChecked`; with `mem_checkedElements`, every one of the template is in `checkedElements`),
    and their warnings, with their sites and their order, are those that a regular element with the
    tag name `svelte:element` and the same attributes, content and ancestors would have, except those
    of the rules that are not for a dynamic element (`notForDynamic`). The name of the element is
    the only thing of it that the right side replaces. -/
theorem svelteElement_warnings (orc : JsText) (E : Elem) (hE : E.e.form = .special .element) :
    isChecked E.anc E.e = true ∧
      elementWarnings orc E =
        (elementWarnings orc (named E)).filter (fun w => !notForDynamic.contains w.1) := by
  constructor
  · simp only [isChecked, hE, Bool.or_eq_true]; exact .inr (by decide)
  · unfold elementWarnings
    rw [List.filter_append, filter_flatMap]
    have hp : (named E).plain = E.plain := rfl
    rw [hp]
    congr 1
    · congr 1
      funext ⟨a, i⟩
      simp only
      rw [List.filter_append, filter_flatMap]
      congr 1
      · exact filterMap_guard _ _ (fun r => !notForDynamic.contains r) (fun r => (r, Site.attr i)) (fun w => !notForDynamic.contains w.1)
          (fun _ => rfl) (fun r => named_attr hE orc r a) _
      · congr 1
        funext ⟨t, j⟩
        exact filterMap_guard _ _ (fun r => !notForDynamic.contains r) (fun r => (r, Site.token i j)) (fun w => !notForDynamic.contains w.1)
          (fun _ => rfl) (fun r => named_token hE r t) _
    · exact filterMap_guard _ _ (fun r => !notForDynamic.contains r) (fun r => (r, Site.element)) (fun w => !notForDynamic.contains w.1)
          (fun _ => rfl) (fun r => named_element hE orc r) _

/-- a11y.scope.svelte-element, the dynamic element: a rule of `notForDynamic` is never reported for a
    `svelte:element`. -/
theorem svelteElement_dynamic (orc : JsText) (E : Elem) (hE : E.e.form = .special .element) :
    ∀ r ∈ notForDynamic, ∀ s, (r, s) ∉ elementWarnings orc E := by
  intro r hr s h
  rw [(svelteElement_warnings orc E hE).2, List.mem_filter] at h
  simp [hr] at h

/-! ### The value of `this` -/

/-- An item of the start tag with the value of an attribute named `this` replaced by `v`. -/
def thisItem (v : AttrValue) : AttrItem → AttrItem
  | .attribute a => .attribute (if a.name = "this" then { a with value := v } else a)
  | x => x

/-- The element with another value of its attribute `this` (sec-svelte-element). -/
def withThis (v : AttrValue) (E : Elem) : Elem :=
  ⟨{ E.e with attributes := E.e.attributes.map (thisItem v) }, E.anc⟩

/-- An attribute with another value when it is named `this`. -/
def thisAttr (v : AttrValue) (a : Attribute) : Attribute :=
  if a.name = "this" then { a with value := v } else a

theorem thisAttr_name (v : AttrValue) (a : Attribute) : (thisAttr v a).name = a.name := by
  unfold thisAttr; split <;> rfl

theorem isEvent_this (v : AttrValue) (a : Attribute) :
    Ctx.isEventAttribute (thisAttr v a) = Ctx.isEventAttribute a := by
  unfold thisAttr
  split
  · rename_i h
    have : ("this".startsWith "on") = false := by decide +kernel
    simp [Ctx.isEventAttribute, h, this]
  · rfl

theorem find_map_this (v : AttrValue) (n : String) (hn : n ≠ "this") : ∀ l : List Attribute,
    (l.map (thisAttr v)).find? (·.name == n) = l.find? (·.name == n)
  | [] => rfl
  | a :: l => by
    simp only [List.map_cons, List.find?_cons, thisAttr_name, find_map_this v n hn l]
    cases h : (a.name == n) with
    | false => rfl
    | true =>
      have : a.name ≠ "this" := by rw [beq_iff_eq.mp h]; exact hn
      simp [thisAttr, this]

section
variable (v : AttrValue) (E : Elem)

theorem this_plain : (withThis v E).plain = E.plain.map (thisAttr v) := by
  show (E.e.attributes.map (thisItem v)).filterMap _ = _
  unfold Elem.plain
  rw [List.filterMap_map, List.map_filterMap]
  congr 1
  funext x
  cases x with
  | «attribute» a =>
    show (if Ctx.isEventAttribute (thisAttr v a) then none else some (thisAttr v a)) =
      Option.map (thisAttr v) (if Ctx.isEventAttribute a then none else some a)
    rw [isEvent_this]; cases Ctx.isEventAttribute a <;> rfl
  | _ => rfl

theorem this_attr (n : String) (hn : n ≠ "this") : (withThis v E).attr n = E.attr n := by
  unfold Elem.attr; rw [this_plain, find_map_this v n hn]

theorem this_has : (withThis v E).has = E.has := by
  funext n
  unfold Elem.has
  rw [this_plain, List.any_map]
  congr 1
  funext a
  simp [Function.comp, thisAttr_name]

theorem this_sv (n : String) (hn : n ≠ "this") : (withThis v E).sv n = E.sv n := by
  unfold Elem.sv; rw [this_attr v E n hn]

theorem this_stv (n : String) (hn : n ≠ "this") : (withThis v E).stv n = E.stv n := by
  unfold Elem.stv; rw [this_attr v E n hn]

theorem this_spread : (withThis v E).hasSpread = E.hasSpread := by
  show (E.e.attributes.map (thisItem v)).any _ = _
  unfold Elem.hasSpread
  rw [List.any_map]
  congr 1
  funext x; cases x <;> rfl

theorem this_handlers : (withThis v E).handlers = E.handlers := by
  show (E.e.attributes.map (thisItem v)).filterMap _ = _
  unfold Elem.handlers
  rw [List.filterMap_map]
  congr 1
  funext x
  cases x with
  | «attribute» a =>
    show (if Ctx.isEventAttribute (thisAttr v a) then some (dropChars (thisAttr v a).name 2) else none) = _
    rw [isEvent_this, thisAttr_name]
  | _ => rfl

theorem this_handles : (withThis v E).handles = E.handles := by
  funext hs; unfold Elem.handles; rw [this_handlers]

theorem this_effective : effectiveRole (withThis v E) = effectiveRole E := by
  unfold effectiveRole; rw [this_stv v E _ (by decide)]

theorem this_hidden : isHidden (withThis v E) = isHidden E := by
  unfold isHidden; rw [this_has, this_sv v E _ (by decide)]

theorem this_disabled : hasDisabled (withThis v E) = hasDisabled E := by
  unfold hasDisabled; rw [this_sv v E _ (by decide), this_sv v E _ (by decide)]

theorem this_tag : (withThis v E).tag = E.tag := rfl
theorem this_dynamic : (withThis v E).dynamic = E.dynamic := rfl

theorem this_interactivity : interactivity (withThis v E) = interactivity E := by
  unfold interactivity; rw [this_has]; rfl

theorem this_implicit : implicitRole (withThis v E) = implicitRole E := by
  unfold implicitRole; rw [this_has, this_stv v E _ (by decide)]; rfl

theorem this_roleName : roleName (withThis v E) = roleName E := by
  unfold roleName; rw [this_has, this_effective, this_implicit]

theorem this_closest : closestAncestorIn (withThis v E) = closestAncestorIn E := rfl

theorem this_attrHolds (orc : JsText) (ho : orc.toLowerCase "this" = "this") (r : Rule)
    (a : Attribute) : attrHolds orc (withThis v E) r (thisAttr v a) = attrHolds orc E r a := by
  have h1 : attrHolds orc (withThis v E) r (thisAttr v a) = attrHolds orc E r (thisAttr v a) := by
    simp only [attrHolds, this_tag, this_dynamic, this_interactivity, this_has, this_spread,
      this_roleName, this_closest]
  rw [h1]
  unfold thisAttr
  split
  · rename_i h
    have h2 : ("this".startsWith "aria-") = false := by decide +kernel
    have h3 : isAriaAttribute "this" = false := by decide +kernel
    cases r <;> simp [attrHolds, h, ho, h2, h3]
  · rfl

theorem this_tokens (orc : JsText) (ho : orc.toLowerCase "this" = "this") (a : Attribute) :
    tokensOf orc (thisAttr v a) = tokensOf orc a := by
  unfold thisAttr
  split
  · rename_i h; simp [tokensOf, h, ho]
  · rfl

theorem this_tokenHolds (r : Rule) (t : String) :
    tokenHolds (withThis v E) r t = tokenHolds E r t := by
  have hs : isSemanticRoleElement t (withThis v E) = (!E.dynamic && semanticRoleRows.any
      (fun (t', cond, roles) => t' == E.tag && roles.contains t &&
        match cond with
        | none => true
        | some (n, w) => (withThis v E).sv n == .str w)) := rfl
  cases hd : E.dynamic with
  | true =>
    cases r <;> simp only [tokenHolds, this_tag, this_dynamic, this_interactivity, this_has,
      this_spread, this_implicit, this_closest, this_disabled, this_hidden, this_handles, hd,
      Bool.not_true, Bool.false_and]
  | false =>
    have : isSemanticRoleElement t (withThis v E) = isSemanticRoleElement t E := by
      rw [hs]
      unfold isSemanticRoleElement
      congr 1
      rw [Bool.eq_iff_iff, List.any_eq_true, List.any_eq_true]
      refine exists_congr fun x => and_congr_right fun hx => ?_
      obtain ⟨t', cond, roles⟩ := x
      cases cond with
      | none => rfl
      | some nw =>
        obtain ⟨n, w⟩ := nw
        have hn : n ≠ "this" := by
          have := (semanticRoleRows_aria _ hx).2
          simp only [Option.all_some, Bool.or_eq_true, beq_iff_eq] at this
          rcases this with h | h <;> rw [h] <;> decide
        simp only [this_sv v E n hn]
    cases r <;> simp only [tokenHolds, this_tag, this_dynamic, this_interactivity, this_has,
      this_spread, this_implicit, this_closest, this_disabled, this_hidden, this_handles, this]

theorem this_elementHolds (hE : E.e.form = .special .element) (orc : JsText) (r : Rule) :
    elementHolds orc (withThis v E) r = elementHolds orc E r := by
  have ht : (withThis v E).tag = "svelte:element" := by rw [this_tag, tag_eq hE]
  have h1 : headingElements.contains "svelte:element" = false := by decide +kernel
  have h2 : requiredAttributes.lookup "svelte:element" = none := by decide +kernel
  cases r <;>
    simp only [elementHolds, ht, tag_eq hE, this_dynamic, this_interactivity, this_has, this_spread,
      this_hidden, this_handles, this_handlers, this_effective, h1, h2,
      this_stv v E "tabindex" (by decide)] <;>
    simp

end

theorem zipIdx_map' {α β : Type} (f : α → β) : ∀ (l : List α) (k : Nat),
    (l.map f).zipIdx k = (l.zipIdx k).map (fun p => (f p.1, p.2))
  | [], _ => rfl
  | a :: l, k => by simp [zipIdx_map' f l (k + 1)]

/-- **a11y.scope.svelte-element, "not the value of its `this` attribute"**: the warnings of a
    `svelte:element` are the same for every value `v` of `this`, a text such as `"img"` or `"button"`
    and an expression alike. `ho` is a fact of ECMA-262 about the oracle `toLowerCase`
    (`JsText`): the lower case of `this` is `this`. -/
theorem svelteElement_this (orc : JsText) (ho : orc.toLowerCase "this" = "this") (E : Elem)
    (hE : E.e.form = .special .element) (v : AttrValue) :
    elementWarnings orc (withThis v E) = elementWarnings orc E := by
  unfold elementWarnings
  rw [this_plain, zipIdx_map', List.flatMap_map]
  congr 1
  · congr 1
    funext ⟨a, i⟩
    simp only [this_attrHolds v E orc ho, this_tokens v orc ho, this_tokenHolds]
  · simp only [this_elementHolds v E hE]

/-! ## a11y.scope.custom-renderer -/

/-- The first attribute of a start tag named `customRenderer` (sec-custom-renderer-attribute). -/
def FirstCustom (as : List AttrItem) (a : Attribute) : Prop :=
  ∃ pre post, as = pre ++ .attribute a :: post ∧ a.name = "customRenderer" ∧
    ∀ b, AttrItem.attribute b ∈ pre → b.name ≠ "customRenderer"

/-- No `<svelte:options>` element of the component has an attribute named `customRenderer`. -/
def NoCustom (c : Component) : Prop :=
  ∀ e ∈ c.options, ∀ a, AttrItem.attribute a ∈ e.attributes → a.name ≠ "customRenderer"

/-- The String or null value of a `customRenderer` attribute (sec-componentrenderermodule step 3): a
    text, a string literal in braces, or `null` in braces. Any other value is a compile error
    (options.element.custom-renderer-value). -/
inductive CustomValue (syn : JsSyntax) : AttrValue → RendererModule → Prop where
  | text {v : AttrValue} {raw d : String} {sp : Span} : v.chunkList = [.text raw d sp] →
      CustomValue syn v (.module d)
  | string {v : AttrValue} {e : Js} {sp : Span} {s : String} : v.chunkList = [.expression e sp] →
      syn.bareShape e = .literal (.string s) → CustomValue syn v (.module s)
  | null {v : AttrValue} {e : Js} {sp : Span} : v.chunkList = [.expression e sp] →
      syn.bareShape e = .literal .null → CustomValue syn v .null

/-- ComponentRendererModule(component, options) returns `m` (sec-componentrenderermodule), one
    constructor for each result: step 2; step 3; step 4; step 5; and steps 6 to 8 for a function
    whose call returns a String or null. -/
inductive Selects (syn : JsSyntax) : RendererOption → Component → RendererModule → Prop where
  | unset (c : Component) : Selects syn .unset c .unset
  | «attribute» {opt : RendererOption} {c : Component} {e : Element} {a : Attribute}
      {m : RendererModule} : opt ≠ .unset → c.options = [e] → FirstCustom e.attributes a →
      CustomValue syn a.value m → Selects syn opt c m
  | «true» {c : Component} : NoCustom c → Selects syn .true_ c .null
  | string {c : Component} (s : String) : NoCustom c → Selects syn (.module s) c (.module s)
  | returnsString {c : Component} (s : String) : NoCustom c →
      Selects syn (.function (some s)) c (.module s)
  | returnsNull {c : Component} : NoCustom c → Selects syn (.function none) c .null

/-- The attribute that step 3 of ComponentRendererModule reads, as `rendererModule` finds it. -/
def readCustom (c : Component) : Option Attribute :=
  c.options.findSome? (fun e => e.attributes.findSome? (fun
    | .attribute a => if a.name == "customRenderer" then some a else none
    | _ => none))

theorem readCustom_none {c : Component} (h : NoCustom c) : readCustom c = none := by
  unfold readCustom
  rw [List.findSome?_eq_none_iff]
  intro e he
  rw [List.findSome?_eq_none_iff]
  intro x hx
  cases x with
  | «attribute» a => simp [h e he a hx]
  | _ => rfl

theorem readCustom_some {c : Component} {e : Element} {a : Attribute} (ho : c.options = [e])
    (h : FirstCustom e.attributes a) : readCustom c = some a := by
  obtain ⟨pre, post, hs, hn, hp⟩ := h
  unfold readCustom
  rw [ho, List.findSome?_cons, hs, List.findSome?_append]
  have : pre.findSome? (fun
      | .attribute a => if a.name == "customRenderer" then some a else none
      | _ => none) = (none : Option Attribute) := by
    rw [List.findSome?_eq_none_iff]
    intro x hx
    cases x with
    | «attribute» b => simp [hp b hx]
    | _ => rfl
  rw [this]
  simp [hn]

/-- `rendererModule` with an option that is set. -/
theorem rendererModule_eq (syn : JsSyntax) (c : Component) (opt : RendererOption)
    (ho : opt ≠ .unset) : rendererModule syn opt c = match readCustom c with
      | some a => match a.value.chunkList with
        | [.text _ d _] => .module d
        | [.expression e _] => match syn.bareShape e with
          | .literal (.string s) => .module s
          | _ => .null
        | _ => .null
      | none => match (generalizing := false) opt with
        | .module s => .module s
        | .function (some s) => .module s
        | _ => .null := by
  cases opt with
  | unset => exact absurd rfl ho
  | _ => rfl

/-- `rendererModule` (the function that `a11yCheck` uses) computes the relation. -/
theorem selects_sound {syn : JsSyntax} {opt : RendererOption} {c : Component} {m : RendererModule}
    (h : Selects syn opt c m) : rendererModule syn opt c = m := by
  cases h with
  | unset => rfl
  | «attribute» ho hc ha hv =>
    rw [rendererModule_eq syn c opt ho, readCustom_some hc ha]
    cases hv with
    | text h => simp only [h]
    | string h h' => simp only [h, h']
    | null h h' => simp only [h, h']
  | «true» hn => rw [rendererModule_eq syn c _ (by simp), readCustom_none hn]
  | string s hn => rw [rendererModule_eq syn c _ (by simp), readCustom_none hn]
  | returnsString s hn => rw [rendererModule_eq syn c _ (by simp), readCustom_none hn]
  | returnsNull hn => rw [rendererModule_eq syn c _ (by simp), readCustom_none hn]

/-- **a11y.scope.custom-renderer**: when ComponentRendererModule returns a String (the option names a
    renderer module, a function returns one, or the `customRenderer` attribute names one, `Selects`), no
    warning of the clause is produced for any element of the component; when it returns null (the
    option is `true`, a function returns null, or `customRenderer={null}` overrides the option) or
    unset, the checks are performed: every warning of the checks of every checked element is
    reported unless a comment that applies to the element ignores it. For every component, all
    other compile options and all answers of the oracles. The clause leaves the empty String to the
    implementation (Annex E): for `s = ""` the first part says only what the model does, which makes no
    check, while the reference makes the checks. -/
theorem custom_renderer (syn : JsSyntax) (st : JsStatic) (o : CheckOptions) (orc : JsText)
    (opt : RendererOption) (c : Component) (m : RendererModule) (h : Selects syn opt c m) :
    (∀ s, m = .module s → a11yCheck syn st o orc opt c = []) ∧
    (m = .null ∨ m = .unset → a11yCheck syn st o orc opt c =
      (checkedElements c).flatMap (reportedFor (determineMode syn st o c == .runes) orc)) := by
  have hm := selects_sound h
  constructor
  · rintro s rfl
    rw [a11yCheck_eq, hm]; rfl
  · intro hn
    refine a11yCheck_elements syn st o orc opt c fun s hs => ?_
    rw [hm] at hs
    subst hs
    rcases hn with h | h <;> cases h

/-- a11y.scope.custom-renderer, the attribute: with any option that is set, the attribute alone
    decides, so `customRenderer={null}` overrides an option that names a renderer module. -/
theorem custom_renderer_attribute (syn : JsSyntax) (opt opt' : RendererOption) (c : Component)
    (h : opt ≠ .unset) (h' : opt' ≠ .unset) (hc : ¬ NoCustom c) :
    rendererModule syn opt c = rendererModule syn opt' c := by
  have hs : readCustom c ≠ none := by
    intro hn
    apply hc
    intro e he a ha hname
    unfold readCustom at hn
    rw [List.findSome?_eq_none_iff] at hn
    have := List.findSome?_eq_none_iff.mp (hn e he) _ ha
    simp [hname] at this
  cases hr : readCustom c with
  | none => exact absurd hr hs
  | some a => rw [rendererModule_eq syn c opt h, rendererModule_eq syn c opt' h', hr]

end SvelteStatic.Pkg92AnnexCDiagnostics05
