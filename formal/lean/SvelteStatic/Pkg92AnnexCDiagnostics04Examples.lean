/-
  Annex D.3 (SvelteStatic): the conditions and hypotheses of the package
  92-annex-c-diagnostics-04 are satisfiable, and refutable: small elements, decided by the kernel.
-/
import SvelteStatic.Pkg92AnnexCDiagnostics04
import SvelteStatic.Pkg92AnnexCDiagnostics03Examples

namespace SvelteStatic.Pkg92AnnexCDiagnostics04

open SvelteCore SvelteStatic.A11y SvelteStatic.Pkg92AnnexCDiagnostics01
  SvelteStatic.Pkg92AnnexCDiagnostics02 SvelteStatic.Pkg92AnnexCDiagnostics03

/-- An oracle that trims and splits as ECMA-262 and lowercases ASCII letters. -/
def exTrim : JsText := { exEs with trim := trimWs }

/-- The codes that the checks of an element with attributes and children emit. -/
def exIn (name : String) (attrs : List AttrItem) (children : List Node) : List A11yCode :=
  (elementWarnings exTrim (exElem name attrs children)).map (·.1.code)

/-- An element node of any form. -/
def exForm (form : ElementForm) (name : String) (attrs : List AttrItem) (children : List Node) :
    Node := .element ⟨form, name, sp0, attrs, children, .endTag, sp0⟩

/-- An if block with one branch and an else fragment. -/
def exIf (body alt : List Node) : Node := .ifBlock ⟨[⟨default, body, sp0⟩], some alt, sp0⟩

/-- An await block with a pending fragment and two clauses. -/
def exAwait (p t c : List Node) : Node :=
  .awaitBlock ⟨default, some p, some ⟨none, t, false, sp0⟩, some ⟨none, c, false, sp0⟩, sp0⟩

/-- A render tag. -/
def exRender : Node := .renderTag ⟨default, sp0⟩

/-- a11y.consider-explicit-label: no content, white space, an element without content, an element
    with `popover`, a dynamic `inert`; and what suppresses the warning. -/
theorem example_consider :
    exIn "button" [] [] = [.a11y_consider_explicit_label] ∧
    exIn "button" [] [exText " \n\u00A0"] = [.a11y_consider_explicit_label] ∧
    exIn "button" [exDyn "inert"] [exNode "b" [exNode "i" []]] = [.a11y_consider_explicit_label] ∧
    exIn "button" [exDyn "aria-hidden"] [exForm .regular "b" [exBoolean "popover"] [exText "x"]]
      = [.a11y_consider_explicit_label] ∧
    exIn "a" [exAttr "href" "/"] [exNode "img" []] = [.a11y_consider_explicit_label] ∧
    exIn "button" [] [exNode "b" [exNode "i" [exText "x"]]] = [] ∧
    exIn "button" [] [exForm .regular "img" [exDyn "alt"] []] = [] ∧
    exIn "button" [] [exNode "selectedcontent" []] = [] ∧
    exIn "button" [] [exIf [] []] = [] ∧ exIn "button" [] [exForm .component "C" [] []] = [] ∧
    exIn "button" [] [exNode "slot" []] = [] ∧ exIn "button" [] [.comment ⟨"", sp0⟩] = [] ∧
    exIn "button" [exBoolean "inert"] [] = [] ∧ exIn "button" [exAttr "inert" "false"] [] = [] ∧
    exIn "button" [exAttr "aria-hidden" "true"] [] = [] ∧ exIn "button" [exSpread] [] = [] ∧
    exIn "div" [] [] = [] := by decide +kernel

/-- a11y.missing-content: a heading without content, `contenteditable`, and what suppresses it. -/
theorem example_missing_content :
    exIn "h1" [] [] = [.a11y_missing_content] ∧
    exIn "h6" [exBoolean "contenteditable"] [exForm (.special .element) "svelte:element" [] []] =
      [.a11y_missing_content] ∧
    exIn "h2" [] [exForm (.special .element) "svelte:element" [] [exText "x"]] = [] ∧
    exIn "h2" [exAttr "title" ""] [] = [] ∧
    exIn "h2" [.directive ⟨.bind, "innerText", [], none, sp0, sp0⟩] [] = [] ∧
    exIn "h2" [.directive ⟨.bind, "clientWidth", [], none, sp0, sp0⟩] [] =
      [.a11y_missing_content] ∧ exIn "h7" [] [] = [] := by decide +kernel

/-- a11y.label-control: a control at any depth, in every kind of fragment; the special elements that
    are not controls; and what suppresses the warning. -/
theorem example_label :
    exIn "label" [] [exText "x"] = [.a11y_label_has_associated_control] ∧
    exIn "label" [] [exForm (.special .self) "svelte:self" [] [],
      exForm (.special .component) "svelte:component" [] [exNode "p" []],
      exForm (.special .fragment) "svelte:fragment" [] []] =
      [.a11y_label_has_associated_control] ∧
    exIn "label" [] [exForm (.special .self) "svelte:self" [] [exNode "input" []]] = [] ∧
    exIn "label" [] [exIf [] [exNode "p" [exNode "select" []]]] = [] ∧
    exIn "label" [] [exIf [exRender] []] = [] ∧
    (∀ f ∈ [exAwait [exNode "meter" []] [] [], exAwait [] [exNode "output" []] [],
      exAwait [] [] [exNode "slot" []], exForm .component "C" [] [],
      exForm (.special .element) "svelte:element" [] []], exIn "label" [] [f] = []) ∧
    exIn "label" [exBoolean "for"] [] = [] ∧ exIn "label" [exSpread] [] = [] := by decide +kernel

/-- The hypotheses of `special_transparent`: `svelte:self` as the only child of a label. -/
theorem example_transparent :
    let e : Element := ⟨.special .self, "svelte:self", sp0, [], [exNode "input" []], .endTag, sp0⟩
    e.form = .special .self ∧ SpecialKind.self ≠ .element ∧
      (exElem "label" [] [.element e]).e.children = [.element e] ∧ HasLabelable ⟨e, []⟩ :=
  ⟨rfl, by decide, rfl, (hasLabelable_iff _).mp (by decide +kernel)⟩

/-- The hypotheses of `special_flatten`: `svelte:self` between two other children. -/
theorem example_flatten :
    let e : Element := ⟨.special .self, "svelte:self", sp0, [], [exNode "input" []], .endTag, sp0⟩
    (exElem "label" [] [exText "x", .element e, exNode "p" []]).e.children =
        [exText "x"] ++ .element e :: [exNode "p" []] ∧
      (exElem "label" [] [exText "x", exNode "input" [], exNode "p" []]).e.children =
        [exText "x"] ++ e.children ++ [exNode "p" []] ∧
      HasLabelable (exElem "label" [] [exText "x", .element e, exNode "p" []]) :=
  ⟨rfl, rfl, (hasLabelable_iff _).mp (by decide +kernel)⟩

/-- `Autofill` accepts and rejects lists of tokens: the parts in their order, once each. -/
theorem example_autofill :
    (∀ l ∈ [["on"], [""], ["section-a", "shipping", "home", "tel", "webauthn"],
      ["billing", "country"], ["section-", "email"], ["username", "webauthn"]], Autofill l) ∧
    (∀ l ∈ [[], ["bogus"], ["shipping"], ["section-a"], ["home", "country"], ["home"],
      ["shipping", "billing", "name"], ["shipping", "section-a", "name"], ["webauthn"],
      ["name", "webauthn", "webauthn"], ["name", "tel"], ["home", "work", "tel"]], ¬Autofill l) := by
  simp only [← validTokens_iff]; decide +kernel

/-- The hypotheses of `contenteditable_irrelevant`, for a heading that is reported. -/
theorem example_contenteditable :
    let E := exElem "h1" [exAttr "id" "i"]
    let E' := exElem "h1" [exAttr "id" "i", exBoolean "contenteditable"]
    E.e.attributes = [exAttr "id" "i"] ++ [] ∧
      E'.e.attributes = [exAttr "id" "i"] ++ exBoolean "contenteditable" :: [] ∧
      MissingContent exTrim E ∧ MissingContent exTrim E' :=
  ⟨rfl, rfl, (missingContent_holds _ _).mp (by decide +kernel),
    (missingContent_holds _ _).mp (by decide +kernel)⟩

/-- a11y.autocomplete: a value outside the grammar, no value, a spread; and the values and elements
    that are accepted. White space alone has the one empty token, a field name token. -/
theorem example_autocomplete :
    exIn "input" [exAttr "type" "text", exAttr "autocomplete" "bogus"] [] =
      [.a11y_autocomplete_valid] ∧
    exIn "input" [exDyn "type", exSpread, exBoolean "autocomplete"] [] =
      [.a11y_autocomplete_valid] ∧
    exIn "input" [exAttr "type" "text", exAttr "autocomplete" " Shipping\tHOME  tel "] [] = [] ∧
    exIn "input" [exAttr "type" "text", exAttr "autocomplete" "  "] [] = [] ∧
    exIn "input" [exAttr "type" "text", exAttr "autocomplete" ""] [] = [] ∧
    exIn "input" [exAttr "type" "text", exDyn "autocomplete"] [] = [] ∧
    exIn "input" [exAttr "autocomplete" "bogus"] [] = [] ∧
    exIn "select" [exAttr "type" "text", exAttr "autocomplete" "bogus"] [] = [] := by
  decide +kernel

/-- The hypotheses of `text_counts` and `tokens_es`: the oracle `exTrim` trims and splits a value
    with white space around it as ECMA-262. -/
theorem example_trims :
    TrimsAsEs exTrim " Home \n tel\u00A0" ∧ TrimsAsEs exTrim " \t" ∧
      SplitsAsEs exTrim (exTrim.toLowerCase (exTrim.trim " Home \n tel\u00A0")) ∧
      valueTokens exTrim " Home \n tel\u00A0" = ["home", "tel"] := by
  have h1 : exTrim.trim " Home \n tel\u00A0" = "Home \n tel" := by decide +kernel
  have h2 : exTrim.trim " \t" = "" := by decide +kernel
  refine ⟨⟨[' '], ['\u00A0'], ?_⟩, ⟨[' ', '\t'], [], ?_⟩, rfl, by decide +kernel⟩
  · rw [h1]
    refine ⟨by decide +kernel, by decide +kernel, by decide +kernel, ?_, ?_⟩
    · intro c hc
      rw [show "Home \n tel".toList.head? = some 'H' by decide +kernel] at hc
      cases hc; decide +kernel
    · intro c hc
      rw [show "Home \n tel".toList.getLast? = some 'l' by decide +kernel] at hc
      cases hc; decide +kernel
  · rw [h2]
    exact ⟨by decide +kernel, by decide +kernel, by simp, by simp, by simp⟩

/-- `inert_forms` and `autocomplete_dynamic` have an instance for each form. -/
theorem example_attr_forms :
    (∃ (E : Elem) (a : Attribute), E.attr "inert" = some a ∧ NoValue a) ∧
    (∃ (E : Elem) (a : Attribute), E.attr "inert" = some a ∧ StaticText a "false") ∧
    (∃ (E : Elem) (a : Attribute), E.attr "inert" = some a ∧ Dynamic a) ∧
    ∃ (E : Elem) (a : Attribute), E.attr "autocomplete" = some a ∧ Dynamic a :=
  ⟨⟨exElem "a" [exBoolean "inert"], ⟨"inert", sp0, .boolean, sp0⟩, by decide +kernel, rfl⟩,
   ⟨exElem "a" [exAttr "inert" "false"],
      ⟨"inert", sp0, .chunks .double [.text "false" "false" sp0], sp0⟩, by decide +kernel, .double,
      "false", sp0, rfl⟩,
   ⟨exElem "a" [exDyn "inert"], ⟨"inert", sp0, .expression default false sp0, sp0⟩,
      by decide +kernel, default, sp0, List.mem_singleton.mpr rfl⟩,
   ⟨exElem "input" [exDyn "autocomplete"],
      ⟨"autocomplete", sp0, .expression default false sp0, sp0⟩, by decide +kernel, default, sp0,
      List.mem_singleton.mpr rfl⟩⟩

/-- The hypotheses of `autocomplete_spread`, for an element that is reported. -/
theorem example_spread :
    let E := exElem "input" [exAttr "type" "text", exAttr "autocomplete" "bogus"]
    let E' := exElem "input" [exAttr "type" "text", exSpread, exAttr "autocomplete" "bogus"]
    E'.e.form = E.e.form ∧ E'.e.name = E.e.name ∧
      E.e.attributes = [exAttr "type" "text"] ++ [exAttr "autocomplete" "bogus"] ∧
      E'.e.attributes = [exAttr "type" "text"] ++ .spread default sp0 ::
        [exAttr "autocomplete" "bogus"] ∧ BadAutocomplete exTrim E :=
  ⟨rfl, rfl, rfl, rfl, (autocomplete_holds _ _).mp (by decide +kernel)⟩

/-- A `track` element. -/
def exTrack (attrs : List AttrItem) : Node := exForm .regular "track" attrs []

/-- a11y.media-caption: the first `track` child decides, not a later one and not one in a block. -/
theorem example_media :
    exIn "video" [exAttr "src" "v"] [] = [.a11y_media_has_caption] ∧
    exIn "video" [exBoolean "src"] [exTrack [exDyn "kind"], exTrack [exAttr "kind" "captions"]] =
      [.a11y_media_has_caption] ∧
    exIn "video" [exAttr "src" "v"] [exIf [exTrack [exAttr "kind" "captions"]] []] =
      [.a11y_media_has_caption] ∧
    exIn "video" [exAttr "src" "v", exAttr "aria-hidden" "false"] [exTrack [exAttr "kind" "Captions"]]
      = [.a11y_media_has_caption] ∧
    exIn "video" [exAttr "src" "v"] [exText "x", exTrack [exAttr "kind" "captions"], exTrack []] =
      [] ∧
    exIn "video" [exAttr "src" "v"] [exTrack [exSpread]] = [] ∧ exIn "video" [] [] = [] ∧
    exIn "video" [exAttr "src" "v", exDyn "muted"] [] = [] ∧
    exIn "video" [exAttr "src" "v", exAttr "aria-hidden" "true"] [] = [] ∧
    exIn "audio" [exAttr "src" "v"] [] = [] := by decide +kernel

/-- The hypotheses of `media_later` and `firstTrack_unique`: a `track` after a text node. -/
theorem example_first_track :
    ElementNamed "track" (exTrack []) ∧ (∀ c ∈ [exText "x"], ¬ElementNamed "track" c) ∧
    FirstTrack (exElem "video" [] [exText "x", exTrack [], exTrack [exSpread]])
      ⟨.regular, "track", sp0, [], [], .endTag, sp0⟩ := by
  have h1 : ElementNamed "track" (exTrack []) := ⟨_, rfl, rfl, rfl⟩
  have h2 : ∀ c ∈ [exText "x"], ¬ElementNamed "track" c := by
    rintro c hc ⟨e, h, _⟩
    rw [List.mem_singleton.mp hc] at h
    cases h
  exact ⟨h1, h2, [exText "x"], [exTrack [exSpread]], rfl, h1, h2⟩

/-- a11y.figcaption-index: an entry on both sides of the first `figcaption`; comments and the four
    white space code points are no entries, U+00A0 and U+000C are. -/
theorem example_figure :
    let cap := exNode "figcaption" [exText "c"]
    let p := exNode "p" []
    exIn "figure" [] [p, cap, p] = [.a11y_figcaption_index] ∧
    exIn "figure" [] [p, cap, cap] = [.a11y_figcaption_index] ∧
    exIn "figure" [] [exText "\u00A0", cap, exText "\u000C"] = [.a11y_figcaption_index] ∧
    exIn "figure" [exSpread] [exText "x", cap, exIf [] []] = [.a11y_figcaption_index] ∧
    exIn "figure" [] [exText " \t\r\n", .comment ⟨"c", sp0⟩, cap, p] = [] ∧
    exIn "figure" [] [p, cap, exText "\n", .comment ⟨"c", sp0⟩] = [] ∧
    exIn "figure" [] [cap, p, cap, p] = [] ∧ exIn "figure" [] [p, exIf [cap] [], p] = [] ∧
    exIn "figure" [] [p, p] = [] ∧ exIn "div" [] [p, cap, p] = [] := by decide +kernel

end SvelteStatic.Pkg92AnnexCDiagnostics04
