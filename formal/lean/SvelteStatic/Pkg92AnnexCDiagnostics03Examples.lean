/-
  Annex D.3 (SvelteStatic): the conditions and hypotheses of the package
  92-annex-c-diagnostics-03 are satisfiable, and refutable: small elements, decided by the kernel.
-/
import SvelteStatic.Pkg92AnnexCDiagnostics03Names
import SvelteStatic.Pkg92AnnexCDiagnostics02Examples

namespace SvelteStatic.Pkg92AnnexCDiagnostics03

open SvelteCore SvelteStatic.A11y SvelteStatic.Pkg92AnnexCDiagnostics01
  SvelteStatic.Pkg92AnnexCDiagnostics02

/-- A spread `{...x}`. -/
def exSpread : AttrItem := .spread default sp0

/-- An `on:` directive without modifiers and without a handler, as `on:click`. -/
def exForward (n : String) (mods : List String := []) : AttrItem := .directive ⟨.on, n, mods, none, sp0, sp0⟩

/-- The codes that the checks of an element with some content emit, with an oracle that knows two
    texts. -/
def exContent (name : String) (attrs : List AttrItem) : List A11yCode :=
  (elementWarnings
    { exEs with javascriptUrl := (· == "javascript:void(0)"), redundantAltWord := (· == "a photo") }
    (exElem name attrs [exText "x"])).map (·.1.code)

/-- a11y.mouse-events.mouseover and a11y.mouse-events.mouseout: each alone, both on one element, and
    what suppresses them. -/
theorem example_mouse :
    exCodes "button" [exAttr "title" "t", exOn "mouseover"] = [.a11y_mouse_events_have_key_events] ∧
    exCodes "button" [exAttr "title" "t", exOn "mouseout"] = [.a11y_mouse_events_have_key_events] ∧
    exCodes "button" [exAttr "title" "t", exOn "mouseover", exOn "mouseout"] =
      [.a11y_mouse_events_have_key_events, .a11y_mouse_events_have_key_events] ∧
    exCodes "button" [exAttr "title" "t", exOn "mouseover", exOn "mouseout", exOn "focusin"] =
      [.a11y_mouse_events_have_key_events] ∧
    exCodes "button" [exOn "mouseover", exOn "mouseout", exForward "focus", exForward "blur",
      exAttr "title" "t"] = [] ∧
    exCodes "button" [exOn "mouseover", exSpread, exOn "mouseout"] = [] := by decide +kernel

/-- The hypotheses of `mouse_events_both`. -/
theorem example_mouse_both :
    let E := exElem "p" [exOn "mouseover", exOn "mouseout"]
    ¬HasSpread E ∧ HandlerName E "mouseover" ∧ HandlerName E "mouseout" ∧
      ∀ k ∈ ["focus", "focusin", "blur", "focusout"], ¬HandlerName E k := by
  simp only [← hasSpread_false_iff, ← mem_handlers]; decide +kernel

/-- a11y.invalid-attribute: an empty `href`, `#`, a match, and `xlink:href` only without `href`;
    not on another element, for another value, or for a missing or dynamic one. -/
theorem example_invalid :
    exContent "a" [exAttr "href" ""] = [.a11y_invalid_attribute] ∧
    exContent "a" [exAttr "xlink:href" "#"] = [.a11y_invalid_attribute] ∧
    exContent "a" [exAttr "href" "javascript:void(0)"] = [.a11y_invalid_attribute] ∧
    exContent "a" [exAttr "xlink:href" "#", exAttr "href" "/"] = [] ∧
    exContent "a" [exAttr "href" "/x"] = [] ∧ exContent "a" [exBoolean "href"] = [] ∧
    exContent "a" [exDyn "href"] = [] ∧ exContent "use" [exAttr "xlink:href" "#"] = [] := by
  decide +kernel

/-- a11y.missing-attribute.href: a static `id` or `name`, `id` without value, `aria-disabled` and a
    spread suppress the warning; an empty or dynamic one does not. -/
theorem example_missing_href :
    exContent "a" [] = [.a11y_missing_attribute] ∧
    exContent "a" [exAttr "id" "", exDyn "name"] = [.a11y_missing_attribute] ∧
    exContent "a" [exAttr "name" "n"] = [] ∧ exContent "a" [exBoolean "id"] = [] ∧
    exContent "a" [exAttr "aria-disabled" "true", exAttr "role" "link"] = [] ∧
    exContent "a" [exSpread] = [] := by decide +kernel

/-- `nullOrEmpty_forms` has an instance for each of the three forms. -/
theorem example_forms :
    (∃ (E : Elem) (a : Attribute), E.attr "id" = some a ∧ Dynamic a) ∧
    (∃ (E : Elem) (a : Attribute), E.attr "id" = some a ∧ NoValue a) ∧
    ∃ (E : Elem) (a : Attribute), E.attr "id" = some a ∧ StaticText a "" :=
  ⟨⟨exElem "a" [exDyn "id"], ⟨"id", sp0, .expression default false sp0, sp0⟩,
      by decide +kernel, default, sp0,
      List.mem_singleton.mpr rfl⟩,
   ⟨exElem "a" [exBoolean "id"], ⟨"id", sp0, .boolean, sp0⟩, by decide +kernel, rfl⟩,
   ⟨exElem "a" [exAttr "id" ""], ⟨"id", sp0, .chunks .double [.text "" "" sp0], sp0⟩,
      by decide +kernel, .double, "", sp0, rfl⟩⟩

/-- a11y.missing-attribute.input-image and a11y.missing-attribute.required. -/
theorem example_missing :
    exCodes "input" [exAttr "type" "image"] = [.a11y_missing_attribute] ∧
    exCodes "input" [exAttr "type" "image", exDyn "aria-label"] = [] ∧
    exCodes "input" [exAttr "type" "IMAGE"] = [] ∧
    exCodes "iframe" [] = [.a11y_missing_attribute] ∧ exCodes "iframe" [exBoolean "title"] = [] ∧
    exCodes "area" [exAttr "aria-labelledby" "l"] = [] ∧ exCodes "html" [exSpread] = [] := by
  decide +kernel

/-- a11y.img-redundant-alt and a11y.distracting. -/
theorem example_img :
    exContent "img" [exAttr "alt" "a photo"] = [.a11y_img_redundant_alt] ∧
    exContent "img" [exAttr "alt" "a photo", exAttr "aria-hidden" "false"] =
      [.a11y_img_redundant_alt] ∧
    exContent "img" [exAttr "alt" "a photo", exAttr "aria-hidden" "true"] = [] ∧
    exContent "img" [exAttr "alt" "a cat"] = [] ∧
    exContent "blink" [exSpread, exAttr "title" "t"] = [.a11y_distracting_elements] ∧
    exContent "marquee" [] = [.a11y_distracting_elements] := by decide +kernel

/-- The hypothesis of `invalid_attribute_es` and `img_redundant_alt_es`: an oracle that answers the
    two regular expressions as ECMA-262 exists. -/
theorem example_matchesAsEs : ∃ orc : JsText, MatchesAsEs orc := by
  classical
  exact ⟨{ exOrc with
    javascriptUrl := fun s => decide (JavascriptUrl s),
    redundantAltWord := fun s => decide (RedundantWord s) },
    fun s => by simp, fun s => by simp⟩

/-- The two regular expressions: `" -JavaScript:x"` matches the first and `xjavascript:` does not;
    `"My Photo!"` matches the second and `photograph` does not. -/
theorem example_regexps :
    JavascriptUrl " -JavaScript:x" ∧ ¬JavascriptUrl "xjavascript:" ∧ RedundantWord "My Photo!" ∧
      ¬RedundantWord "photograph" := by
  refine ⟨⟨[' ', '-'], "JavaScript:".toList, ['x'], by decide +kernel, by decide +kernel,
      by simp only [SameLetters]; decide +kernel⟩, ?_,
    ⟨"My ".toList, "Photo".toList, ['!'], by decide +kernel, ⟨"photo", by simp, by simp only [SameLetters]; decide +kernel⟩,
      fun c h => ?_, fun c h => ?_⟩, ?_⟩
  · rintro ⟨pre, word, rest, h, hp, hw⟩
    have key : ∀ k ≤ 12, ∀ m ≤ 12,
        ¬((∀ c ∈ "xjavascript:".toList.take k, isWord c = false) ∧
          (("xjavascript:".toList.drop k).take m).map asciiLowerChar = "javascript:".toList) := by
      decide +kernel
    have hl := congrArg List.length h
    simp only [List.length_append, show "xjavascript:".toList.length = 12 by decide +kernel] at hl
    refine key pre.length (by omega) word.length (by omega) ⟨?_, ?_⟩
    · rw [h, List.append_assoc, List.take_left]; exact hp
    · rw [h, List.append_assoc, List.drop_left, List.take_left]; exact hw
  · rw [show "My ".toList.getLast? = some ' ' by decide +kernel] at h
    cases h; decide +kernel
  · cases h; decide +kernel
  · rintro ⟨pre, word, rest, h, ⟨w, hw, hs⟩, _, hr⟩
    have key : ∀ k ≤ 10, ∀ m ≤ 10, ∀ w ∈ ["image", "picture", "photo"],
        (("photograph".toList.drop k).take m).map asciiLowerChar = w.toList →
        ∃ c, (("photograph".toList.drop k).drop m).head? = some c ∧ isWord c = true := by
      decide +kernel
    have hl := congrArg List.length h
    simp only [List.length_append, show "photograph".toList.length = 10 by decide +kernel] at hl
    obtain ⟨c, h1, h2⟩ := key pre.length (by omega) word.length (by omega) w hw (by
      rw [h, List.append_assoc, List.drop_left, List.take_left]; exact hs)
    rw [h, List.append_assoc, List.drop_left, List.drop_left] at h1
    rw [hr c h1] at h2; cases h2

/-- The hypotheses of `exact_name`, and that it is about the names: `ALT` and `HREF` are not names
    of the clause and change nothing, `alt` and `href` are and do. The attribute `ROLE` is examined by
    the per-token checks (its lowercased name), and gives the element no role. -/
theorem example_exact :
    Ctx.isEventAttribute ⟨"ALT", sp0, .chunks .double [.text "p" "p" sp0], sp0⟩ = false ∧
    "ALT" ∉ namesRead ∧ "HREF" ∉ namesRead ∧ "ROLE" ∉ namesRead ∧
    exCodes "img" [exAttr "ALT" "p"] = [.a11y_missing_attribute] ∧
    exCodes "img" [exAttr "alt" "p"] = [] ∧
    exContent "a" [exAttr "HREF" "/"] = [.a11y_missing_attribute] ∧
    exContent "a" [exAttr "href" "/"] = [] ∧
    exCodes "li" [exAttr "ARIA-REQUIRED" "true"] = [] ∧
    exCodes "li" [exAttr "aria-required" "true"] = [.a11y_role_supports_aria_props_implicit] ∧
    exCodes "li" [exAttr "ROLE" "none", exAttr "tabindex" "0", exAttr "aria-level" "2"] =
      [.a11y_no_noninteractive_tabindex] ∧
    ownCount exEs (exElem "div" []) .a11y_unknown_role
      ⟨"ROLE", sp0, .chunks .double [.text "x y" "x y" sp0], sp0⟩ = 2 := by decide +kernel

/-- a11y.attr.handlers: `onClick` and `onclickcapture` are not `click`, `on:click` without a handler
    and `on:click|once` are; `onclick` with a static value is an attribute and not a handler. -/
theorem example_handlers :
    exCodes "div" [exOn "Click"] = [] ∧ exCodes "div" [exOn "clickcapture"] = [] ∧
    exCodes "div" [exOn "click", exOn "keydowncapture"] = exCodes "div" [exOn "click"] ∧
    exCodes "div" [exForward "click"] = exCodes "div" [exOn "click"] ∧
    exCodes "div" [exForward "click" ["once", "preventDefault"]] = exCodes "div" [exOn "click"] ∧
    exCodes "div" [exOn "click"] =
      [.a11y_click_events_have_key_events, .a11y_no_static_element_interactions] ∧
    exCodes "div" [exAttr "onclick" "f()"] = [] := by decide +kernel

/-- The hypotheses of `unlisted_same` for `<constructor><b/></constructor>` inside `<toString>`, and
    the same with the names `valueOf` and `x-y`; and `ElemView` does not relate `p` and `b`. -/
theorem example_view :
    ElemView (exInside "constructor" [exOn "click"] [exAnc "toString"])
      (exInside "valueOf" [exOn "click"] [exAnc "x-y"]) ∧
    ¬ElemView (exElem "p" []) (exElem "b" []) := by
  constructor
  · exact ⟨.element (.inr (by decide +kernel)) (.refl _) .nil,
      .cons (.element (.inr (by decide +kernel)) Iff.rfl) .nil⟩
  · intro h
    have := (nodeView_parts h.node).2.1
    rcases this with h | ⟨h, _⟩
    · exact absurd h (by decide)
    · exact absurd (by decide +kernel : "p" ∈ tagsRead) h

/-- a11y.prototype-names: such elements are static, so the interaction rules apply to them like to a
    `div`, and nothing else does. -/
theorem example_unlisted :
    exCodes "constructor" [] = [] ∧
    exCodes "constructor" [exOn "click"] = exCodes "div" [exOn "click"] ∧
    exCodes "valueOf" [exAttr "role" "button link heading"] =
      exCodes "div" [exAttr "role" "button link heading"] ∧
    exCodes "toString" [exAttr "tabindex" "0"] = [.a11y_no_noninteractive_tabindex] := by
  decide +kernel

end SvelteStatic.Pkg92AnnexCDiagnostics03
