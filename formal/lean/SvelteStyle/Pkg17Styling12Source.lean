/-
  Annex D.8 (SvelteStyle), work package 17-styling-12: `style` elements of the template, from the source text
  (css.nested-style.raw-text, css.nested-style.as-is).

  `nested_content`: the content of a nested `style` element is one text, the source text between its tags; no
  `{` in it starts an expression tag. `any_content`: every text without `</style>` is accepted, so nothing in it
  can be a syntax error. `css_errors`, `unused_selectors`: the diagnostics of chapter 17 are about the top-level
  `style` elements only.
-/
import SvelteStyle.Pkg17Styling12
import SvelteStyle.Pkg17Styling12Clean
import SvelteStyle.Pkg17Styling01
import SvelteStyle.Pkg17Styling05Unused
import SvelteStyle.Pkg17Styling05
import SvelteSyntax.Pkg02Markup03Compose

namespace SvelteStyle.Pkg17Styling12

open SvelteCore SvelteSyntax SvelteSyntax.Generated SvelteSyntax.Build
open SvelteSyntax.Pkg02Markup02 (Occurs)
open SvelteSyntax.Pkg02Markup03 (StartAt raw_text_element self_closing_element ElementAt Opens Whole rawClose
  elementAt_accepted)
open SvelteRender.Pkg02Markup08 (rawOf)

variable {C : Build.Ctx} {X : Ext} {c : Component} {md : Pkg02Markup02.Mode} {e : Element}

/-- **css.nested-style.raw-text** and the text of **css.nested-style.as-is**: the content of a `style` element of
    the template, at any depth, that is not self-closing. Between the `>` of its start tag at `m` and the first
    `</style>` at `t` there is the source text `C.str (m + 1) t`; it is the only child, a text node, so no `{` in
    it starts an expression tag; and it is the raw text that `lowNode` puts in the document and that `ShowsF`
    speaks about. -/
theorem nested_content (h : construct C X = some c) (ho : Occurs c md (.element e)) (hr : e.form = .regular)
    (hn : e.name = "style") (hc : e.ending ≠ .selfClosing) :
    ∃ m t, StartAt C X e e.span.start (stringToCps "style") m ∧ C.S[m]? = some 62 ∧ m + 1 ≤ t ∧
      litAt C.S false (stringToCps "</style>") t = true ∧
      (∀ x, m + 1 ≤ x → x < t → litAt C.S false (stringToCps "</style>") x = false) ∧
      rawOf e.children = C.str (m + 1) t ∧
      (∀ nd ∈ e.children, ∃ x, nd = .text x) ∧
      (∀ x, x ∈ e.children → ∀ tag, x ≠ .expressionTag tag) := by
  obtain ⟨m, t, h1, h2, h3, h4, h5, h6, _⟩ := raw_text_element h ho hr (.inr rfl) hn hc
  refine ⟨m, t, h1, h2, h3, h4, h5, ?_, ?_, ?_⟩
  · rw [h6]; simp [rawOf]
  · rw [h6]; intro nd hd; exact ⟨_, List.mem_singleton.mp hd⟩
  · rw [h6]; intro x hx tag; rw [List.mem_singleton.mp hx]; simp

/-- **css.nested-style.raw-text**: every `{` (123) of the source between the tags is a character of the raw text. -/
theorem nested_brace {m t k : Nat} (h : rawOf e.children = C.str (m + 1) t) (h1 : m + 1 ≤ k) (h2 : k < t)
    (hb : C.S[k]? = some 123) : '{' ∈ (rawOf e.children).toList := by
  have hk : k < C.S.size := by
    apply Classical.byContradiction
    intro hn
    rw [Array.getElem?_eq_none (Nat.le_of_not_lt hn)] at hb
    cases hb
  have hm : 123 ∈ C.cps (m + 1) t := by
    unfold Build.Ctx.cps
    rw [List.mem_iff_getElem?]
    refine ⟨k - (m + 1), ?_⟩
    rw [Array.getElem?_toList, Array.getElem?_extract_of_lt (by omega)]
    rw [Array.getElem?_eq_getElem hk] at hb
    simpa only [show m + 1 + (k - (m + 1)) = k by omega] using hb
  rw [h]
  unfold Build.Ctx.str cpsToString
  rw [String.toList_ofList]
  exact List.mem_map.mpr ⟨123, hm, by decide⟩

/-- A self-closing `style` element has no content (markup.self-closing.empty), and its raw text is empty. -/
theorem nested_self_closing (h : construct C X = some c) (ho : Occurs c md (.element e)) (hr : e.form = .regular)
    (hc : e.ending = .selfClosing) : rawOf e.children = "" := by
  obtain ⟨_, _, _, _, h1, h2⟩ := self_closing_element h ho hr
  rw [(h1 (h2 hc)).1]; rfl

/-- **The compiler does not parse the content** (css.nested-style.as-is): wherever a node is read, a start tag of
    a `style` element up to its `>` at `m`, any text without `</style>`, whatever it has (braces, `<`, invalid
    CSS), and `</style>` at `t` are a whole node. No text makes the source text ill-formed. -/
theorem any_content {S : Array Nat} (hX : ExtSound External.mayBeEmpty S X) {i m t : Nat}
    (ho : Opens S X i (stringToCps "style") m) (hm : S[m]? = some 62) (hle : m + 1 ≤ t)
    (ht : litAt S false (stringToCps "</style>") t = true)
    (hf : ∀ x, m + 1 ≤ x → x < t → litAt S false (stringToCps "</style>") x = false) :
    Whole S X i (t + 8) := by
  have hc : rawClose (stringToCps "style") = stringToCps "</style>" := by decide
  have := elementAt_accepted hX (.raw ho (by decide +kernel) hm hle (by rw [hc]; exact ht) (by rw [hc]; exact hf))
  exact this

/-- **No early error of chapter 17** (css.nested-style.as-is): a component without a top-level `style` element has
    none of the errors of sec-style-early-errors-list, whatever its nested `style` elements contain; and in general
    the errors are those of the top-level ones (`Clean.checkAll_css`), so two components with the same top-level
    `style` elements have the same. -/
theorem css_errors (syn : JsSyntax) (st : SvelteStatic.JsStatic) (jc : SvelteStatic.JsCodes)
    (co : SvelteStatic.OptValue) (filtered : List String) (c c' : Component) (hs : c'.styles = c.styles)
    {d : SvelteStatic.XDiagnostic} {x : SvelteStatic.XCode} (hc : d.code = .ext x) (hx : Clean.isCss x = true) :
    (d ∈ SvelteStatic.checkAll syn st jc co filtered c' ↔ d ∈ SvelteStatic.checkAll syn st jc co filtered c) ∧
      (c.styles = [] → d ∉ SvelteStatic.checkAll syn st jc co filtered c) := by
  rw [Clean.checkAll_css syn st jc co filtered c' hc hx, Clean.checkAll_css syn st jc co filtered c hc hx, hs]
  refine ⟨Iff.rfl, fun h => ?_⟩
  rw [h]; rintro ⟨_, h, _⟩; cases h

/-- **No warning of chapter 17** (css.nested-style.as-is): with any template `t`, `css_unused_selector` is
    reported only for complex selectors of the style sheet of the component, the top-level `style` element `s`.
    The analysis reads no content of a nested `style` element. -/
theorem unused_selectors (P : AParams) (s : StyleSheet) (t : List SvelteStyle.Node) (i : Nat)
    (h : i ∈ Pkg17Styling05.warnings P (Pkg17Styling01.ofSheet s) t) :
    ∃ o ∈ Pkg17Styling05.occItems (envOf (Pkg17Styling01.ofSheet s) false) []
      (Pkg17Styling01.ofSheet s), o.c.id = i := by
  obtain ⟨q, o, h1, h2, _⟩ := (Pkg17Styling05.warnings_iff P (Pkg17Styling01.ofSheet s) t i).mp h
  exact ⟨o, h1.occ.1, h2⟩

end SvelteStyle.Pkg17Styling12
