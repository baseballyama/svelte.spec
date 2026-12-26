/-
  Annex D.3 (SvelteStatic), work package 02-markup-06: the hypotheses of the theorems of
  `Pkg02Markup06*.lean` hold for concrete inputs (sec-content-restrictions,
  sec-implicitly-closed-elements), and the machine of sec-closed-by-end-tag computed on the examples of
  the specification.
-/
import SvelteStatic.Pkg02Markup06Scripts
import SvelteSyntax.Pkg02Markup03Examples

namespace SvelteStatic.Pkg02Markup06.Examples

open SvelteCore SvelteStatic.XCtx

/-! ## The hypotheses about the source text -/

section
open SvelteSyntax SvelteSyntax.Generated SvelteSyntax.Build SvelteSyntax.Pkg02Markup03
open SvelteSyntax.Pkg09ControlFlow01.Examples (src runOf)
open SvelteSyntax.Pkg15Components01.Examples (cmX cmA endS)

/-- Every source text made of characters is encoded (sec-source-text-encoding). -/
theorem encoded_src (s : String) : Encoded (src s) := by
  intro c hc
  simp only [src, List.mem_toArray, List.mem_map] at hc
  obtain ⟨ch, -, rfl⟩ := hc
  exact ch.valid

/-- `construct` accepts `<ul><li>a<li>b</ul >` (the example of sec-closed-by-start-tag). -/
theorem list_constructed (C : Build.Ctx) (hC : C.S = src list) : ∃ c, construct C (cmX (src list)) = some c := by
  have ul : Opens (src list) (cmX (src list)) 0 [117, 108] 3 :=
    opensS (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have li1 : Opens (src list) (cmX (src list)) 4 [108, 105] 7 :=
    opensS (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have li2 : Opens (src list) (cmX (src list)) 9 [108, 105] 12 :=
    opensS (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have t1 : NodesAt (src list) (cmX (src list)) [108, 105] false 8 9 :=
    .node (fun _ _ x => absurd x (no_tagS (by decide +kernel))) (whole_text (textS (by decide +kernel)))
      (fun _ x => absurd x (no_tagS (by decide +kernel))) .done
  have t2 : NodesAt (src list) (cmX (src list)) [108, 105] false 13 14 :=
    .node (fun _ _ x => absurd x (no_tagS (by decide +kernel))) (whole_text (textS (by decide +kernel)))
      (fun _ x => absurd x (no_tagS (by decide +kernel))) .done
  have e1 : ElementAt (src list) (cmX (src list)) 4 9 true :=
    .closed li1 (by decide +kernel) (by decide +kernel) t1 li2.tag (by decide +kernel)
  have e2 : ElementAt (src list) (cmX (src list)) 9 14 false :=
    .other li2 (by decide +kernel) (by decide +kernel) t2 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have e : ElementAt (src list) (cmX (src list)) 0 20 false :=
    .ended (g := 19) ul (by decide +kernel) (by decide +kernel)
      (.element (fun _ => onlyS li1.tag (by decide +kernel)) e1 (.element (fun h => by cases h) e2 .done)) (endS (by decide +kernel))
  have hs : (src list).size = 20 := by decide +kernel
  have top : TopAt (src list) (cmX (src list)) 0 := .element (onlyS ul.tag (by decide +kernel)) e (hs ▸ .done)
  rw [← hC] at top ⊢
  exact component_accepted (by rw [hC]; exact (cmA _).sound) top

/-- An implicitly closed element that is named neither `slot` nor `title` is a regular element
    (sec-classifyelement): `RegularImplicit` holds for every source text without these two names. -/
theorem regularImplicit_of_names {X : Ext} {C : Build.Ctx} {c : Component} (h : construct C X = some c)
    (h1 : ∀ i, ¬ TagAt C.S i (stringToCps "slot")) (h2 : ∀ i, ¬ TagAt C.S i (stringToCps "title")) :
    RegularImplicit c := by
  intro anc l e hF he hi
  obtain ⟨md, ho⟩ := occurs_of_frag hF _ he
  obtain ⟨w, m, hs, -⟩ := regular_element h ho hi.1
  have no : ∀ n : String, (∀ i, ¬ TagAt C.S i (stringToCps n)) → '\uFFFD' ∉ n.toList → e.name ≠ n := by
    intro n hn hn' he
    have : w = stringToCps n := (Pkg02Markup02.cps_eq hn').mp (hs.name ▸ he)
    exact hn _ (this ▸ hs.tag)
  have a := no "slot" h1 (by decide +kernel)
  have b := no "title" h2 (by decide +kernel)
  unfold isRegular Ctx.isSlotElement Ctx.isTitleElement
  rw [form_beq.mpr hi.1, beq_eq_false_iff_ne.mpr a, beq_eq_false_iff_ne.mpr b]
  rfl

/-- The hypotheses of `closing_eq`, `source_warnings`, `warning_start` and `warning_end`. -/
example (C : Build.Ctx) (hC : C.S = src list) : ∃ c, construct C (cmX (src list)) = some c ∧ Encoded C.S ∧
    Closing c.source c ∧ RegularImplicit c := by
  obtain ⟨c, h⟩ := list_constructed C hC
  have hS : Encoded C.S := hC ▸ encoded_src _
  have key : ∀ (w : List Nat), (∀ i < 20, litAt (src list) false w (i + 1) = false) → ∀ i, ¬ TagAt C.S i w := by
    intro w hw i x
    have hn := x.name
    have hlt := x.lt
    rw [hC] at hn hlt
    have hi : i < 20 := by
      have := (Array.getElem?_eq_some_iff.mp hlt).1
      have hs : (src list).size = 20 := by decide +kernel
      omega
    rw [hw i hi] at hn; cases hn
  exact ⟨c, h, hS, closing_of_construct h hS,
    regularImplicit_of_names h (key _ (by decide +kernel)) (key _ (by decide +kernel))⟩

/-- The hypotheses of `warning_reported` and `ssr_reported`: the external nonterminals are sound, and the
    oracle knows no comments. -/
example (C : Build.Ctx) (hC : C.S = src list) (st : JsStatic) (hst : st.ignores = fun _ => []) :
    ∃ c, construct C (cmX (src list)) = some c ∧ ExtSound External.mayBeEmpty C.S (cmX (src list)) ∧
      ∀ anc l e, FragAt c anc l → .element e ∈ l → st.ignores e.span = [] := by
  obtain ⟨c, h⟩ := list_constructed C hC
  exact ⟨c, h, by rw [hC]; exact (cmA _).sound, fun _ _ _ _ _ => by rw [hst]⟩

end

/-! ## The machine on the examples of sec-implicitly-closed-elements -/

/-- An element of the form of a regular element. -/
def el (name : String) (a b : Nat) (ending : ElementEnd) (children : List Node := []) : Node :=
  .element { form := .regular, name, nameSpan := ⟨a + 1, a + 1 + name.length⟩, attributes := [], children, ending, span := ⟨a, b⟩ }

/-- A template and its source text. -/
def comp (source : String) (fragment : List Node) : Component := { (default : Component) with source, fragment }

/-- What the machine gives, and what `autoClosed` gives. -/
def both (c : Component) : Option (List Span) × List Span :=
  (match closing c with | .ok s => some s.out | .error _ => none, (autoClosed c.source 1 none c.fragment).1)

-- `<ul><li>a<li>b</ul>`: the second start tag closes the first `li`, the end tag the second
#guard both (comp "<ul><li>a<li>b</ul>" [el "ul" 0 19 .endTag [el "li" 4 9 .implicit, el "li" 9 14 .implicit]]) ==
  (some [⟨4, 9⟩, ⟨9, 14⟩], [⟨4, 9⟩, ⟨9, 14⟩])

-- `<p>{#key 1}<p>a<div></div>{/key}<span>b</p>`: the end tag names the element most recently closed by
-- a start tag, so there is no warning for the `span`
#guard both (comp "<p>{#key 1}<p>a<div></div>{/key}<span>b</p>" [el "p" 0 43 .endTag [
    .keyBlock { expression := default, body := [el "p" 11 15 .implicit, el "div" 15 26 .endTag], span := ⟨3, 32⟩ },
    el "span" 32 39 .implicit]]) == (some [⟨11, 15⟩], [⟨11, 15⟩])

-- the same with `<b></b>` in front of the `span`: this end tag closes the parent, so the warning is back
#guard both (comp "<p>{#key 1}<p>a<div></div>{/key}<b></b><span>b</p>" [el "p" 0 50 .endTag [
    .keyBlock { expression := default, body := [el "p" 11 15 .implicit, el "div" 15 26 .endTag], span := ⟨3, 32⟩ },
    el "b" 32 39 .endTag, el "span" 39 46 .implicit]]) == (some [⟨11, 15⟩, ⟨39, 46⟩], [⟨11, 15⟩, ⟨39, 46⟩])

-- with a `textarea`, which is read as a whole, it is not
#guard both (comp "<p>{#key 1}<p>a<div></div>{/key}<textarea></textarea><span>b</p>" [el "p" 0 64 .endTag [
    .keyBlock { expression := default, body := [el "p" 11 15 .implicit, el "div" 15 26 .endTag], span := ⟨3, 32⟩ },
    el "textarea" 32 53 .endTag, el "span" 53 60 .implicit]]) == (some [⟨11, 15⟩], [⟨11, 15⟩])

/-- `handleEndTag_iff`, `last_iff`: `</li>` closes a `b` in an `li`. -/
example : Pending [.element true "b" ⟨4, 8⟩] "li" := by
  intro o ho
  cases List.mem_singleton.mp ho
  exact ⟨"b", _, rfl, by decide⟩

/-- `LastClosed`: after `<ul><li><li>` the element most recently closed by a start tag is the first `li`. -/
example : LastClosed start [.start "ul" true ⟨0, 9⟩ true, .start "li" true ⟨4, 8⟩ true, .start "li" true ⟨8, 9⟩ true] "li" 2 :=
  ⟨[.start "ul" true ⟨0, 9⟩ true, .start "li" true ⟨4, 8⟩ true], "li", true, ⟨8, 9⟩, true, [], _, ⟨4, 8⟩,
    [.element true "ul" ⟨0, 9⟩, .other], _, rfl, rfl, rfl, by decide +kernel, rfl, rfl, .nil⟩

/-! ## Placement -/

/-- The entry of a regular element. -/
abbrev reg (n : String) : Anc := .element .regular n []

theorem regA {n : String} (h : n ≠ "slot") (rest : List Anc) : RegularAnc (reg n) rest n := ⟨[], rfl, fun h' => absurd h' h⟩

/-- `ancestor_error`: a `form` in a `div` in a `form`. -/
example : Reach [reg "div", reg "form"] ["div"] false "form" ∧
    isValidDescendant "form" (["div"] ++ ["form"]) = false :=
  ⟨.regular (regA (by decide) _) (.here (regA (by decide) _)), by
    simp [isValidDescendant, contentRule, contentTable, closers, closersTable, List.lookup]⟩

/-- `block_downgrades`: a `div` in an `if` block in a `p`: every offending element is behind the block. -/
example : (∀ ns a b, Reach [.block .if_, reg "p"] ns b a → Violates "div" ns a → b = true) ∧
    ∃ ns a b, Reach [.block .if_, reg "p"] ns b a ∧ Violates "div" ns a := by
  constructor
  · intro ns a b h _
    cases h with
    | here h => obtain ⟨_, h, -⟩ := h; cases h
    | regular h _ => obtain ⟨_, h, -⟩ := h; cases h
    | block _ _ => rfl
    | other _ h _ _ => exact absurd ⟨_, rfl, by decide⟩ h
  · exact ⟨[], "p", true, .block ⟨_, rfl, by decide⟩ (.here (regA (by decide) _)), by
      simp [Violates, isValidChild, isValidChild, contentRule, contentTable, closers, closersTable, List.lookup]⟩

/-- `custom_child`, `custom_parent`: names with `-`. -/
example : ("x-a".contains '-') = true := by simp

/-- `custom_between`: `dt` in `x-a` in `dt` is accepted, `a` in `x-a` in `a` is not. -/
example : ¬ Violates "dt" ["x-a"] "dt" ∧ Violates "dt" ["div"] "dt" ∧ Violates "a" ["x-a"] "a" := by
  simp [Violates, isValidDescendant, contentRule, contentTable, closers, closersTable, List.lookup]

/-- `template_children`: an `a` in a `template` in an `a` is checked against the outer `a`. -/
example : ∃ ns a, Reach [reg "a"] ns false a ∧ isValidDescendant "a" ("template" :: ns ++ [a]) = false :=
  ⟨[], "a", .here (regA (by decide) _), by
    simp [isValidDescendant, contentRule, contentTable, closers, closersTable, List.lookup]⟩

/-- `template_only`, `top_level`: the top level has no nearest enclosing regular element. -/
example : ∀ a, ¬ Nearest [] a := by rintro a ⟨_, h⟩; cases h

/-- `boundary_ends`, `boundary_text`: a snippet block in a `table`, with a key block inside it. -/
example : Boundary (.block .snippet) ∧ ∀ y ∈ [Anc.block .key], ∀ n at_, y ≠ .element .regular n at_ :=
  ⟨.snippet, by simp⟩

/-- `text_placement`: a text in a `table`, below a key block; a text of white space is not significant. -/
example : TextLike (.text { raw := "x", data := "x", span := ⟨7, 8⟩ }) ⟨7, 8⟩ ∧ Nearest [.block .key, reg "table"] "table" ∧
    ¬ Significant " \t\r\n" ∧ Significant "\u00a0" := by
  refine ⟨.text ⟨'x', by decide +kernel, by decide⟩, ⟨true, .block ⟨_, rfl, by decide⟩ (.here (regA (by decide) _))⟩, ?_, ?_⟩
  · rw [← significantText_iff]; decide +kernel
  · rw [← significantText_iff]; decide +kernel

/-- `FragAt`, `start_tag_warning`: two `li` elements in a `ul`. -/
example : ∃ c anc l1 l2 e f, FragAt c anc (l1 ++ .element e :: .element f :: l2) ∧ Implicit e ∧
    closesByStartTag e.name f.name = true := by
  refine ⟨comp "" [el "ul" 0 19 .endTag [el "li" 4 9 .implicit, el "li" 9 14 .implicit]], _, [], [], _, _,
    .inside .root List.mem_cons_self List.mem_cons_self, ⟨rfl, rfl⟩, by decide +kernel⟩

end SvelteStatic.Pkg02Markup06.Examples
