/-
  Annex D.3 (SvelteStatic), work package 02-markup-07: the hypotheses of the theorems of
  `Pkg02Markup07*.lean` hold for concrete inputs, and the notions of the requirements computed on small
  names, values and components (sec-attributes-early-errors, sec-attributes-warnings,
  sec-element-classification, sec-self-closing-tags).
-/
import SvelteStatic.Pkg02Markup07Command
import SvelteSyntax.Pkg02Markup04Examples

namespace SvelteStatic.Pkg02Markup07.Examples

open SvelteCore SvelteStatic.XCtx SvelteStatic.Pkg15Components02
open SvelteStatic.Pkg02Markup06 (ancOf FragAt)
open SvelteStatic.Pkg16SpecialElements02 (Regular)

/-! ## The source text -/

section
open SvelteSyntax SvelteSyntax.Generated SvelteSyntax.Build SvelteSyntax.Pkg02Markup04
open SvelteSyntax.Pkg02Markup02 (Occurs)
open SvelteSyntax.Pkg02Markup03 (TagAt)
open SvelteSyntax.Pkg09ControlFlow01.Examples (src)
open SvelteSyntax.Pkg15Components01.Examples (cmX cmA)
open SvelteSyntax.Pkg02Markup04.Examples (ascii ascii_ok ascii_unicode ctx)

/-- Whether a component is one element with the form `f`, computed. -/
def oneElement (f : ElementForm) (c : Component) : Bool :=
  match c.fragment with
  | [.element e] => e.form == f
  | _ => false

theorem one_of {s : String} {f : ElementForm}
    (h : ((construct (ctx s) (cmX (src s))).map (oneElement f)) = some true) :
    ∃ c e, construct (ctx s) (cmX (src s)) = some c ∧ .element e ∈ c.fragment ∧ e.form = f := by
  cases hc : construct (ctx s) (cmX (src s)) with
  | none => rw [hc] at h; cases h
  | some c =>
    rw [hc] at h
    have h : oneElement f c = true := by simpa using h
    unfold oneElement at h
    split at h
    · rename_i e he; exact ⟨c, e, rfl, by rw [he]; simp, (form_beq _ _).mp h⟩
    · cases h

/-- `svelte_form`, `unknown_svelte`, `svelte_meta_invalid_tag_source`: the hypotheses hold for
    `<svelte:x/>`, whose element has the form `special unknown`, and for `<svelte:head/>`. The tag name
    `w` exists for every element (`Pkg02Markup04.element_text`). -/
theorem source_example (s : String) (f : ElementForm)
    (h : ((construct (ctx s) (cmX (src s))).map (oneElement f)) = some true) :
    ∃ c e w, construct (ctx s) (cmX (src s)) = some c ∧ ExtSound External.mayBeEmpty (ctx s).S (cmX (src s)) ∧
      Unicode ascii (ctx s).S (cmX (src s)) ∧ ascii.Ok ∧ At c [] e ∧ TagAt (ctx s).S e.span.start w ∧ e.form = f := by
  obtain ⟨c, e, hc, he, hf⟩ := one_of h
  have hX : ExtSound External.mayBeEmpty (ctx s).S (cmX (src s)) := (cmA _).sound
  obtain ⟨i, v, m, ht⟩ := element_text hX (ascii_unicode _) ascii_ok hc (.template he)
  cases ht.begins
  exact ⟨c, e, v, hc, hX, ascii_unicode _, ascii_ok, ⟨_, .root, he⟩, ht.tag, hf⟩

example := source_example "<svelte:x/>" (.special .unknown) (by decide +kernel)
example := source_example "<svelte:head/>" (.special .head) (by decide +kernel)

/-- `allowed_source`: an oracle that knows no comments. -/
example (st : JsStatic) (hst : st.ignores = fun _ => []) (c : Component) :
    ∀ anc l e, FragAt c anc l → .element e ∈ l → st.ignores e.span = [] := fun _ _ _ _ _ => by rw [hst]

end

/-! ## The words of the requirements -/

example : InvalidName "1a" ∧ InvalidName "-a" ∧ InvalidName "a@b" ∧ ¬ InvalidName "a-1.b" ∧ ¬ InvalidName "a,<`" := by
  simp only [← invalidName_iff]; decide +kernel

example : IllegalColon "a:b" ∧ IllegalColon "Xml:a" ∧ ¬ IllegalColon "xlink:href" ∧ ¬ IllegalColon "xml:lang" := by
  have key : ∀ n, IllegalColon n ↔ ':' ∈ n.toList ∧ ∀ p ∈ ["xmlns:", "xlink:", "xml:"], ¬ p.toList <+: n.toList := by
    intro n
    refine and_congr_right fun _ => forall_congr' fun p => imp_congr_right fun _ => not_congr ?_
    rw [← starts_iff, String.startsWith_string_iff]
  simp only [key]; decide +kernel

/-- `unprefixed_unique`, `prefix_unique`: the prefixes of `a-b:c:br`. -/
example : Unprefixed "a-b:c:br" "br" ∧ Unprefixed "a1:br" "a1:br" := by
  have h1 : stripPrefixes "a-b:c:br" = "br" := by decide +kernel
  have h2 : stripPrefixes "a1:br" = "a1:br" := by decide +kernel
  exact ⟨h1 ▸ stripPrefixes_unprefixed _, h2 ▸ stripPrefixes_unprefixed _⟩

example : NotSelfClosable "div" ∧ NotSelfClosable "a:div" ∧ NotSelfClosable "bR" ∧ ¬ NotSelfClosable "svg:rect" ∧
    ¬ NotSelfClosable "br" ∧ ¬ NotSelfClosable "m:mi" := by
  simp only [← notSelfClosable_iff]; decide +kernel

/-! ## Components -/

/-- The oracle of the examples: `s, s` is a sequence, and nothing has comments. -/
def syn : JsSyntax :=
  { ({ externals := [], fragments := [] } : SyntaxTable).toJsSyntax with
    shape := fun e => if e.text == "s, s" then .sequence [] else .identifier e.text }
def st : JsStatic := ({ bound := [], sites := [] } : StaticTable).toJsStatic

def attr (name : String) (value : AttrValue) (a b : Nat) : AttrItem :=
  .attribute { name, nameSpan := ⟨a, a + name.length⟩, value, span := ⟨a, b⟩ }

def js (text : String) : Js := { kind := .expression, span := ⟨0, 0⟩, text }

/-- The value `"{s}"`. -/
def quoted : AttrValue := .chunks .double [.expression (js "s") ⟨0, 0⟩]

/-- An element with a start tag. -/
def el (form : ElementForm) (name : String) (attributes : List AttrItem) (children : List Node) (a b : Nat)
    (ending : ElementEnd := .endTag) : Node :=
  .element { form, name, nameSpan := ⟨a + 1, a + 1 + name.length⟩, attributes, children, ending, span := ⟨a, b⟩ }

/-- The codes with their spans that `checkMarkup` reports for a template. -/
def codes (fragment : List Node) (runes : Bool := true) : List (String × Nat) :=
  (attrDiags syn st {} (CheckOptions.toCompile { runes := some runes }) []
    { (default : Component) with fragment }).map fun d => (d.code.name, d.span.start)

-- attr.name.invalid, attr.warning.illegal-colon: a regular element, a component, and an attribute after a
-- legacy slot element, which has neither rule
#guard codes [el .regular "div" [attr "1a" .boolean 5 7, attr "a:b" .boolean 8 11] [] 0 20,
    el .component "C" [attr "a@" .boolean 25 27, attr "a:b" .boolean 28 31] [] 21 40,
    el .regular "slot" [attr "1a" .boolean 45 47, attr "a:b" .boolean 48 51] [] 41 60] false ==
  [("attribute_invalid_name", 5), ("attribute_illegal_colon", 8), ("attribute_illegal_colon", 28)]

-- attr.unquoted-sequence, attr.sequence-expression, in runes mode only; a value of two chunks is not checked
def seqs : List Node := [el .regular "p" [
  attr "a" (.chunks .unquoted [.text "b" "b" ⟨0, 0⟩, .expression (js "s") ⟨0, 0⟩]) 3 9,
  attr "c" (.expression (js "s, s") false ⟨0, 0⟩) 10 18,
  attr "d" (.chunks .double [.text "x" "x" ⟨0, 0⟩, .expression (js "s, s") ⟨0, 0⟩]) 19 29] [] 0 40]
#guard codes seqs == [("attribute_unquoted_sequence", 3), ("attribute_invalid_sequence_expression", 10)]
#guard codes seqs false == []

-- attr.warning.quoted: a component and custom elements, not other elements, and not the `this` attribute of
-- `svelte:component`
#guard codes [el .component "C" [attr "a" quoted 3 8] [] 0 10, el .regular "x-a" [attr "a" quoted 15 20] [] 11 30,
    el .regular "p" [attr "a" quoted 33 38] [] 31 40,
    el (.special .component) "svelte:component" [attr "this" quoted 58 68, attr "this" quoted 69 79] [] 41 80] ==
  [("attribute_quoted", 3), ("attribute_quoted", 15), ("attribute_quoted", 69)]

-- markup.warning.self-closing, attr.warning.avoid-is, attr.warning.property-name,
-- markup.textarea.value-conflict
#guard codes [el .regular "div" [attr "is" .boolean 5 7, attr "className" .boolean 8 17] [] 0 20 .selfClosing,
    el .regular "textarea" [attr "value" .boolean 31 36] [.text { raw := " ", data := " ", span := ⟨37, 38⟩ }] 21 50] false ==
  [("attribute_invalid_property_name", 8), ("element_invalid_self_closing_tag", 0), ("attribute_avoid_is", 5),
    ("textarea_invalid_content", 21)]

-- attr.duplicate: the names are compared case-sensitively, `this` is exempt
#guard codes [el .regular "div" [attr "a" .boolean 5 6, attr "A" .boolean 7 8, attr "a" .boolean 9 10,
    attr "this" .boolean 11 15, attr "this" .boolean 16 20] [] 0 30] false == [("attribute_duplicate", 9)]

/-! ### `slot` in a declarative shadow root -/

/-- `<div shadowrootmode><slot 1a></slot></div><slot></slot>`. -/
def shadow : List Node := [el .regular "div" [attr "shadowrootmode" .boolean 5 19]
  [el .regular "slot" [attr "1a" .boolean 26 28] [] 20 36] 0 42, el .regular "slot" [] [] 42 55]

-- the first one has the rules of regular elements and is not reported as a slot element
#guard codes shadow == [("slot_element_deprecated", 42), ("attribute_invalid_name", 26)]
#guard slotElements st { (default : Component) with fragment := shadow } == [(⟨42, 55⟩, false), (⟨20, 36⟩, true)]

/-- `slot_regular_iff`: the ancestor of the first `slot`. -/
example : ∃ inner n as outer, [Anc.element .regular "div" ["shadowrootmode"]] = inner ++ .element .regular n as :: outer ∧
    "shadowrootmode" ∈ as ∧ Regular (.element .regular n as) outer :=
  ⟨[], "div", _, [], rfl, List.mem_cons_self, "div", _, rfl, by decide, by decide⟩

/-- `mem_base`: its hypotheses hold for the codes that it is used for. -/
example : ∀ k ∈ Code.attribute_duplicate :: slotCodes, baseCode k = false ∧ Rules.ok (.base k) = false ∧
    rendererExempt (.base k) = false := by decide +kernel

/-! ### Unused imports -/

/-- `component_name_lowercase_iff`: the condition on the binding, for an import `foo` without references and
    with one reference. -/
example : (∃ b, resolve [⟨.instance, [{ name := "foo", span := ⟨15, 18⟩, form := .import_, scope := .instance }]⟩] "foo" = some b ∧
    b.form = .import_) ∧ UnusedImport [] [⟨.instance, [{ name := "foo", span := ⟨15, 18⟩, form := .import_, scope := .instance }]⟩] "foo" :=
  have h : resolve [⟨.instance, [{ name := "foo", span := ⟨15, 18⟩, form := .import_, scope := .instance }]⟩] "foo" =
    some { name := "foo", span := ⟨15, 18⟩, form := .import_, scope := .instance } := by decide +kernel
  ⟨⟨_, h, rfl⟩, _, h, rfl, .inl rfl, fun _ h => by cases h⟩

end SvelteStatic.Pkg02Markup07.Examples
