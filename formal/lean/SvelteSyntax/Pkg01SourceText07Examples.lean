/-
  Annex D.4 (SvelteSyntax), work package 01-source-text-07: the hypotheses of the theorems of this package hold for concrete
  source texts, and the theorems give what the requirements say of these texts. Every hypothesis is
  computed on the source text.
-/
import SvelteSyntax.Pkg01SourceText07Command
import SvelteSyntax.Pkg00Front06Examples
import SvelteSyntax.Pkg02Markup04Examples

namespace SvelteSyntax.Pkg01SourceText07.Examples

open SvelteCore SvelteSyntax SvelteSyntax.Generated SvelteSyntax.Build SvelteSyntax.Full
open SvelteSyntax.Pkg00Front01 (WhiteSpace WsAt WsRun)
open SvelteSyntax.Pkg09ControlFlow01.Examples (src exX exD exA runOf)
open SvelteSyntax.Pkg17Styling01 (componentItem ItemsTo)
open SvelteSyntax.Pkg17Styling02 (runB_eq)
open SvelteSyntax.Pkg02Markup01 (afterWs SlashOracle)
open SvelteSyntax.Pkg00Front06 (EndTagAt FirstEnd firstEnd_iff scriptEnd_iff partsExt)
open SvelteSyntax.Pkg00Front06.Examples (exF)
open SvelteSyntax.Pkg00Front05 (firstFrom scriptEnd)
open SvelteSyntax.Pkg02Markup04.Examples (ctx)
open SvelteSyntax.Pkg02Markup03 (tagS)

local macro "dk" : term => `(by decide +kernel)

variable {S : Array Nat} {X : Ext} {tag : Tag} {t u i j n v w k : Nat}

/-- No `/>` is read as part of a JavaScript expression. -/
def exS : SlashOracle := fun _ => false

/-- The code of a source text, for given answers: with `exX`, letters and digits, the expression `a`, and no script. -/
abbrev code (X : Array Nat → Ext) (s : String) : Option String := sourceCode (src s) (X (src s)) none exD exS

theorem sound (s : String) : ExtSound External.mayBeEmpty (src s) (exX (src s)) := (exA (src s)).sound

/-- Match, computed. -/
theorem matchOf {e : Expr} (h : ((interp grammar S X 400 e i []).map fun r => r.map fun p => (p.1, p.2.1)) = some (some (j, []))) :
    Match grammar S X e i [] (some (j, [])) := by
  cases hi : interp grammar S X 400 e i [] with
  | none => rw [hi] at h; cases h
  | some r =>
    cases r with
    | none => rw [hi] at h; cases h
    | some p =>
      obtain ⟨a, b, c⟩ := p
      rw [hi] at h; cases h
      exact interp_sound_match hi

/-- The code point after `<svelte:options`. -/
theorem optionsStop {c : Nat} (h : S[t]? = some c) (hc : ¬ TagChar c) : ¬ ∃ c, S[t]? = some c ∧ TagChar c := by
  rintro ⟨d, h1, h2⟩; rw [h] at h1; cases h1; exact hc h2
theorem space : ¬ TagChar 32 := fun h => h.1 (by rw [ws_table]; omega)

theorem attrOf (h : Pkg17Styling02.runB S 10 i = some j) (h61 : S[j]? ≠ some 61) : AttrAt S i j := by
  rw [runB_eq S rfl] at h
  exact ((attr_iff i j).mp h).resolve_right fun h => h61 h.2.1

/-- No retry with [TS] true. -/
theorem same : SameItems S none t := fun _ h => by cases h

/-- `Head`, computed. -/
theorem headOf (h : opens S tag t = true)
    (h' : (readAttrs S (S.size + 1) (afterWs S (t + tag.text.length))).toOption = some u) : Head S tag t u := by
  refine ⟨(opens_iff tag t).mp h, _, afterWs_run _, ?_⟩
  cases hr : readAttrs S (S.size + 1) (afterWs S (t + tag.text.length)) with
  | error => rw [hr] at h'; cases h'
  | ok v => rw [hr] at h'; cases h'; exact (readAttrs_ok (by omega) hr).1

/-- One item, computed. -/
theorem itemOf (h : ((interp grammar S X 400 componentItem 0 []).map fun r => r.map fun p => (p.1, p.2.1)) = some (some (j, []))) :
    ItemsTo S X 0 j := .step (matchOf h) .refl

theorem nameOf (h : Pkg17Styling02.runB S 11 i = some n) : NameAt S i n := by
  rw [runB_name] at h; exact (name_iff i n).mp h

theorem valueOf (h : Pkg17Styling02.runB S 12 v = some w) : ValueAt S v w := by
  rw [runB_value] at h; exact (value_iff v w).mp h

theorem firstOf (h : firstFrom (scriptEnd S) (S.size - i) i = some k) : FirstEnd S i k := firstEnd_iff.mp h

/-! ## Rejected source texts -/

/-- `static_attribute_eof`: after another element and two attributes. -/
example : code exX "<b/><script a=\"b\" c" = some "unexpected_eof" :=
  static_attribute_eof (t := 4) (tag := .script) (sound _) (itemOf dk) (headOf dk dk)

/-- `script_eof`: right after the start tag. -/
example : code exX "<script a=b>" = some "unexpected_eof" :=
  script_eof (t := 0) (sound _) .refl (.inr ⟨11, headOf dk dk, dk, dk⟩)

/-- `style_eof`. -/
example : code exX "<style" = some "unexpected_eof" :=
  style_eof (t := 0) (sound _) .refl (headOf dk dk)

/-- `static_missing_value`: a `>` after the `=` and a space. -/
example : code exX "<script a b= ></script>" = some "expected_attribute_value" :=
  static_missing_value (tag := .script) (t := 0) (i := 10) (n := 11) (v := 13) (sound _) .refl
    ⟨(opens_iff _ _).mp dk, 8, runOf dk, .cons (attrOf (j := 9) dk dk) (runOf dk) .nil⟩ (nameOf dk) dk (runOf dk) (.inr dk)

/-- `static_quote`: after the value. -/
example : code exX "<style a=\"b\"\"></style>" = some "expected_token" :=
  static_quote (tag := .style) (t := 0) (i := 7) (n := 8) (sound _) .refl same ⟨(opens_iff _ _).mp dk, 7, runOf dk, .nil⟩ (nameOf dk)
    (.inr ⟨9, 12, dk, runOf dk, valueOf dk, dk⟩)

/-- `static_space_before_equals`. -/
example : code exX "<script a =b></script>" = some "expected_token" :=
  (static_space_before_equals (tag := .script) (t := 0) (i := 8) (n := 9) (u := 10) (sound _) .refl same
    ⟨(opens_iff _ _).mp dk, 8, runOf dk, .nil⟩ (nameOf dk) ⟨32, dk, by rw [ws_table]; omega⟩ (runOf dk) dk).2

/-- `script_self_closing`, `style_self_closing`. -/
example : code exX "<script a/></script>" = some "expected_token" :=
  script_self_closing (t := 0) (u := 9) (sound _) .refl same (headOf dk dk) dk dk
example : code exX "<style />" = some "expected_token" :=
  style_self_closing (t := 0) (u := 7) (sound _) .refl same (headOf dk dk) dk dk

/-- `script_unclosed`: `</script b>` is no end tag. -/
example : code exX "<script>a</script b>" = some "element_unclosed" :=
  script_unclosed (t := 0) (u := 7) (sound _) .refl (headOf dk dk) dk dk fun k _ h => by
    have h1 : ((List.range 20).all fun k => !scriptEnd (src "<script>a</script b>") k) = true := dk
    have := List.all_eq_true.mp h1 k (List.mem_range.mpr h.lt)
    rw [scriptEnd_iff.mpr h] at this; cases this

/-- `script_js_parse_error`, `script_accepted`: the parser of the examples (Pkg00Front06Examples.lean) does not
    accept `a b` as a module, and accepts `export { x }`. -/
example : code exX "<script>\"</script>\"</script>" = some "js_parse_error" :=
  script_js_parse_error (t := 0) (u := 7) (k := 9) (sound _) .refl (headOf dk dk) dk (firstOf dk) rfl

/-- `style_unclosed`. -/
example : code exX "<style>a{}" = some "expected_token" :=
  style_unclosed (t := 0) (u := 6) (sound _) .refl same (headOf dk dk) dk (matchOf dk)

/-- `style_invalid_content`: markup follows the style sheet. -/
example : ∃ c, code exX "<style>a{}<b>" = some c := by
  obtain ⟨c, -, h⟩ := style_invalid_content (S := src "<style>a{}<b>") (X := exX _) (XTs := none) (D := exD) (F := exS) (t := 0) (u := 6)
    (sound _) .refl same (headOf dk dk) dk (fun e he => by
      have h1 : Match grammar (src "<style>a{}<b>") (exX (src "<style>a{}<b>")) (.ref NT.Css) 7 [] (some (10, [])) := matchOf dk
      cases he.det h1
      exact ⟨dk, fun h => absurd (h 1 dk) dk⟩)
  exact ⟨c, h⟩

/-- `style_invalid_content`, the example of source.style.unclosed-invalid-content: the code is `css_expected_identifier`. -/
example : code exX "<style><h1>Hello</h1>" = some "css_expected_identifier" := by
  have hn : Match grammar (src "<style><h1>Hello</h1>") (exX (src "<style><h1>Hello</h1>")) (.ref NT.Css) 7 [] (some (7, [])) := matchOf dk
  obtain ⟨c, h1, h2⟩ := style_invalid_content (S := src "<style><h1>Hello</h1>") (X := exX _) (XTs := none) (D := exD) (F := exS) (t := 0) (u := 6)
    (sound _) .refl same (headOf dk dk) dk (fun e he => by
      cases he.det hn
      exact ⟨dk, fun h => absurd (h 1 dk) dk⟩)
  have h3 : Pkg17Styling02.cssCode (src "<style><h1>Hello</h1>") (6 + 1) = some "css_expected_identifier" := by decide +kernel
  rw [h3] at h1
  exact h2.trans h1.symm

/-- `SameItems` holds with a retry too ([TS] is false, and the parser with [TS] true is `exX` again): `script_self_closing` after
    another element. -/
example : sourceCode (src "<b/><script/>") (exX (src "<b/><script/>")) (some (exX (src "<b/><script/>"))) exD exS = some "expected_token" :=
  script_self_closing (t := 4) (u := 11) (sound _) (itemOf dk) (fun _ h => by cases h; exact ⟨sound _, itemOf dk⟩) (headOf dk dk) dk dk

/-! ## `<svelte:options>` -/

open SvelteSyntax.Pkg15Components01.Examples (cmX cmA cmL)

/-- `options_eof`: after an attribute, and in a quoted value after an expression tag. -/
example : code cmX "<svelte:options a " = some "unexpected_eof" :=
  options_eof (t := 0) (cmA _).sound (cmL _) .refl ⟨dk, optionsStop dk space⟩ (.items (matchOf dk))
example : code cmX "<svelte:options a='{a}b" = some "unexpected_eof" :=
  options_eof (t := 0) (cmA _).sound (cmL _) .refl ⟨dk, optionsStop dk space⟩
    (.value (i := 15) (k := 16) (n := 17) (u := 17) .nil (runOf dk) dk (nameOf dk) (runOf dk)
      ⟨dk, 18, runOf dk, .inr ⟨39, .inr rfl, dk, .expr (matchOf dk) (.char (c := 98) dk dk dk .nil)⟩⟩)

/-- `options_unclosed`: with an element after the start tag. -/
example : code cmX "<svelte:options a><b/>" = some "block_unclosed" :=
  options_unclosed (t := 0) (u := 17) (cmA _).sound (cmL _) .refl ⟨dk, optionsStop dk space⟩ (matchOf dk) dk
    (matchOf dk)

/-- `options_other_end`: an end tag that closes nothing. -/
example : code cmX "<svelte:options a><b/></p>" = some "element_invalid_closing_tag" :=
  (options_other_end (t := 0) (u := 17) (w := 22) (cmA _).sound (cmL _) .refl ⟨dk, optionsStop dk space⟩ (matchOf dk) dk
    (matchOf dk) dk dk dk dk).trans (by decide +kernel)

/-! ## Accepted source texts -/

/-- A parser that accepts every text up to an end tag of a script. -/
def anyX (S : Array Nat) : Ext := fun x i => if x = .program then firstFrom (scriptEnd S) (S.size - i) i else exX S x i

/-- A component, computed. -/
theorem construct_of {C : Ctx} {X : Ext} (h : (construct C X).isSome = true) : ∃ c, construct C X = some c :=
  Option.isSome_iff_exists.mp h

/-- `static_value_mismatched`, `script_here`: the value of `<script a="b'>` is `b`. -/
theorem mismatched : ∃ c, construct (ctx "<script a=\"b'></script>") (bounded (src "<script a=\"b'></script>") (anyX (src "<script a=\"b'></script>"))) = some c ∧
    ∃ s ∈ c.scripts, s.span.start = 0 ∧ ∃ a ∈ s.attributes, a.name = "a" ∧ a.value = some "b" := by
  obtain ⟨c, hc⟩ := construct_of (C := ctx "<script a=\"b'></script>") (X := bounded (src "<script a=\"b'></script>") (anyX (src "<script a=\"b'></script>"))) dk
  have h : ((List.range 23).all fun k => decide (k ≤ 10) || (src "<script a=\"b'></script>")[k]? != some 34) = true := dk
  have := static_value_mismatched (C := ctx "<script a=\"b'></script>") hc (t := 0) (i := 8) (n := 9) (v := 10) (w := 13) (q := 34) .refl
    ⟨(opens_iff _ _).mp dk, 8, runOf dk, .nil⟩ (nameOf dk) dk (runOf dk) (.inl rfl) dk
    (fun k hk h1 => by
      have h2 := List.all_eq_true.mp h k (List.mem_range.mpr (Pkg00Front05.lt_of_get h1))
      simp only [Bool.or_eq_true, decide_eq_true_eq, bne_iff_ne] at h2
      rcases h2 with h2 | h2
      · omega
      · exact h2 h1)
    ((valueOf (S := src "<script a=\"b'></script>") (v := 10) (w := 13) dk).resolve_left (fun h => absurd h.2.2.1 dk) |>.resolve_left
      (fun h => absurd h.2.1 dk)).2.2.2 dk
  exact ⟨c, hc, this⟩

/-- `case_sensitive`: `<sTYLE>` is an element, after another one. -/
example : ∃ c e, construct (ctx "<b/><sTYLE></sTYLE>") (exX (src "<b/><sTYLE></sTYLE>")) = some c ∧ .element e ∈ c.fragment ∧ e.name = "sTYLE" ∧
    ∀ s ∈ c.styles, s.span.start ≠ 4 := by
  obtain ⟨c, hc⟩ := construct_of (C := ctx "<b/><sTYLE></sTYLE>") (X := exX (src "<b/><sTYLE></sTYLE>")) dk
  obtain ⟨⟨e, h1, -, h2⟩, -, h3⟩ := case_sensitive (C := ctx "<b/><sTYLE></sTYLE>") hc (t := 4) (w := [115, 84, 89, 76, 69]) (itemOf dk)
    (tagS (w := [115, 84, 89, 76, 69]) dk) dk dk
  exact ⟨c, e, hc, h1, h2.trans dk, h3⟩

/-- `style_end_tag`, `style_end_text`, `style_here`: the text `x` after `</style`. -/
example : ∃ c x, construct (ctx "<style>a{}</stylex") (exX (src "<style>a{}</stylex")) = some c ∧ Node.text x ∈ c.fragment ∧ x.span.start = 17 ∧
    ∃ s ∈ c.styles, s.span.start = 0 := by
  obtain ⟨c, hc⟩ := construct_of (C := ctx "<style>a{}</stylex") (X := exX (src "<style>a{}</stylex")) dk
  have hh : Head (src "<style>a{}</stylex") .style 0 6 := headOf dk dk
  obtain ⟨j, x, -, h1, h2, -⟩ := style_end_text (C := ctx "<style>a{}</stylex") hc (t := 0) (u := 6) (m := 10) (g := 17) (d := 120) .refl
    hh dk (matchOf dk) (fun k hk => by
      match k, hk with
      | 0, _ | 1, _ | 2, _ | 3, _ | 4, _ | 5, _ | 6, _ => decide +kernel) (runOf dk) dk dk ⟨by omega, by omega⟩
  obtain ⟨s, h3, h4, -⟩ := style_here (C := ctx "<style>a{}</stylex") hc (t := 0) .refl hh.1
  exact ⟨c, x, hc, h1, by rw [h2], s, h3, h4⟩

/-- `script_export_undeclared`: the script exports `x`, which it does not declare. -/
example : ∃ j, 20 < j ∧ ItemsTo (src "<script>export { x }</script>") (partsExt exF (src "<script>export { x }</script>") true (exX (src "<script>export { x }</script>"))) 0 j :=
  (script_export_undeclared (F' := exF) (ts := true) (X := exX (src "<script>export { x }</script>")) (t := 0) (u := 7) (k := 20)
    (toks := [(8, 14), (15, 16), (17, 18), (19, 20)]) (m := ⟨[], [[120]], false⟩) .refl (headOf dk dk) dk (firstOf dk)
    (Pkg00Front06.scan_iff.mp dk) dk rfl).1

end SvelteSyntax.Pkg01SourceText07.Examples
