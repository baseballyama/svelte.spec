/-
  Annex D.3 (SvelteStatic), work package 02-markup-05: the hypotheses of the theorems can be satisfied,
  and the examples of the requirements.
-/
import SvelteStatic.Pkg02Markup05Reqs

namespace SvelteStatic.Pkg02Markup05.Examples

open SvelteCore SvelteStatic.Unified

/-! ## The form and the words of a comment -/

example : isIgnoreComment " svelte-ignore a11y_hidden" = true := by decide +kernel
/-- `svelte-ignore` followed by `:` is an ordinary comment (markup.ignore.syntax). -/
example : isIgnoreComment " svelte-ignore: a11y_hidden" = false := by decide +kernel
/-- The list ends at the first word without a comma directly after it (markup.ignore.runes-list). -/
example : Ctx.ignoreCodes true " svelte-ignore a11y_hidden, avoid-is , block_empty" =
    ["a11y_hidden", "avoid-is"] := by decide +kernel
example : IgnoreText " svelte-ignore a, b c" "a, b c".toList :=
  ⟨[' '], ' ', by decide +kernel, by decide, by decide⟩
example : CodeList "a, b c".toList ["a", "b"] :=
  (codeList_iff (data := " svelte-ignore a, b c")
    ⟨[' '], ' ', by decide +kernel, by decide, by decide⟩ _).mpr (by decide +kernel)
/-- `avoid-is` ignores `attribute_avoid_is` in legacy mode, and nothing in runes mode
    (markup.ignore.legacy-table, markup.ignore.legacy-code). -/
example : namesB false "attribute_avoid_is" " svelte-ignore avoid-is" = true ∧
    namesB true "attribute_avoid_is" " svelte-ignore avoid-is" = false := by decide +kernel
/-- Two runs (text.warning.bidi). -/
example : XCtx.bidiRuns "a\u202A\u2069b\u2066" = 2 := by decide +kernel

/-! ## JavaScript comments: the two examples of markup.ignore.script-trailing -/

/-- `let x = 1; /*i*/ let count;`: the comment does not precede the second declaration. -/
def same : String := "let x = 1; /*i*/ let count;"
/-- `let x = 1;`, a line feed, `/*i*/ let count;`: it does. -/
def next : String := "let x = 1;\n/*i*/ let count;"
/-- The syntax of both: the comment, the two declarations and their parts. -/
def facts : JsFacts :=
  { comments := [⟨"i", ⟨11, 16⟩⟩], nodes := [⟨0, 10⟩, ⟨4, 9⟩, ⟨17, 27⟩, ⟨21, 26⟩] }

example : precedesB same.toList.toArray facts ⟨"i", ⟨11, 16⟩⟩ ⟨17, 27⟩ = false := by decide +kernel
example : precedesB next.toList.toArray facts ⟨"i", ⟨11, 16⟩⟩ ⟨17, 27⟩ = true := by decide +kernel
/-- `let x = 1, /*i*/ count = 0;`: the comment follows a declarator and a comma. -/
example : trailingB "let x = 1, /*i*/ count = 0;".toList.toArray [⟨0, 27⟩, ⟨4, 9⟩, ⟨17, 26⟩]
    ⟨"i", ⟨11, 16⟩⟩ = true := by decide +kernel

/-- `let x = /*i*/ (y);`: the comment precedes the parenthesized expression, and so suppresses warnings in
    it, although `(` stands between the comment and `y` (markup.ignore.script). -/
def parenthesized : JsFacts :=
  { comments := [⟨"i", ⟨8, 13⟩⟩], nodes := [⟨0, 18⟩, ⟨4, 17⟩, ⟨4, 5⟩, ⟨15, 16⟩], parens := [⟨14, 17⟩] }

example : precedesB "let x = /*i*/ (y);".toList.toArray parenthesized ⟨"i", ⟨8, 13⟩⟩ ⟨14, 17⟩ = true ∧
    precedesB "let x = /*i*/ (y);".toList.toArray parenthesized ⟨"i", ⟨8, 13⟩⟩ ⟨15, 16⟩ = false := by
  decide +kernel
/-- `[(1 /*x*/ ), /*i*/ y]`: a parenthesized expression has no trailing comment of its own. -/
example : trailingB "[(1 /*x*/ ), /*i*/ y]".toList.toArray [⟨0, 21⟩, ⟨2, 3⟩, ⟨19, 20⟩]
    ⟨"i", ⟨13, 18⟩⟩ = false := by decide +kernel

/-! ## The replacements of words (markup.ignore.legacy-table, sec-svelteignorecodes) -/

example : ignoreReplacement "avoid-is" = "attribute_avoid_is" := replacement_row .avoidIs
example : ignoreReplacement "a11y-missing-attribute" = "a11y_missing_attribute" := by decide +kernel

/-! ## A component -/

/-- A paragraph with one text of one bidirectional control character. -/
def p (a : Nat) : Node :=
  .element ⟨.regular, "p", ⟨a + 1, a + 2⟩, [],
    [.text ⟨"\u202A", "\u202A", ⟨a + 3, a + 4⟩⟩], .endTag, ⟨a, a + 8⟩⟩

/-- `<!-- svelte-ignore bidirectional_control_characters -->`, a text, and two paragraphs. -/
def comp : Component :=
  { source := "", ts := false, scripts := [], styles := [], options := [],
    fragment := [.comment ⟨" svelte-ignore bidirectional_control_characters ", ⟨0, 56⟩⟩,
      .text ⟨"t", "t", ⟨56, 57⟩⟩, p 57, p 65] }

/-- An input without JavaScript. -/
def input : UInput := { «syntax» := default, «static» := default, codes := {}, compileOptions := .object [] }

/-- The spans of the component are nested (`SpansNested`). -/
example : SpansNested comp := (spansNested_iff (stOf input) comp).mp (by decide +kernel)

/-- The comment suppresses the warning in the first paragraph (markup.ignore.text-between) and not in the
    second one (markup.ignore.not-siblings). -/
example : bidiAt ⟨60, 61⟩ ∉ checkIgnores input {} comp ∧ bidiAt ⟨68, 69⟩ ∈ checkIgnores input {} comp := by
  have hraw : ∀ sp, bidiAt sp ∈ bidiDiags (stOf input) {} comp → bidiAt sp ∈ rawCheck input {} comp :=
    fun sp h => (mem_rawCheck_bidi input {} comp sp).mpr ⟨by simp [input], h⟩
  have key := fun sp => suppressedB_iff input {} comp
    (warning_listed (.ext .bidirectional_control_characters) rfl) sp
  constructor
  · rw [mem_checkIgnores]
    rintro ⟨_, h | h | h⟩
    · cases h
    · cases h
    · exact h ((key ⟨60, 61⟩).mp (by decide +kernel))
  · rw [mem_checkIgnores]
    refine ⟨hraw _ (by decide +kernel), .inr (.inr (fun h => ?_))⟩
    have := (key ⟨68, 69⟩).mpr h
    revert this
    decide +kernel

-- the whole list, evaluated: both warnings exist before suppression, and one is left
#guard decide (rawCheck input {} comp = [bidiAt ⟨60, 61⟩, bidiAt ⟨68, 69⟩])
#guard decide (checkIgnores input {} comp = [bidiAt ⟨68, 69⟩])

/-- The comment of `comp` is evaluated, because a node follows it (sec-svelte-ignore-evaluation). -/
example : Evaluated {} comp " svelte-ignore bidirectional_control_characters " ⟨0, 56⟩ :=
  .html (a := []) (cm := ⟨_, _⟩) .root ((applies_exists.mpr ⟨p 57, by simp, by
    rintro (⟨_, h⟩ | ⟨_, h⟩) <;> cases h⟩) |> Or.inl)

/-! ## A `script` element -/

/-- A `script` element at `⟨20, 60⟩` with the content `⟨28, 51⟩`. -/
def script : Script :=
  { (default : Script) with content := { (default : Script).content with span := ⟨28, 51⟩ }, span := ⟨20, 60⟩ }

-- two comments before the `script` element, then white space: the last comment counts
-- (markup.ignore.script-element)
#guard scriptIgnoreComment { comp with scripts := [script], fragment :=
    [.comment ⟨"a", ⟨0, 8⟩⟩, .comment ⟨"b", ⟨8, 16⟩⟩, .text ⟨"\n", "\n", ⟨16, 20⟩⟩] } script == some "b"
-- text that is not white space prevents it
#guard scriptIgnoreComment { comp with scripts := [script], fragment :=
    [.comment ⟨"b", ⟨8, 16⟩⟩, .text ⟨"x", "x", ⟨16, 20⟩⟩] } script == none

end SvelteStatic.Pkg02Markup05.Examples
