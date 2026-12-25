/-
  Annex D.4 (SvelteSyntax), work package 10-template-tags-02: the hypotheses of the theorems of this
  package hold for concrete source texts, at the component root and inside an open block, and the
  theorems give the codes of these texts.

  The results of the parser are those of a small language: `a` is the only expression (and
  `type`, where no `:` follows), `(` `)` the only parameter list, and the statement at a `type` that
  `:` follows is a labeled statement.
-/
import SvelteSyntax.Pkg10TemplateTags02Command
import SvelteSyntax.Pkg09ControlFlow01Examples

namespace SvelteSyntax.Pkg10TemplateTags02.Examples

open SvelteCore SvelteSyntax SvelteSyntax.Generated SvelteSyntax.Errors SvelteSyntax.Full
  SvelteSyntax.Pkg00Front01 SvelteSyntax.Pkg09ControlFlow01 SvelteSyntax.Pkg09ControlFlow01.Examples
open SvelteSyntax.Pkg10TemplateTags01 (WordAt Parser tagExt Balanced)

variable {S : Array Nat} {i j t u : Nat} {s : String}

/-- The parser of the small language (sec-external-nonterminals-ecmascript-parser). -/
def exP (S : Array Nat) : Parser where
  statement i := if S[i + 4]? = some 58 then .other else .expressionStatement
  typeParameters _ _ := false
  parameters k := if S[k]? = some 41 then some (k + 1) else none

/-- The other answers of the small language: the expression `a`. -/
def exE (S : Array Nat) : Ext
  | .expression, i => if S[i]? = some 97 then some (i + 1) else none
  | _, _ => none

/-- What the command computes for a source text of the small language with [TS] true. -/
def codeOf (s : String) : Except String (Option String) :=
  (tagError (sourceOf s) true (exP (sourceOf s)) (exP (sourceOf s)) (exE (sourceOf s)) (exE (sourceOf s))).map
    fun o => o.map (·.code)

/-- The recognizer of the small language. -/
abbrev exT (s : String) : Ext := tagExt (sourceOf s) true (exP (sourceOf s)) (exE (sourceOf s))

theorem ok_of {c : String} (hc : consistent (sourceOf s) (exT s) (exP (sourceOf s)) = true)
    (h : ∀ o, tagError (sourceOf s) true (exP (sourceOf s)) (exP (sourceOf s)) (exE (sourceOf s)) (exE (sourceOf s)) = .ok o →
      o.map (·.code) = some c) : codeOf s = .ok (some c) := by
  unfold codeOf
  cases ho : tagError (sourceOf s) true (exP (sourceOf s)) (exP (sourceOf s)) (exE (sourceOf s)) (exE (sourceOf s)) with
  | error e =>
    unfold tagError at ho
    rw [hc] at ho
    simp only [ite_true] at ho
    cases ho
  | ok o =>
    simp only [Except.map]
    rw [h o ho]

theorem root (s : String) : Open (sourceOf s) (exT s) (exP (sourceOf s)).declOracle 0 .root := ⟨.root, [], 0, .root, rfl⟩

theorem tagS {m : Nat} (h : (sourceOf s)[t]? = some 123 ∧ skipWsFrom (sourceOf s) (sourceOf s).size (t + 1) = u ∧
    (sourceOf s)[u]? = some m) : Tag (sourceOf s) t u m := tagOf h.1 h.2.1 h.2.2

theorem not_wsAt (h : isWs (cpAt S i) = false) : ¬ WsAt S i := fun hw => by rw [isWs_cpAt.mpr hw] at h; cases h

/-- render.special.unknown-tag: `{@ html a}` -/
example : codeOf "{@ html a}" = .ok (some "expected_tag") :=
  ok_of (by decide +kernel) fun _ h => (command_special (t := 0) (u := 1) h (root _) (tagS (by decide +kernel))).1 (by decide +kernel)

/-- render.special.unknown-tag, with white space before `@` and a prefix of a name: `{ @htm` -/
example : codeOf "{ @htm" = .ok (some "expected_tag") :=
  ok_of (by decide +kernel) fun _ h => (command_special (t := 0) (u := 2) h (root _) (tagS (by decide +kernel))).1 (by decide +kernel)

/-- render.special.name-whitespace: `{@html}` -/
example : codeOf "{@html}" = .ok (some "expected_whitespace") :=
  ok_of (by decide +kernel) fun _ h => (command_special (t := 0) (u := 1) h (root _) (tagS (by decide +kernel))).2 _ _ .html
    (by decide +kernel) (not_wsAt (by decide +kernel))

/-- render.special.name-whitespace: `{@render(a)}` -/
example : codeOf "{@render(a)}" = .ok (some "expected_whitespace") :=
  ok_of (by decide +kernel) fun _ h => (command_special (t := 0) (u := 1) h (root _) (tagS (by decide +kernel))).2 _ _ .render
    (by decide +kernel) (not_wsAt (by decide +kernel))

/-- render.special.name-whitespace, at the end of the source text: `{@const` -/
example : codeOf "{@const" = .ok (some "expected_whitespace") :=
  ok_of (by decide +kernel) fun _ h => (command_special (t := 0) (u := 1) h (root _) (tagS (by decide +kernel))).2 _ _ .const
    (by decide +kernel) (not_wsAt (by decide +kernel))

/-- render.special.name-whitespace, `@debug` needs none: `{@debug}` -/
example : Match grammar (sourceOf "{@debug}") (exT "{@debug}") (.ref NT.SpecialTag) 0 [] (some (8, [])) :=
  (debug_tight (u := 1) (by decide +kernel) (runOf (by decide +kernel)) (by decide +kernel) (by decide +kernel)).1 (by decide +kernel)

/-- render.special.name-whitespace, `@debug` needs none: `{@debuga}` -/
example : Match grammar (sourceOf "{@debuga}") (exT "{@debuga}") (.ref NT.SpecialTag) 0 [] (some (9, [])) :=
  (debug_tight (u := 1) (by decide +kernel) (runOf (by decide +kernel)) (by decide +kernel) (by decide +kernel)).2 8 8
    (not_wsAt (by decide +kernel)) (by decide +kernel) (by decide +kernel) (runOf (by decide +kernel)) (by decide +kernel)

theorem snippetTag (h : (sourceOf s)[t]? = some 123 ∧ skipWsFrom (sourceOf s) (sourceOf s).size (t + 1) = u ∧
    (sourceOf s)[u]? = some 35) (hw : hasAt (sourceOf s) (u + 1) "snippet" = true) : SnippetTag (sourceOf s) t u := ⟨tagS h, hw⟩

/-- snippet.syntax.whitespace: `{#snippet(a)}` -/
example : codeOf "{#snippet(a)}" = .ok (some "expected_whitespace") :=
  ok_of (by decide +kernel) fun _ h => (command_snippet_name (t := 0) (u := 1) h (root _) (snippetTag (by decide +kernel)
    (by decide +kernel))).1 (not_wsAt (by decide +kernel))

/-- snippet.syntax.name: `{#snippet (a)}` -/
example : codeOf "{#snippet (a)}" = .ok (some "expected_identifier") :=
  ok_of (by decide +kernel) fun _ h => ((command_snippet_name (t := 0) (u := 1) h (root _) (snippetTag (by decide +kernel)
    (by decide +kernel))).2 10 (by decide) (runOf (by decide +kernel))).1 (by decide +kernel)

/-- snippet.syntax.name: `{#snippet arguments()}` -/
example : codeOf "{#snippet arguments()}" = .ok (some "unexpected_reserved_word") :=
  ok_of (by decide +kernel) fun _ h => ((command_snippet_name (t := 0) (u := 1) h (root _) (snippetTag (by decide +kernel)
    (by decide +kernel))).2 10 (by decide) (runOf (by decide +kernel))).2 "arguments" (by decide)
    ⟨(Pkg10TemplateTags01.hasAt_iff _ _ _).mp (by decide +kernel), by decide +kernel⟩

theorem matchT {e : Expr} {Γ : Env} {r : Option (Nat × Env)}
    (h : ((interp grammar (sourceOf s) (exT s) 60 e i Γ).map fun r => r.map fun p => (p.1, p.2.1)) = some r) :
    Match grammar (sourceOf s) (exT s) e i Γ r := by
  cases hi : interp grammar (sourceOf s) (exT s) 60 e i Γ with
  | none => rw [hi] at h; cases h
  | some r' =>
    rw [hi] at h
    cases r' with
    | none => cases h; exact interp_sound_match hi
    | some p => obtain ⟨a, b, c⟩ := p; cases h; exact interp_sound_match hi

/-- Whether the name `a` at 10 of a source text is read, computed. -/
def interpOk (Y : Ext) (S : Array Nat) : Bool :=
  (interp grammar S Y 60 (.ref NT.Identifier) 10 []).map (fun r => r.map fun p => (p.1, p.2.1)) == some (some (11, []))

theorem interpOk_match {Y : Ext} (h : interpOk Y S = true) : Match grammar S Y (.ref NT.Identifier) 10 [] (some (11, [])) := by
  have h : (interp grammar S Y 60 (.ref NT.Identifier) 10 []).map (fun r => r.map fun p => (p.1, p.2.1)) =
      some (some (11, [])) := by simpa [interpOk] using h
  cases hi : interp grammar S Y 60 (.ref NT.Identifier) 10 [] with
  | none => rw [hi] at h; cases h
  | some r =>
    rw [hi] at h
    cases r with
    | none => cases h
    | some p => obtain ⟨a, b, c⟩ := p; cases h; exact interp_sound_match hi

/-- snippet.syntax.parameters-required: `{#snippet a}` -/
example : codeOf "{#snippet a}" = .ok (some "expected_token") :=
  ok_of (by decide +kernel) fun _ h => by
    have hn : NameRead (sourceOf "{#snippet a}") (exT "{#snippet a}") 1 11 :=
      ⟨10, 11, by decide, runOf (by decide +kernel), matchT (by decide +kernel), by decide, runOf (by decide +kernel)⟩
    rcases (command_snippet_parameters (t := 0) h (root _) (snippetTag (by decide +kernel) (by decide +kernel)) hn
      (.plain (.inl (by decide +kernel)) (not_wsAt (by decide +kernel)))).1 (by decide +kernel) with ⟨-, h, -⟩ | ⟨h, -⟩
    · cases h
    · exact h

/-- snippet.syntax.parameters-required, after type parameters: `{#snippet a<a>}` -/
example : codeOf "{#snippet a<a>}" = .ok (some "expected_token") :=
  ok_of (by decide +kernel) fun _ h => by
    have hn : NameRead (sourceOf "{#snippet a<a>}") (exT "{#snippet a<a>}") 1 11 :=
      ⟨10, 11, by decide, runOf (by decide +kernel), matchT (by decide +kernel), by decide, runOf (by decide +kernel)⟩
    have hp : ParenAt (sourceOf "{#snippet a<a>}") true 11 14 :=
      .typed (k := 13) rfl (by decide +kernel) (.otherAngle (c := 97) (by decide +kernel) (by simp) (by simp)
        (.lastAngle (by decide +kernel) (by decide +kernel))) (runOf (by decide +kernel))
    rcases (command_snippet_parameters (t := 0) h (root _) (snippetTag (by decide +kernel) (by decide +kernel)) hn
      hp).1 (by decide +kernel) with ⟨-, h, -⟩ | ⟨h, -⟩
    · cases h
    · exact h

/-- snippet.syntax.parameters-invalid: `{#snippet a(1)}` -/
example : codeOf "{#snippet a(1)}" = .ok (some "js_parse_error") :=
  ok_of (by decide +kernel) fun _ h => by
    have hn : NameRead (sourceOf "{#snippet a(1)}") (exT "{#snippet a(1)}") 1 11 :=
      ⟨10, 11, by decide, runOf (by decide +kernel), matchT (by decide +kernel), by decide, runOf (by decide +kernel)⟩
    exact (command_snippet_parameters (t := 0) h (root _) (snippetTag (by decide +kernel) (by decide +kernel)) hn
      (.plain (.inl (by decide +kernel)) (not_wsAt (by decide +kernel)))).2 13 (by decide +kernel)
      (.other (c := 49) (by decide +kernel) (by decide) (by decide) (by decide) .nil) (by decide +kernel) (by decide +kernel)

/-- snippet.syntax.parameters-invalid, without a closing `)`: `{#snippet a(1}` -/
example : codeOf "{#snippet a(1}" = .ok (some "expected_token") :=
  ok_of (by decide +kernel) fun _ h => by
    have hn : NameRead (sourceOf "{#snippet a(1}") (exT "{#snippet a(1}") 1 11 :=
      ⟨10, 11, by decide, runOf (by decide +kernel), matchT (by decide +kernel), by decide, runOf (by decide +kernel)⟩
    have hb : ¬ ∃ e, Balanced (sourceOf "{#snippet a(1}") 12 e ∧ (sourceOf "{#snippet a(1}")[e]? = some 41 := by
      rintro ⟨e, -, he⟩
      have h1 := (Array.getElem?_eq_some_iff.mp he).1
      have h2 : ∀ e < (sourceOf "{#snippet a(1}").size, (sourceOf "{#snippet a(1}")[e]? ≠ some 41 := by decide +kernel
      exact h2 e h1 he
    rcases command_snippet_unclosed (t := 0) h (root _) (snippetTag (by decide +kernel) (by decide +kernel)) hn
      (.plain (.inl (by decide +kernel)) (not_wsAt (by decide +kernel))) (by decide +kernel) hb (by decide +kernel)
      with ⟨-, h, -⟩ | ⟨h, -⟩
    · cases h
    · exact h

/-- snippet.syntax.parameters-required, with [TS] false, where a second match with [TS] true is tried:
    `{#snippet a}`. The hypothesis on the second match (`AlsoBad`) holds. -/
example : (tagError (sourceOf "{#snippet a}") false (exP (sourceOf "{#snippet a}")) (exP (sourceOf "{#snippet a}"))
    (exE (sourceOf "{#snippet a}")) (exE (sourceOf "{#snippet a}"))).toOption.map (·.map (·.code)) = some (some "expected_token") := by
  cases ho : tagError (sourceOf "{#snippet a}") false (exP (sourceOf "{#snippet a}")) (exP (sourceOf "{#snippet a}"))
      (exE (sourceOf "{#snippet a}")) (exE (sourceOf "{#snippet a}")) with
  | error e =>
    have hc : consistent (sourceOf "{#snippet a}") (tagExt (sourceOf "{#snippet a}") false (exP (sourceOf "{#snippet a}"))
      (exE (sourceOf "{#snippet a}"))) (exP (sourceOf "{#snippet a}")) = true := by decide +kernel
    unfold tagError at ho
    rw [hc] at ho
    simp only [ite_true] at ho
    cases ho
  | ok o =>
    have hr : ∀ Y, interpOk Y (sourceOf "{#snippet a}") = true → NameRead (sourceOf "{#snippet a}") Y 1 11 := fun Y hY =>
      ⟨10, 11, by decide, runOf (by decide +kernel), interpOk_match hY, by decide, runOf (by decide +kernel)⟩
    have h40 : (sourceOf "{#snippet a}")[11]? ≠ some 40 := by decide +kernel
    have h60 : (sourceOf "{#snippet a}")[11]? ≠ some 60 := by decide +kernel
    exact congrArg some (command_snippet_exact (t := 0) (u := 1) (v := 11) (w := 11) (κ := .root) ho
      ⟨.root, [], 0, .root, rfl⟩ (snippetTag (by decide +kernel) (by decide +kernel)) (hr _ (by decide +kernel))
      (.plain (.inr rfl) (not_wsAt (by decide +kernel))) (.inl h40) fun _ =>
        ⟨⟨(exP (sourceOf "{#snippet a}")).declOracle, .root, root _⟩, hr _ (by decide +kernel),
          11, .plain (.inl h60) (not_wsAt (by decide +kernel)), .inl h40⟩)

/-- Type parameters that are not closed: `{#snippet a<a}` -/
example : codeOf "{#snippet a<a}" = .ok (some "unexpected_eof") :=
  ok_of (by decide +kernel) fun _ h => by
    have hn : NameRead (sourceOf "{#snippet a<a}") (exT "{#snippet a<a}") 1 11 :=
      ⟨10, 11, by decide, runOf (by decide +kernel), matchT (by decide +kernel), by decide, runOf (by decide +kernel)⟩
    exact command_snippet_type_parameters (t := 0) (b := .unclosed) h (root _) (snippetTag (by decide +kernel) (by decide +kernel))
      hn (by decide +kernel) (.otherAngle (c := 97) (by decide +kernel) (by simp) (by simp)
        (.otherAngle (c := 125) (by decide +kernel) (by simp) (by simp) (.unclosed (by decide +kernel) rfl))) (by simp)

/-- decl.invalid-type, a word of step 1: `{enum}` -/
example : codeOf "{enum}" = .ok (some "declaration_tag_invalid_type") :=
  ok_of (by decide +kernel) fun _ h => command_invalid_type (t := 0) (u := 1) h (root _) (by decide +kernel) (runOf (by decide +kernel))
    (.inl (.inr (.inr ⟨(Pkg10TemplateTags01.hasAt_iff _ _ _).mp (by decide +kernel), by decide +kernel⟩)))

/-- decl.invalid-type, a labeled statement: `{ type:a}` -/
example : codeOf "{ type:a}" = .ok (some "declaration_tag_invalid_type") :=
  ok_of (by decide +kernel) fun _ h => command_invalid_type (t := 0) (u := 2) h (root _) (by decide +kernel) (runOf (by decide +kernel))
    (.inr ⟨.inr (.inr ⟨(Pkg10TemplateTags01.hasAt_iff _ _ _).mp (by decide +kernel), by decide +kernel⟩), by decide +kernel⟩)

/-! ### Inside an open block -/

/-- After `{#key a}`, the key block is open (`Open`, sec-blocks-syntax-errors). -/
theorem openKey (s : String) (h : (src s)[0]? = some 123 ∧ skipWsFrom (src s) (src s).size 1 = 1 ∧ (src s)[1]? = some 35 ∧
      litAt (src s) false kKey 1 = true ∧ 1 + kKey.length < 6 ∧ skipWsFrom (src s) (src s).size (1 + kKey.length) = 6 ∧
      exX (src s) .expression 6 = some (6 + 1) ∧ skipWsFrom (src s) (src s).size (6 + 1) = 6 + 1 ∧
      (src s)[6 + 1]? = some 125 ∧ 8 = 6 + 2) : Open (src s) (exX (src s)) exD 8 .keyBlock :=
  (openedAt 6 .key h).kind

/-- render.special.unknown-tag, in a key block: `{#key a}{@a}` -/
example : (syntaxErrorBlk (src "{#key a}{@a}") (exX (src "{#key a}{@a}")) none exD).map (·.code) = some "expected_tag" :=
  unknown_tag (t := 8) (u := 9) (exA _) (openKey _ (by decide +kernel)) (tagOf (by decide +kernel) (by decide +kernel) (by decide +kernel))
    (by decide +kernel)

/-- render.special.name-whitespace, in a key block: `{#key a}{@html}` -/
example : (syntaxErrorBlk (src "{#key a}{@html}") (exX (src "{#key a}{@html}")) none exD).map (·.code) =
    some "expected_whitespace" :=
  name_whitespace (t := 8) (u := 9) (exA _) (openKey _ (by decide +kernel)) (tagOf (by decide +kernel) (by decide +kernel) (by decide +kernel))
    .html (by decide +kernel) (not_wsAt (by decide +kernel))

/-- snippet.syntax.whitespace, in a key block: `{#key a}{#snippeta()}` -/
example : (syntaxErrorBlk (src "{#key a}{#snippeta()}") (exX (src "{#key a}{#snippeta()}")) none exD).map (·.code) =
    some "expected_whitespace" :=
  snippet_whitespace (t := 8) (u := 9) (exA _) (openKey _ (by decide +kernel)) ⟨tagOf (by decide +kernel) (by decide +kernel) (by decide +kernel),
    by decide +kernel⟩ (not_wsAt (by decide +kernel))

end SvelteSyntax.Pkg10TemplateTags02.Examples
