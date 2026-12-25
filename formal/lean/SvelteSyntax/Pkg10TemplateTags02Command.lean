/-
  Annex D.4 (SvelteSyntax), work package 10-template-tags-02: the command `svelte-model tag-errors`, the
  syntax error of a source text (`Pkg09ControlFlow01.syntaxErrorBlk`), with the input of `template-tags`:
  `@LexicalDeclaration` and `@SnippetParameters` are computed by the algorithms of
  sec-externallexicaldeclaration and sec-externalsnippetparameters from the results of the ECMAScript
  parser (`Pkg10TemplateTags01.tagExt`). The theorems of this file are the requirements of the package
  stated on `tagError`, the function that the command runs: the hypotheses of the other modules on the
  external nonterminals hold for it (`tag_answers`, `tag_unicode`, `consistent_sound`).
  The generator tools/lean-packages/10-template-tags-02.js runs the command.
-/
import SvelteSyntax.Pkg10TemplateTags02Snippet
import SvelteSyntax.Pkg10TemplateTags01Command

namespace SvelteSyntax.Pkg10TemplateTags02

open SvelteCore SvelteSyntax SvelteSyntax.Generated SvelteSyntax.Errors SvelteSyntax.Full
  SvelteSyntax.Pkg00Front01 SvelteSyntax.Pkg09ControlFlow01 Lean
open SvelteSyntax.Pkg10TemplateTags01 (WordAt Parser ParametersBy DeclarationsBy tagExt tagExt_spec TagItem
  TagInput Balanced)

/-! ## What the command computes -/

/-- The code points of the source text after preprocessing (sec-preprocesscomponentsource). -/
def sourceOf (source : String) : Array Nat := (preprocess (stringToCps source)).source.toArray

/-- Whether the results of the parser are those of an ECMAScript parser at the words of
    sec-externallexicaldeclaration (`Consistent`), at every position of the source text
    (sec-external-nonterminals-ecmascript-parser). -/
def consistent (S : Array Nat) (X : Ext) (P : Parser) : Bool :=
  (List.range S.size).all fun i =>
    (!Int.declStepOneInt S X i || X .expression i == none) &&
      (!Int.declWordInt S X i || match X .expression i with
        | some e => cpAt S (skipWsFrom S S.size e) != 125 || P.statement i != .other
        | none => true)

/-- **What `tag-errors` computes** (sec-grammar-notation-syntax-errors): the syntax error of the source text
    `S`, if any, from the results `P` of the parser and the answers `X` of the other external
    nonterminals for [TS], and, when [TS] is false, `PT` and `XT` for [TS] true; an error message when
    `P` and `X` are not those of an ECMAScript parser (`consistent`). -/
def tagError (S : Array Nat) (ts : Bool) (P PT : Parser) (X XT : Ext) : Except String (Option SyntaxError) :=
  if consistent S (tagExt S ts P X) P then
    .ok (syntaxErrorBlk S (tagExt S ts P X) (if ts then none else some (tagExt S true PT XT)) P.declOracle)
  else .error "the results of the parser are not consistent"

/-- The output of `tag-errors` for one item (sec-grammar-notation-syntax-errors). -/
def runTagError (it : TagItem) : Except String Json := do
  let S := sourceOf it.source
  if let some msg := it.externals.findSome? (entryError S) then throw msg
  match ← tagError S it.ts it.parser.parser it.parserTs.parser (tableExt S it.externals)
      (tableExt S (it.externalsTs.getD it.externals)) with
  | none => return Json.mkObj [("ok", true)]
  | some e => return Json.mkObj [("ok", false), ("error", toJson e)]

/-- `svelte-model tag-errors` (sec-annex-d-core-executable). -/
def tagErrorsCommand : SvelteCore.Command where
  name := "tag-errors"
  summary := "the syntax error of a source text, as ast-blocks, with the input of template-tags (chapter 10, Annex D.4); output [{ok, error?}]"
  run j := do
    let inp : TagInput ← fromJson? j
    return Json.arr (← inp.items.toArray.mapM runTagError)

/-! ## The hypotheses of the theorems hold for the command -/

section
variable {S : Array Nat} {X XT : Ext} {ts : Bool} {P PT : Parser}

/-- The recognizer of the command respects the conventions of the external nonterminals and
    sec-externallexicaldeclaration step 2 (`Answers`). -/
theorem tag_answers (S : Array Nat) (ts : Bool) (P : Parser) (X : Ext) : Answers S (tagExt S ts P X) := by
  obtain ⟨h1, h2, -, -⟩ := tagExt_spec S ts P X
  refine ⟨h1, fun i j h => ?_⟩
  rw [h2, Pkg10TemplateTags01.externalLexicalDeclaration_iff] at h
  exact (Pkg10TemplateTags01.declWord_iff _ _ _).mpr h.1

/-- Every element of the source text of the command is a code point (sec-source-text-encoding). -/
theorem source_valid (source : String) : ∀ (i c : Nat), (sourceOf source)[i]? = some c → c < 0x110000 := by
  have h1 : ∀ c ∈ stringToCps source, c < 0x110000 := by
    intro c hc
    obtain ⟨d, -, rfl⟩ := List.mem_map.mp hc
    have := d.valid
    simp only [UInt32.isValidChar, Nat.isValidChar] at this
    have h2 : d.toNat = d.val.toNat := rfl
    omega
  intro i c hc
  have hm : c ∈ (preprocess (stringToCps source)).source := by
    unfold sourceOf at hc
    rw [List.getElem?_toArray] at hc
    exact List.mem_of_getElem? hc
  have h2 : (preprocess (stringToCps source)).source = trimEndWs (preprocess (stringToCps source)).text := rfl
  rw [h2] at hm
  have h3 : c ∈ (preprocess (stringToCps source)).text := by
    unfold trimEndWs at hm
    exact List.mem_reverse.mp ((List.dropWhile_sublist _).subset (List.mem_reverse.mp hm))
  rw [preprocess_text] at h3
  split at h3
  · exact h1 c (List.mem_of_mem_tail h3)
  · exact h1 c h3

/-- The recognizer of the command answers the Unicode properties of one code point, and those of an ASCII
    code point by its value (`Unicode`, sec-external-unicode). -/
theorem tag_unicode (hS : ∀ (i c : Nat), S[i]? = some c → c < 0x110000) (ts : Bool) (P : Parser) (X : Ext) :
    Unicode S (tagExt S ts P X) := by
  obtain ⟨h1, -, -, h4⟩ := tagExt_spec S ts P X
  refine ⟨fun q e h => ?_, fun q c hc hlt => ?_, fun q c hc hlt => ?_⟩
  · have he : e = q + 1 := h.elim (fun h => ((h4 q e).1 h).1) (fun h => ((h4 q e).2 h).1)
    have hs : e ≤ S.size := by rcases h with h | h <;> exact (h1 _ _ _ h).2.1
    exact ⟨he, S[q], by simp [show q < S.size by omega], hS q _ (by simp [show q < S.size by omega])⟩
  · simp only [tagExt, cpAt_some hc, hlt, ite_true]
    cases isAsciiLetter c <;> simp
  · simp only [tagExt, cpAt_some hc, hlt, ite_true]
    cases hl : isAsciiLetter c <;> simp
    omega

/-- The check of the command gives `Consistent` (sec-external-nonterminals-ecmascript-parser). -/
theorem consistent_sound (h : consistent S X P = true) : Consistent S X P := by
  have key : ∀ i w, WordAt S X i w → w ≠ "" → i < S.size := by
    intro i w hw hne
    have h0 : 0 < (Pkg10TemplateTags01.cps w).length := by
      unfold Pkg10TemplateTags01.cps
      rw [List.length_map, String.length_toList]
      exact Nat.pos_of_ne_zero fun h => hne (by simpa using h)
    have := hw.1 0 h0
    exact (Array.getElem?_eq_some_iff.mp this).1
  unfold consistent at h
  rw [List.all_eq_true] at h
  constructor
  · intro i w hw hat
    have h1 := h i (List.mem_range.mpr (key i w hat (by rcases hw with rfl | rfl | rfl <;> decide)))
    have h2 : Int.declStepOneInt S X i = true :=
      declStepOne_iff.mpr (by rcases hw with rfl | rfl | rfl <;> simp [hat])
    simp only [h2, Bool.not_true, Bool.false_or, Bool.and_eq_true, beq_iff_eq] at h1
    exact h1.1
  · intro i e v w hw hat he hv h125 ho
    have h1 := h i (List.mem_range.mpr (key i w hat (by rcases hw with rfl | rfl | rfl <;> decide)))
    have h2 : Int.declWordInt S X i = true :=
      (Pkg10TemplateTags01.declWord_iff S X i).mpr (by rcases hw with rfl | rfl | rfl <;> simp [hat])
    simp only [h2, he, skipWs_eq hv, cpAt_some h125, ho, Bool.not_true, Bool.false_or, Bool.and_eq_true] at h1
    exact absurd h1.2 (by decide)

/-- The answers for the second match respect the conventions of the external nonterminals. -/
theorem retry_sound : ∀ Y, (if ts then none else some (tagExt S true PT XT)) = some Y →
    ExtSound External.mayBeEmpty S Y := by
  intro Y h
  split at h
  · cases h
  · cases h; exact (tagExt_spec S true PT XT).1

theorem retry_ts : (if ts then none else some (tagExt S true PT XT) : Option Ext).isNone = ts := by
  cases ts <;> rfl

end

/-! ## The requirements, on the command -/

section
variable {s : String} {ts : Bool} {P PT : Parser} {X XT : Ext} {t u v w q e k : Nat} {κ : Kind}
  {o : Option SyntaxError}

local notation "𝒮" => sourceOf s
local notation "𝒳" => tagExt (sourceOf s) ts P X

/-- What `tag-errors` writes is `syntaxErrorBlk` for consistent results of the parser. -/
theorem tagError_ok {S : Array Nat} (h : tagError S ts P PT X XT = .ok o) :
    consistent S (tagExt S ts P X) P = true ∧
      o = syntaxErrorBlk S (tagExt S ts P X) (if ts then none else some (tagExt S true PT XT)) P.declOracle := by
  unfold tagError at h
  split at h
  · exact ⟨‹_›, (Except.ok.inj h).symm⟩
  · cases h

/-- **render.special.unknown-tag** and **render.special.name-whitespace** in the command, for every source text
    and all results of the parsers. -/
theorem command_special (h : tagError 𝒮 ts P PT X XT = .ok o) (ho : Open 𝒮 𝒳 P.declOracle t κ)
    (ht : Tag 𝒮 t u 64) :
    (["html", "render", "const", "debug"].any (hasAt 𝒮 (u + 1)) = false → o.map (·.code) = some "expected_tag") ∧
    ∀ k w, Spaced k w → hasAt 𝒮 (u + 1) w = true → ¬ WsAt 𝒮 (u + 1 + w.length) →
      o.map (·.code) = some "expected_whitespace" := by
  obtain ⟨-, hr⟩ := tagError_ok h
  rw [hr]
  clear hr h
  have hA := tag_answers 𝒮 ts P X
  exact ⟨fun hn => unknown_tag hA ho ht hn, fun k w h1 h2 h3 => name_whitespace hA ho ht h1 h2 h3⟩

/-- **snippet.syntax.whitespace** and **snippet.syntax.name** in the command, for every source text and all
    results of the parsers. -/
theorem command_snippet_name (h : tagError 𝒮 ts P PT X XT = .ok o) (ho : Open 𝒮 𝒳 P.declOracle t κ)
    (ht : SnippetTag 𝒮 t u) :
    (¬ WsAt 𝒮 (u + 8) → o.map (·.code) = some "expected_whitespace") ∧
    ∀ q, u + 8 < q → WsRun 𝒮 (u + 8) q →
      (isIdentifierStartAt 𝒮 𝒳 q = false → o.map (·.code) = some "expected_identifier") ∧
      ∀ w ∈ Pkg00Front02.reservedWords, WordAt 𝒮 𝒳 q w → o.map (·.code) = some "unexpected_reserved_word" := by
  obtain ⟨-, hr⟩ := tagError_ok h
  rw [hr]
  clear hr h
  have hA := tag_answers 𝒮 ts P X
  exact ⟨fun hs => snippet_whitespace hA ho ht hs,
    fun q h1 h2 => snippet_name hA (tag_unicode (source_valid s) ts P X) ho ht h1 h2⟩

/-- **snippet.syntax.parameters-required** and **snippet.syntax.parameters-invalid** in the command, for every
    source text and all results of the parsers: no `(` where the parameter list is expected, and a
    parameter list up to its `)` that the parser does not accept. -/
theorem command_snippet_parameters (h : tagError 𝒮 ts P PT X XT = .ok o) (ho : Open 𝒮 𝒳 P.declOracle t κ)
    (ht : SnippetTag 𝒮 t u) (hn : NameRead 𝒮 𝒳 u v) (hw : ParenAt 𝒮 ts v w) :
    ((𝒮)[w]? ≠ some 40 →
      o.map (·.code) = some "js_parse_error" ∧ ts = false ∧
          Pkg10TemplateTags01.TypeScriptText 𝒮 𝒳 (tagExt 𝒮 true PT XT) ∨
        o.map (·.code) = some "expected_token" ∧
          ¬ (ts = false ∧ Pkg10TemplateTags01.TypeScriptText 𝒮 𝒳 (tagExt 𝒮 true PT XT))) ∧
    ∀ e, (𝒮)[w]? = some 40 → Balanced 𝒮 (w + 1) e → (𝒮)[e]? = some 41 → P.parameters (w + 1) = none →
      o.map (·.code) = some "js_parse_error" := by
  obtain ⟨-, hr⟩ := tagError_ok h
  rw [hr]
  clear hr h
  have hA := tag_answers 𝒮 ts P X
  have hP : ParametersBy 𝒮 (if ts then none else some (tagExt 𝒮 true PT XT) : Option Ext).isNone 𝒳 P := by
    rw [retry_ts]; exact (tagExt_spec 𝒮 ts P X).2.2.1
  have hw' : ParenAt 𝒮 (if ts then none else some (tagExt 𝒮 true PT XT) : Option Ext).isNone v w := by
    rw [retry_ts]; exact hw
  constructor
  · intro h40
    rcases snippet_parameters_required (P := P) hA retry_sound hP ho ht hn hw' h40 with ⟨h1, XT', h2, h3⟩ | ⟨h1, h2⟩
    · refine .inl ⟨h1, ?_⟩
      cases ts with
      | true => cases h2
      | false => cases h2; exact ⟨rfl, h3⟩
    · refine .inr ⟨h1, ?_⟩
      rintro ⟨rfl, h3⟩
      exact h2 ⟨_, rfl, h3⟩
  · intro e h40 hb he hbad
    exact snippet_parameters_invalid hA retry_sound hP ho ht hn hw' h40 hb he hbad

/-- **snippet.syntax.parameters-invalid** in the command, when the closing `)` is not found
    (sec-externalsnippetparameters steps 5 and 6). -/
theorem command_snippet_unclosed (h : tagError 𝒮 ts P PT X XT = .ok o) (ho : Open 𝒮 𝒳 P.declOracle t κ)
    (ht : SnippetTag 𝒮 t u) (hn : NameRead 𝒮 𝒳 u v) (hw : ParenAt 𝒮 ts v w) (h40 : (𝒮)[w]? = some 40)
    (hb : ¬ ∃ e, Balanced 𝒮 (w + 1) e ∧ (𝒮)[e]? = some 41) (hbad : P.parameters (w + 1) = none) :
    o.map (·.code) = some "js_parse_error" ∧ ts = false ∧
        Pkg10TemplateTags01.TypeScriptText 𝒮 𝒳 (tagExt 𝒮 true PT XT) ∨
      o.map (·.code) = some "expected_token" ∧
        ¬ (ts = false ∧ Pkg10TemplateTags01.TypeScriptText 𝒮 𝒳 (tagExt 𝒮 true PT XT)) := by
  obtain ⟨-, hr⟩ := tagError_ok h
  rw [hr]
  clear hr h
  have hA := tag_answers 𝒮 ts P X
  have hP : ParametersBy 𝒮 (if ts then none else some (tagExt 𝒮 true PT XT) : Option Ext).isNone 𝒳 P := by
    rw [retry_ts]; exact (tagExt_spec 𝒮 ts P X).2.2.1
  have hw' : ParenAt 𝒮 (if ts then none else some (tagExt 𝒮 true PT XT) : Option Ext).isNone v w := by
    rw [retry_ts]; exact hw
  rcases snippet_parameters_unclosed (P := P) hA retry_sound hP ho ht hn hw' h40 hb hbad with ⟨h1, XT', h2, h3⟩ | ⟨h1, h2⟩
  · refine .inl ⟨h1, ?_⟩
    cases ts with
    | true => cases h2
    | false => cases h2; exact ⟨rfl, h3⟩
  · refine .inr ⟨h1, ?_⟩
    rintro ⟨rfl, h3⟩
    exact h2 ⟨_, rfl, h3⟩

/-- For the command with [TS] false, `AlsoBad` is a condition on the answers for [TS] true alone. -/
theorem alsoBad_command {S : Array Nat} (h : ts = false → (∃ D' κ', Open S (tagExt S true PT XT) D' t κ') ∧
    NameRead S (tagExt S true PT XT) u v ∧ NoSignature S PT v) :
    AlsoBad S (if ts then none else some (tagExt S true PT XT)) PT t u v := by
  intro Y hY
  cases ts with
  | true => cases hY
  | false =>
    cases hY
    obtain ⟨h1, h2, h3⟩ := h rfl
    exact ⟨tag_answers S true PT XT, (tagExt_spec S true PT XT).2.2.1, h1, h2, h3⟩

/-- **snippet.syntax.parameters-required** and the unclosed list of **snippet.syntax.parameters-invalid** in the
    command, without exception: when, for [TS] false, the signature is not one with [TS] true either, the
    code is `expected_token`. -/
theorem command_snippet_exact (h : tagError 𝒮 ts P PT X XT = .ok o) (ho : Open 𝒮 𝒳 P.declOracle t κ)
    (ht : SnippetTag 𝒮 t u) (hn : NameRead 𝒮 𝒳 u v) (hw : ParenAt 𝒮 ts v w)
    (hs : (𝒮)[w]? ≠ some 40 ∨ (𝒮)[w]? = some 40 ∧ (¬ ∃ e, Balanced 𝒮 (w + 1) e ∧ (𝒮)[e]? = some 41) ∧
      P.parameters (w + 1) = none)
    (hT : ts = false → (∃ D' κ', Open 𝒮 (tagExt 𝒮 true PT XT) D' t κ') ∧
      NameRead 𝒮 (tagExt 𝒮 true PT XT) u v ∧ NoSignature 𝒮 PT v) :
    o.map (·.code) = some "expected_token" := by
  obtain ⟨-, hr⟩ := tagError_ok h
  rw [hr]
  clear hr h
  have hA := tag_answers 𝒮 ts P X
  have hP : ParametersBy 𝒮 (if ts then none else some (tagExt 𝒮 true PT XT) : Option Ext).isNone 𝒳 P := by
    rw [retry_ts]; exact (tagExt_spec 𝒮 ts P X).2.2.1
  have hw' : ParenAt 𝒮 (if ts then none else some (tagExt 𝒮 true PT XT) : Option Ext).isNone v w := by
    rw [retry_ts]; exact hw
  rcases hs with h40 | ⟨h40, hb, hbad⟩
  · exact snippet_parameters_required_exact hA retry_sound hP ho ht hn hw' h40 (alsoBad_command hT)
  · exact snippet_parameters_unclosed_exact hA retry_sound hP ho ht hn hw' h40 hb hbad (alsoBad_command hT)

/-- Type parameters that are not closed, in the command with [TS] true (sec-externalsnippetparameters step 2,
    block.eof-in-tag). -/
theorem command_snippet_type_parameters {b : BracketEnd} (h : tagError 𝒮 true P PT X XT = .ok o)
    (ho : Open 𝒮 (tagExt 𝒮 true P X) P.declOracle t κ) (ht : SnippetTag 𝒮 t u)
    (hn : NameRead 𝒮 (tagExt 𝒮 true P X) u v) (h60 : (𝒮)[v]? = some 60) (hb : Brackets 𝒮 (v + 1) [.angle] b)
    (hc : ∀ k, b ≠ .closed k) : o.map (·.code) = some b.code := by
  obtain ⟨-, hr⟩ := tagError_ok h
  rw [hr]
  clear hr h
  exact snippet_type_parameters_unclosed (tag_answers 𝒮 true P X) (tagExt_spec 𝒮 true P X).2.2.1 ho ht hn h60 hb hc

/-- **decl.invalid-type** in the command, for every source text and all consistent results of the parsers. -/
theorem command_invalid_type (h : tagError 𝒮 ts P PT X XT = .ok o) (ho : Open 𝒮 𝒳 P.declOracle t κ)
    (hb : (𝒮)[t]? = some 123) (hw : WsRun 𝒮 (t + 1) u) (hd : OtherDeclaration 𝒮 𝒳 P u) :
    o.map (·.code) = some "declaration_tag_invalid_type" := by
  obtain ⟨hc, hr⟩ := tagError_ok h
  rw [hr]
  clear hr h
  exact invalid_type (tag_answers 𝒮 ts P X) (tagExt_spec 𝒮 ts P X).2.1 (consistent_sound hc) ho hb hw hd

end

end SvelteSyntax.Pkg10TemplateTags02
