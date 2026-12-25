/-
  Annex D.4 (SvelteSyntax), work package 00-front-04: the command `svelte-model syntax-note`, the code
  of the syntax error of a source text (`noteCode`). The input is that of `tag-errors`, with the
  TypeScript syntax in what each external nonterminal matches with [TS] true (`TsNodes`).

  The theorems of the package have hypotheses on the external nonterminals and on the parser. They hold for
  the recognizer of the command (`note_setting`), and `command_code` carries every theorem about `firstCode`
  over to what the command writes. The generator tools/lean-packages/00-front-04.js runs the command.
-/
import SvelteSyntax.Pkg00Front04Places
import SvelteSyntax.Pkg00Front04Default

namespace SvelteSyntax.Pkg00Front04

open SvelteCore SvelteSyntax SvelteSyntax.Generated SvelteSyntax.Errors SvelteSyntax.Full
  SvelteSyntax.Pkg00Front01 SvelteSyntax.Pkg09ControlFlow01 Lean
open SvelteSyntax.Pkg10TemplateTags01 (Parser ParametersBy DeclarationsBy tagExt tagExt_spec TagItem)
open SvelteSyntax.Pkg10TemplateTags02 (sourceOf source_valid tag_answers tag_unicode)

/-- Whether the text that an external nonterminal matches up to `e` ends as `ExpressionEnd` says, where the
    source text goes on after the white space (sec-external-nonterminals-ecmascript-parser). -/
def endsWell (S : Array Nat) : Option Nat → Bool
  | none => true
  | some e =>
    let v := skipWsFrom S S.size e
    decide (S.size ≤ v) || ((tagAt S v).all fun q => cpAt S q.2 != 58) && cpAt S (v - 1) != 60

/-- Whether the answers of the parser are those of an ECMAScript parser as far as the theorems need it, at every
    position (sec-external-nonterminals-ecmascript-parser): `Reads`, `PatternBegins` and `EndsWell`. -/
def regular (S : Array Nat) (X : Ext) (P : Parser) : Bool :=
  (List.range S.size).all fun i =>
    (!Int.declWordInt S X i || match X .expression i, P.statement i with
        | some e, .fails _ => cpAt S (skipWsFrom S S.size e) != 125
        | _, _ => true) &&
      (X .pattern i == none || isIdentifierStartAt S X i || cpAt S i == 123 || cpAt S i == 91) &&
      endsWell S (X .expression i) && endsWell S (X .pattern i) && endsWell S (X .lexicalDeclaration i)

/-- Whether the clauses of chapter 02 (`Pkg02Markup01.rules`) give no code, or the code `c` of `firstCode`, for the farthest
    failures (sec-grammar-notation-syntax-errors). Where they give another code, as at `<p { ..a}`
    (attr.syntax.shorthand-invalid), the source text is one for `syntax-code`. -/
def agrees (S : Array Nat) (X : Ext) (D : DeclOracle) (c : Option String) : Bool :=
  let fl := (runL S X (fuel S.size)).2
  c.isNone || (Int.declCodeInt S X D fl.decls).isSome ||
    match Pkg02Markup01.markupCode S X fl.pos fl.fails with
    | some c' => c == some c'
    | none => true

/-- **What `syntax-note` computes** (sec-grammar-notation-syntax-errors): the code of the syntax error of the source
    text `S`, if any, from the results `P` of the parser and the answers `X` of the other external
    nonterminals for [TS], and, when [TS] is false, `PT`, `XT` and the TypeScript syntax `T` of the match with
    [TS] true; an error message when the answers are not those of an ECMAScript parser (`regular`), or
    when a clause of chapter 02 gives another code (`agrees`). -/
def note (S : Array Nat) (ts : Bool) (P PT : Parser) (X XT : Ext) (T : TsNodes) : Except String (Option String) :=
  if regular S (tagExt S ts P X) P = false then .error "the results of the parser are not regular"
  else if agrees S (tagExt S ts P X) P.declOracle (firstCode S (tagExt S ts P X) ts P.declOracle) then
    .ok (noteCode S (tagExt S ts P X) (if ts then none else some (tagExt S true PT XT)) T P.declOracle)
  else .error "a clause of chapter 02 gives the code: use syntax-code"

/-- The TypeScript syntax in one match of an external nonterminal (sec-grammar-notation-ts-retry). -/
structure TypedEntry where
  ext : External
  start : Nat
  «end» : Nat
  nodes : List (Nat × Nat)
deriving FromJson

/-- One input of `syntax-note`: that of `tag-errors`, and the TypeScript syntax of the matches with [TS]
    true. -/
structure NoteItem where
  item : TagItem
  typed : List TypedEntry
deriving FromJson

/-- The input of `syntax-note`. -/
structure NoteInput where
  items : List NoteItem
deriving FromJson

/-- The TypeScript syntax that the entries give (sec-grammar-notation-ts-retry). -/
def nodesOf (l : List TypedEntry) : TsNodes := fun x a b =>
  (l.filter fun e => e.ext == x && e.start == a && e.end == b).flatMap (·.nodes)

/-- The output of `syntax-note` for one item (sec-grammar-notation-syntax-errors). -/
def runNote (n : NoteItem) : Except String Json := do
  let it := n.item
  let S := sourceOf it.source
  if let some msg := it.externals.findSome? (entryError S) then throw msg
  let X := tableExt S it.externals
  let P := it.parser.parser
  match ← note S it.ts P it.parserTs.parser X (tableExt S (it.externalsTs.getD it.externals)) (nodesOf n.typed) with
  | none => return Json.mkObj [("ok", true)]
  | some c => return Json.mkObj [("ok", false), ("code", toJson c),
      ("first", toJson (firstCode S (tagExt S it.ts P X) it.ts P.declOracle))]

/-- `svelte-model syntax-note` (sec-annex-d-core-executable). -/
def syntaxNoteCommand : SvelteCore.Command where
  name := "syntax-note"
  summary := "the code of the syntax error of a source text, with the second match with TypeScript syntax (sec-grammar-notation-syntax-errors, Annex D.4); input {items: [{item, typed: [{ext, start, end, nodes: [[start, end]]}]}]}, item as in tag-errors; output [{ok, code?, first?}], first is the code before the second match"
  run j := do
    let inp : NoteInput ← fromJson? j
    return Json.arr (← inp.items.toArray.mapM runNote)

variable {S : Array Nat} {X XT : Ext} {ts : Bool} {P PT : Parser} {T : TsNodes} {o : Option String} {c : String}

/-- **Where the source text goes on after an expression, a pattern or a declaration, the text ends as `ExpressionEnd`
    says**: the condition of the theorems for tags (`absent_literal`). -/
def EndsWell (S : Array Nat) (X : Ext) : Prop :=
  ∀ y i e v, y = .expression ∨ y = .pattern ∨ y = .lexicalDeclaration → X y i = some e → WsRun S e v → v < S.size →
    ExpressionEnd S v

theorem endsWell_sound {e v : Nat} (h : endsWell S (some e) = true) (hv : WsRun S e v) (hlt : v < S.size) : ExpressionEnd S v := by
  unfold endsWell at h
  simp only [skipWs_eq hv, Bool.or_eq_true, decide_eq_true_eq, Bool.and_eq_true, bne_iff_ne] at h
  obtain ⟨h1, h2⟩ := h.resolve_left (by omega)
  refine ⟨fun t u ht => ?_, h2⟩
  rw [ht] at h1
  simpa using h1

/-- The check of the command gives `Reads`, `PatternBegins` and `EndsWell`. -/
theorem regular_sound (h : regular S X P = true) (hX : ExtSound External.mayBeEmpty S X) :
    Reads S X P ∧ PatternBegins S X ∧ EndsWell S X := by
  unfold regular at h
  rw [List.all_eq_true] at h
  refine ⟨?_, ?_, ?_⟩
  · intro i e v hw he hv h125 q hq
    have hlt : i < S.size := by
      have h1 := hX .expression i e he
      have h2 := h1.2.2
      simp [External.mayBeEmpty] at h2
      omega
    have h1 := h i (List.mem_range.mpr hlt)
    simp only [hw, he, hq, skipWs_eq hv, cpAt_some h125, Bool.and_eq_true] at h1
    exact absurd h1.1.1.1.1 (by decide)
  · intro i j hx
    have hlt : i < S.size := by
      have h1 := hX .pattern i j hx
      have h2 := h1.2.2
      simp [External.mayBeEmpty] at h2
      omega
    have h1 := h i (List.mem_range.mpr hlt)
    simp only [hx, Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq, reduceCtorEq, false_or] at h1
    rcases h1.1.1.1.2 with (h2 | h2) | h2
    · exact .inl (by simpa using h2)
    · exact .inr (.inl ((cpAt_iff (by omega)).mp h2))
    · exact .inr (.inr ((cpAt_iff (by omega)).mp h2))
  · intro y i e v hy hx hv hlt
    have hi : i < S.size := by
      have h1 := hX y i e hx
      have h2 := h1.2.2
      rcases hy with rfl | rfl | rfl <;> (simp [External.mayBeEmpty] at h2; omega)
    have h1 := h i (List.mem_range.mpr hi)
    simp only [Bool.and_eq_true] at h1
    refine endsWell_sound (e := e) ?_ hv hlt
    rcases hy with rfl | rfl | rfl <;> rw [← hx]
    · exact h1.1.1.2
    · exact h1.1.2
    · exact h1.2

/-- **The hypotheses of the theorems of this package on the external nonterminals and on the parser hold for the
    command**, for every source text and all results of the parsers that it accepts
    (sec-external-nonterminals). -/
theorem note_setting (source : String) (h : note (sourceOf source) ts P PT X XT T = .ok o) :
    let Y := tagExt (sourceOf source) ts P X
    Answers (sourceOf source) Y ∧ Unicode (sourceOf source) Y ∧ DeclarationsBy (sourceOf source) Y P ∧
      ParametersBy (sourceOf source) ts Y P ∧ Reads (sourceOf source) Y P ∧ PatternBegins (sourceOf source) Y ∧
      EndsWell (sourceOf source) Y := by
  have hA := tag_answers (sourceOf source) ts P X
  obtain ⟨-, h2, h3, -⟩ := tagExt_spec (sourceOf source) ts P X
  have hr : regular (sourceOf source) (tagExt (sourceOf source) ts P X) P = true := by
    unfold note at h
    split at h
    · cases h
    · simpa using ‹¬ _ = false›
  obtain ⟨h4, h5⟩ := regular_sound hr hA.sound
  exact ⟨hA, tag_unicode (source_valid source) ts P X, h2, h3, h4, h5⟩

/-- **The output of the command** (sec-grammar-notation-syntax-errors, notation.syntax-error.ts-retry), for all results
    of the parsers: it gives no code exactly to the source texts that the grammar matches; and where the
    rules determine the code `c`, it writes `js_parse_error` when [TS] is false, `c` is `expected_token` or
    `js_parse_error` and the second match reads TypeScript syntax (`Typed`), and `c` otherwise. -/
theorem command_code (h : note S ts P PT X XT T = .ok o) :
    (o = none ↔ ∃ Γ, Match grammar S (tagExt S ts P X) (.ref goal) 0 [] (some (S.size, Γ))) ∧
    ∀ c, firstCode S (tagExt S ts P X) ts P.declOracle = some c →
      ((c = "expected_token" ∨ c = "js_parse_error") ∧ ts = false ∧ Typed S (tagExt S true PT XT) T →
        o = some "js_parse_error") ∧
      (¬ ((c = "expected_token" ∨ c = "js_parse_error") ∧ ts = false ∧ Typed S (tagExt S true PT XT) T) →
        o = some c) := by
  have ho : o = noteCode S (tagExt S ts P X) (if ts then none else some (tagExt S true PT XT)) T P.declOracle := by
    unfold note at h
    split at h
    · cases h
    · split at h
      · exact (Except.ok.inj h).symm
      · cases h
  have hX := (tagExt_spec S ts P X).1
  have hT := (tagExt_spec S true PT XT).1
  rw [ho]
  cases ts with
  | true =>
    have key := noteCode_spec (XTs := none) hX (by rintro _ ⟨⟩) T P.declOracle
    refine ⟨key.1, fun c hc => ⟨fun h => (by cases h.2.1), fun _ => ?_⟩⟩
    exact (key.2 c hc).2 (by rintro ⟨-, _, ⟨⟩, -⟩)
  | false =>
    have key := noteCode_spec (XTs := some (tagExt S true PT XT)) hX (by rintro _ ⟨⟩; exact hT) T P.declOracle
    refine ⟨key.1, fun c hc => ⟨fun h => (key.2 c hc).1 ⟨h.1, _, rfl, h.2.2⟩, fun h => (key.2 c hc).2 ?_⟩⟩
    rintro ⟨h1, _, ⟨⟩, h2⟩
    exact h ⟨h1, rfl, h2⟩

end SvelteSyntax.Pkg00Front04
