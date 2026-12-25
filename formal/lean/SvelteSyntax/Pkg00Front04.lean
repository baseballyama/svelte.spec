/-
  Annex D.4 (SvelteSyntax), work package 00-front-04: the code of a syntax error
  (sec-grammar-notation-syntax-errors) and the second match with TypeScript syntax
  (notation.syntax-error.ts-retry).

  - `firstCode` is the code that the clause of the construct and the defaults of
    sec-grammar-notation-syntax-errors determine, for one value of [TS]: the farthest failures of the
    match (`runL`), read by `classifyNote`. That is `Pkg09ControlFlow01.classifyBlk` with one correction
    (`corrected`): a missing `}` of a tag is `expected_token` whatever the text before it looks like, and at the end
    of the source text in a start tag, where `classifyBlk` always gives `unexpected_eof`, the rules of chapter 02 apply
    (markup.error.unexpected-eof). Where those rules give another code before the end, as at `<p { ..a}`, the code
    is that of `Pkg02Markup01.syntaxCode`; the command says so (`agrees`).
  - `retry` is notation.syntax-error.ts-retry. What is "TypeScript syntax" in a matched text is a
    property of the tree of the ECMAScript parser, so it is an input (`TsNodes`), as the external
    nonterminals are. The model before this package guessed it from the text (`Errors.containsTs`).
  - `noteCode`, their composition, is what the command `syntax-note` writes.

  `retry_iff` is the requirement, on Match with its parse tree (`MatchT`): the code becomes
  `js_parse_error` if and only if [TS] is false, the code is one of the two, the source text is
  matched with [TS] true, and an external nonterminal of that match read TypeScript syntax that is
  not in the type parameters of a snippet block.
-/
import SvelteSyntax.Pkg10TemplateTags02Command
import SvelteSyntax.Pkg02Markup01

namespace SvelteSyntax.Pkg00Front04

open SvelteCore SvelteSyntax SvelteSyntax.Generated SvelteSyntax.Errors SvelteSyntax.Full
  SvelteSyntax.RowsFail SvelteSyntax.Pkg00Front01 SvelteSyntax.Pkg09ControlFlow01

variable {S : Array Nat} {X XT : Ext} {ts : Bool} {D : DeclOracle} {c : String} {pm : Nat}

/-! ## The code before the second match -/

/-- The codes of `classifyBlk` that say what is missing at the place that is read
    (sec-grammar-notation-syntax-errors); `corrected` keeps them. -/
def keep : List String :=
  ["expected_token", "js_parse_error", "expected_whitespace", "expected_identifier", "unexpected_reserved_word",
    "expected_pattern", "unterminated_string_constant"]

/-- The nonterminals `"{" ... "}"` outside block tags and start tags (sec-expression-tag-syntax,
    sec-special-tags, sec-declaration-tag-syntax). -/
def braceTags : List Nat := [19, 89, 90, 91, 92, 93]

/-- The `}` of such a tag, or the `=` of `{@const`, is missing (notation.syntax-error.expected-token). -/
def braceRule (y : Failure) : Option String :=
  match y.stack, y.expected with
  | (k, _) :: _, .lit [c] _ => if braceTags.contains k && (c == 125 || c == 61) then some "expected_token" else none
  | _, _ => none

/-- The code `c` of `classifyBlk`, corrected. A missing `}` is `expected_token` (`braceRule`), also where the text before
    it looks like the start of a tag, as in `{a = /{/ b}`. Where the source text ends while a construct is read, the
    rules of chapter 02 give the codes in a start tag, an attribute value and the content of a `textarea`
    (`Pkg02Markup01.markupCode`, markup.error.unexpected-eof). Before that end, `unexpected_eof` is only the code of
    a pattern (sec-externalpattern) and stays. -/
def corrected (S : Array Nat) (X : Ext) (fl : FarthestL) (c : String) : String :=
  if keep.contains c = true ∨ (fl.pos < S.size ∧ c = "unexpected_eof") then c else
    match fl.fails.findSome? (fun y => braceRule y.fail) with
    | some c' => c'
    | none => if S.size ≤ fl.pos then (Pkg02Markup01.markupCode S X fl.pos fl.fails).getD c else c

/-- **The code of a syntax error from the farthest failures** (sec-grammar-notation-syntax-errors): the code of a
    declaration that is not read (sec-externallexicaldeclaration), or that of `classifyBlk`, corrected
    (`corrected`). -/
def classifyNote (S : Array Nat) (X : Ext) (ts : Bool) (D : DeclOracle) (fl : FarthestL) : String :=
  match Int.declCodeInt S X D fl.decls with
  | some c => c
  | none => corrected S X fl (classifyBlk S X ts D fl)

/-- `corrected` changes neither a code of `keep` nor `unexpected_eof` before the end of the source text. -/
theorem classifyNote_eq {fl : FarthestL} (hc : classifyBlk S X ts D fl = c) (h : keep.contains c = true ∨ (fl.pos < S.size ∧ c = "unexpected_eof")) :
    classifyNote S X ts D fl = c := by
  unfold classifyNote
  cases hd : Int.declCodeInt S X D fl.decls with
  | some d => rw [← hc]; unfold classifyBlk; rw [hd]
  | none =>
    simp only [hc]
    unfold corrected
    rw [ite_eq_left h]

/-- The code of the syntax error of a source text for one value of [TS], before
    notation.syntax-error.ts-retry (sec-grammar-notation-syntax-errors); `none` when the grammar
    matches the source text. -/
def firstCode (S : Array Nat) (X : Ext) (ts : Bool) (D : DeclOracle) : Option String :=
  let (r, fl) := runL S X (fuel S.size)
  if acceptedL S.size r then none else some (classifyNote S X ts D fl)

/-! ## The second match -/

/-- The TypeScript syntax in what an external nonterminal matched (sec-grammar-notation-ts-retry): the
    ranges of the nodes of the TypeScript extension of the ECMAScript parser in the text that `x`
    matches from `a` to `b`, with [TS] true. -/
def TsNodes := External → Nat → Nat → List (Nat × Nat)

/-- **The text matched by an external nonterminal contains TypeScript syntax, other than the type parameters
    of a snippet block** (notation.syntax-error.ts-retry): `x` matched the text from `a` to `b`, and a
    node of the TypeScript extension is in it. In a snippet signature that begins with `<`, only the
    nodes after the `>` that closes the type parameters count (sec-externalsnippetparameters
    step 2). -/
inductive TypedText (S : Array Nat) (T : TsNodes) : External → Nat → Nat → Prop
  | node {x a b s e} : x ≠ .snippetParameters ∨ S[a]? ≠ some 60 → (s, e) ∈ T x a b → TypedText S T x a b
  | signature {a b k s e} : S[a]? = some 60 → Brackets S (a + 1) [.angle] (.closed k) →
      (s, e) ∈ T .snippetParameters a b → k < s → TypedText S T .snippetParameters a b

/-- `TypedText`, computed. -/
def typedText (S : Array Nat) (T : TsNodes) (l : External × Nat × Nat) : Bool :=
  if l.1 == .snippetParameters && S[l.2.1]? == some 60 then
    match bracketScan S (S.size + 1) (l.2.1 + 1) [.angle] with
    | .close k => (T l.1 l.2.1 l.2.2).any fun n => decide (k < n.1)
    | .fail _ => false
  else !(T l.1 l.2.1 l.2.2).isEmpty

theorem typedText_iff {T : TsNodes} {x : External} {a b : Nat} :
    typedText S T (x, a, b) = true ↔ TypedText S T x a b := by
  unfold typedText
  simp only
  by_cases h : x = .snippetParameters ∧ S[a]? = some 60
  · obtain ⟨rfl, h60⟩ := h
    have h1 : (External.snippetParameters == External.snippetParameters && S[a]? == some 60) = true := by
      rw [h60]; rfl
    simp only [h1, ite_true]
    obtain ⟨o, ho⟩ := Brackets.total S _ (a + 1) [.angle] (Nat.le_refl _) (by simp) (by simp [isBracket])
    have hs := ho.scan (S.size + 1) (by omega)
    have key : ∀ {k}, Brackets S (a + 1) [.angle] (.closed k) → o.result = .close k := by
      intro k hk; rw [← hs, hk.scan (S.size + 1) (by omega)]; rfl
    rw [hs]
    constructor
    · intro h
      cases o with
      | closed k =>
        simp only [BracketEnd.result, List.any_eq_true, decide_eq_true_eq] at h
        obtain ⟨⟨s, e⟩, h2, h3⟩ := h
        exact .signature h60 ho h2 h3
      | _ => simp [BracketEnd.result] at h
    · intro h
      cases h with
      | node h _ => exact absurd h60 (h.resolve_left (by simp))
      | signature _ hk h2 h3 =>
        rw [key hk]
        simp only [List.any_eq_true, decide_eq_true_eq]
        exact ⟨_, h2, h3⟩
  · have h1 : (x == External.snippetParameters && S[a]? == some 60) = false := by
      rw [Bool.eq_false_iff]
      intro hc
      simp only [Bool.and_eq_true, beq_iff_eq] at hc
      exact h ⟨by have h2 := hc.1; revert h2; cases x <;> first | exact fun _ => rfl | exact fun h => (by cases h), hc.2⟩
    simp only [h1, Bool.false_eq_true, ite_false]
    constructor
    · intro h2
      cases hT : T x a b with
      | nil => rw [hT] at h2; cases h2
      | cons n l => exact .node (s := n.1) (e := n.2) (Decidable.not_and_iff_not_or_not.mp h) (by rw [hT]; exact List.mem_cons_self)
    · intro h2
      have : T x a b ≠ [] := by
        cases h2 with
        | node _ h3 => exact List.ne_nil_of_mem h3
        | signature _ _ h3 _ => exact List.ne_nil_of_mem h3
      cases hT : T x a b with
      | nil => exact absurd hT this
      | cons _ _ => rfl

/-- **The second match succeeds and reads TypeScript syntax** (notation.syntax-error.ts-retry): with the
    answers `XT` for [TS] true, Match(`Component`, 0, ∅) matches the whole source text, with the
    parse tree `F`, and the text matched by one of the external nonterminals of the tree contains
    TypeScript syntax other than the type parameters of a snippet block (`TypedText`). -/
def Typed (S : Array Nat) (XT : Ext) (T : TsNodes) : Prop :=
  ∃ Γ F, MatchT grammar S XT (.ref goal) 0 [] (some (S.size, Γ, F)) ∧
    ∃ x a b, (x, a, b) ∈ F.flatMap extLeaves ∧ TypedText S T x a b

/-- **notation.syntax-error.ts-retry**: what the second match makes of the code `c`. `XTs` is `none` when
    [TS] is true, and otherwise the answers of the external nonterminals for [TS] true. -/
def retry (S : Array Nat) (XTs : Option Ext) (T : TsNodes) (c : String) : String :=
  match XTs with
  | none => c
  | some XT =>
    if c == "expected_token" || c == "js_parse_error" then
      match interp grammar S XT (fuel S.size) (.ref goal) 0 [] with
      | some (some (j, _, F)) =>
        if j == S.size && (F.flatMap extLeaves).any (typedText S T) then "js_parse_error" else c
      | _ => c
    else c

/-- The code of the syntax error of a source text (sec-grammar-notation-syntax-errors): `firstCode` and
    notation.syntax-error.ts-retry. The command `syntax-note` runs it. -/
def noteCode (S : Array Nat) (X : Ext) (XTs : Option Ext) (T : TsNodes) (D : DeclOracle) : Option String :=
  (firstCode S X XTs.isNone D).map (retry S XTs T)

set_option maxRecDepth 4000 in
/-- What the second match computes is `Typed` (sec-match). -/
theorem retry_typed (hT : ExtSound External.mayBeEmpty S XT) (T : TsNodes)
    (hc : c = "expected_token" ∨ c = "js_parse_error") :
    (Typed S XT T → retry S (some XT) T c = "js_parse_error") ∧ (¬ Typed S XT T → retry S (some XT) T c = c) := by
  have h0 : (c == "expected_token" || c == "js_parse_error") = true := by rcases hc with rfl | rfl <;> rfl
  have hI := interp_fuel S XT hT Build.goal_lt (Nat.zero_le _) [] (Nat.le_refl _)
  obtain ⟨r, hr⟩ := Option.ne_none_iff_exists'.mp hI
  have hm := interp_sound hr
  have huniq : ∀ {r'}, MatchT grammar S XT (.ref goal) 0 [] r' → r' = r := by
    intro r' h'
    obtain ⟨n, hn⟩ := interp_complete h'
    have h1 := hn _ (Nat.le_max_left n (fuel S.size))
    have h2 := interp_mono hr (Nat.le_max_right n (fuel S.size))
    rw [h1] at h2; exact Option.some.inj h2
  unfold retry
  simp only [h0, ite_true, hr]
  constructor
  · rintro ⟨Γ, F, hF, x, a, b, h1, h2⟩
    cases huniq hF
    have : (F.flatMap extLeaves).any (typedText S T) = true :=
      List.any_eq_true.mpr ⟨_, h1, typedText_iff.mpr h2⟩
    simp only [beq_self_eq_true, this, Bool.and_self, ite_true]
  · intro hn
    cases r with
    | none => rfl
    | some p =>
      obtain ⟨j, Γ, F⟩ := p
      simp only
      split
      · rename_i hh
        simp only [Bool.and_eq_true, beq_iff_eq, List.any_eq_true] at hh
        obtain ⟨rfl, ⟨x, a, b⟩, h1, h2⟩ := hh
        exact absurd ⟨Γ, F, hm, x, a, b, h1, typedText_iff.mp h2⟩ hn
      · rfl

/-- **notation.syntax-error.ts-retry**: for every code `c` that the rules determine, the code becomes
    `js_parse_error` when [TS] is false, `c` is `expected_token` or `js_parse_error`, and the match
    with [TS] true succeeds and reads TypeScript syntax (`Typed`). Otherwise it is `c`. -/
theorem retry_iff {XTs : Option Ext} (hT : ∀ XT, XTs = some XT → ExtSound External.mayBeEmpty S XT) (T : TsNodes) :
    ((c = "expected_token" ∨ c = "js_parse_error") ∧ (∃ XT, XTs = some XT ∧ Typed S XT T) →
      retry S XTs T c = "js_parse_error") ∧
    (¬ ((c = "expected_token" ∨ c = "js_parse_error") ∧ ∃ XT, XTs = some XT ∧ Typed S XT T) →
      retry S XTs T c = c) := by
  constructor
  · rintro ⟨hc, XT, rfl, h⟩
    exact (retry_typed (hT _ rfl) T hc).1 h
  · intro hn
    cases XTs with
    | none => rfl
    | some XT =>
      by_cases hc : c = "expected_token" ∨ c = "js_parse_error"
      · exact (retry_typed (hT _ rfl) T hc).2 fun h => hn ⟨hc, XT, rfl, h⟩
      · unfold retry
        have : (c == "expected_token" || c == "js_parse_error") = false := by
          simpa [not_or] using hc
        simp [this]

/-- A code other than `expected_token` and `js_parse_error` stays (notation.syntax-error.ts-retry). -/
theorem retry_other {XTs : Option Ext} (T : TsNodes) (h1 : c ≠ "expected_token") (h2 : c ≠ "js_parse_error") :
    retry S XTs T c = c := by
  cases XTs with
  | none => rfl
  | some XT => unfold retry; simp [h1, h2]

/-- `js_parse_error` stays, whatever the second match gives (notation.syntax-error.ts-retry). -/
theorem retry_js {XTs : Option Ext} (T : TsNodes) : retry S XTs T "js_parse_error" = "js_parse_error" := by
  unfold retry
  split
  · rfl
  · split
    · split
      · split <;> rfl
      · rfl
    · rfl

/-- **notation.syntax-error.ts-retry on the source text**: `noteCode` gives a code exactly to the source
    texts that the grammar does not match, and it is the code before the second match, changed by the
    rule. -/
theorem noteCode_spec {XTs : Option Ext} (hX : ExtSound External.mayBeEmpty S X)
    (hT : ∀ XT, XTs = some XT → ExtSound External.mayBeEmpty S XT) (T : TsNodes) (D : DeclOracle) :
    (noteCode S X XTs T D = none ↔ ∃ Γ, Match grammar S X (.ref goal) 0 [] (some (S.size, Γ))) ∧
    ∀ c, firstCode S X XTs.isNone D = some c →
      ((c = "expected_token" ∨ c = "js_parse_error") ∧ (∃ XT, XTs = some XT ∧ Typed S XT T) →
        noteCode S X XTs T D = some "js_parse_error") ∧
      (¬ ((c = "expected_token" ∨ c = "js_parse_error") ∧ ∃ XT, XTs = some XT ∧ Typed S XT T) →
        noteCode S X XTs T D = some c) := by
  constructor
  · rw [← syntaxErrorBlk_none_iff S X XTs D hX]
    unfold noteCode firstCode syntaxErrorBlk syntaxErrorBlkWith
    rcases runL S X (fuel S.size) with ⟨r, fl⟩
    simp only
    split <;> simp
  · intro c hc
    unfold noteCode
    rw [hc]
    exact ⟨fun h => congrArg some ((retry_iff hT T).1 h), fun h => congrArg some ((retry_iff hT T).2 h)⟩

/-- **The type parameters of a snippet block alone do not count** (notation.syntax-error.ts-retry): when all
    the TypeScript syntax that the second match reads is between the `<` of a snippet signature and
    the `>` that closes it, the code is unchanged. -/
theorem typeParameters_alone (T : TsNodes)
    (h : ∀ Γ F, MatchT grammar S XT (.ref goal) 0 [] (some (S.size, Γ, F)) → ∀ x a b, (x, a, b) ∈ F.flatMap extLeaves →
      ∀ n ∈ T x a b, x = .snippetParameters ∧ S[a]? = some 60 ∧
        ∃ k, Brackets S (a + 1) [.angle] (.closed k) ∧ n.1 ≤ k) : ¬ Typed S XT T := by
  rintro ⟨Γ, F, hF, x, a, b, h1, h2⟩
  cases h2 with
  | node h3 h4 =>
    obtain ⟨h5, h6, -⟩ := h Γ F hF x a b h1 _ h4
    exact h3.elim (fun h => h h5) (fun h => h h6)
  | signature h3 h4 h5 h6 =>
    obtain ⟨-, -, k, h7, h8⟩ := h Γ F hF _ a b h1 _ h5
    have e1 := h4.scan (S.size + 1) (by omega)
    rw [h7.scan (S.size + 1) (by omega)] at e1
    simp only [BracketEnd.result, BracketResult.close.injEq] at e1
    omega

/-! ## From the theorems about `syntaxErrorBlk` -/

/-- The second match with the answers of the first one (sec-grammar-notation-ts-retry). -/
def self (ts : Bool) (X : Ext) : Option Ext := if ts then none else some X

theorem self_isNone : (self ts X).isNone = ts := by cases ts <;> rfl

theorem self_sound (hX : ExtSound External.mayBeEmpty S X) :
    ∀ Y, self ts X = some Y → ExtSound External.mayBeEmpty S Y := by
  intro Y h
  unfold self at h
  split at h
  · cases h
  · cases h; exact hX

/-- `firstCode` gives a code exactly where `syntaxErrorBlk` does (notation.grammar.whole-input). -/
theorem firstCode_none_iff (hX : ExtSound External.mayBeEmpty S X) :
    firstCode S X ts D = none ↔ ∃ Γ, Match grammar S X (.ref goal) 0 [] (some (S.size, Γ)) := by
  rw [← syntaxErrorBlk_none_iff S X (self ts X) D hX]
  unfold firstCode syntaxErrorBlk syntaxErrorBlkWith
  rcases runL S X (fuel S.size) with ⟨r, fl⟩
  simp only
  split <;> simp

set_option maxRecDepth 4000 in
/-- What `syntaxErrorBlk` gives is the code of `classifyBlk`, when the answers of the first match are those of
    the second one: that match fails again (notation.syntax-error.ts-retry). -/
theorem blk_code (hX : ExtSound External.mayBeEmpty S X) {e : SyntaxError}
    (h : syntaxErrorBlk S X (self ts X) D = some e) :
    e.pos = (runL S X (fuel S.size)).2.pos ∧ e.code = classifyBlk S X ts D (runL S X (fuel S.size)).2 ∧
      acceptedL S.size (runL S X (fuel S.size)).1 = false := by
  have hn := syntaxErrorBlk_none_iff S X (self ts X) D hX
  rw [h] at hn
  simp only [reduceCtorEq, false_iff] at hn
  unfold syntaxErrorBlk syntaxErrorBlkWith at h
  generalize runL S X (fuel S.size) = R at h ⊢
  obtain ⟨r, fl⟩ := R
  simp only at h ⊢
  split at h
  · cases h
  · rename_i ha
    cases h
    refine ⟨rfl, ?_, by simpa using ha⟩
    simp only
    rw [self_isNone, tsRetry_rejected]
    intro XT h
    unfold self at h
    split at h
    · cases h
    · cases h; exact hn

set_option maxRecDepth 4000 in
/-- A rejection of `Pkg09ControlFlow01`, as a value of `firstCode` (sec-grammar-notation-syntax-errors): for the
    codes of `keep`, and for `unexpected_eof` before the end of the source text. -/
theorem firstCode_of (hX : ExtSound External.mayBeEmpty S X) (h : Pkg09ControlFlow01.Rejected S X (self ts X) D c pm)
    (hk : keep.contains c = true ∨ (pm < S.size ∧ c = "unexpected_eof")) : firstCode S X ts D = some c := by
  have hn := syntaxErrorBlk_none_iff S X (self ts X) D hX
  obtain ⟨e, h1, h2, h3⟩ := h
  rw [h1] at hn
  simp only [reduceCtorEq, false_iff] at hn
  rw [tsRetry_rejected] at h3
  · obtain ⟨g1, g2, g3⟩ := blk_code hX h1
    unfold firstCode
    rcases hR : runL S X (fuel S.size) with ⟨r, fl⟩
    rw [hR] at g1 g2 g3
    simp only at g1 g2 g3 ⊢
    rw [g3]
    simp only [Bool.false_eq_true, ite_false]
    rw [classifyNote_eq (g2.symm.trans h3) (hk.imp id fun h => ⟨by omega, h.2⟩)]
  · intro XT h
    unfold self at h
    split at h
    · cases h
    · cases h; exact hn

/-- As `firstCode_of`, for a statement about the code only. -/
theorem firstCode_blk (hX : ExtSound External.mayBeEmpty S X)
    (h : (syntaxErrorBlk S X (self ts X) D).map (·.code) = some c) (hk : keep.contains c = true) :
    firstCode S X ts D = some c := by
  cases he : syntaxErrorBlk S X (self ts X) D with
  | none => rw [he] at h; cases h
  | some e =>
    rw [he] at h
    obtain ⟨g1, g2, g3⟩ := blk_code hX he
    unfold firstCode
    rcases hR : runL S X (fuel S.size) with ⟨r, fl⟩
    rw [hR] at g1 g2 g3
    simp only at g1 g2 g3 ⊢
    rw [g3]
    simp only [Bool.false_eq_true, ite_false]
    rw [classifyNote_eq (g2.symm.trans (Option.some.inj h)) (.inl hk)]

/-! ## The code of a source text -/

/-- **The source text is rejected with the code `c`, subject to notation.syntax-error.ts-retry**
    (sec-grammar-notation-syntax-errors): `c` is the code before the second match, and the code is
    `js_parse_error` when the rule applies and `c` when it does not. -/
structure Code (S : Array Nat) (X : Ext) (XTs : Option Ext) (T : TsNodes) (D : DeclOracle) (c : String) : Prop where
  first : firstCode S X XTs.isNone D = some c
  code : noteCode S X XTs T D = some (retry S XTs T c)

theorem Code.of {XTs : Option Ext} {T : TsNodes} (h : firstCode S X XTs.isNone D = some c) : Code S X XTs T D c :=
  ⟨h, by unfold noteCode; rw [h]; rfl⟩

/-- The code itself, where the rule does not apply to it (notation.syntax-error.ts-retry). -/
theorem Code.exact {XTs : Option Ext} {T : TsNodes} (h : Code S X XTs T D c) (h1 : c ≠ "expected_token") :
    noteCode S X XTs T D = some c := by
  rw [h.code]
  by_cases h2 : c = "js_parse_error"
  · rw [h2, retry_js]
  · rw [retry_other T h1 h2]

/-- With [TS] true, the code before the second match is the code (notation.syntax-error.ts-retry). -/
theorem Code.exact_ts {T : TsNodes} (h : Code S X none T D c) : noteCode S X none T D = some c := h.code

end SvelteSyntax.Pkg00Front04
