/-
  Annex D.4 (SvelteSyntax), work package 10-template-tags-02: the opening tag of a snippet block that is
  not read (sec-snippet-block-syntax): **snippet.syntax.whitespace**, **snippet.syntax.name**,
  **snippet.syntax.parameters-required** and **snippet.syntax.parameters-invalid**, for every source
  text, inside every open construct (`Open`, sec-blocks-syntax-errors).

  `Pkg09ControlFlow01.snippet_opening` gives the code from the result of Match on the parts of the tag.
  Here the parts are read from the text: the word `snippet`, the template reserved words of
  sec-identifier-syntax (`Pkg00Front02.reservedWords`), the `(` and the `)` of the parameter list, and
  from the results of the ECMAScript parser (`ParametersBy`).
-/
import SvelteSyntax.Pkg10TemplateTags02Decl
import SvelteSyntax.Pkg10TemplateTags01Types
import SvelteSyntax.Pkg00Front02

namespace SvelteSyntax.Pkg10TemplateTags02

open SvelteCore SvelteSyntax SvelteSyntax.Generated SvelteSyntax.Errors SvelteSyntax.Full
  SvelteSyntax.RowsFail SvelteSyntax.Pkg00Front01 SvelteSyntax.Pkg09ControlFlow01
open SvelteSyntax.Pkg10TemplateTags01 (WordAt Parser ParametersBy ParameterListAt Balanced TypeScriptText
  externalSnippetParameters_iff hasAt_iff)

variable {S : Array Nat} {X : Ext} {D : DeclOracle} {i j k n pm t u q v w e : Nat} {c : String} {Γ : Env}
  {ts : Bool} {XTs : Option Ext} {κ : Kind} {P : Parser}

/-- `{`, optional white space and `#snippet` (sec-snippet-block-syntax): `u` is the position of `#`. -/
structure SnippetTag (S : Array Nat) (t u : Nat) : Prop where
  tag : Tag S t u 35
  word : hasAt S (u + 1) "snippet" = true

theorem SnippetTag.lit (h : SnippetTag S t u) : litAt S false kSnippet u = true := by
  show litAt S false (35 :: "snippet".toList.map Char.toNat) u = true
  rw [litAt_cons, ← hasAt_litAt _ (by decide)]
  exact ⟨h.tag.marker, h.word⟩

/-- **snippet.syntax.whitespace**: in every open construct, `#snippet` that no white space follows is
    rejected with `expected_whitespace`, whatever follows, also at the end of the source text. -/
theorem snippet_whitespace (hA : Answers S X) (ho : Open S X D t κ) (h : SnippetTag S t u)
    (hs : ¬ WsAt S (u + 8)) : (syntaxErrorBlk S X XTs D).map (·.code) = some "expected_whitespace" :=
  (snippet_opening hA ho h.tag h.lit (.ws hs)).code (by simp) (by simp)

/-! ## snippet.syntax.name -/

/-- The Unicode properties of the ASCII code points, and none for the others (sec-external-unicode):
    enough for the template reserved words, whose letters are ASCII. -/
def ascii : Pkg00Front02.Unicode where
  idStart c := c < 128 && isAsciiLetter c
  idContinue c := c < 128 && (isAsciiLetter c || (48 ≤ c && c ≤ 57) || c == 95)
  asciiStart c h := by simp [h]
  asciiContinue c h := by simp [h]
  validStart c h := by simp only [Bool.and_eq_true, decide_eq_true_eq] at h; omega
  validContinue c h := by simp only [Bool.and_eq_true, decide_eq_true_eq] at h; omega

/-- Where the classifier reads no *IdentifierPart*, `IdentifierPart` does not match
    (sec-identifier-syntax). -/
theorem part_none (hU : Unicode S X) (h : isIdentifierPartAt S X i = false) :
    Match grammar S X (.ref 4) i Γ none ∧ ¬ ascii.PartAt S i := by
  have key : ∀ c, S[i]? = some c → c ≠ 36 ∧ c ≠ 8204 ∧ c ≠ 8205 ∧ X .unicodeIDContinue i = none ∧
      ascii.idContinue c = false := by
    intro c hs
    unfold isIdentifierPartAt at h
    rw [cpAt_some hs] at h
    simp only at h
    split at h
    · rename_i hc
      simp only [Bool.or_eq_false_iff, beq_eq_false_iff_ne] at h
      refine ⟨h.1.2, by omega, by omega, ?_, ?_⟩
      · cases hx : X .unicodeIDContinue i with
        | none => rfl
        | some e =>
          obtain ⟨rfl, -⟩ := hU.one i e (.inr hx)
          have := (hU.part i c hs hc).mp hx
          obtain ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩ := h
          rcases this with h5 | h5 | h5
          · rw [h1] at h5; cases h5
          · simp only [Bool.and_eq_false_imp, decide_eq_true_eq, decide_eq_false_iff_not] at h2; omega
          · omega
      · simp only [ascii, h.1.1.1, h.1.1.2, Bool.or_self, Bool.false_or, Bool.and_eq_false_imp, beq_eq_false_iff_ne]
        exact fun _ => h.2
    · rename_i hc
      have hx : X .unicodeIDContinue i = none := by
        cases hx : X .unicodeIDContinue i with
        | none => rfl
        | some e =>
          obtain ⟨rfl, d, hd, hlt⟩ := hU.one i e (.inr hx)
          rw [hs] at hd; cases hd
          simp [hx] at h
          omega
      simp only [hx, Bool.and_eq_false_imp, bne_iff_ne, Bool.or_eq_false_iff, beq_eq_false_iff_ne] at h
      refine ⟨by omega, ?_, ?_, hx, by simp [ascii, hc]⟩
      · rintro rfl; exact (h (by decide)).1.1 rfl
      · rintro rfl; exact (h (by decide)).1.2 rfl
  constructor
  · have hx : X .unicodeIDContinue i = none := by
      cases hx : X .unicodeIDContinue i with
      | none => rfl
      | some e => obtain ⟨-, d, hd, -⟩ := hU.one i e (.inr hx); rw [(key d hd).2.2.2.1] at hx; cases hx
    have hm := ext_run (S := S) (X := X) (x := .unicodeIDContinue) (i := i) (Γ := Γ)
    rw [hx] at hm
    exact .ref r4 (.choiceNext hm (.choiceNext (lit_norun (litAt_head fun hs => (key _ hs).1 rfl))
      (.choiceNext (lit_norun (litAt_head fun hs => (key _ hs).2.1 rfl))
        (lit_norun (litAt_head fun hs => (key _ hs).2.2.1 rfl)))))
  · rintro ⟨c, hc, h1 | h1 | h1 | h1⟩
    · rw [(key c hc).2.2.2.2] at h1; cases h1
    · exact (key c hc).1 h1
    · exact (key c hc).2.1 h1
    · exact (key c hc).2.2.1 h1

/-- **A template reserved word at a position** (sec-identifier-syntax): one of the 48 words, not
    continued by an *IdentifierPart*, is read by the first part of `Identifier`, which excludes it. -/
theorem reserved_at_word (hU : Unicode S X) {w : String} (hr : w ∈ Pkg00Front02.reservedWords)
    (h : WordAt S X q w) : ReservedAt S X q Γ := by
  obtain ⟨h1, h2⟩ := h
  have hlow := Pkg00Front02.Reserved.lower (w := Pkg00Front02.codes w) ⟨w, hr, rfl⟩
  have hlen : (Pkg00Front02.codes w).length = w.length := by simp [Pkg00Front02.codes, String.length_toList]
  have hat : Pkg00Front02.At S q (Pkg00Front02.codes w) := by
    refine (Pkg00Front02.litAt_iff _ _).mp ?_
    rw [← hasAt_iff, hasAt_litAt] at h1
    · exact h1
    · rw [List.all_eq_true]; intro c hc
      have := hlow.2 c hc
      simp only [decide_eq_true_eq]; omega
  obtain ⟨h3, h4⟩ := part_none (Γ := Γ) hU h2
  have hn : ascii.NameAt S q (Pkg00Front02.codes w) :=
    ⟨hat, ascii.idName_reserved ⟨w, hr, rfl⟩, by rw [hlen]; exact h4⟩
  have hm := Pkg00Front02.match_word (S := S) (X := X) q Γ
  rw [(Pkg00Front02.find_word hn).1 ⟨w, hr, rfl⟩] at hm
  exact ⟨_, .seqOk hm (.not (r := none) (by rw [hlen]; exact h3))⟩

/-- Where no identifier can start, `Identifier` fails at `IdentifierStart`
    (sec-identifier-syntax-errors). -/
theorem no_name (hU : Unicode S X) (h : isIdentifierStartAt S X q = false) : IdentCode S X q [] "expected_identifier" := by
  have h1 : NoName S X q := by
    apply Classical.byContradiction
    intro hn
    rw [(start_iff hU).mpr hn] at h; cases h
  refine .start (.seqFail ?_) h1
  have hm := Pkg00Front02.match_word (S := S) (X := X) q []
  cases hf : Pkg00Front02.words.find? (litAt S false · q) with
  | none => rw [hf] at hm; exact hm
  | some w =>
    exfalso
    have hl := List.find?_some (p := (litAt S false · q)) hf
    obtain ⟨h2, h3⟩ := Pkg00Front02.words_lower w (List.mem_of_find?_eq_some hf)
    cases w with
    | nil => exact h2 rfl
    | cons d ds =>
      have h4 := h3 d List.mem_cons_self
      unfold isIdentifierStartAt at h
      rw [cpAt_some (litAt_cons.mp hl).1] at h
      simp only [show d < 128 by omega, ite_true, isAsciiLetter] at h
      simp at h
      omega

/-- **snippet.syntax.name**: in every open construct, after `#snippet` and white space, a text where no
    identifier can start (also the end of the source text) is rejected with `expected_identifier`,
    and one of the 48 template reserved words with `unexpected_reserved_word`. -/
theorem snippet_name (hA : Answers S X) (hU : Unicode S X) (ho : Open S X D t κ) (h : SnippetTag S t u)
    (hlt : u + 8 < q) (hq : WsRun S (u + 8) q) :
    (isIdentifierStartAt S X q = false →
      (syntaxErrorBlk S X XTs D).map (·.code) = some "expected_identifier") ∧
    ∀ w ∈ Pkg00Front02.reservedWords, WordAt S X q w →
      (syntaxErrorBlk S X XTs D).map (·.code) = some "unexpected_reserved_word" :=
  ⟨fun hs => (snippet_opening hA ho h.tag h.lit (.name hlt hq (no_name hU hs))).code (by simp) (by simp),
    fun _ hw hr => (snippet_opening hA ho h.tag h.lit (.name hlt hq (.reserved (reserved_at_word hU hw hr)))).code
      (by simp) (by simp)⟩

/-! ## The parameter list -/

/-- `#snippet`, white space, a name and optional white space (sec-snippet-block-syntax): the parameter list
    is expected at `v`. -/
def NameRead (S : Array Nat) (X : Ext) (u v : Nat) : Prop :=
  ∃ i₁ q, u + 8 < i₁ ∧ WsRun S (u + 8) i₁ ∧ Match grammar S X (.ref NT.Identifier) i₁ [] (some (q, [])) ∧
    i₁ < q ∧ WsRun S q v

/-- Whether the source text is rejected with the code `c`, or with `js_parse_error` when the retry with
    TypeScript syntax applies (notation.syntax-error.ts-retry): with [TS] false, the source text
    matches with [TS] true and contains TypeScript syntax other than type parameters
    (`TypeScriptText`). -/
def CodeOrRetry (S : Array Nat) (X : Ext) (XTs : Option Ext) (D : DeclOracle) (c : String) : Prop :=
  (syntaxErrorBlk S X XTs D).map (·.code) = some "js_parse_error" ∧ (∃ XT, XTs = some XT ∧ TypeScriptText S X XT) ∨
    (syntaxErrorBlk S X XTs D).map (·.code) = some c ∧ ¬ ∃ XT, XTs = some XT ∧ TypeScriptText S X XT

theorem code_or_retry (hT : ∀ XT, XTs = some XT → ExtSound External.mayBeEmpty S XT)
    (h : Rejected S X XTs D c pm) (hc : c = "expected_token" ∨ c = "js_parse_error") : CodeOrRetry S X XTs D c := by
  cases XTs with
  | none => exact .inr ⟨h.code_ts, by simp⟩
  | some XT =>
    obtain ⟨e, h1, -, h2⟩ := h
    obtain ⟨h3, h4⟩ := Pkg10TemplateTags01.retry_code (X := X) (hT XT rfl) hc
    by_cases hr : TypeScriptText S X XT
    · exact .inl ⟨by rw [h1, Option.map_some, h2, h3 hr], XT, rfl, hr⟩
    · exact .inr ⟨by rw [h1, Option.map_some, h2, h4 hr], by rintro ⟨_, ⟨⟩, h⟩; exact hr h⟩

theorem paren_none (hP : ParametersBy S ts X P) (hw : ParenAt S ts v w)
    (h : ∀ e, ¬ ParameterListAt S P w e) : X .snippetParameters v = none := by
  cases hx : X .snippetParameters v with
  | none => rfl
  | some e =>
    rw [hP, externalSnippetParameters_iff] at hx
    cases hw with
    | plain h1 h2 =>
      rcases hx with ⟨-, h3⟩ | ⟨⟨h3, h4⟩, -⟩
      · exact absurd h3 (h e)
      · rcases h1 with h1 | h1
        · exact absurd h4 h1
        · rw [h1] at h3; cases h3
    | @typed k w h1 h2 h3 h4 =>
      rcases hx with ⟨h5, -⟩ | ⟨-, c, h5, -, m, h6, h7⟩
      · exact absurd ⟨h1, h2⟩ h5
      · rw [h3.scan (S.size + 1) (by omega)] at h5
        cases h5
        obtain rfl := h6.unique h4
        exact absurd ⟨m, ⟨Nat.le_refl _, fun _ h1 h2 => by omega, h4.2.2⟩, h7⟩ (h e)

theorem paren_run (hw : ParenAt S ts v w) : WsRun S w w := by
  cases hw with
  | plain _ h => exact ⟨Nat.le_refl _, fun _ h1 h2 => by omega, h⟩
  | typed _ _ _ h => exact ⟨Nat.le_refl _, fun _ h1 h2 => by omega, h.2.2⟩

/-- **snippet.syntax.parameters-required**: in every open construct, when the name of a snippet block is not
    followed, after optional white space and, with [TS] true, optional type parameters (`ParenAt`), by
    `(`, the source text is rejected with `expected_token`, subject to
    notation.syntax-error.ts-retry (`CodeOrRetry`). -/
theorem snippet_parameters_required (hA : Answers S X) (hT : ∀ XT, XTs = some XT → ExtSound External.mayBeEmpty S XT)
    (hP : ParametersBy S XTs.isNone X P) (ho : Open S X D t κ) (h : SnippetTag S t u) (hn : NameRead S X u v)
    (hw : ParenAt S XTs.isNone v w) (h40 : S[w]? ≠ some 40) : CodeOrRetry S X XTs D "expected_token" := by
  obtain ⟨i₁, q, h1, h2, h3, h4, h5⟩ := hn
  have hx := paren_none hP hw (by
    rintro e ⟨m, h6, h7, -⟩
    obtain rfl := h6.unique (paren_run hw)
    exact h40 h7)
  have hr := snippet_opening (XTs := XTs) (D := D) hA ho h.tag h.lit (.params h1 h2 h3 h4 h5 hx)
  rw [params_code hw (.inl h40)] at hr
  exact code_or_retry hT hr (.inl rfl)

/-- The code of a parameter list whose closing `)` is found by counting (sec-externalsnippetparameters
    steps 5 and 6). -/
theorem list_code (hw : ParenAt S ts v w) (h40 : S[w]? = some 40) (hb : Balanced S (w + 1) e)
    (he : S[e]? = some 41) : extCode S X ts .snippetParameters v = "js_parse_error" := by
  have hle := hb.le
  have hlt := (Array.getElem?_eq_some_iff.mp he).1
  have hcl : extCode.close S S.size (w + 1) 1 = true := by
    have := hb.close (S.size - e + (w + 1)) 1 (Nat.le_refl _)
    rw [show e - (w + 1) + (S.size - e + (w + 1)) = S.size by omega] at this
    rw [this, show S.size - e + (w + 1) = (S.size - e + w) + 1 by omega, extCode.close]
    simp [cpAt_some he]
  have key : ∀ k, WsRun S k w → (let k := skipWsFrom S S.size k
      if cpAt S k != 40 then "expected_token"
      else if extCode.close S S.size (k + 1) 1 then "js_parse_error" else "expected_token") = "js_parse_error" := by
    intro k hk
    simp only [skipWs_eq hk, cpAt_some h40, hcl]
    simp
  cases hw with
  | plain h60 hn =>
    have h1 : (ts && cpAt S v == 60) = false := by rw [cpAt_some h40]; simp
    unfold extCode
    simp only [h1, Bool.false_eq_true, ite_false]
    exact key v ⟨Nat.le_refl _, fun _ h1 h2 => by omega, hn⟩
  | typed hts h60 hb' hr =>
    subst hts
    unfold extCode
    simp only [cpAt_some h60, hb'.scan (S.size + 1) (by omega), BracketEnd.result]
    exact key _ hr

/-- **snippet.syntax.parameters-invalid**: in every open construct, a parameter list, from `(` at `w` to the
    `)` that closes it, that the ECMAScript parser does not accept as the parameters of an arrow
    function is rejected with `js_parse_error`, whatever follows. -/
theorem snippet_parameters_invalid (hA : Answers S X) (hT : ∀ XT, XTs = some XT → ExtSound External.mayBeEmpty S XT)
    (hP : ParametersBy S XTs.isNone X P) (ho : Open S X D t κ) (h : SnippetTag S t u) (hn : NameRead S X u v)
    (hw : ParenAt S XTs.isNone v w) (h40 : S[w]? = some 40) (hb : Balanced S (w + 1) e) (he : S[e]? = some 41)
    (hbad : P.parameters (w + 1) = none) :
    (syntaxErrorBlk S X XTs D).map (·.code) = some "js_parse_error" := by
  obtain ⟨i₁, q, h1, h2, h3, h4, h5⟩ := hn
  have hx := paren_none hP hw (by
    rintro e' ⟨m, h6, -, h7, -⟩
    obtain rfl := h6.unique (paren_run hw)
    rw [hbad] at h7; cases h7)
  have hr := snippet_opening (XTs := XTs) (D := D) hA ho h.tag h.lit (.params h1 h2 h3 h4 h5 hx)
  rw [list_code hw h40 hb he] at hr
  rcases code_or_retry hT hr (.inr rfl) with h | h <;> exact h.1

/-- When counting finds the end of a parameter list, its parentheses are balanced up to a `)`
    (sec-externalsnippetparameters step 5): the converse of `Balanced.close`. -/
theorem balanced_of_close : ∀ (n q d : Nat), extCode.close S n q (d + 1) = true →
    ∃ e, Balanced S q e ∧ S[e]? = some 41 ∧ (d = 0 ∨ ∃ m, m ≤ n ∧ extCode.close S m (e + 1) d = true) := by
  intro n
  induction n using Nat.strongRecOn with
  | ind n ih =>
    intro q d h
    cases n with
    | zero => simp [extCode.close] at h
    | succ n =>
      cases hq : S[q]? with
      | none => simp [extCode.close, cpAt, hq] at h
      | some c =>
        rw [extCode.close] at h
        simp only [cpAt_some hq] at h
        by_cases h0 : c = 0x110000
        · simp [h0] at h
        by_cases h1 : c = 41
        · subst h1
          refine ⟨q, .nil, hq, ?_⟩
          by_cases hd : d = 0
          · exact .inl hd
          · refine .inr ⟨n, by omega, ?_⟩
            simpa [hd] using h
        by_cases h2 : c = 40
        · subst h2
          have h : extCode.close S n (q + 1) (d + 1 + 1) = true := by simpa using h
          obtain ⟨m, hb, hm, h3⟩ := ih n (by omega) _ _ h
          obtain ⟨n', hn, h4⟩ := h3.resolve_left (by omega)
          obtain ⟨e, hb', he, h5⟩ := ih n' (by omega) _ _ h4
          exact ⟨e, .parens hq hb hm hb', he, h5.imp_right fun ⟨m', x, y⟩ => ⟨m', by omega, y⟩⟩
        · have h : extCode.close S n (q + 1) (d + 1) = true := by simpa [h0, h1, h2] using h
          obtain ⟨e, hb, he, h5⟩ := ih n (by omega) _ _ h
          exact ⟨e, .other hq h2 h1 h0 hb, he, h5.imp_right fun ⟨m', x, y⟩ => ⟨m', by omega, y⟩⟩

/-- The code of a parameter list where counting finds no closing `)` (sec-externalsnippetparameters steps
    5 and 6). -/
theorem open_code (hw : ParenAt S ts v w) (h40 : S[w]? = some 40)
    (hb : ¬ ∃ e, Balanced S (w + 1) e ∧ S[e]? = some 41) :
    extCode S X ts .snippetParameters v = "expected_token" := by
  have hcl : extCode.close S S.size (w + 1) 1 = false := by
    cases h : extCode.close S S.size (w + 1) 1 with
    | false => rfl
    | true =>
      obtain ⟨e, h1, h2, -⟩ := balanced_of_close S.size (w + 1) 0 h
      exact absurd ⟨e, h1, h2⟩ hb
  have key : ∀ k, WsRun S k w → (let k := skipWsFrom S S.size k
      if cpAt S k != 40 then "expected_token"
      else if extCode.close S S.size (k + 1) 1 then "js_parse_error" else "expected_token") = "expected_token" := by
    intro k hk
    simp only [skipWs_eq hk, hcl]
    simp
  cases hw with
  | plain h60 hn =>
    have h1 : (ts && cpAt S v == 60) = false := by rw [cpAt_some h40]; simp
    unfold extCode
    simp only [h1, Bool.false_eq_true, ite_false]
    exact key v ⟨Nat.le_refl _, fun _ h1 h2 => by omega, hn⟩
  | typed hts h60 hb' hr =>
    subst hts
    unfold extCode
    simp only [cpAt_some h60, hb'.scan (S.size + 1) (by omega), BracketEnd.result]
    exact key _ hr

/-- **snippet.syntax.parameters-invalid**, the other case: a parameter list that the parser does not accept and
    whose closing `)` is not found (sec-externalsnippetparameters steps 5 and 6: the source text ends
    first, or a literal has a `(`) is rejected with `expected_token`, subject to
    notation.syntax-error.ts-retry (`CodeOrRetry`). -/
theorem snippet_parameters_unclosed (hA : Answers S X) (hT : ∀ XT, XTs = some XT → ExtSound External.mayBeEmpty S XT)
    (hP : ParametersBy S XTs.isNone X P) (ho : Open S X D t κ) (h : SnippetTag S t u) (hn : NameRead S X u v)
    (hw : ParenAt S XTs.isNone v w) (h40 : S[w]? = some 40)
    (hb : ¬ ∃ e, Balanced S (w + 1) e ∧ S[e]? = some 41) (hbad : P.parameters (w + 1) = none) :
    CodeOrRetry S X XTs D "expected_token" := by
  obtain ⟨i₁, q, h1, h2, h3, h4, h5⟩ := hn
  have hx := paren_none hP hw (by
    rintro e' ⟨m, h6, -, h7, -⟩
    obtain rfl := h6.unique (paren_run hw)
    rw [hbad] at h7; cases h7)
  have hr := snippet_opening (XTs := XTs) (D := D) hA ho h.tag h.lit (.params h1 h2 h3 h4 h5 hx)
  rw [open_code hw h40 hb] at hr
  exact code_or_retry hT hr (.inl rfl)

/-! ## Where the second match does not apply -/

/-- **A snippet block that TypeScript syntax does not make valid** (notation.syntax-error.ts-retry): when the
    tag is also reached with [TS] true and its signature does not match there either, the source text
    does not match with [TS] true, so the retry changes no code. -/
theorem no_retry {XT : Ext} {D' : DeclOracle} {κ' : Kind} (hA : Answers S XT) (ho : Open S XT D' t κ')
    (h : SnippetTag S t u) (hn : NameRead S XT u v) (hx : XT .snippetParameters v = none) :
    ¬ TypeScriptText S X XT := by
  obtain ⟨i₁, q, h1, h2, h3, h4, h5⟩ := hn
  obtain ⟨e, he, -⟩ := snippet_opening (XTs := none) hA ho h.tag h.lit (.params h1 h2 h3 h4 h5 hx)
  rintro ⟨Γ, ts, hm, -⟩
  have := (syntaxErrorBlk_none_iff S XT none D' hA.sound).mpr ⟨Γ, hm.toMatch⟩
  rw [this] at he; cases he

/-- What is wrong with the signature at `v` when it is read with [TS] true by the parser `PT`
    (sec-externalsnippetparameters steps 1 to 4): no `(` where the parameter list is expected, or a
    parameter list that the parser does not accept. -/
def NoSignature (S : Array Nat) (PT : Parser) (v : Nat) : Prop :=
  ∃ w, ParenAt S true v w ∧ (S[w]? ≠ some 40 ∨ PT.parameters (w + 1) = none)

theorem NoSignature.none {XT : Ext} {PT : Parser} (h : NoSignature S PT v) (hP : ParametersBy S true XT PT) :
    XT .snippetParameters v = none := by
  obtain ⟨w, hw, h⟩ := h
  refine paren_none hP hw ?_
  rintro e ⟨m, h6, h7, h8, -⟩
  obtain rfl := h6.unique (paren_run hw)
  rcases h with h | h
  · exact h h7
  · rw [h] at h8; cases h8

/-- When [TS] is false, that the signature is not one with [TS] true either, at a tag that is also
    reached with [TS] true (notation.syntax-error.ts-retry). When [TS] is true there is no second match. -/
def AlsoBad (S : Array Nat) (XTs : Option Ext) (PT : Parser) (t u v : Nat) : Prop :=
  ∀ XT, XTs = some XT → Answers S XT ∧ ParametersBy S true XT PT ∧ (∃ D' κ', Open S XT D' t κ') ∧
    NameRead S XT u v ∧ NoSignature S PT v

theorem CodeOrRetry.exact {PT : Parser} (x : CodeOrRetry S X XTs D c) (h : SnippetTag S t u)
    (hb : AlsoBad S XTs PT t u v) : (syntaxErrorBlk S X XTs D).map (·.code) = some c := by
  rcases x with ⟨-, XT, h1, h2⟩ | ⟨h1, -⟩
  · obtain ⟨hA, hP, ⟨D', κ', ho⟩, hn, hs⟩ := hb XT h1
    exact absurd h2 (no_retry hA ho h hn (hs.none hP))
  · exact h1

/-- **snippet.syntax.parameters-required, without exception**: when no `(` is where the parameter list is
    expected, neither for [TS] nor for the second match (as in `{#snippet foo}`), the code is
    `expected_token`, whatever TypeScript syntax the rest of the source text has. -/
theorem snippet_parameters_required_exact {PT : Parser} (hA : Answers S X)
    (hT : ∀ XT, XTs = some XT → ExtSound External.mayBeEmpty S XT)
    (hP : ParametersBy S XTs.isNone X P) (ho : Open S X D t κ) (h : SnippetTag S t u) (hn : NameRead S X u v)
    (hw : ParenAt S XTs.isNone v w) (h40 : S[w]? ≠ some 40) (hb : AlsoBad S XTs PT t u v) :
    (syntaxErrorBlk S X XTs D).map (·.code) = some "expected_token" :=
  (snippet_parameters_required hA hT hP ho h hn hw h40).exact h hb

/-- **snippet.syntax.parameters-invalid, without a closing `)`, without exception**: when the parser accepts the
    list neither for [TS] nor for the second match, the code is `expected_token`. -/
theorem snippet_parameters_unclosed_exact {PT : Parser} (hA : Answers S X)
    (hT : ∀ XT, XTs = some XT → ExtSound External.mayBeEmpty S XT)
    (hP : ParametersBy S XTs.isNone X P) (ho : Open S X D t κ) (h : SnippetTag S t u) (hn : NameRead S X u v)
    (hw : ParenAt S XTs.isNone v w) (h40 : S[w]? = some 40)
    (hc : ¬ ∃ e, Balanced S (w + 1) e ∧ S[e]? = some 41) (hbad : P.parameters (w + 1) = none)
    (hb : AlsoBad S XTs PT t u v) : (syntaxErrorBlk S X XTs D).map (·.code) = some "expected_token" :=
  (snippet_parameters_unclosed hA hT hP ho h hn hw h40 hc hbad).exact h hb

/-- **Type parameters that are not closed** (sec-externalsnippetparameters step 2, block.eof-in-tag): with [TS]
    true, a `<` after the name whose `>` bracket matching does not find is rejected with the code of bracket
    matching: `unexpected_eof` at the end of the source text, `unterminated_string_constant` when that is
    inside a literal, and `expected_token` for a mismatch inside a template literal. -/
theorem snippet_type_parameters_unclosed {o : BracketEnd} (hA : Answers S X) (hP : ParametersBy S true X P)
    (ho : Open S X D t κ) (h : SnippetTag S t u) (hn : NameRead S X u v) (h60 : S[v]? = some 60)
    (hb : Brackets S (v + 1) [.angle] o) (hc : ∀ k, o ≠ .closed k) :
    (syntaxErrorBlk S X none D).map (·.code) = some o.code := by
  obtain ⟨i₁, q, h1, h2, h3, h4, h5⟩ := hn
  have hx : X .snippetParameters v = none := by
    cases hx : X .snippetParameters v with
    | none => rfl
    | some e =>
      rw [hP, externalSnippetParameters_iff] at hx
      rcases hx with ⟨h6, -⟩ | ⟨-, c, h6, -⟩
      · exact absurd ⟨rfl, h60⟩ h6
      · rw [hb.scan (S.size + 1) (by omega)] at h6
        cases o with
        | closed k => exact absurd rfl (hc k)
        | _ => cases h6
  have hr := snippet_opening (XTs := none) (D := D) hA ho h.tag h.lit (.params h1 h2 h3 h4 h5 hx)
  have hcode : extCode S X true .snippetParameters v = o.code := by
    unfold extCode
    simp only [cpAt_some h60, hb.scan (S.size + 1) (by omega)]
    cases o with
    | closed k => exact absurd rfl (hc k)
    | _ => rfl
  rw [show (none : Option Ext).isNone = true from rfl, hcode] at hr
  exact hr.code_ts

/-- **Every signature is in one of the cases** (sec-externalsnippetparameters): where the text after the name and
    white space begins, either the place of the `(` is determined (`ParenAt`), and there is no `(`, or
    a `(` with or without its `)`; or [TS] is true and the type parameters are not closed. So the theorems
    snippet_parameters_required, snippet_parameters_invalid, snippet_parameters_unclosed and
    snippet_type_parameters_unclosed cover every signature that the parser does not accept. -/
theorem signature_total (S : Array Nat) (ts : Bool) (hv : ¬ WsAt S v) :
    (∃ w, ParenAt S ts v w ∧ (S[w]? ≠ some 40 ∨ S[w]? = some 40 ∧
      ((∃ e, Balanced S (w + 1) e ∧ S[e]? = some 41) ∨ ¬ ∃ e, Balanced S (w + 1) e ∧ S[e]? = some 41))) ∨
    ts = true ∧ S[v]? = some 60 ∧ ∃ o, Brackets S (v + 1) [.angle] o ∧ ∀ k, o ≠ .closed k := by
  have split : ∀ w, S[w]? ≠ some 40 ∨ S[w]? = some 40 ∧
      ((∃ e, Balanced S (w + 1) e ∧ S[e]? = some 41) ∨ ¬ ∃ e, Balanced S (w + 1) e ∧ S[e]? = some 41) := fun w =>
    (Classical.em (S[w]? = some 40)).elim (fun h => .inr ⟨h, Classical.em _⟩) .inl
  by_cases h : ts = true ∧ S[v]? = some 60
  · obtain ⟨o, hb⟩ := Brackets.total S _ (v + 1) [.angle] (Nat.le_refl _) (by simp) (by simp [isBracket])
    by_cases hc : ∃ k, o = .closed k
    · obtain ⟨k, rfl⟩ := hc
      obtain ⟨w, hw⟩ := exists_run (S := S) (k + 1)
      exact .inl ⟨_, .typed h.1 h.2 hb hw, split _⟩
    · exact .inr ⟨h.1, h.2, o, hb, fun k hk => hc ⟨k, hk⟩⟩
  · refine .inl ⟨v, .plain ?_ hv, split v⟩
    cases ts with
    | false => exact .inr rfl
    | true => exact .inl fun h' => h ⟨rfl, h'⟩

end SvelteSyntax.Pkg10TemplateTags02
