/-
  Annex D.4 (SvelteSyntax), work package 02-markup-01: the requirements of chapter 02 about syntax
  errors in start tags, attributes, attribute values, expression tags, end tags and unclosed
  elements. The form of the statements is that of `Pkg02Markup01Codes.lean`.
-/
import SvelteSyntax.Pkg02Markup01Codes

namespace SvelteSyntax.Pkg02Markup01

open SvelteCore SvelteSyntax SvelteSyntax.Generated SvelteSyntax.Errors SvelteSyntax.Full
  SvelteSyntax.RowsFail SvelteSyntax.Pkg00Front01

variable {S : Array Nat} {X : Ext}

/-! ## Start tags: the missing `>` and the lone `/` -/

/-- What follows a start tag in the productions of elements (sec-elements-syntax): `/>` or `>`, an
    optional `/` and `>`, or `>`. -/
def startTagEnd : Expr → Bool
  | .choice (.lit [47, 62] false) (.seq (.lit [62] false) _) => true
  | .seq (.opt (.lit [47] false)) (.lit [62] false) => true
  | .seq (.lit [62] false) _ => true
  | _ => false

/-- Whether an expression that begins with `StartTag` is followed by `startTagEnd`. -/
def endsStartTag : Expr → Bool
  | .seq (.ref 55) t => startTagEnd t
  | _ => true

/-- In every element production, `StartTag` is followed by its `>` or `/>` (sec-elements-syntax). -/
theorem startTag_shape : ∀ k ∈ elementProductions, ∀ b, grammar.rules[k]? = some b →
    ∀ t, .seq (.ref 55) t ∈ subs b → startTagEnd t = true := by
  have h : (elementProductions.all fun k => ((grammar.rules[k]?.map subs).getD []).all
      endsStartTag) = true := by decide +kernel
  intro k hk b hb t ht
  have := List.all_eq_true.mp h k hk
  rw [hb] at this
  exact List.all_eq_true.mp this _ ht

/-- **markup.error.expected-token**, the `>` or `/>` of a start tag: where Match reads the start tag
    of an element (`k` is `RegularElement`, `RegularElementOmittedEnd`, `ComponentElement` or
    `SpecialElementTag`) and `StartTag` ends at `u` before the end of the source text, but the code
    point at `u` is neither `>` nor `/`, the source text stops there and the code is
    `expected_token`. -/
theorem startTag_end_missing (hX : ExtSound External.mayBeEmpty S X) (XTs : Option Ext)
    {D : DeclOracle} {k i s t j Δ u Δ'} (hk : k ∈ elementProductions)
    (h : Reaches S X ((k, i) :: s) (.seq (.ref NT.StartTag) t) j Δ)
    (hm : Match grammar S X (.ref NT.StartTag) j Δ (some (u, Δ'))) (hu : u < S.size)
    (h1 : S[u]? ≠ some 62) (h2 : S[u]? ≠ some 47) (hs : StopsAt S X u)
    (ho : OneError S X D u 11) :
    syntaxCode S X XTs D = some (withRetry S X XTs "expected_token") := by
  obtain ⟨b, hb, hsub⟩ := h.shape
  have hshape := startTag_shape k hk b hb t hsub
  have hr := h.next hm
  have hf : FailsIn S X u ((k, i) :: s) (.lit [47, 62] 0) ∨ FailsIn S X u ((k, i) :: s) (.lit [62] 0) := by
    unfold startTagEnd at hshape
    split at hshape
    · exact .inl (hr.left.litFails h2)
    · exact .inr ((hr.next (.optNone (match_one_none h2 _))).litFails h1)
    · exact .inr (hr.first.litFails h1)
    · cases hshape
  have hc : elementProductions.contains k = true := by simpa using hk
  rcases hf with hf | hf
  all_goals
    refine code_of_failure hX hs ho (n := 11) rfl hf (fun L => by
      simp only [startTagEndRule, hu, hc]; rfl) (fun y c' h' => ?_)
    unfold startTagEndRule at h'
    split at h'
    · split at h' <;> simp_all
    · cases h'

theorem rule_item : grammar.rules[NT.StartTagItem]? = some rule56 := by decide +kernel
theorem rule_tagComment : grammar.rules[NT.StartTagComment]? = some rule57 := by decide +kernel
theorem rule_attribute : grammar.rules[NT.Attribute]? = some rule58 := by decide +kernel
theorem rule_shorthand : grammar.rules[NT.AttributeShorthand]? = some rule59 := by decide +kernel
theorem rule_value : grammar.rules[NT.AttributeValue]? = some rule62 := by decide +kernel

/-- A `/` in a start tag begins an item only as `//` or `/*` (sec-attributes-syntax). -/
theorem slash_item (hX : ExtSound External.mayBeEmpty S X) {i : Nat} (hi : S[i]? = some 47)
    (h1 : S[i + 1]? ≠ some 47) (h2 : S[i + 1]? ≠ some 42) (Γ : Env) :
    Match grammar S X (.ref NT.StartTagItem) i Γ none := by
  have hl : ∀ {d cps}, S[i + 1]? ≠ some d → Match grammar S X (.lit (47 :: d :: cps) false) i Γ none := by
    intro d cps hd
    refine match_lit_none ?_ Γ
    unfold litAt litAt
    rw [hi]
    cases hs : S[i + 1]? with
    | none => simp
    | some e => rw [hs] at hd; have : e ≠ d := fun hh => hd (hh ▸ rfl); simp [this]
  refine .ref (r := none) rule_item (.choiceNext ?_ ?_)
  · exact .ref (r := none) rule_tagComment (.choiceNext (.seqFail (hl h1)) (.seqFail (hl h2)))
  · exact fails_of_text hX (text_one hi) 40 (by decide +kernel) Γ

/-- **markup.self-closing.space**: a `/` in a start tag that is followed neither by `>` (nor by `/`
    or `*`, which begin a comment in the tag) ends no start tag: no item begins there, and neither
    `/>`, nor `>`, nor `"/"? ">"` matches there. -/
theorem slash_ends_nothing (hX : ExtSound External.mayBeEmpty S X) {i : Nat} (hi : S[i]? = some 47)
    (h0 : S[i + 1]? ≠ some 62) (h1 : S[i + 1]? ≠ some 47) (h2 : S[i + 1]? ≠ some 42) (Γ : Env)
    {t : Expr} (ht : startTagEnd t = true) :
    Match grammar S X (.ref NT.StartTagItem) i Γ none ∧ Match grammar S X t i Γ none := by
  refine ⟨slash_item hX hi h1 h2 Γ, ?_⟩
  have hgt : Match grammar S X (.lit [62] false) i Γ none := match_one_none (by rw [hi]; decide) Γ
  unfold startTagEnd at ht
  split at ht
  · refine .choiceNext (match_lit_none ?_ Γ) (.seqFail hgt)
    unfold litAt litAt
    rw [hi]
    cases hs : S[i + 1]? with
    | none => simp
    | some e => rw [hs] at h0; have : e ≠ 62 := fun hh => h0 (hh ▸ rfl); simp [this]
  · exact .seqOk (.optOk (match_one hi Γ)) (match_one_none h0 Γ)
  · exact .seqFail hgt
  · cases ht

/-- **markup.self-closing.space, markup.error.expected-token**: where an item of a start tag is read
    at a `/` that is followed neither by `/` nor by `*`, and the source text stops after it (it
    does unless `>` follows, `slash_ends_nothing`), the code is `expected_token`. In particular a
    start tag that ends in `/`, white space and `>` has this code. -/
theorem slash_space (hX : ExtSound External.mayBeEmpty S X) (XTs : Option Ext) {D : DeclOracle}
    {s i Δ} (h : Reaches S X s (.ref NT.StartTagItem) i Δ) (hi : S[i]? = some 47)
    (h1 : S[i + 1]? ≠ some 47) (hs : StopsAt S X (i + 1))
    (ho : OneError S X D (i + 1) 8) :
    syntaxCode S X XTs D = some (withRetry S X XTs "expected_token") := by
  have hc := (h.call rule_item).left
  have hst := hc.notStyle (by decide)
  have hf := (hc.call rule_tagComment).left.first.fails (.lit (by
    unfold litStep litAt litAt; rw [hi]
    cases hs : S[i + 1]? with
    | none => simp
    | some d => rw [hs] at h1; have : d ≠ 47 := fun hh => h1 (hh ▸ rfl); simp [this]))
  rw [litK_one (by simpa [inStyle, show NT.StartTagComment ≠ NT.StyleElement by decide] using hst) hi h1] at hf
  refine code_of_failure hX hs ho (n := 8) rfl hf (fun L => by simp [slashRule]) (fun y c' h' => ?_)
  unfold slashRule at h'
  split at h'
  · split at h' <;> simp_all
  · cases h'

/-! ## Attributes -/

/-- An attribute name without a value that is followed by a quote is not an attribute
    (attr.syntax.quote-without-equals), and a path fails at the quote. -/
theorem quote_not_attribute {i j u : Nat} {Γ Γ₁ : Env} (hi : S[i]? ≠ some 123)
    (hn : Match grammar S X (.ref NT.AttributeName) i Γ (some (j, Γ₁))) (hw : WsRun S j u)
    (hq : S[u]? = some 34 ∨ S[u]? = some 39) :
    Match grammar S X (.ref NT.Attribute) i Γ none := by
  have hnb : Match grammar S X (.not (.lit [123] false)) i Γ (some (i, Γ)) := by
    simpa using Match.not (match_one_none (X := X) hi Γ)
  have heq : S[u]? ≠ some 61 := by rcases hq with h | h <;> rw [h] <;> decide
  have hquote : Match grammar S X (.cls false [(34, 34), (39, 39)]) u Γ₁ (some (u + 1, Γ₁)) := by
    have := @Match.cls grammar S X false [(34, 34), (39, 39)] u Γ₁
    rcases hq with h | h <;> simpa [clsStep, h, inRanges] using this
  refine .ref (r := none) rule_attribute (.choiceNext ?_ (.seqOk hnb (.seqOk hn (.seqOk (match_ws hw _)
    (.choiceNext (.seqFail (match_one_none heq _)) (by simpa using Match.not hquote))))))
  exact .ref (r := none) rule_shorthand (.seqFail (match_one_none hi Γ))

/-- **attr.syntax.quote-without-equals** (also markup.error.expected-token, the missing `=`): an
    attribute name (not a `{`) at `i` followed, after optional white space, by `"` or `'` at `u`,
    where an attribute is read: where the source text stops at the quote, the code is
    `expected_token`. -/
theorem quote_without_equals (hX : ExtSound External.mayBeEmpty S X) (XTs : Option Ext)
    {D : DeclOracle} {s i j u Δ Δ'} (h : Reaches S X s (.ref NT.Attribute) i Δ)
    (hi : S[i]? ≠ some 123) (hn : Match grammar S X (.ref NT.AttributeName) i Δ (some (j, Δ')))
    (hw : WsRun S j u) (hq : S[u]? = some 34 ∨ S[u]? = some 39) (hs : StopsAt S X u)
    (ho : OneError S X D u 10) :
    syntaxCode S X XTs D = some (withRetry S X XTs "expected_token") := by
  have hnb : Match grammar S X (.not (.lit [123] false)) i Δ (some (i, Δ)) := by
    simpa using Match.not (match_one_none (X := X) hi Δ)
  have heq : S[u]? ≠ some 61 := by rcases hq with h | h <;> rw [h] <;> decide
  have hquote : Match grammar S X (.cls false [(34, 34), (39, 39)]) u Δ' (some (u + 1, Δ')) := by
    have := @Match.cls grammar S X false [(34, 34), (39, 39)] u Δ'
    rcases hq with h | h <;> simpa [clsStep, h, inRanges] using this
  have hsh : Match grammar S X (.ref NT.AttributeShorthand) i Δ none :=
    .ref (r := none) rule_shorthand (.seqFail (match_one_none hi Δ))
  have hf := (((((h.call rule_attribute).right hsh).next hnb).next hn).next (match_ws hw _)).right
    (.seqFail (match_one_none heq _)) |>.fails (.not hquote)
  have hcp : (cpAt S u == 34 || cpAt S u == 39) = true := by
    rcases hq with h | h <;> simp [cpAt_some h]
  refine code_of_failure hX hs ho (n := 10) rfl hf (fun L => by simp [quoteRule, hcp])
    (fun y c' h' => ?_)
  unfold quoteRule at h'
  split at h'
  · split at h' <;> simp_all
  · cases h'

/-- What the clause of `@UnicodeIDStart` says about ASCII (sec-external-nonterminals): it matches one
    code point, and among the ASCII code points only letters. -/
def AsciiStart (S : Array Nat) (X : Ext) : Prop :=
  ∀ q r, X .unicodeIDStart q = some r → r = q + 1 ∧ ∃ c, S[q]? = some c ∧ c < 0x110000 ∧
    (c < 128 → isAsciiLetter c = true)

theorem rule_identifier : grammar.rules[NT.Identifier]? = some rule2 := by decide +kernel
theorem rule_identifierStart : grammar.rules[NT.IdentifierStart]? = some rule3 := by decide +kernel

/-- No identifier begins where no identifier start is (sec-identifier-syntax). -/
theorem identifier_none (hX : ExtSound External.mayBeEmpty S X) (hU : AsciiStart S X) {v : Nat}
    (hv : v ≤ S.size) (h : isIdentifierStartAt S X v = false) (Γ : Env) :
    Match grammar S X (.ref NT.Identifier) v Γ none := by
  have hc : ∀ c, c < 128 → (isAsciiLetter c || c == 36 || c == 95) = true → S[v]? ≠ some c := by
    intro c h1 h2 h3
    unfold isIdentifierStartAt at h
    simp only [cpAt_some h3, h1, ite_true] at h
    rw [h] at h2; cases h2
  have hu : X .unicodeIDStart v = none := by
    cases hx : X .unicodeIDStart v with
    | none => rfl
    | some r =>
      exfalso
      obtain ⟨rfl, c, h1, h3, h2⟩ := hU v r hx
      by_cases hlt : c < 128
      · exact hc c hlt (by simp [h2 hlt]) h1
      · unfold isIdentifierStartAt at h
        simp only [cpAt_some h1, hlt, ite_false, hx, beq_self_eq_true, Bool.and_true,
          bne_eq_false_iff_eq] at h
        omega
  have hst : Match grammar S X (.ref NT.IdentifierStart) v Γ none := by
    refine .ref (r := none) rule_identifierStart (.choiceNext ?_ (.choiceNext
      (match_one_none (hc 36 (by omega) (by decide)) Γ) (match_one_none (hc 95 (by omega) (by decide)) Γ)))
    have := @Match.ext grammar S X .unicodeIDStart v Γ
    rwa [hu] at this
  obtain ⟨r, hr, -⟩ := Match.total grammar_wellFormed hX (n := NT.Identifier) (by decide +kernel) hv Γ
  generalize he : Expr.ref NT.Identifier = e at hr
  cases hr with
  | @ref _ _ _ _ r0 hk hm =>
    cases he
    rw [rule_identifier] at hk; cases hk
    cases hm with
    | seqFail hn => exact .ref (r := none) rule_identifier (.seqFail hn)
    | seqOk h1 h2 =>
      have hΓ := noCap_env h1 (by rfl) _ _ rfl
      have hj : ∀ {e i Γ j Δ}, Match grammar S X (.not e) i Γ (some (j, Δ)) → j = i := by
        intro e i Γ j Δ h
        generalize hr : some (j, Δ) = r at h
        cases h with
        | @not _ _ _ r _ => cases r <;> simp at hr; exact hr.1
      cases hj h1; subst hΓ
      exact .ref (r := none) rule_identifier (.seqOk h1 (.seqFail hst))
  | _ => cases he

/-- **attr.syntax.shorthand-invalid**, the error: at a `{` in a start tag that is not followed, after
    optional white space, by `...`, `@attach` or an identifier, no item of a start tag matches. -/
theorem empty_shorthand_none (hX : ExtSound External.mayBeEmpty S X) (hU : AsciiStart S X) {i v : Nat}
    (hi : S[i]? = some 123) (hw : WsRun S (i + 1) v) (h1 : hasAt S v "..." = false)
    (h2 : hasAt S v "@attach" = false) (h3 : isIdentifierStartAt S X v = false) (Γ : Env) :
    Match grammar S X (.ref NT.StartTagItem) i Γ none := by
  have e1 : ("...".toList.map Char.toNat) = [46, 46, 46] := by decide
  have e2 : ("@attach".toList.map Char.toNat) = [64, 97, 116, 116, 97, 99, 104] := by decide
  rw [hasAt_eq, e1] at h1
  rw [hasAt_eq, e2] at h2
  have hv : v ≤ S.size := by
    rcases Nat.lt_or_ge (i + 1) v with h | h
    · obtain ⟨c, hc, -⟩ := hw.2.1 (v - 1) (by omega) (by omega)
      have := (Array.getElem?_eq_some_iff.mp hc).1; omega
    · have := (Array.getElem?_eq_some_iff.mp hi).1; omega
  have r110 : grammar.rules[NT.AttachTag]? = some rule110 := by decide +kernel
  have r61 : grammar.rules[NT.SpreadAttribute]? = some rule61 := by decide +kernel
  have hb := match_one (X := X) hi Γ
  have hws := match_ws (X := X) hw Γ
  refine .ref (r := none) rule_item (.choiceNext ?_ (.choiceNext ?_ (.choiceNext ?_ (.choiceNext ?_ ?_))))
  · exact fails_of_text hX (text_one hi) 40 (by decide +kernel) Γ
  · exact .ref (r := none) r110 (.seqOk hb (.seqOk hws (.seqFail (match_lit_none h2 Γ))))
  · exact .ref (r := none) r61 (.seqOk hb (.seqOk hws (.seqFail (match_lit_none h1 Γ))))
  · exact fails_of_text hX (text_one hi) 40 (by decide +kernel) Γ
  · refine .ref (r := none) rule_attribute (.choiceNext (.ref (r := none) rule_shorthand
      (.seqOk hb (.seqOk hws (.seqFail (identifier_none hX hU hv h3 Γ))))) (.seqFail ?_))
    simpa using Match.not hb

/-- **attr.syntax.shorthand-invalid**, `attribute_empty_shorthand`: where an item of a start tag is
    read at a `{` that is not followed, after optional white space, by `...`, `@attach` or an
    identifier, and the source text stops there, the code is `attribute_empty_shorthand`. -/
theorem empty_shorthand (hX : ExtSound External.mayBeEmpty S X) (XTs : Option Ext) {D : DeclOracle}
    {s i v Δ} (h : Reaches S X s (.ref NT.StartTagItem) i Δ) (hi : S[i]? = some 123)
    (hw : WsRun S (i + 1) v) (h1 : hasAt S v "..." = false) (h2 : hasAt S v "@attach" = false)
    (h3 : isIdentifierStartAt S X v = false) (hs : StopsAt S X v) (ho : OneError S X D v 7) :
    syntaxCode S X XTs D = some "attribute_empty_shorthand" := by
  have r110 : grammar.rules[NT.AttachTag]? = some rule110 := by decide +kernel
  have hc := ((h.call rule_item).right (fails_of_text hX (text_one hi) 40 (by decide +kernel) Δ)).left
  have hf := (((hc.call r110).next (match_one hi Δ)).first).wsFails hw
  have he : emptyShorthandAt S X i = true := by
    simp [emptyShorthandAt, afterWs_eq hw, cpAt_some hi, h1, h2, h3]
  rw [← withRetry_other (S := S) (X := X) XTs (c := "attribute_empty_shorthand") (by decide) (by decide)]
  refine code_of_failure hX hs ho (n := 7) rfl hf (fun L => ?_) (fun y c' h' => ?_)
  · have : ((((0, i + 1) :: (NT.AttachTag, i) :: (NT.StartTagItem, i) :: s).any
        fun (k, s) => k == NT.StartTagItem && emptyShorthandAt S X s)) = true :=
      List.any_eq_true.mpr ⟨(NT.StartTagItem, i), by simp, by simp [he]⟩
    simp only [shorthandRule]
    exact ite_eq_left this
  · unfold shorthandRule at h'; split at h' <;> simp_all

/-- A reserved word: the lookahead of `Identifier` (sec-identifier-syntax) matches at `v`, that is, one
    of the reserved words is there and no identifier part follows it. -/
def ReservedAt (S : Array Nat) (X : Ext) (v : Nat) (Γ : Env) : Prop :=
  ∃ r, Match grammar S X (.seq (.ref NT.IdentifierReservedWord) (.not (.ref NT.IdentifierPart))) v Γ (some r)

/-- **attr.syntax.shorthand-invalid**, a reserved word: where a shorthand is read at a `{` followed,
    after optional white space, by a reserved word, it does not match, and where the source text
    stops there the code is `unexpected_reserved_word`. -/
theorem reserved_shorthand (hX : ExtSound External.mayBeEmpty S X) (XTs : Option Ext)
    {D : DeclOracle} {s i v Δ} (h : Reaches S X s (.ref NT.AttributeShorthand) i Δ)
    (hi : S[i]? = some 123) (hw : WsRun S (i + 1) v) (hr : ReservedAt S X v Δ) :
    Match grammar S X (.ref NT.AttributeShorthand) i Δ none ∧
    (StopsAt S X v → OneError S X D v 6 →
      syntaxCode S X XTs D = some "unexpected_reserved_word") := by
  obtain ⟨⟨r, Θ⟩, hr⟩ := hr
  have hb := match_one (X := X) hi Δ
  have hws := match_ws (X := X) hw Δ
  have hnot : Match grammar S X (.not (.seq (.ref 5) (.not (.ref 4)))) v Δ none := by
    simpa using Match.not hr
  refine ⟨.ref (r := none) rule_shorthand (.seqOk hb (.seqOk hws (.seqFail
    (.ref (r := none) rule_identifier (.seqFail hnot))))), fun hs ho => ?_⟩
  have hf := (((((h.call rule_shorthand).next hb).next hws).first.call rule_identifier).first).fails
    (.not hr)
  rw [← withRetry_other (S := S) (X := X) XTs (c := "unexpected_reserved_word") (by decide) (by decide)]
  refine code_of_failure hX hs ho (n := 6) rfl hf (fun L => by simp [reservedRule]) (fun y c' h' => ?_)
  unfold reservedRule at h'
  split at h'
  · split at h' <;> simp_all
  · cases h'

/-- **attr.syntax.shorthand-invalid, markup.error.expected-token**, the missing `}` of a shorthand: where
    a shorthand is read at a `{` followed, after optional white space, by an identifier that ends at
    `j`, and the code point after it and optional white space (at `u`) is not `}`, the shorthand
    does not match, and where the source text stops there the code is `expected_token`. -/
theorem shorthand_brace (hX : ExtSound External.mayBeEmpty S X) (XTs : Option Ext)
    {D : DeclOracle} {s i v j u Δ Δ'} (h : Reaches S X s (.ref NT.AttributeShorthand) i Δ)
    (hi : S[i]? = some 123) (hw : WsRun S (i + 1) v)
    (hid : Match grammar S X (.ref NT.Identifier) v Δ (some (j, Δ'))) (hw' : WsRun S j u)
    (hu : S[u]? ≠ some 125) :
    Match grammar S X (.ref NT.AttributeShorthand) i Δ none ∧
    (StopsAt S X u → OneError S X D u 3 →
      syntaxCode S X XTs D = some (withRetry S X XTs "expected_token")) := by
  have hb := match_one (X := X) hi Δ
  have hws := match_ws (X := X) hw Δ
  have hws' := match_ws (X := X) hw' Δ'
  refine ⟨.ref (r := none) rule_shorthand (.seqOk hb (.seqOk hws (.seqOk hid (.seqOk hws'
    (match_one_none hu Δ'))))), fun hs ho => ?_⟩
  have hf := ((((h.call rule_shorthand).next hb).next hws).next hid).next hws' |>.litFails hu
  refine code_of_failure hX hs ho (n := 3) rfl hf (fun L => by simp [braceRule]) (fun y c' h' => ?_)
  unfold braceRule at h'
  split at h'
  · split at h' <;> simp_all
  · cases h'

/-! ## Attribute values -/

/-- **attr.value.empty-unquoted**: where an attribute value is read (after `=` and white space) at a
    code point that begins none, that is `=`, `<`, `>` or a backtick (at `>`, the value is missing),
    no value matches, and where the source text stops there the code is `expected_attribute_value`. -/
theorem empty_value (hX : ExtSound External.mayBeEmpty S X) (XTs : Option Ext) {D : DeclOracle}
    {s v c Δ} (h : Reaches S X s (.ref NT.AttributeValue) v Δ) (hv : S[v]? = some c)
    (hc : c ∈ [60, 61, 62, 96]) :
    Match grammar S X (.ref NT.AttributeValue) v Δ none ∧
    (StopsAt S X v → OneError S X D v 9 →
      syntaxCode S X XTs D = some "expected_attribute_value") := by
  constructor
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
    rcases hc with rfl | rfl | rfl | rfl <;>
      exact fails_of_text hX (text_one hv) 40 (by decide +kernel) Δ
  · intro hs ho
    have h47 : S[v]? ≠ some 47 := by
      rw [hv]; intro hh; cases hh; revert hc; decide
    have hf := (h.call rule_value).left.first.litFails h47
    have hsz := (Array.getElem?_eq_some_iff.mp hv).1
    rw [← withRetry_other (S := S) (X := X) XTs (c := "expected_attribute_value") (by decide) (by decide)]
    refine code_of_failure hX hs ho (n := 9) rfl hf (fun L => by simp [valueRule, inside, hsz])
      (fun y c' h' => ?_)
    unfold valueRule at h'; split at h' <;> simp_all

/-- The code of a block or special tag where a value has an expression (attr.value.block,
    markup.textarea.block). -/
def placementCode (c : Nat) : String :=
  if c = 35 then "block_invalid_placement" else "tag_invalid_placement"

/-- **attr.value.block, markup.textarea.block**: where an expression chunk is read (in an attribute
    value or in the content of a `textarea`, the only places of `AttributeValueExpression`) at `{#`
    or `{@`, and the source text stops there, the code is `block_invalid_placement` for `{#` and
    `tag_invalid_placement` for `{@`. -/
theorem chunk_placement (hX : ExtSound External.mayBeEmpty S X) (XTs : Option Ext) {D : DeclOracle}
    {s t c Δ} (h : Reaches S X s (.ref NT.AttributeValueExpression) t Δ) (ht : S[t]? = some 123)
    (hc : S[t + 1]? = some c) (hc' : c = 35 ∨ c = 64) (hs : StopsAt S X (t + 1))
    (ho : OneError S X D (t + 1) 2) : syntaxCode S X XTs D = some (placementCode c) := by
  have hw : WsRun S (t + 1) (t + 1) := wsRun_empty hc (by rcases hc' with rfl | rfl <;> decide)
  have hf := ((h.call rule_valueExpression).next (match_one ht Δ)).first.wsFails hw
  have hn : placementCode c ≠ "expected_token" ∧ placementCode c ≠ "js_parse_error" := by
    rcases hc' with rfl | rfl <;> decide
  rw [← withRetry_other (S := S) (X := X) XTs hn.1 hn.2]
  refine code_of_failure hX hs ho (n := 2) rfl hf (fun L => ?_) (fun y c' h' => ?_)
  · rcases hc' with rfl | rfl <;>
      simp [placementRule, inside, cpAt_some ht, cpAt_some hc, placementCode]
  · unfold placementRule at h'
    rcases hc' with rfl | rfl <;> simp only [cpAt_some hc] at h' <;> split at h' <;>
      simp_all [placementCode]

/-- **markup.textarea.block**: the content of a `textarea` that begins at `j` ends at `t` at `{#` or
    `{@` (its chunks and text before `t` match): `chunk_placement` applies at `t`. -/
theorem textarea_block (hX : ExtSound External.mayBeEmpty S X) (XTs : Option Ext) {D : DeclOracle}
    {s j t c Δ Δ'} (h : Reaches S X s (.ref NT.RegularElementTextareaContent) j Δ)
    (hm : Match grammar S X rule32 j Δ (some (t, Δ'))) (ht : S[t]? = some 123)
    (hc : S[t + 1]? = some c) (hc' : c = 35 ∨ c = 64) (hs : StopsAt S X (t + 1))
    (ho : OneError S X D (t + 1) 2) : syntaxCode S X XTs D = some (placementCode c) :=
  chunk_placement hX XTs ((h.call rule_textarea).starEnd hm).left ht hc hc' hs ho

/-- **attr.value.block**: the chunks of an attribute value. A value that begins at `v` with `{`, and a
    quoted value whose chunks and text before `t` match, read the chunk at `t`
    (`AttributeValueExpression`), so that `chunk_placement` applies there. -/
theorem value_chunk {s v t q Δ Δ'} (h : Reaches S X s (.ref NT.AttributeValue) v Δ)
    (hq : q = 34 ∨ q = 39) (hv : S[v]? = some q)
    (hm : Match grammar S X (.star (.choice (.ref 64) (.cls true [(q, q), (123, 123)]))) (v + 1) Δ
      (some (t, Δ'))) :
    Reaches S X ((NT.AttributeValue, v) :: s) (.ref NT.AttributeValueExpression) t Δ' ∧
    (t = S.size → EndsInside S X NT.AttributeValue v) := by
  have h' := h.call rule_value
  have h47 : S[v]? ≠ some 47 := by rcases hq with rfl | rfl <;> rw [hv] <;> decide
  have hs1 : Match grammar S X (.seq (.lit [47] false) (.and (.lit [62] false))) v Δ none :=
    .seqFail (match_one_none h47 Δ)
  have key : ∃ e, Reaches S X ((NT.AttributeValue, v) :: s) (.seq
      (.star (.choice (.ref 64) (.cls true [(q, q), (123, 123)]))) e) (v + 1) Δ := by
    rcases hq with rfl | rfl
    · exact ⟨_, ((h'.right hs1).left).next (match_one hv Δ)⟩
    · exact ⟨_, (((h'.right hs1).right (.seqFail (match_one_none (by rw [hv]; decide) Δ))).left).next
        (match_one hv Δ)⟩
  obtain ⟨e, key⟩ := key
  have hr := (key.first.starEnd hm).left
  refine ⟨hr, ?_⟩
  rintro rfl
  exact ⟨_, _, (hr.call rule_valueExpression).first.litFails
    (by rw [Array.getElem?_eq_none (Nat.le_refl _)]; simp), by simp⟩

/-- **attr.value.block** for an unquoted value: as `value_chunk`, for the first chunk of the value or
    a later one after the parts from `v` to `t`. -/
theorem value_chunk_unquoted {s v t c Δ Δ'} (h : Reaches S X s (.ref NT.AttributeValue) v Δ)
    (hv : S[v]? = some c) (hc : c ∉ [34, 39, 47])
    (hm : Match grammar S X (.star (.choice (.ref 64) (.seq (.not (.ref 63)) (.cls true [(123, 123)]))))
      v Δ (some (t, Δ'))) :
    Reaches S X ((NT.AttributeValue, v) :: s) (.ref NT.AttributeValueExpression) t Δ' ∧
    (t = S.size → EndsInside S X NT.AttributeValue v) := by
  have h' := h.call rule_value
  have hne : ∀ d, d ∈ [34, 39, 47] → S[v]? ≠ some d := by
    intro d hd hh; rw [hv] at hh; cases hh; exact hc hd
  have h4 := (((h'.right (.seqFail (match_one_none (hne 47 (by decide)) Δ))).right
    (.seqFail (match_one_none (hne 34 (by decide)) Δ))).right
    (.seqFail (match_one_none (hne 39 (by decide)) Δ)))
  have h5 := h4.first.step (.plus .here)
  have hr : Reaches S X ((NT.AttributeValue, v) :: s) (.ref NT.AttributeValueExpression) t Δ' := by
    generalize he : some (t, Δ') = r at hm
    cases hm with
    | starDone h => cases he; exact h5.first.left
    | starStep h1 h2 => subst he; exact ((h5.next h1).starEnd h2).left
  refine ⟨hr, ?_⟩
  rintro rfl
  exact ⟨_, _, (hr.call rule_valueExpression).first.litFails
    (by rw [Array.getElem?_eq_none (Nat.le_refl _)]; simp), by simp⟩

/-- **attr.value.eof** (also markup.error.unexpected-eof): a value that is read at `v` and whose text
    and chunks reach the end of the source text, quoted (without the closing quote) or unquoted: the
    code is `unexpected_eof`. -/
theorem value_eof (hX : ExtSound External.mayBeEmpty S X) (XTs : Option Ext) {D : DeclOracle}
    {s v c Δ Δ'} (h : Reaches S X s (.ref NT.AttributeValue) v Δ) (hv : S[v]? = some c) (hc : c ≠ 47)
    (hm : (∃ q, (q = 34 ∨ q = 39) ∧ c = q ∧ Match grammar S X
          (.star (.choice (.ref 64) (.cls true [(q, q), (123, 123)]))) (v + 1) Δ (some (S.size, Δ'))) ∨
        (c ≠ 34 ∧ c ≠ 39 ∧ Match grammar S X
          (.star (.choice (.ref 64) (.seq (.not (.ref 63)) (.cls true [(123, 123)]))))
          v Δ (some (S.size, Δ'))))
    (ho : OneError S X D S.size 16) : syntaxCode S X XTs D = some "unexpected_eof" := by
  refine ends_in_start_tag hX XTs (k := NT.AttributeValue) (i := v) (by decide) ?_ ho
  rcases hm with ⟨q, hq, rfl, hm⟩ | ⟨h1, h2, hm⟩
  · exact (value_chunk h hq hv hm).2 rfl
  · exact (value_chunk_unquoted h hv (by simp [h1, h2, hc]) hm).2 rfl

end SvelteSyntax.Pkg02Markup01
