/-
  Annex D.4 (SvelteSyntax), work package 02-markup-01: the requirements of chapter 02 about
  expression tags, the empty tag name, raw text, end tags, unclosed elements and block tags inside
  elements. The form of the statements is that of `Pkg02Markup01Codes.lean`.
-/
import SvelteSyntax.Pkg02Markup01Tags

namespace SvelteSyntax.Pkg02Markup01

open SvelteCore SvelteSyntax SvelteSyntax.Generated SvelteSyntax.Errors SvelteSyntax.Full
  SvelteSyntax.RowsFail SvelteSyntax.Pkg00Front01

variable {S : Array Nat} {X : Ext}

/-! ## Expressions in braces -/

/-- `AtExpression S X a`: Match reads the expression of an expression tag, of a chunk of an attribute
    value or of the content of a `textarea`, of a spread attribute or of an attach tag, at `a`
    (`expressionTags`, sec-expression-tag-syntax, sec-attributes-syntax). -/
def AtExpression (S : Array Nat) (X : Ext) (a : Nat) : Prop :=
  ∃ k i s t Δ, k ∈ expressionTags ∧ Reaches S X ((k, i) :: s) (.seq (.ext .expression) t) a Δ

theorem rule_tag : grammar.rules[NT.ExpressionTag]? = some rule19 := by decide +kernel
theorem rule_spread : grammar.rules[NT.SpreadAttribute]? = some rule61 := by decide +kernel

/-- An expression tag reads its expression after `{` and white space, unless a reserved start is there
    (sec-expression-tag-syntax). -/
theorem atExpression_tag {s i a Δ} (h : Reaches S X s (.ref NT.ExpressionTag) i Δ)
    (hi : S[i]? = some 123) (hw : WsRun S (i + 1) a)
    (hr : Match grammar S X (.ref NT.ExpressionTagReservedStart) a Δ none) : AtExpression S X a :=
  ⟨NT.ExpressionTag, i, s, _, Δ, by decide, (((h.call rule_tag).next (match_one hi Δ)).next
    (match_ws hw Δ)).next (by simpa using Match.not hr)⟩

/-- A chunk of an attribute value or of the content of a `textarea` reads its expression after `{` and
    white space (sec-attribute-values). -/
theorem atExpression_value {s i a Δ} (h : Reaches S X s (.ref NT.AttributeValueExpression) i Δ)
    (hi : S[i]? = some 123) (hw : WsRun S (i + 1) a) : AtExpression S X a :=
  ⟨NT.AttributeValueExpression, i, s, _, Δ, by decide,
    ((h.call rule_valueExpression).next (match_one hi Δ)).next (match_ws hw Δ)⟩

/-- A spread attribute reads its expression after `...` (sec-attributes-syntax). -/
theorem atExpression_spread {s i a Δ} (h : Reaches S X s (.ref NT.SpreadAttribute) i Δ)
    (hi : S[i]? = some 123) (hw : WsRun S (i + 1) a) (hd : litAt S false [46, 46, 46] a = true) :
    AtExpression S X (a + 3) :=
  ⟨NT.SpreadAttribute, i, s, _, Δ, by decide, (((h.call rule_spread).next (match_one hi Δ)).next
    (match_ws hw Δ)).next (match_lit hd Δ)⟩

/-- Whether an expression that begins with `@Expression` is `@Expression _ "}"`. -/
def closesBrace : Expr → Bool
  | .seq (.ext .expression) (.seq (.ref 0) (.lit [125] false)) => true
  | .seq (.ext .expression) _ => false
  | _ => true

/-- In the four tags, white space and `}` follow the expression. -/
theorem brace_shape {k : Nat} (hk : k ∈ expressionTags) {b : Expr} (hb : grammar.rules[k]? = some b)
    {t : Expr} (ht : .seq (.ext .expression) t ∈ subs b) :
    t = .seq (.ref 0) (.lit [125] false) := by
  have h : (expressionTags.all fun k => ((grammar.rules[k]?.map subs).getD []).all
      closesBrace) = true := by decide +kernel
  have := List.all_eq_true.mp h k hk
  rw [hb] at this
  have := List.all_eq_true.mp this _ ht
  unfold closesBrace at this
  split at this
  · rename_i h; cases h; rfl
  · cases this
  · rename_i h; exact absurd rfl (h _)

/-- **markup.error.expected-token**, the `}` after an expression: where the longest prefix that parses
    as an expression (`@Expression`, sec-externalexpression) at `a` ends at `j`, and the code point
    after it and optional white space (at `u`) is not `}` (or the source text ends there), and the
    source text stops there, the code is `expected_token`. -/
theorem brace_missing (hX : ExtSound External.mayBeEmpty S X) (XTs : Option Ext) {D : DeclOracle}
    {a j u : Nat} (h : AtExpression S X a) (he : X .expression a = some j) (hw : WsRun S j u)
    (hu : S[u]? ≠ some 125) (hs : StopsAt S X u) (ho : OneError S X D u 3) :
    syntaxCode S X XTs D = some (withRetry S X XTs "expected_token") := by
  obtain ⟨k, i, s, t, Δ, hk, h⟩ := h
  obtain ⟨b, hb, hsub⟩ := h.shape
  cases brace_shape hk hb hsub
  have hm : Match grammar S X (.ext .expression) a Δ (some (j, Δ)) := by
    have := @Match.ext grammar S X .expression a Δ
    rwa [he] at this
  have hf := ((h.next hm).next (match_ws hw Δ)).litFails hu
  have hc : expressionTags.contains k = true := by simpa using hk
  refine code_of_failure hX hs ho (n := 3) rfl hf (fun L => by simp only [braceRule, hc]; rfl)
    (fun y c' h' => ?_)
  unfold braceRule at h'
  split at h'
  · split at h' <;> simp_all
  · cases h'

theorem extFailPos_eq {a : Nat} (h : ¬ WsAt S a) : extFailPos S a = a := by
  unfold extFailPos
  have : ((S.extract a S.size).toList.takeWhile isWs) = [] := by
    cases hl : (S.extract a S.size).toList with
    | nil => rfl
    | cons c l =>
      have hc : S[a]? = some c := by
        have h0 : (S.extract a S.size).toList[0]? = some c := by rw [hl]; rfl
        rw [Array.getElem?_toList, Array.getElem?_extract] at h0
        split at h0
        · simpa using h0
        · cases h0
      have : isWs c = false := by
        cases hh : isWs c with
        | false => rfl
        | true => exact absurd (wsAt_iff.mpr (by rw [cpAt_some hc, hh])) h
      simp [this]
  rw [this]; rfl

/-- **markup.error.expression-runs-on, markup.expression-tag.empty**: where the text at `a` has no
    prefix that parses as an expression (`@Expression` does not match there, whatever the reason: the
    following markup is read as its continuation, or there is no expression), the tag does not match
    and, where the source text stops there, the code is `js_parse_error`, not `expected_token`, also
    after the retry of notation.syntax-error.ts-retry. -/
theorem expression_error (hX : ExtSound External.mayBeEmpty S X) (XTs : Option Ext) {D : DeclOracle}
    {a : Nat} (h : AtExpression S X a) (hw : ¬ WsAt S a) (he : X .expression a = none)
    (hs : StopsAt S X a) (ho : OneError S X D a 4) :
    syntaxCode S X XTs D = some "js_parse_error" := by
  obtain ⟨k, i, s, t, Δ, hk, h⟩ := h
  have hf := h.first.fails (.ext he)
  have hp : parserExternal .expression = true := rfl
  rw [hp, ite_eq_left rfl, extFailPos_eq hw] at hf
  rw [← withRetry_js (S := S) (X := X) XTs]
  have hc : expressionTags.contains k = true := by simpa using hk
  refine code_of_failure hX hs ho (n := 4) rfl hf (fun L => by simp only [expressionRule, hc]; rfl)
    (fun y c' h' => ?_)
  unfold expressionRule at h'
  split at h'
  · split at h' <;> simp_all
  · cases h'

/-- An expression tag without an expression that parses is not matched (sec-expression-tag-syntax). -/
theorem expressionTag_none {i a : Nat} (hi : S[i]? = some 123) (hw : WsRun S (i + 1) a)
    (hr : ∀ Γ, Match grammar S X (.ref NT.ExpressionTagReservedStart) a Γ none)
    (he : X .expression a = none) (Γ : Env) : Match grammar S X (.ref NT.ExpressionTag) i Γ none := by
  have hx : Match grammar S X (.ext .expression) a Γ none := by
    have := @Match.ext grammar S X .expression a Γ
    rwa [he] at this
  exact .ref (r := none) rule_tag (.seqOk (match_one hi Γ) (.seqOk (match_ws hw Γ)
    (.seqOk (by simpa using Match.not (hr Γ)) (.seqFail hx))))

/-- **markup.expression-tag.empty**: `{`, optional white space and `}` where an expression tag is
    read. No ECMAScript expression begins with `}`, so `@Expression` does not match there
    (`he`, sec-externalexpression). The tag does not match, and where the source text stops there
    the code is `js_parse_error`. -/
theorem empty_tag (hX : ExtSound External.mayBeEmpty S X) (XTs : Option Ext) {D : DeclOracle}
    {s i a Δ} (h : Reaches S X s (.ref NT.ExpressionTag) i Δ) (hi : S[i]? = some 123)
    (hw : WsRun S (i + 1) a) (ha : S[a]? = some 125)
    (he : ∀ q, S[q]? = some 125 → X .expression q = none) :
    Match grammar S X (.ref NT.ExpressionTag) i Δ none ∧
    (StopsAt S X a → OneError S X D a 4 → syntaxCode S X XTs D = some "js_parse_error") := by
  have hr : ∀ Γ, Match grammar S X (.ref NT.ExpressionTagReservedStart) a Γ none :=
    fails_of_text hX (text_one ha) 20 (by decide +kernel)
  exact ⟨expressionTag_none hi hw hr (he a ha) Δ, fun hs ho =>
    expression_error hX XTs (atExpression_tag h hi hw (hr Δ)) hw.2.2 (he a ha) hs ho⟩

/-- The tag `{}` (without white space) that begins a node is read as an expression tag: every other
    alternative of `Node` fails (sec-fragments-syntax). No declaration begins with `}` (`hd`,
    sec-externallexicaldeclaration). -/
theorem empty_tag_node (hX : ExtSound External.mayBeEmpty S X) {s i Δ}
    (h : Reaches S X s (.ref NT.Node) i Δ) (hi : S[i]? = some 123) (ha : S[i + 1]? = some 125)
    (hd : X .lexicalDeclaration (i + 1) = none) :
    Reaches S X ((NT.Node, i) :: s) (.ref NT.ExpressionTag) i Δ := by
  have ht := text_two hi ha
  exact (((((h.call rule_node).right (fails_of_text hX ht 60 (by decide +kernel) Δ)).right
    (fails_of_text hX ht 60 (by decide +kernel) Δ)).right
    (fails_of_text hX ht 60 (by decide +kernel) Δ)).right
    (fails_of_text hX ht 60 (by decide +kernel) Δ)).right
    (fails_of_text_ext hX ht (fun x o => x == .lexicalDeclaration && o == 1) (fun x o hx => by
      simp only [Bool.and_eq_true, beq_iff_eq] at hx
      obtain ⟨hx, rfl⟩ := hx
      cases x <;> first | exact hd | cases hx) 60 (by decide +kernel) Δ)

/-! ## Reserved starts (markup.expression-tag.reserved-start) -/

/-- The reserved starts of a tag: `#`, `:` or `@`, or `/` not followed by `/` or `*`. -/
def ReservedStart (S : Array Nat) (a : Nat) : Prop :=
  S[a]? = some 35 ∨ S[a]? = some 58 ∨ S[a]? = some 64 ∨
    (S[a]? = some 47 ∧ S[a + 1]? ≠ some 47 ∧ S[a + 1]? ≠ some 42)

theorem rule_reserved : grammar.rules[NT.ExpressionTagReservedStart]? = some rule20 := by
  decide +kernel

/-- `ExpressionTagReservedStart` matches exactly at a reserved start (sec-expression-tag-syntax). -/
theorem reservedStart_match {a : Nat} (h : ReservedStart S a) (Γ : Env) :
    Match grammar S X (.ref NT.ExpressionTagReservedStart) a Γ (some (a + 1, Γ)) := by
  have hne : ∀ {c d : Nat}, S[a]? = some c → c ≠ d →
      Match grammar S X (.lit [d] false) a Γ none := fun h1 h2 =>
    match_one_none (by rw [h1]; intro hh; cases hh; exact h2 rfl) Γ
  refine .ref (r := some (a + 1, Γ)) rule_reserved ?_
  rcases h with h | h | h | ⟨h, h1, h2⟩
  · exact .choiceOk (match_one h Γ)
  · exact .choiceNext (hne h (by decide)) (.choiceOk (match_one h Γ))
  · exact .choiceNext (hne h (by decide)) (.choiceNext (hne h (by decide)) (.choiceOk (match_one h Γ)))
  · refine .choiceNext (hne h (by decide)) (.choiceNext (hne h (by decide)) (.choiceNext
      (hne h (by decide)) (.seqOk (match_one h Γ) ?_)))
    simpa using Match.not (g := grammar) (X := X)
      (Match.choiceNext (match_one_none h1 Γ) (match_one_none h2 Γ))

/-- **markup.expression-tag.reserved-start**, first half: a tag whose first code point after `{` and
    white space is a reserved start is never an expression tag. -/
theorem reserved_not_expression {i a : Nat} (hi : S[i]? = some 123) (hw : WsRun S (i + 1) a)
    (h : ReservedStart S a) (Γ : Env) : Match grammar S X (.ref NT.ExpressionTag) i Γ none :=
  .ref (r := none) rule_tag (.seqOk (match_one hi Γ) (.seqOk (match_ws hw Γ)
    (.seqFail (by simpa using Match.not (reservedStart_match (X := X) h Γ)))))

/-- **markup.expression-tag.reserved-start**, second half: where such a tag begins a node, the node is
    exactly what `Block` matches there, else what `SpecialTag` matches there; if neither matches,
    the tag is no node, so it is a block continuation or the end of a block (which the block
    around it reads), or it is rejected. -/
theorem reserved_node (hX : ExtSound External.mayBeEmpty S X) {i a : Nat} (hi : S[i]? = some 123)
    (hw : WsRun S (i + 1) a) (h : ReservedStart S a) (Γ : Env) (r : Nat × Env) :
    Match grammar S X (.ref NT.Node) i Γ (some r) ↔
      Match grammar S X (.ref NT.Block) i Γ (some r) ∨
      (Match grammar S X (.ref NT.Block) i Γ none ∧
        Match grammar S X (.ref NT.SpecialTag) i Γ (some r)) := by
  have h1 : Match grammar S X (.ref 17) i Γ none := fails_of_text hX (text_one hi) 40 (by decide +kernel) Γ
  have h2 : Match grammar S X (.ref 18) i Γ none := fails_of_text hX (text_one hi) 40 (by decide +kernel) Γ
  have h3 : Match grammar S X (.ref 21) i Γ none := fails_of_text hX (text_one hi) 40 (by decide +kernel) Γ
  have h6 := reserved_not_expression (X := X) hi hw h Γ
  have hlen : i ≤ S.size := Nat.le_of_lt (Array.getElem?_eq_some_iff.mp hi).1
  have henv : ∀ {k r}, Match grammar S X (.ref k) i Γ (some r) → r.2 = Γ := fun {k r} hm =>
    noCap_env hm rfl r.1 r.2 rfl
  obtain ⟨rb, hb, -⟩ := Match.total grammar_wellFormed hX (n := NT.Block) (by decide +kernel) hlen Γ
  obtain ⟨rs, hsp, -⟩ := Match.total grammar_wellFormed hX (n := NT.SpecialTag) (by decide +kernel) hlen Γ
  have node : ∀ {r0}, Match grammar S X rule16 i Γ (some r0) → r0.2 = Γ →
      Match grammar S X (.ref NT.Node) i Γ (some r0) := by
    rintro ⟨r1, r2⟩ hm rfl
    exact .ref (r := some (r1, r2)) rule_node hm
  cases rb with
  | some rb =>
    have hn := node (.choiceNext h1 (.choiceNext h2 (.choiceNext h3 (.choiceOk hb)))) (henv hb)
    constructor
    · intro hm; cases hm.det hn; exact .inl hb
    · rintro (hm | ⟨hm, -⟩)
      · cases hm.det hb; exact hn
      · cases hm.det hb
  | none =>
    cases rs with
    | some rs =>
      have hn := node (.choiceNext h1 (.choiceNext h2 (.choiceNext h3 (.choiceNext hb (.choiceOk hsp)))))
        (henv hsp)
      constructor
      · intro hm; cases hm.det hn; exact .inr ⟨hb, hsp⟩
      · rintro (hm | ⟨-, hm⟩)
        · cases hm.det hb
        · cases hm.det hsp; exact hn
    | none =>
      have hn : Match grammar S X (.ref NT.Node) i Γ none := .ref (r := none) rule_node (.choiceNext h1
        (.choiceNext h2 (.choiceNext h3 (.choiceNext hb (.choiceNext hsp h6)))))
      constructor
      · intro hm; cases hm.det hn
      · rintro (hm | ⟨-, hm⟩)
        · cases hm.det hb
        · cases hm.det hsp

/-! ## Block tags inside elements (markup.error.block-close-in-element) -/

/-- The code of a block close tag or a block continuation inside a regular element
    (markup.error.block-close-in-element). -/
def blockTagCode (c : Nat) : String :=
  if c = 47 then "block_unexpected_close" else "block_invalid_continuation_placement"

/-- **markup.error.block-close-in-element**: a tag `{/`...`}` or `{:`...`}` that is read as a node at
    `t`, while the innermost open construct (`openAt`) is a regular element. It is no node, so it
    does not close the element (the element is closed only by an end tag or a start tag,
    `closes_at`), and where the source text stops at its marker the code is
    `block_unexpected_close` for a close tag and `block_invalid_continuation_placement` for a
    continuation. -/
theorem block_tag_in_element (hX : ExtSound External.mayBeEmpty S X) (XTs : Option Ext)
    {D : DeclOracle} {s t u c Δ} (h : Reaches S X s (.ref NT.Node) t Δ) (ht : S[t]? = some 123)
    (hw : WsRun S (t + 1) u) (hu : S[u]? = some c)
    (hc : c = 58 ∨ (c = 47 ∧ S[u + 1]? ≠ some 47 ∧ S[u + 1]? ≠ some 42))
    (hopen : (openAt t s).any regularElements.contains = true) (hs : StopsAt S X u)
    (ho : OneError S X D u 14) : syntaxCode S X XTs D = some (blockTagCode c) := by
  have hta := tagAt_eq ht hw hu (hc.imp (fun h => by simp [h]) id)
  have r65 : grammar.rules[NT.Block]? = some rule65 := by decide +kernel
  have r66 : grammar.rules[NT.IfBlock]? = some rule66 := by decide +kernel
  have hb := (((((h.call rule_node).right (fails_of_text hX (text_one ht) 40 (by decide +kernel) Δ)).right
    (fails_of_text hX (text_one ht) 40 (by decide +kernel) Δ)).right
    (fails_of_text hX (text_one ht) 40 (by decide +kernel) Δ)).left.call r65).left
  have hf := (((hb.call r66).next (match_one ht Δ)).next (match_ws hw Δ)).first.litFails
    (by rw [hu]; rcases hc with rfl | ⟨rfl, -⟩ <;> decide)
  have hopen' : (openAt t ((NT.IfBlock, t) :: (NT.Block, t) :: (NT.Node, t) :: s)).any
      regularElements.contains = true := by
    have : openAt t ((NT.IfBlock, t) :: (NT.Block, t) :: (NT.Node, t) :: s) = openAt t s := by
      simp [openAt]
    rw [this]; exact hopen
  have hcode : ∀ y : FailureL, (y.fail.stack = (NT.IfBlock, t) :: (NT.Block, t) :: (NT.Node, t) :: s) →
      blockTagRule S u y = some (blockTagCode c) := by
    intro y hy
    unfold blockTagRule
    rw [hta, hy]
    simp only [inside, hopen', cpAt_some hu]
    rcases hc with rfl | ⟨rfl, -⟩ <;> simp [blockTagCode, hy]
  have hn : blockTagCode c ≠ "expected_token" ∧ blockTagCode c ≠ "js_parse_error" := by
    rcases hc with rfl | ⟨rfl, -⟩ <;> decide
  rw [← withRetry_other (S := S) (X := X) XTs hn.1 hn.2]
  refine code_of_failure hX hs ho (n := 14) rfl hf (fun L => hcode _ rfl) (fun y c' h' => ?_)
  unfold blockTagRule at h'
  rw [hta] at h'
  simp only [cpAt_some hu] at h'
  split at h'
  · rcases hc with rfl | ⟨rfl, -⟩ <;> simp_all [blockTagCode]
  · cases h'

/-- What follows the content of a regular element (sec-elements-syntax): an end tag, or a lookahead
    for the start tag or end tag that closes the element implicitly. -/
def closers : Expr → Option Expr
  | .seq (.ref c) t => if contents.contains c then some t else none
  | _ => none

/-- **A regular element never ends at a block tag or at the end of the source text**
    (markup.error.block-close-in-element, html.autoclose.unclosed): after the content of a regular
    element, whatever its name, everything that ends the element (`EndTag`,
    `RegularElementMismatchedEnd` and the lookaheads `RegularElementClosedBy...`) fails at `i` if
    the source text ends at `i` or its code point at `i` is `{`. -/
theorem closes_at (hX : ExtSound External.mayBeEmpty S X) {i : Nat}
    (hi : S[i]? = some 123 ∨ i = S.size) : ∀ k ∈ regularElements, ∀ b, grammar.rules[k]? = some b →
    ∀ c t, c ∈ contents → .seq (.ref c) t ∈ subs b → ∀ Γ, Match grammar S X t i Γ none := by
  have h1 : (regularElements.all fun k => ((grammar.rules[k]?.map subs).getD []).all fun e =>
      (closers e).all fun t => evalKnown grammar (fun _ _ => false) (knownText [123] false) 40 t 0 == some none) = true := by
    decide +kernel
  have h2 : (regularElements.all fun k => ((grammar.rules[k]?.map subs).getD []).all fun e =>
      (closers e).all fun t => evalKnown grammar (fun _ _ => false) (knownText [] true) 40 t 0 == some none) = true := by
    decide +kernel
  intro k hk b hb c t hc ht Γ
  have hcl : closers (.seq (.ref c) t) = some t := by simp [closers, hc]
  rcases hi with hi | rfl
  · have := List.all_eq_true.mp h1 k hk
    rw [hb] at this
    have := List.all_eq_true.mp this _ ht
    rw [hcl] at this
    exact fails_of_text hX (text_one hi) 40 (eq_of_beq this) Γ
  · have := List.all_eq_true.mp h2 k hk
    rw [hb] at this
    have := List.all_eq_true.mp this _ ht
    rw [hcl] at this
    exact fails_of_end hX (cs := []) (by simp) (by simp) 40 (eq_of_beq this) Γ

/-! ## Unclosed elements (markup.error.element-unclosed, html.autoclose.unclosed) -/

/-- A path fails at the end of the source text where a node is read there (sec-fragments-syntax). -/
theorem node_at_end {s Δ} (h : Reaches S X s (.ref NT.Node) S.size Δ) :
    FailsIn S X S.size ((NT.Text, S.size) :: (NT.Node, S.size) :: s) .cls := by
  have r17 : grammar.rules[NT.Text]? = some rule17 := by decide +kernel
  exact (((h.call rule_node).left.call r17).step (.plus .here)).first.fails
    (.cls (by simp [clsStep]))

/-- **markup.error.element-unclosed, html.autoclose.unclosed**: where the content of an open
    construct reaches the end of the source text (a node is read there) and the innermost open
    construct is a regular element, the code is `element_unclosed`. The element is not closed
    implicitly there (`closes_at`). -/
theorem element_unclosed (hX : ExtSound External.mayBeEmpty S X) (XTs : Option Ext) {D : DeclOracle}
    {s Δ} (h : Reaches S X s (.ref NT.Node) S.size Δ)
    (hopen : (openAt S.size s).any regularElements.contains = true) (ho : OneError S X D S.size 19) :
    syntaxCode S X XTs D = some "element_unclosed" := by
  have hf := node_at_end h
  have hs : StopsAt S X S.size := by obtain ⟨L, hf⟩ := hf; exact stops_end hX hf
  have he : openAt S.size ((NT.Text, S.size) :: (NT.Node, S.size) :: s) = openAt S.size s := by
    simp [openAt]
  rw [← withRetry_other (S := S) (X := X) XTs (c := "element_unclosed") (by decide) (by decide)]
  refine code_of_failure hX hs ho (n := 19) rfl hf (fun L => ?_) (fun y c' h' => ?_)
  · simp only [elementOpenRule, he, hopen]
    simp [inside]
  · unfold elementOpenRule at h'; split at h' <;> simp_all

/-- **markup.error.element-unclosed**, second sentence: where the innermost open construct `k` around
    the end of the source text is a component, a special element or a block, the code is
    `block_unclosed`, even if a regular element encloses it (the condition is on the innermost
    construct of `s` alone). That it is no regular element is part of `OneError` here: the rule of
    `element_unclosed` is the 20th and does not apply. -/
theorem block_unclosed (hX : ExtSound External.mayBeEmpty S X) (XTs : Option Ext) {D : DeclOracle}
    {s k Δ} (h : Reaches S X s (.ref NT.Node) S.size Δ) (hopen : openAt S.size s = some k)
    (ho : OneError S X D S.size 20) : syntaxCode S X XTs D = some "block_unclosed" := by
  have hf := node_at_end h
  have hs : StopsAt S X S.size := by obtain ⟨L, hf⟩ := hf; exact stops_end hX hf
  have he : openAt S.size ((NT.Text, S.size) :: (NT.Node, S.size) :: s) = openAt S.size s := by
    simp [openAt]
  rw [← withRetry_other (S := S) (X := X) XTs (c := "block_unclosed") (by decide) (by decide)]
  refine code_of_failure hX hs ho (n := 20) rfl hf (fun L => ?_) (fun y c' h' => ?_)
  · simp only [blockOpenRule, he, hopen]
    simp [inside]
  · unfold blockOpenRule at h'; split at h' <;> simp_all

/-! ## The empty tag name (markup.name.invalid) -/

/-- **markup.name.invalid**, the empty name: where a node is read at a `<` followed by white space or
    `>`, it does not match, and where the source text stops after the `<` the code is
    `tag_invalid_name`. (A `<` followed by `/` begins an end tag, `EndTag`.) The names that are not
    empty are checked on the abstract syntax: `SvelteStatic.Unified.checkUnifiedFull_tagInvalid`. -/
theorem empty_name (hX : ExtSound External.mayBeEmpty S X) (XTs : Option Ext) {D : DeclOracle}
    {s i c Δ} (h : Reaches S X s (.ref NT.Node) i Δ) (hi : S[i]? = some 60)
    (hc : S[i + 1]? = some c) (hw : WhiteSpace c ∨ c = 62) (hs : StopsAt S X (i + 1))
    (ho : OneError S X D (i + 1) 12) : syntaxCode S X XTs D = some "tag_invalid_name" := by
  have hcm := h.comment hX hi
  have hst := hcm.notStyle (by decide)
  have hne : c ≠ 33 := by
    rintro rfl
    rcases hw with hw | hw
    · exact absurd ((isWs_iff 33).mpr hw) (by decide)
    · cases hw
  have h2 : S[i + 1]? ≠ some 33 := by rw [hc]; intro hh; cases hh; exact hne rfl
  have hf := (hcm.call rule_comment).first.fails (.lit (by
    unfold litStep litAt litAt; rw [hi, hc]; simp [hne]))
  rw [litK_one (by simpa [inStyle, show NT.Comment ≠ NT.StyleElement by decide] using hst) hi h2] at hf
  rw [← withRetry_other (S := S) (X := X) XTs (c := "tag_invalid_name") (by decide) (by decide)]
  have hcw : (isWs c || c == 62) = true := by
    rcases hw with hw | rfl
    · simp [(isWs_iff c).mpr hw]
    · simp
  refine code_of_failure hX hs ho (n := 12) rfl hf (fun L => ?_) (fun y c' h' => ?_)
  · simp only [nameRule, Nat.add_sub_cancel, cpAt_some hi, cpAt_some hc, hcw]
    simp [inside]
  · unfold nameRule at h'; split at h' <;> simp_all

/-! ## Raw text (markup.raw-text.unterminated) -/

theorem litAt_append : ∀ (a b : List Nat) (i : Nat),
    litAt S false (a ++ b) i = (litAt S false a i && litAt S false b (i + a.length))
  | [], b, i => by simp [litAt]
  | c :: a, b, i => by
    simp only [List.cons_append, litAt, Bool.false_eq_true, ite_false, List.length_cons]
    cases S[i]? with
    | none => simp
    | some d => rw [litAt_append a b (i + 1), Bool.and_assoc, Nat.add_right_comm, Nat.add_assoc]

/-- The content of a nested `script` or `style` element in `RegularElement` (sec-raw-text-elements). -/
def rawContent : Expr :=
  .star (.seq (.not (.seq (.lit [60, 47] false) (.seq (.backref 0) (.lit [62] false)))) .any)

/-- In `RegularElement`, the end tag follows the raw text. -/
theorem raw_shape {t : Expr} (ht : .seq rawContent t ∈ subs rule25) :
    ∃ e, t = .seq (.lit [60, 47] false) e := by
  have h : ((subs rule25).all fun e => match e with
      | .seq a t => a != rawContent || (match t with | .seq (.lit [60, 47] false) _ => true | _ => false)
      | _ => true) = true := by decide +kernel
  have := List.all_eq_true.mp h _ ht
  have hr : (rawContent != rawContent) = false := by decide
  simp only [hr, Bool.false_or] at this
  split at this
  · exact ⟨_, rfl⟩
  · cases this

/-- **markup.raw-text.unterminated, markup.error.expected-token**: where the raw text of a nested
    `script` or `style` element with the tag name `name` is read at `j`, and the end tag
    `</`*name*`>` does not occur at or after `j`, the raw text and the end tag do not match, so that
    the element does not, and the code is `expected_token`. -/
theorem raw_unterminated (hX : ExtSound External.mayBeEmpty S X) (XTs : Option Ext) {D : DeclOracle}
    {i s t j Δ name} (h : Reaches S X ((NT.RegularElement, i) :: s) (.seq rawContent t) j Δ)
    (hj : j ≤ S.size) (hn : Δ.lookup 0 = some name)
    (hno : ∀ m, j ≤ m → litAt S false ([60, 47] ++ name ++ [62]) m = false) :
    Match grammar S X (.seq rawContent t) j Δ none ∧ (OneError S X D S.size 18 →
      syntaxCode S X XTs D = some (withRetry S X XTs "expected_token")) := by
  obtain ⟨b, hb, hsub⟩ := h.shape
  have r25 : grammar.rules[NT.RegularElement]? = some rule25 := by decide +kernel
  rw [r25] at hb; cases hb
  obtain ⟨e, rfl⟩ := raw_shape hsub
  have hdec : ∀ m, (litAt S false ([60, 47] ++ name ++ [62]) m = true → ∃ r, Match grammar S X
        (.seq (.lit [60, 47] false) (.seq (.backref 0) (.lit [62] false))) m Δ (some r)) ∧
      (¬ litAt S false ([60, 47] ++ name ++ [62]) m = true → Match grammar S X
        (.seq (.lit [60, 47] false) (.seq (.backref 0) (.lit [62] false))) m Δ none) := by
    intro m
    have e2 : m + [60, 47].length = m + 2 := rfl
    rw [litAt_append, litAt_append, e2]
    have hbr := @Match.backref grammar S X 0 (m + 2) Δ
    cases h1 : litAt S false [60, 47] m with
    | false => exact ⟨fun h => by simp at h, fun _ => .seqFail (match_lit_none h1 Δ)⟩
    | true =>
      cases h2 : litAt S false name (m + 2) with
      | false =>
        have : backrefStep S Δ 0 (m + 2) = none := by simp [backrefStep, hn, litStep, h2]
        rw [this] at hbr
        exact ⟨fun h => by simp at h, fun _ => .seqOk (match_lit h1 Δ) (.seqFail hbr)⟩
      | true =>
        have : backrefStep S Δ 0 (m + 2) = some (m + 2 + name.length) := by
          simp [backrefStep, hn, litStep, h2]
        rw [this] at hbr
        have hlen : m + ([60, 47] ++ name).length = m + 2 + name.length := by
          simp only [List.length_append, List.length_cons, List.length_nil]; omega
        rw [hlen]
        refine ⟨fun h => ⟨_, .seqOk (match_lit h1 Δ) (.seqOk hbr (match_lit (by simpa using h) Δ))⟩,
          fun h => .seqOk (match_lit h1 Δ) (.seqOk hbr (match_lit_none (by simpa using h) Δ))⟩
  obtain ⟨k, h1, h2, h3, -, h5⟩ := until_match (X := X) (Γ := Δ)
    (fun m => litAt S false ([60, 47] ++ name ++ [62]) m = true) (fun m => (hdec m).1)
    (fun m => (hdec m).2) j hj
  have hk : k = S.size := h5.resolve_left (by rw [hno k h1]; decide)
  subst hk
  have hend : litAt S false [60, 47] S.size = false := by simp [litAt]
  refine ⟨.seqOk h3 (.seqFail (match_lit_none hend Δ)), fun ho => ?_⟩
  have hf := (h.next h3).first.litFails (by rw [Array.getElem?_eq_none (Nat.le_refl _)]; simp)
  have hs : StopsAt S X S.size := by obtain ⟨L, hf⟩ := hf; exact stops_end hX hf
  refine code_of_failure hX hs ho (n := 18) rfl hf (fun L => by simp [rawTextRule])
    (fun y c' h' => ?_)
  unfold rawTextRule at h'
  split at h'
  · split at h' <;> simp_all
  · split at h' <;> simp_all
  · cases h'

/-! ## End tags (markup.void.end-tag, html.autoclose.end-tag-error) -/

/-- **The source text stops in the end tag at `t`**, with no condition on lastAutoClosed: every path
    that fails at `p` in an end tag is reading that one (sec-closed-by-end-tag). -/
structure StopsAtEndTag (S : Array Nat) (X : Ext) (p t : Nat) : Prop where
  stops : StopsAt S X p
  reads : ∃ y, Fails S X p y ∧ endTagOf S p y.fail = some t
  only : ∀ y t', Fails S X p y → endTagOf S p y.fail = some t' → t' = t

/-- **The source text stops in the end tag at `t`** (HandleEndTag, sec-closed-by-end-tag): it stops
    being matchable at `p`, a path that fails there is reading an end tag (`endTagOf`), and every
    such path is reading the end tag at `t` with lastAutoClosed `L`. A regular element whose name the
    end tag has is closed by it, and any other regular element ends before it, so that its parent
    reads the end tag (`endTag_step`): so the end tag is read by one open regular element after
    another, until it matches one or until what reads it is not a regular element, where no node
    matches (`endTag_at_node`). `endTag_at_node` and `endTag_at_element` give `reads`. -/
structure StopsInEndTag (S : Array Nat) (X : Ext) (p t : Nat) (L : Option AutoClosed) : Prop where
  stops : StopsAt S X p
  reads : ∃ y, Fails S X p y ∧ endTagOf S p y.fail = some t
  only : ∀ y t', Fails S X p y → endTagOf S p y.fail = some t' → t' = t ∧ y.last = L

/-- The code of an end tag at which the source text stops is that of `endTagCode`. -/
theorem endTag_code (hX : ExtSound External.mayBeEmpty S X) (XTs : Option Ext) {D : DeclOracle}
    {p t : Nat} {L : Option AutoClosed} (h : StopsInEndTag S X p t L) (ho : OneError S X D p 13) :
    syntaxCode S X XTs D = some (withRetry S X XTs (endTagCode S t L)) := by
  obtain ⟨y, hy, ht⟩ := h.reads
  refine code_of_rule hX ho.noDecl h.stops (.inl (ho.rej hX h.stops)) (n := 13) rfl ho.before
    ⟨y, hy, by simp [endTagRule, ht, (h.only y t hy ht).2]⟩ ?_
  intro z hz c' hc'
  simp only [endTagRule, Option.map_eq_some_iff] at hc'
  obtain ⟨t', h1, rfl⟩ := hc'
  obtain ⟨rfl, h2⟩ := h.only z t' hz h1
  rw [h2]

theorem StopsInEndTag.at {p t : Nat} {L : Option AutoClosed} (h : StopsInEndTag S X p t L) :
    StopsAtEndTag S X p t := ⟨h.stops, h.reads, fun y t' h1 h2 => (h.only y t' h1 h2).1⟩

/-- The code of an end tag, where `endTagCode` does not depend on lastAutoClosed. -/
theorem endTag_code_any (hX : ExtSound External.mayBeEmpty S X) (XTs : Option Ext) {D : DeclOracle}
    {p t : Nat} {c : String} (h : StopsAtEndTag S X p t) (hc : ∀ L, endTagCode S t L = c)
    (ho : OneError S X D p 13) : syntaxCode S X XTs D = some (withRetry S X XTs c) := by
  obtain ⟨y, hy, ht⟩ := h.reads
  refine code_of_rule hX ho.noDecl h.stops (.inl (ho.rej hX h.stops)) (n := 13) rfl ho.before
    ⟨y, hy, by simp [endTagRule, ht, hc]⟩ ?_
  intro z hz c' hc'
  simp only [endTagRule, Option.map_eq_some_iff] at hc'
  obtain ⟨t', h1, rfl⟩ := hc'
  rw [h.only z t' hz h1, hc]

/-- **markup.error.expected-token**, the `>` of an end tag: the source text stops in an end tag whose
    name is not followed, after optional white space, by `>`, and does not end before the name: the
    code is `expected_token`, whatever lastAutoClosed is. -/
theorem endTag_unfinished (hX : ExtSound External.mayBeEmpty S X) (XTs : Option Ext) {D : DeclOracle}
    {p t : Nat} (h : StopsAtEndTag S X p t) (hc : endTagClosed S t = false)
    (hn : afterWs S (t + 2) < S.size) (ho : OneError S X D p 13) :
    syntaxCode S X XTs D = some (withRetry S X XTs "expected_token") :=
  endTag_code_any hX XTs h (fun L => by simp [endTagCode, hc, Nat.not_le.mpr hn]) ho

/-- **markup.error.unexpected-eof**, after `</`: the source text ends before the name of the end tag at
    which it stops (after `</` and optional white space): the code is `unexpected_eof`. -/
theorem endTag_eof (hX : ExtSound External.mayBeEmpty S X) (XTs : Option Ext) {D : DeclOracle}
    {p t : Nat} (h : StopsAtEndTag S X p t) (hc : endTagClosed S t = false)
    (hn : S.size ≤ afterWs S (t + 2)) (ho : OneError S X D p 13) :
    syntaxCode S X XTs D = some "unexpected_eof" := by
  rw [← withRetry_other (S := S) (X := X) XTs (c := "unexpected_eof") (by decide) (by decide)]
  exact endTag_code_any hX XTs h (fun L => by simp [endTagCode, hc, hn]) ho

/-- **markup.void.end-tag**: the source text stops in an end tag (complete, `endTagClosed`) that names
    a void element name: the code is `void_element_invalid_content`, whatever lastAutoClosed is. That
    such an end tag closes no element is `void_not_closed` and `endTag_name_not_void`. -/
theorem endTag_void (hX : ExtSound External.mayBeEmpty S X) (XTs : Option Ext) {D : DeclOracle}
    {p t : Nat} (h : StopsAtEndTag S X p t) (hc : endTagClosed S t = true)
    (hv : isVoidName (endTagName S t) = true) (ho : OneError S X D p 13) :
    syntaxCode S X XTs D = some "void_element_invalid_content" := by
  rw [← withRetry_other (S := S) (X := X) XTs (c := "void_element_invalid_content") (by decide) (by decide)]
  exact endTag_code_any hX XTs h (fun L => by simp [endTagCode, hc, hv]) ho

/-- **html.autoclose.end-tag-error**: the source text stops in an end tag (complete, and not of a void
    element) that does not name the element most recently closed by a start tag
    (lastAutoClosed): the code is `element_invalid_closing_tag`. -/
theorem endTag_error (hX : ExtSound External.mayBeEmpty S X) (XTs : Option Ext) {D : DeclOracle}
    {p t : Nat} {L : Option AutoClosed} (h : StopsInEndTag S X p t L)
    (hc : endTagClosed S t = true) (hv : isVoidName (endTagName S t) = false)
    (hl : ∀ a, L = some a → a.tag ≠ endTagName S t) (ho : OneError S X D p 13) :
    syntaxCode S X XTs D = some "element_invalid_closing_tag" := by
  rw [← withRetry_other (S := S) (X := X) XTs (c := "element_invalid_closing_tag") (by decide) (by decide)]
  have : (L.any fun a => a.tag == endTagName S t) = false := by
    cases L with
    | none => rfl
    | some a => simpa using hl a rfl
  simpa [endTagCode, hc, hv, this] using endTag_code hX XTs h ho

/-- **html.autoclose.end-tag-error-autoclosed**: the source text stops in an end tag (complete, and not
    of a void element) at the end of a path that has read `pre`, then a start tag that closed the
    element `a`, then end tags that closed neither the parent of `a` nor a node around it (each
    left at least the `a.depth` open nodes that there were when `a` was closed; the end of a block
    is no event at all), and the end tag names `a`: the code is
    `element_invalid_closing_tag_autoclosed`. -/
theorem endTag_autoclosed (hX : ExtSound External.mayBeEmpty S X) (XTs : Option Ext) {D : DeclOracle}
    {p t : Nat} {L : Option AutoClosed} (h : StopsInEndTag S X p t L)
    {pre post : List Ev} {a : AutoClosed} {s e q Δ ex}
    (hr : Reads S X (pre ++ .closed a :: post) s e q Δ) (hf : TermFail grammar S X s Δ e q p ex)
    (het : endTagOf S p ⟨ex, s⟩ = some t) (hpost : ∀ e ∈ post, ∃ d, e = .ended d ∧ a.depth ≤ d)
    (hc : endTagClosed S t = true) (hv : isVoidName (endTagName S t) = false)
    (hn : a.tag = endTagName S t) (ho : OneError S X D p 13) :
    syntaxCode S X XTs D = some "element_invalid_closing_tag_autoclosed" := by
  have hL := (h.only ⟨⟨ex, s⟩, lastOf none (pre ++ .closed a :: post)⟩ t
    ⟨_, e, q, Δ, hr, hf, rfl⟩ het).2
  rw [← hL, (lastOf_iff _ a).mpr ⟨pre, post, rfl, hpost⟩] at h
  rw [← withRetry_other (S := S) (X := X) XTs (c := "element_invalid_closing_tag_autoclosed")
    (by decide) (by decide)]
  simpa [endTagCode, hc, hv, hn] using endTag_code hX XTs h ho

/-- Where an end tag is read in place of a node, no node matches: only an open element reads an end
    tag (sec-elements-syntax), and a path fails after its `<`. This is the case where the process
    of sec-closed-by-end-tag reaches a node that is not a regular element: a component, a special
    element, a block or the component root reads a node or its own end there. (`hu`: a `/` is neither
    an upper case letter nor an identifier start, sec-external-nonterminals.) -/
theorem endTag_at_node (hX : ExtSound External.mayBeEmpty S X) {s t Δ}
    (h : Reaches S X s (.ref NT.Node) t Δ) (h1 : S[t]? = some 60) (h2 : S[t + 1]? = some 47)
    (hu : X .unicodeUppercaseLetter (t + 1) = none ∧ X .unicodeIDStart (t + 1) = none) :
    Match grammar S X (.ref NT.Node) t Δ none ∧
      ∃ y, Fails S X (t + 1) y ∧ endTagOf S (t + 1) y.fail = some t := by
  refine ⟨fails_of_text_ext hX (text_two h1 h2)
    (fun x o => (x == .unicodeUppercaseLetter || x == .unicodeIDStart) && o == 1) (fun x o hx => by
      simp only [Bool.and_eq_true, beq_iff_eq] at hx
      obtain ⟨hx, rfl⟩ := hx
      cases x <;> first | exact hu.1 | exact hu.2 | cases hx) 60 (by decide +kernel) Δ, ?_⟩
  have hcm := h.comment hX h1
  have hst := hcm.notStyle (by decide)
  have h3 : S[t + 1]? ≠ some 33 := by rw [h2]; decide
  have hf := (hcm.call rule_comment).first.fails (.lit (by unfold litStep litAt litAt; rw [h1, h2]; simp))
  rw [litK_one (by simpa [inStyle, show NT.Comment ≠ NT.StyleElement by decide] using hst) h1 h3] at hf
  obtain ⟨L, hf⟩ := hf
  exact ⟨_, hf, by simp [endTagOf, cpAt_some h1, cpAt_some h2, show NT.Comment ≠ NT.EndTag by decide,
    show NT.Comment ≠ NT.Node by decide]⟩

theorem rule_endTag : grammar.rules[NT.EndTag]? = some rule24 := by decide +kernel

/-- Where the end tag of an open element with the name `name` is read at `t` and does not match, a
    path fails in that end tag: after `</` if the text there is not `name`, and after the name and
    white space (at `u`) if `>` is not there (markup.error.expected-token). -/
theorem endTag_at_element {s t Δ name} (h : Reaches S X s (.ref NT.EndTag) t Δ)
    (h1 : S[t]? = some 60) (h2 : S[t + 1]? = some 47) (hn : Δ.lookup 0 = some name) :
    (litAt S false name (t + 2) = false →
      ∃ y, Fails S X (t + 2) y ∧ endTagOf S (t + 2) y.fail = some t) ∧
    (litAt S false name (t + 2) = true → ∀ u, WsRun S (t + 2 + name.length) u → S[u]? ≠ some 62 →
      ∃ y, Fails S X u y ∧ endTagOf S u y.fail = some t) := by
  have hl : litAt S false [60, 47] t = true := by simp [litAt, h1, h2]
  have h' := (h.call rule_endTag).next (match_lit hl Δ)
  have hof : ∀ p ex, endTagOf S p ⟨ex, (NT.EndTag, t) :: s⟩ = some t := by
    intro p ex; simp [endTagOf, cpAt_some h1, cpAt_some h2]
  constructor
  · intro hne
    obtain ⟨L, hf⟩ := h'.first.fails (p := t + 2) (.backref (by simp [backrefStep, hn, litStep, hne]))
    exact ⟨_, hf, hof _ _⟩
  · intro hne u hw hu
    have hbr := @Match.backref grammar S X 0 (t + 2) Δ
    rw [show backrefStep S Δ 0 (t + 2) = some (t + 2 + name.length) by
      simp [backrefStep, hn, litStep, hne]] at hbr
    obtain ⟨L, hf⟩ := ((h'.next hbr).next (match_ws hw Δ)).litFails hu
    exact ⟨_, hf, hof _ _⟩

theorem rule_mismatched : grammar.rules[NT.RegularElementMismatchedEnd]? = some rule31 := by
  decide +kernel

/-- **One step of the process of an end tag** (sec-closed-by-end-tag, html.autoclose.end-tag-error):
    an open regular element with the name `name` (`$tag`) reads the end tag at `t`. Either the end tag
    has that name (`name` and the end of a name follow `</`): then the element does not end
    implicitly there, and it ends with the end tag if `>` follows the name and optional white space;
    or it has another name: then `EndTag` does not match, and the element ends before the end tag
    (`RegularElementMismatchedEnd` matches the empty sequence at `t`), which the node around the
    element reads. -/
theorem endTag_step (hX : ExtSound External.mayBeEmpty S X) {t : Nat} {Δ : Env} {name : List Nat}
    (h1 : S[t]? = some 60) (h2 : S[t + 1]? = some 47) (hn : Δ.lookup 0 = some name) :
    ((∃ r, Match grammar S X (.seq (.backref 0) (.ref NT.ElementNameEnd)) (t + 2) Δ (some r)) ∧
      Match grammar S X (.ref NT.RegularElementMismatchedEnd) t Δ none ∧
      ∀ u, WsRun S (t + 2 + name.length) u → S[u]? = some 62 →
        Match grammar S X (.ref NT.EndTag) t Δ (some (u + 1, Δ))) ∨
    (Match grammar S X (.seq (.backref 0) (.ref NT.ElementNameEnd)) (t + 2) Δ none ∧
      Match grammar S X (.ref NT.RegularElementMismatchedEnd) t Δ (some (t, Δ)) ∧
      Match grammar S X (.ref NT.EndTag) t Δ none) := by
  have hl0 : litAt S false [60, 47] t = true := by simp [litAt, h1, h2]
  have hl := match_lit (X := X) hl0 Δ
  have hmis : ∀ {r : Option (Nat × Env)},
      Match grammar S X (.seq (.backref 0) (.ref NT.ElementNameEnd)) (t + 2) Δ r →
      Match grammar S X (.ref NT.RegularElementMismatchedEnd) t Δ
        (if r.isSome then none else some (t, Δ)) := by
    intro r hr
    have hs := Match.and (Match.seqOk hl (Match.not hr))
    cases r with
    | none => exact .ref (r := some (t, Δ)) rule_mismatched hs
    | some r => exact .ref (r := none) rule_mismatched hs
  have hbr := @Match.backref grammar S X 0 (t + 2) Δ
  cases hname : litAt S false name (t + 2) with
  | false =>
    rw [show backrefStep S Δ 0 (t + 2) = none by simp [backrefStep, hn, litStep, hname]] at hbr
    have hnone : Match grammar S X (.seq (.backref 0) (.ref NT.ElementNameEnd)) (t + 2) Δ none :=
      .seqFail hbr
    exact .inr ⟨hnone, by simpa using hmis hnone, .ref (r := none) rule_endTag (.seqOk hl (.seqFail hbr))⟩
  | true =>
    rw [show backrefStep S Δ 0 (t + 2) = some (t + 2 + name.length) by
      simp [backrefStep, hn, litStep, hname]] at hbr
    have hbr : Match grammar S X (.backref 0) (t + 2) Δ (some (t + 2 + name.length, Δ)) := hbr
    generalize hv : t + 2 + name.length = v at hbr ⊢
    have hle : v ≤ S.size := by
      have := litAt_bound hname (Array.getElem?_eq_some_iff.mp h2).1
      omega
    obtain ⟨r, hr, -⟩ := Match.total grammar_wellFormed hX (n := NT.ElementNameEnd) (by decide +kernel) hle Δ
    cases r with
    | some r =>
      have hm := Match.seqOk hbr hr
      refine .inl ⟨⟨r, hm⟩, by simpa using hmis hm, fun u hw hu => ?_⟩
      exact .ref (r := some (u + 1, Δ)) rule_endTag (.seqOk hl (.seqOk hbr (.seqOk (match_ws hw Δ)
        (match_one hu Δ))))
    | none =>
      have hm := Match.seqOk hbr hr
      refine .inr ⟨hm, by simpa using hmis hm, ?_⟩
      have r23 : grammar.rules[NT.ElementNameEnd]? = some rule23 := by decide +kernel
      have hnw : ¬ WsAt S v := by
        intro hw
        obtain ⟨j, hj, -⟩ := star_run (S := S) (X := X) v Δ
        have h1 : Match grammar S X (.ref 1) v Δ (some (j, Δ)) :=
          (required_iff v Δ _).mpr (.inl ⟨j, rfl, hj.lt_iff.mpr hw, hj⟩)
        have := hr.det (.ref (r := some (j, Δ)) r23 (.choiceOk h1))
        cases this
      have hgt : S[v]? ≠ some 62 := by
        intro hc
        have h0 : Match grammar S X (.ref 1) v Δ none := (required_iff v Δ _).mpr (.inr ⟨rfl, hnw⟩)
        have := hr.det (.ref (r := some (v + 1, Δ)) r23 (.choiceNext h0 (.choiceNext
          (match_one_none (by rw [hc]; decide) Δ) (.choiceOk (match_one hc Δ)))))
        cases this
      have hrun : WsRun S v v :=
        ⟨Nat.le_refl _, fun k h1 h2 => absurd h2 (Nat.not_lt.mpr h1), hnw⟩
      exact .ref (r := none) rule_endTag (.seqOk hl (.seqOk hbr (.seqOk (match_ws hrun Δ)
        (match_one_none hgt Δ))))

end SvelteSyntax.Pkg02Markup01
