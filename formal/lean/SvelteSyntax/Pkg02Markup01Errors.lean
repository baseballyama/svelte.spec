/-
  Annex D.4 (SvelteSyntax), work package 02-markup-01: what the codes mean without the order of the
  rules, and the end tags of void elements.

  - `ErrorAt S X p c`: some construct that is being read at `p` has the error `c`. `code_is_error`:
    the code of a source text is always that of such a construct, with no hypothesis about other
    errors; `code_unique`: where only one code is possible, it is the code, whatever the order of
    the rules (sec-grammar-notation-syntax-errors: the code of a source text with several errors is
    that of one of them).
  - `before_end`, `before_mid`: which rules can apply at the end of the source text and before it,
    so that `Before` asks nothing about the others.
  - `textareaEnd_eof`, `startTagEnd_eof`, `quoted_eof`: what would end a `textarea`, a start tag and a
    quoted value does not match at the end of the source text.
  - `endTag_name_not_void`: no element reads an end tag that names a void element name, so that such
    an end tag never closes anything (markup.void.end-tag).
-/
import SvelteSyntax.Pkg02Markup01Ends

namespace SvelteSyntax.Pkg02Markup01

open SvelteCore SvelteSyntax SvelteSyntax.Generated SvelteSyntax.Errors SvelteSyntax.Full
  SvelteSyntax.RowsFail SvelteSyntax.Pkg00Front01

variable {S : Array Nat} {X : Ext}

/-! ## The order of the rules -/

/-- A construct that is being read at `p`, where a path of Match fails, has the error `c`
    (sec-grammar-notation-syntax-errors). -/
def ErrorAt (S : Array Nat) (X : Ext) (p : Nat) (c : String) : Prop :=
  ∃ y, Fails S X p y ∧ ∃ r ∈ rules S X p, r y = some c

/-- **The code is that of an error of the source text** (sec-grammar-notation-syntax-errors): if a
    construct of chapter 02 has an error where the source text stops being matchable, `syntaxCode`
    is the code of such an error, whichever other errors there are. -/
theorem code_is_error (hX : ExtSound External.mayBeEmpty S X) (XTs : Option Ext) {D : DeclOracle}
    (hD : NoDeclError S X D) {p : Nat} (hs : StopsAt S X p) (hrej : p = S.size → Rejected S X)
    (h : ∃ c, ErrorAt S X p c) :
    ∃ c, ErrorAt S X p c ∧ syntaxCode S X XTs D = some (withRetry S X XTs c) := by
  have hr : Rejected S X := OneError.rej (n := 0) hX ⟨hrej, hD, fun _ _ r h => by simp at h⟩ hs
  have hpos := farthest_eq S X hX hs
  have hmem := mem_fails_iff S X hX hs
  have hdecl := declCode_none hX hD
  have hsome : syntaxCode S X XTs D ≠ none := fun h => ((syntaxCode_none_iff hX XTs D).mp h).1 hr
  cases hc : markupCode S X p (runL S X (fuel S.size)).2.fails with
  | none =>
    exfalso
    obtain ⟨c, y, hy, r, hr, hc'⟩ := h
    unfold markupCode at hc
    have := List.findSome?_eq_none_iff.mp (List.findSome?_eq_none_iff.mp hc r hr) y ((hmem y).mpr hy)
    rw [this] at hc'; cases hc'
  | some c =>
    refine ⟨c, ?_, ?_⟩
    · obtain ⟨r, hr, h1⟩ := List.exists_of_findSome?_eq_some hc
      obtain ⟨y, hy, h2⟩ := List.exists_of_findSome?_eq_some h1
      exact ⟨y, (hmem y).mp hy, r, hr, h2⟩
    · unfold syntaxCode syntaxCodeWith at hsome ⊢
      simp only at hsome ⊢
      split at hsome
      · exact absurd rfl hsome
      · rename_i hacc
        simp only [hacc, Bool.false_eq_true, ite_false, withRetry, classifyMarkup, hdecl, hpos, hc]

/-- **Where only one code is possible, it is the code**, whatever the order of the rules: the source
    text has exactly one error condition (sec-grammar-notation-syntax-errors). -/
theorem code_unique (hX : ExtSound External.mayBeEmpty S X) (XTs : Option Ext) {D : DeclOracle}
    (hD : NoDeclError S X D) {p : Nat} (hs : StopsAt S X p) (hrej : p = S.size → Rejected S X)
    {c : String} (h : ErrorAt S X p c) (hu : ∀ c', ErrorAt S X p c' → c' = c) :
    syntaxCode S X XTs D = some (withRetry S X XTs c) := by
  obtain ⟨c', h1, h2⟩ := code_is_error hX XTs hD hs hrej ⟨c, h⟩
  rw [h2, hu c' h1]

/-- The rules that can apply at the end of the source text. -/
def endRules (S : Array Nat) (X : Ext) : List (FailureL → Option String) :=
  let p := S.size
  [commentRule S p, commentStartRule S p, braceRule, expressionRule, reservedRule, shorthandRule S X,
   slashRule p, endTagRule S p, blockTagRule S p, attachSpaceRule S p, startTagEofRule S p,
   textareaRule S p, rawTextRule S p, elementOpenRule S p, blockOpenRule S p]

/-- The rules that can apply before the end of the source text. -/
def midRules (S : Array Nat) (X : Ext) (p : Nat) : List (FailureL → Option String) :=
  [placementRule S p, braceRule, expressionRule, commentTagRule S p, reservedRule, shorthandRule S X,
   slashRule p, valueRule S p, quoteRule S p, startTagEndRule S p, nameRule S p, endTagRule S p,
   blockTagRule S p]

/-- **At the end of the source text**, no error of a block or special tag in a value, of a missing
    value, of a quote, of a missing `>` or of an empty tag name is possible, so `Before` asks only
    about the others (`endRules`). -/
theorem before_end {n : Nat}
    (h : ∀ y, Fails S X S.size y → ∀ r ∈ (rules S X S.size).take n, r ∈ endRules S X → r y = none) :
    Before S X S.size n := by
  intro y hy r hr
  by_cases he : r ∈ endRules S X
  · exact h y hy r hr he
  · have hm := List.mem_of_mem_take hr
    have hc : cpAt S S.size = 0x110000 := cpAt_end (Nat.le_refl _)
    simp only [rules, endRules, List.mem_cons, List.not_mem_nil, or_false] at hm he
    rcases hm with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h
    all_goals first
      | (exfalso; apply he; simp only [h, true_or, or_true]; done)
      | (subst h; unfold placementRule; simp [hc]; done)
      | (subst h; unfold valueRule; simp; done)
      | (subst h; unfold nameRule; rw [hc]; simp [show isWs 0x110000 = false by decide]; done)
      | (subst h; unfold commentTagRule; split <;> simp [hc]; done)
      | (subst h; unfold quoteRule; split <;> simp [hc]; done)
      | (subst h; unfold startTagEndRule; split <;> simp; done)

/-- **Before the end of the source text**, no error of an unterminated comment, raw text or
    `textarea`, of an unclosed element or of the end of the source text is possible, so `Before`
    asks only about the others (`midRules`). -/
theorem before_mid {p n : Nat} (hp : p < S.size)
    (h : ∀ y, Fails S X p y → ∀ r ∈ (rules S X p).take n, r ∈ midRules S X p → r y = none) :
    Before S X p n := by
  intro y hy r hr
  by_cases he : r ∈ midRules S X p
  · exact h y hy r hr he
  · have hm := List.mem_of_mem_take hr
    have hlt : ¬ S.size ≤ p := Nat.not_le.mpr hp
    simp only [rules, midRules, List.mem_cons, List.not_mem_nil, or_false] at hm he
    rcases hm with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h
    all_goals first
      | (exfalso; apply he; simp only [h, true_or, or_true]; done)
      | (subst h; simp [commentRule, commentStartRule, startTagEofRule, textareaRule, elementOpenRule,
          blockOpenRule, hlt]; done)
      | (subst h; unfold attachSpaceRule; split <;> simp [hlt]; done)
      | (subst h; unfold rawTextRule; split <;> simp [hlt]; done)

/-! ## Constructs that the end of the source text leaves open -/

/-- **markup.textarea.eof**: the end tag of a `textarea` does not match at the end of the source text,
    so an element whose content reaches it does not match. -/
theorem textareaEnd_eof (hX : ExtSound External.mayBeEmpty S X) (Γ : Env) :
    Match grammar S X (.ref NT.RegularElementTextareaEnd) S.size Γ none :=
  fails_of_end hX (cs := []) (by simp) (by simp) 20 (by decide +kernel) Γ

/-- **markup.error.unexpected-eof**, start tags: nothing that ends a start tag (`startTagEnd`,
    `startTag_shape`) matches at the end of the source text. -/
theorem startTagEnd_eof {t : Expr} (ht : startTagEnd t = true) (Γ : Env) :
    Match grammar S X t S.size Γ none := by
  have hlit : ∀ c cps, Match grammar S X (.lit (c :: cps) false) S.size Γ none := fun c cps =>
    match_lit_none (by simp [litAt]) Γ
  unfold startTagEnd at ht
  split at ht
  · exact .choiceNext (hlit _ _) (.seqFail (hlit _ _))
  · exact .seqOk (.optNone (hlit _ _)) (hlit _ _)
  · exact .seqFail (hlit _ _)
  · cases ht

/-- **attr.value.eof**: a quoted value whose text and chunks reach the end of the source text does not
    match. (An unquoted one does, but then nothing ends the start tag, `startTagEnd_eof`.) -/
theorem quoted_eof (hX : ExtSound External.mayBeEmpty S X) {v q : Nat} {Γ Θ : Env} (hq : q = 34 ∨ q = 39) (hv : S[v]? = some q)
    (hm : Match grammar S X (.star (.choice (.ref 64) (.cls true [(q, q), (123, 123)]))) (v + 1) Γ
      (some (S.size, Θ))) : Match grammar S X (.ref NT.AttributeValue) v Γ none := by
  have hne : ∀ {d}, d ≠ q → Match grammar S X (.lit [d] false) v Γ none := fun hd =>
    match_one_none (by rw [hv]; simpa using Ne.symm hd) Γ
  have hend : Match grammar S X (.lit [q] false) S.size Θ none :=
    match_one_none (by rw [Array.getElem?_eq_none (Nat.le_refl _)]; simp) Θ
  have hopen := Match.seqOk (match_one hv Γ) (Match.seqOk hm hend)
  have hplus : Match grammar S X (.plus (.choice (.ref 64)
      (.seq (.not (.ref 63)) (.cls true [(123, 123)])))) v Γ none := by
    rcases hq with rfl | rfl <;> exact fails_of_text hX (text_one hv) 40 (by decide +kernel) Γ
  refine .ref (r := none) rule_value ?_
  rcases hq with rfl | rfl
  · exact .choiceNext (.seqFail (hne (by decide))) (.choiceNext hopen
      (.choiceNext (.seqFail (hne (by decide))) (.seqFail hplus)))
  · exact .choiceNext (.seqFail (hne (by decide))) (.choiceNext (.seqFail (hne (by decide)))
      (.choiceNext hopen (.seqFail hplus)))

/-! ## The end tags of void elements (markup.void.end-tag) -/

/-- The void element names of `RegularElementVoidName` that are compared exactly (sec-void-elements). -/
def voidCps : List (List Nat) :=
  ["area", "base", "br", "col", "command", "embed", "hr", "img", "input", "keygen", "link", "meta",
    "param", "source", "track", "wbr"].map fun s => s.toList.map Char.toNat

/-- A path that reaches `t` inside the invocation `(k, i)` runs from the definition of `k` at `i`
    without another invocation (sec-match step 3). -/
theorem Path.inside {stk e i Γ es s t q Δ} (h : Path grammar S X stk e i Γ es s t q Δ) :
    s = stk ∨ ∃ k j r b Θ fs, s = (k, j) :: r ∧ grammar.rules[k]? = some b ∧
      Path grammar S X ((k, j) :: r) b j Θ fs ((k, j) :: r) t q Δ := by
  induction h with
  | here => exact .inl rfl
  | capture _ ih | opt _ ih | starIn _ ih | seqL _ ih | choiceL _ ih | seqR _ _ ih | choiceR _ _ ih
  | starNext _ _ ih | plus _ ih => exact ih
  | call hb hp ih =>
    rcases ih with rfl | h
    · exact .inr ⟨_, _, _, _, _, _, rfl, hb, hp⟩
    · exact .inr h

theorem Path.length {stk e i Γ es s t q Δ} (h : Path grammar S X stk e i Γ es s t q Δ) :
    stk.length ≤ s.length := by
  obtain ⟨s', rfl, -⟩ := h.toChain
  simp

/-- Within one invocation, a path goes to a part of the expression. -/
theorem Path.shape_here {stk e i Γ es t q Δ} (h : Path grammar S X stk e i Γ es stk t q Δ) :
    t ∈ subs e := by
  generalize hs : stk = s at h
  rw [← hs] at h
  have key : ∀ {stk e i Γ es s t q Δ}, Path grammar S X stk e i Γ es s t q Δ → s.length = stk.length →
      t ∈ subs e := by
    intro stk e i Γ es s t q Δ h
    induction h with
    | here => intro _; exact subs_self _
    | capture _ ih | opt _ ih | starIn _ ih | seqL _ ih | choiceL _ ih | seqR _ _ ih | choiceR _ _ ih =>
      intro hl; simp [subs, ih hl]
    | starNext _ _ ih => exact ih
    | plus _ ih =>
      intro hl
      have := ih hl
      simp only [subs, List.mem_cons, List.mem_append] at this ⊢
      grind
    | call _ hp _ =>
      intro hl
      have := hp.length
      simp only [List.length_cons] at this
      omega
  subst hs
  exact key h rfl

/-- Within one invocation, a path through an expression without a capture keeps the environment. -/
theorem Path.env_here {stk e i Γ es s t q Δ} (h : Path grammar S X stk e i Γ es s t q Δ) :
    s.length = stk.length → noCap e = true → Δ = Γ := by
  induction h with
  | here => intro _ _; rfl
  | capture _ _ => intro _ h; cases h
  | opt _ ih | starIn _ ih => intro hl h; exact ih hl h
  | seqL _ ih | choiceL _ ih =>
    intro hl h; simp only [noCap, Bool.and_eq_true] at h; exact ih hl h.1
  | seqR hm _ ih =>
    intro hl h; simp only [noCap, Bool.and_eq_true] at h
    rw [ih hl h.2, noCap_env hm.toMatch h.1 _ _ rfl]
  | choiceR _ _ ih =>
    intro hl h; simp only [noCap, Bool.and_eq_true] at h; exact ih hl h.2
  | starNext hm _ ih =>
    intro hl h
    rw [ih hl h, noCap_env hm.toMatch h _ _ rfl]
  | plus _ ih => intro hl h; exact ih hl (by simpa [noCap] using h)
  | call _ hp _ =>
    intro hl
    have := hp.length
    simp only [List.length_cons] at this
    omega

theorem lit_lt {i : Nat} {Γ Δ : Env} {j : Nat}
    (h : Match grammar S X (.lit [60] false) i Γ (some (j, Δ))) :
    S[i]? = some 60 ∧ (j, Δ) = (i + 1, Γ) := by
  by_cases hi : S[i]? = some 60
  · exact ⟨hi, Option.some.inj (h.det (match_one hi Γ))⟩
  · cases h.det (match_one_none hi Γ)

/-- The alternatives `&a b` of an ordered choice, as pairs, and what follows them (sec-match step 8). -/
def alts : Expr → List (Expr × Expr)
  | .choice (.seq (.and a) b) c => (a, b) :: alts c
  | _ => []

def lastAlt : Expr → Expr
  | .choice (.seq (.and _) _) c => lastAlt c
  | e => e

/-- A path to an end tag through such a choice goes through one alternative, whose lookahead
    matched, or through the last one. -/
theorem path_alts {stk i Γ q Δ} : ∀ (e : Expr) {es},
    Path grammar S X stk e i Γ es stk (.ref 24) q Δ →
    (∃ a b p fs, (a, b) ∈ alts e ∧ Match grammar S X a i Γ (some p) ∧
      Path grammar S X stk b i Γ fs stk (.ref 24) q Δ) ∨
    ∃ fs, Path grammar S X stk (lastAlt e) i Γ fs stk (.ref 24) q Δ := by
  intro e
  fun_induction alts e with
  | case1 a b c ih =>
    intro es h
    cases h with
    | choiceR _ h =>
      rcases ih h with ⟨a', b', p, fs, hm, h⟩ | h
      · exact .inl ⟨a', b', p, fs, List.mem_cons_of_mem _ hm, h⟩
      · exact .inr (by simpa [lastAlt] using h)
    | choiceL h =>
      cases h with
      | seqL h => cases h
      | seqR hm h => cases hm with | and hm => exact .inl ⟨a, b, _, _, List.mem_cons_self .., hm, h⟩
  | case2 e hne =>
    intro es h
    refine .inr ⟨es, ?_⟩
    unfold lastAlt
    split
    · exact absurd rfl (hne _ _ _)
    · exact h

/-- Whether an expression is `"<" $tag:ElementName b`, where `b` binds nothing. -/
def opensTag : Expr → Bool
  | .seq (.lit [60] false) (.seq (.capture 0 (.ref 22)) b) => noCap b
  | _ => false

/-- `"<" $tag:ElementName StartTag ...`: the environment at an end tag inside it, and the name. -/
theorem tag_name {stk e i Γ es q Δ} (h : Path grammar S X stk e i Γ es stk (.ref 24) q Δ)
    (he : opensTag e = true) :
    ∃ j, Match grammar S X (.ref 22) (i + 1) Γ (some (j, Γ)) ∧ S[i]? = some 60 ∧
      Δ = (0, slice S (i + 1) j) :: Γ := by
  unfold opensTag at he
  split at he
  · cases h with
    | seqL h => cases h
    | seqR hm h =>
      have hm := hm.toMatch
      obtain ⟨hi, he'⟩ := lit_lt hm
      cases he'
      cases h with
      | seqL h => cases h with | capture h => exact absurd h.shape_here (by simp [subs])
      | seqR hc h =>
        cases hc with
        | capture hc =>
          have hc := hc.toMatch
          have hz := noCap_env hc (by rfl) _ _ rfl
          subst hz
          exact ⟨_, hc, hi, h.env_here rfl he⟩
  · cases he

theorem star_end {a : Expr} {i : Nat} {Γ : Env} {r : Option (Nat × Env)}
    (h : Match grammar S X (.star a) i Γ r) : ∀ j Θ, r = some (j, Θ) → Match grammar S X a j Θ none := by
  generalize he : Expr.star a = e at h
  induction h with
  | starDone h => cases he; intro j Θ hr; cases hr; exact h
  | starStep _ _ _ ih => cases he; exact ih rfl
  | _ => cases he

/-- `ElementNameEnd` matches where an element name ends (sec-elements-syntax). -/
theorem nameEnd_match {i j : Nat} {Γ : Env}
    (h : Match grammar S X (.ref 22) i Γ (some (j, Γ))) :
    ∃ r, Match grammar S X (.ref 23) j Γ (some r) := by
  have r22 : grammar.rules[22]? = some rule22 := by decide +kernel
  have r23 : grammar.rules[23]? = some rule23 := by decide +kernel
  have hcls : ∃ rs, rule22 = .plus (.cls true rs) ∧ ∀ c, inRanges c rs = true →
      isWs c = true ∨ c = 47 ∨ c = 62 := by
    refine ⟨_, rfl, fun c hc => ?_⟩
    simp only [inRanges, List.any_cons, List.any_nil, Bool.or_false, Bool.or_eq_true, Bool.and_eq_true,
      decide_eq_true_eq] at hc
    simp only [isWs, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq]
    omega
  obtain ⟨rs, hr, hrs⟩ := hcls
  obtain ⟨Θ, hend⟩ : ∃ Θ, Match grammar S X (.cls true rs) j Θ none := by
    generalize hq : some (j, Γ) = q at h
    cases h with
    | @ref _ b _ _ r0 hk hm =>
      rw [r22] at hk; cases hk
      rw [hr] at hm
      cases r0 with
      | none => cases hq
      | some p =>
        obtain ⟨j', Θ⟩ := p
        simp only [Option.map_some, Option.some.injEq, Prod.mk.injEq] at hq
        obtain ⟨rfl, -⟩ := hq
        generalize hq : some (j, Θ) = q at hm
        cases hm with
        | plus hm =>
          cases hm with
          | seqFail _ => cases hq
          | seqOk _ hm => exact ⟨Θ, star_end hm _ _ hq.symm⟩
  have hnone : clsStep S true rs j = none := by
    generalize hq : (none : Option (Nat × Env)) = q at hend
    cases hend with
    | cls =>
      cases hc : clsStep S true rs j with
      | none => rfl
      | some k => rw [hc] at hq; cases hq
  cases hj : S[j]? with
  | none =>
    have hlit : ∀ c, Match grammar S X (.lit [c] false) j Γ none := fun c =>
      match_one_none (by rw [hj]; simp) Γ
    have hany : Match grammar S X .any j Γ none := by
      have := @Match.any grammar S X j Γ
      have hge : ¬ j < S.size := fun hlt => by rw [Array.getElem?_eq_getElem hlt] at hj; cases hj
      simpa [anyStep, hge] using this
    have hw : Match grammar S X (.ref 1) j Γ none :=
      (required_iff j Γ _).mpr (.inr ⟨rfl, by rintro ⟨c, hc, -⟩; rw [hj] at hc; cases hc⟩)
    exact ⟨_, .ref (r := some (j, Γ)) r23 (.choiceNext hw (.choiceNext (hlit 47) (.choiceNext (hlit 62)
      (by simpa using Match.not hany))))⟩
  | some c =>
    have hin : inRanges c rs = true := by
      unfold clsStep at hnone
      rw [hj] at hnone
      cases hh : inRanges c rs with
      | true => rfl
      | false => simp [hh] at hnone
    by_cases hw : WsAt S j
    · obtain ⟨k, hk, -⟩ := star_run (S := S) (X := X) j Γ
      have h1 : Match grammar S X (.ref 1) j Γ (some (k, Γ)) :=
        (required_iff j Γ _).mpr (.inl ⟨k, rfl, hk.lt_iff.mpr hw, hk⟩)
      exact ⟨_, .ref (r := some (k, Γ)) r23 (.choiceOk h1)⟩
    · have h1 : Match grammar S X (.ref 1) j Γ none := (required_iff j Γ _).mpr (.inr ⟨rfl, hw⟩)
      rcases hrs c hin with h | rfl | rfl
      · exact absurd (wsAt_iff.mpr (by rw [cpAt_some hj]; exact h)) hw
      · exact ⟨_, .ref (r := some (j + 1, Γ)) r23 (.choiceNext h1 (.choiceOk (match_one hj Γ)))⟩
      · exact ⟨_, .ref (r := some (j + 1, Γ)) r23 (.choiceNext h1 (.choiceNext
          (match_one_none (by rw [hj]; decide) Γ) (.choiceOk (match_one hj Γ))))⟩

def isEndTag : Expr → Bool
  | .ref 24 => true
  | _ => false

/-- The alternatives of `RegularElement` that read an end tag open a tag, and the lookahead of each
    fails at `<` followed by a void element name, or by `!`. -/
theorem alts_check : ∀ a b, (a, b) ∈ alts rule25 → .ref 24 ∈ subs b → opensTag b = true ∧
    ∀ v ∈ [33] :: voidCps,
      evalKnown grammar (fun _ _ => false) (knownText (60 :: v) false) 20 a 0 = some none := by
  have h : ((alts rule25).all fun (a, b) => !(subs b).any isEndTag || (opensTag b &&
      ([33] :: voidCps).all fun v =>
        evalKnown grammar (fun _ _ => false) (knownText (60 :: v) false) 20 a 0 == some none)) = true := by
    decide +kernel
  intro a b hm hb
  have := List.all_eq_true.mp h (a, b) hm
  have he : (subs b).any isEndTag = true := List.any_eq_true.mpr ⟨_, hb, rfl⟩
  simp only [he, Bool.not_true, Bool.false_or, Bool.and_eq_true, List.all_eq_true, beq_iff_eq] at this
  exact this

theorem slice_text {i j o c : Nat} (h : (slice S i j)[o]? = some c) : S[i + o]? = some c := by
  unfold slice at h
  rw [Array.getElem?_toList, Array.getElem?_extract] at h
  split at h
  · exact h
  · cases h

theorem slice_length {i j : Nat} (h : i ≤ j) (hj : j ≤ S.size) : i + (slice S i j).length = j := by
  unfold slice
  simp only [Array.length_toList, Array.size_extract]
  omega

/-- A literal that is known from the text (sec-match step 1). -/
theorem litAt_of_text {ci : Bool} : ∀ (cps v : List Nat) (i : Nat),
    (∀ o c, v[o]? = some c → S[i + o]? = some c) →
    (if ci then v.map lowerAscii = cps.map lowerAscii else v = cps) → litAt S ci cps i = true
  | [], _, _, _, _ => by simp [litAt]
  | c :: cps, [], _, _, h => by cases ci <;> simp at h
  | c :: cps, d :: v, i, ht, h => by
    have h0 : S[i]? = some d := by simpa using ht 0 d rfl
    have ih := litAt_of_text (ci := ci) cps v (i + 1) (fun o e he => by
      have := ht (o + 1) e (by simpa using he)
      rw [show i + 1 + o = i + (o + 1) by omega]; exact this) (by cases ci <;> simp_all)
    unfold litAt
    rw [h0]
    simp only [ih, Bool.and_true]
    cases ci <;> simp_all

theorem name_le (hX : ExtSound External.mayBeEmpty S X) {i j : Nat} {Γ : Env}
    (h : Match grammar S X (.ref 22) i Γ (some (j, Γ))) : i ≤ j := Match.le hX h rfl

/-- The name choice of `RegularElementVoidName` matches the exact names (sec-void-elements). -/
theorem voidChoice_check : ∃ a, rule26 = .seq a (.ref 23) ∧ noCap a = true ∧ ∀ v ∈ voidCps,
    evalKnown grammar (fun _ _ => false) (knownText v false) 20 a 0 = some (some v.length) := by
  refine ⟨_, rfl, by decide, ?_⟩
  decide +kernel

/-- `!doctype` matches there in any case (sec-void-elements). -/
theorem voidDoctype {k : Nat} {v : List Nat}
    (hv : v.map lowerAscii = "!doctype".toList.map Char.toNat) (ht : ∀ o c, v[o]? = some c → S[k + o]? = some c)
    (Γ : Env) : ∃ a, rule26 = .seq a (.ref 23) ∧ Match grammar S X a k Γ (some (k + v.length, Γ)) := by
  refine ⟨_, rfl, ?_⟩
  have hlen : v.length = 8 := by simpa using congrArg List.length hv
  have h33 : S[k]? = some 33 := by
    match v, hv with
    | d :: v, hv =>
      have h0 := ht 0 d rfl
      simp only [List.map_cons] at hv
      have hd : lowerAscii d = 33 := (List.cons.inj hv).1
      have : d = 33 := by unfold lowerAscii at hd; split at hd <;> simp_all <;> omega
      simpa [this] using h0
  have hl : litAt S true [33, 100, 111, 99, 116, 121, 112, 101] k = true :=
    litAt_of_text _ v k ht (by rw [ite_eq_left rfl, hv]; decide)
  have hm : Match grammar S X (.lit [33, 100, 111, 99, 116, 121, 112, 101] true) k Γ (some (k + v.length, Γ)) := by
    have := @Match.lit grammar S X [33, 100, 111, 99, 116, 121, 112, 101] true k Γ
    simpa [litStep, hl, hlen] using this
  have hne : ∀ {d cps}, d ≠ 33 → Match grammar S X (.lit (d :: cps) false) k Γ none := fun hd =>
    match_lit_none (by unfold litAt; rw [h33]; simp [Ne.symm hd]) Γ
  iterate 16 refine .choiceNext (hne (by decide)) ?_
  exact hm

/-- **An element name that is a void element name excludes its alternative**: `RegularElementExcludedName`
    matches (sec-elements-syntax). -/
theorem excluded_void (hX : ExtSound External.mayBeEmpty S X) {i j : Nat} {Γ : Env}
    (hm : Match grammar S X (.ref 22) i Γ (some (j, Γ))) (hj : j ≤ S.size)
    (hv : slice S i j ∈ voidCps ∨
      (slice S i j).map lowerAscii = "!doctype".toList.map Char.toNat) :
    ∃ r, Match grammar S X (.ref 28) i Γ (some r) := by
  have r26 : grammar.rules[26]? = some rule26 := by decide +kernel
  have r28 : grammar.rules[28]? = some rule28 := by decide +kernel
  have hlen := slice_length (S := S) (name_le hX hm) hj
  have ht : ∀ o c, (slice S i j)[o]? = some c → S[i + o]? = some c := fun o c => slice_text
  obtain ⟨⟨j', Θ⟩, hend⟩ := nameEnd_match hm
  have hch : ∃ a, rule26 = .seq a (.ref 23) ∧ Match grammar S X a i Γ (some (j, Γ)) := by
    rcases hv with hv | hv
    · obtain ⟨a, h1, h2, h3⟩ := voidChoice_check
      refine ⟨a, h1, ?_⟩
      have hK : Agrees S i (knownText (slice S i j) false) := by
        intro o
        unfold knownText
        cases ho : (slice S i j)[o]? with
        | none => trivial
        | some c => exact ht o c ho
      obtain ⟨Δ, hr⟩ := evalKnown_sound (X := X) hX hK (E := fun _ _ => false) (by simp) 20 a 0 Γ _ (h3 _ hv)
      rw [hlen, noCap_env hr h2 _ _ rfl] at hr
      exact hr
    · obtain ⟨a, h1, h2⟩ := voidDoctype (X := X) hv ht Γ
      rw [hlen] at h2
      exact ⟨a, h1, h2⟩
  obtain ⟨a, ha, hr⟩ := hch
  have h26 : Match grammar S X (.ref 26) i Γ (some (j', Γ)) :=
    .ref (r := some (j', Θ)) r26 (ha ▸ .seqOk hr hend)
  have hi : i ≤ S.size := Nat.le_trans (name_le hX hm) hj
  have hb := @Match.lit grammar S X [33, 45, 45] false i Γ
  have hl := @Match.lit grammar S X [115, 118, 101, 108, 116, 101, 58] false i Γ
  obtain ⟨r29, h29, -⟩ := Match.total grammar_wellFormed hX (n := 29) (by decide +kernel) hi Γ
  generalize (litStep S [33, 45, 45] false i).map (·, Γ) = rb at hb
  generalize (litStep S [115, 118, 101, 108, 116, 101, 58] false i).map (·, Γ) = rl at hl
  cases rb with
  | some r => exact ⟨_, .ref r28 (.choiceOk hb)⟩
  | none =>
    cases rl with
    | some r => exact ⟨_, .ref r28 (.choiceNext hb (.choiceOk hl))⟩
    | none =>
      cases r29 with
      | some r => exact ⟨_, .ref r28 (.choiceNext hb (.choiceNext hl (.choiceOk h29)))⟩
      | none => exact ⟨_, .ref r28 (.choiceNext hb (.choiceNext hl (.choiceNext h29 (.choiceOk h26))))⟩

/-- **markup.void.end-tag: no element reads an end tag that names a void element name.** Wherever Match
    reads the end tag of a regular element (`EndTag` compares the name with `$tag`, `name`), `name` is
    neither a void element name nor `!doctype` in any case. So an end tag that names one closes no
    element: every open regular element ends before it (`endTag_step`), and the node that reads it
    then does not match (`endTag_at_node`). -/
theorem endTag_name_not_void (hX : ExtSound External.mayBeEmpty S X) {s : List (Nat × Nat)} {i t : Nat}
    {Δ : Env} {name : List Nat} (h : Reaches S X ((NT.RegularElement, i) :: s) (.ref NT.EndTag) t Δ)
    (hn : Δ.lookup 0 = some name) :
    name ∉ voidCps ∧ name.map lowerAscii ≠ "!doctype".toList.map Char.toNat := by
  rw [← not_or]
  intro hv
  obtain ⟨es, h⟩ := h
  rcases h.inside with h | ⟨k, j0, r, b, Γ, fs, hs, hb, hp⟩
  · cases h
  cases hs
  have r25 : grammar.rules[NT.RegularElement]? = some rule25 := by decide +kernel
  rw [r25] at hb; cases hb
  rcases path_alts rule25 hp with ⟨a, b, p, gs, hab, hm, hp⟩ | ⟨gs, hp⟩
  · obtain ⟨h1, h2⟩ := alts_check a b hab hp.shape_here
    obtain ⟨j, hj, hi, rfl⟩ := tag_name hp h1
    simp only [List.lookup_cons_self, Option.some.injEq] at hn
    subst hn
    have hlt := (Array.getElem?_eq_some_iff.mp hi).1
    have hnone : ∃ v ∈ [33] :: voidCps, ∀ o c, (60 :: v)[o]? = some c → S[i + o]? = some c := by
      rcases hv with hv | hv
      · refine ⟨_, List.mem_cons_of_mem _ hv, fun o c ho => ?_⟩
        cases o with
        | zero => simpa [hi] using ho
        | succ o =>
          have := slice_text (S := S) (by simpa using ho)
          rwa [Nat.add_assoc, Nat.add_comm 1 o] at this
      · refine ⟨[33], List.mem_cons_self .., text_two hi ?_⟩
        generalize hw : slice S (i + 1) j = w at hv
        match w, hv with
        | d :: v, hv =>
          have h0 := slice_text (S := S) (i := i + 1) (j := j) (o := 0) (c := d) (by rw [hw]; rfl)
          have hd : lowerAscii d = 33 := (List.cons.inj hv).1
          have : d = 33 := by unfold lowerAscii at hd; split at hd <;> simp_all <;> omega
          simpa [this] using h0
    obtain ⟨v, hv, ht⟩ := hnone
    cases hm.det (fails_of_text hX ht 20 (h2 v hv) Γ)
  · have hlast : lastAlt rule25 = .seq (.lit [60] false) (.seq (.not (.ref 28)) (.seq (.capture 0 (.ref 22))
        (.seq (.ref 55) (.choice (.lit [47, 62] false) (.seq (.lit [62] false) (.seq (.ref 15)
          (.choice (.ref 24) (.ref 31)))))))) := rfl
    rw [hlast] at hp
    cases hp with
    | seqL h => cases h
    | seqR hm h1 =>
      obtain ⟨hi, he⟩ := lit_lt hm.toMatch
      cases he
      cases h1 with
      | seqL h => cases h
      | seqR hm h2 =>
        cases hm with
        | not hx =>
          cases h2 with
          | seqL h => cases h with | capture h => exact absurd h.shape_here (by simp [subs])
          | seqR hc h3 =>
            cases hc with
            | capture hc =>
              have hc := hc.toMatch
              have hz := noCap_env hc (by rfl) _ _ rfl
              subst hz
              have hd := h3.env_here rfl (by rfl)
              subst hd
              simp only [List.lookup_cons_self, Option.some.injEq] at hn
              subst hn
              have hlt := (Array.getElem?_eq_some_iff.mp hi).1
              obtain ⟨r, hr⟩ := excluded_void hX hc (Match.bound hX hc hlt rfl) hv
              cases hr.det hx

end SvelteSyntax.Pkg02Markup01
