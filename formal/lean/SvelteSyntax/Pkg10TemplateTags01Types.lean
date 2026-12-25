/-
  Annex D.4 (SvelteSyntax), work package 10-template-tags-01: with [TS] false, type parameters and
  type annotations of a snippet block are rejected, and with which codes
  (snippet.syntax.type-parameters, notation.syntax-error.ts-retry).

  `typeParameters_code` and `annotation_code` speak about every source text that stops being
  matchable in the signature of a snippet block; `typeParameters_first` and `annotation_first`
  about every source text whose first markup is such a block, without a hypothesis on the match.

  See spec/93-annex-d-formal/04-syntax.md.
-/
import SvelteSyntax.Pkg10TemplateTags01First

namespace SvelteSyntax.Pkg10TemplateTags01

open SvelteCore SvelteSyntax SvelteSyntax.Generated SvelteSyntax.Errors SvelteSyntax.RowsFail
  SvelteSyntax.Full SvelteSyntax.Pkg00Front01

section
variable {S : Array Nat} {X : Ext} {Γ Γ' : Env}

/-! ## The source text is rejected -/

/-- A repetition that ends at `b` tries its operand once more there (sec-match step 10). -/
theorem star_last {e : Expr} {i : Nat} {r : Option (Nat × Env)}
    (h : Match grammar S X (.star e) i Γ r) : ∀ b Γ', r = some (b, Γ') →
      Chain grammar S X (.star e) i Γ [] (.star e) b Γ' := by
  generalize he : Expr.star e = e' at h
  induction h with
  | starDone _ => intro b Γ' h; cases h; exact .here
  | starStep h _ _ ih => cases he; intro b Γ' hr; exact .starNext h (ih rfl b Γ' hr)
  | _ => cases he

/-- **A source text that stops being matchable before its end is rejected**
    (notation.grammar.whole-input, sec-grammar-notation-syntax-errors). -/
theorem stops_rejected (hX : ExtSound External.mayBeEmpty S X) {k : Nat} (hk : k < S.size)
    (h : ∀ p y, Fails S X p y → p ≤ k) (XTs : Option Ext) (D : DeclOracle) :
    Int.syntaxErrorInt S X XTs D ≠ none := by
  intro hn
  obtain ⟨Γ, hm⟩ := (Int.syntaxErrorInt_none_iff S X XTs D hX).mp hn
  generalize he : Expr.ref goal = e at hm
  generalize hr : some (S.size, Γ) = r at hm
  cases hm with
  | @ref _ _ _ _ r hb hm =>
    cases he
    rw [show grammar.rules[goal]? = some (.star topItem) from component_rule] at hb
    cases hb
    cases r with
    | none => cases hr
    | some r =>
      obtain ⟨j, Γ₁⟩ := r
      simp only [Option.map_some, Option.some.injEq, Prod.mk.injEq] at hr
      obtain ⟨rfl, -⟩ := hr
      have hc := star_last hm _ _ rfl
      obtain ⟨ds, e, hb⟩ := lt_rules NT.ScriptElement (by simp)
      have h1 : Chain grammar S X (.star topItem) S.size Γ₁ [(NT.ScriptElement, S.size)]
          (.lit (60 :: ds) false) S.size Γ₁ := by
        rw [topItem_eq]
        exact .starIn (.choiceL (Chain.call (s := []) hb (.seqL .here)))
      have h2 := Chain.call (k := goal) component_rule (chain_trans hc h1)
      have hl : litStep S (60 :: ds) false S.size = none := by simp [litStep, litAt]
      have := h _ ⟨.lit (60 :: ds) (litK S [(NT.ScriptElement, S.size), (goal, 0)] (60 :: ds) false S.size),
        [(NT.ScriptElement, S.size), (goal, 0)]⟩ ⟨_, _, _, h2, .lit hl⟩
      omega
  | _ => cases he

/-! ## The second match with [TS] true -/

/-- **The second match gives `js_parse_error`** (notation.syntax-error.ts-retry): the source text
    matches with [TS] true (`XT`), and the text matched by some external nonterminal then
    contains TypeScript syntax other than the type parameters of a snippet block
    (`Errors.containsTs`). -/
def TypeScriptText (S : Array Nat) (X XT : Ext) : Prop :=
  ∃ Γ ts, MatchT grammar S XT (.ref goal) 0 [] (some (S.size, Γ, ts)) ∧
    ∃ l ∈ ts.flatMap extLeaves, containsTs S X l = true

theorem retry_code {XT : Ext} (hT : ExtSound External.mayBeEmpty S XT) {c : String}
    (hc : c = "expected_token" ∨ c = "js_parse_error") :
    (TypeScriptText S X XT → tsRetry S X (some XT) (fuel S.size) c = "js_parse_error") ∧
    (¬ TypeScriptText S X XT → tsRetry S X (some XT) (fuel S.size) c = c) := by
  obtain ⟨r, hr⟩ := Option.ne_none_iff_exists'.mp
    (interp_fuel S XT hT Build.goal_lt (Nat.zero_le _) [] (Nat.le_refl _))
  have hm := interp_sound hr
  have h1 : (c == "expected_token" || c == "js_parse_error") = true := by
    rcases hc with rfl | rfl <;> decide
  unfold tsRetry
  simp only [h1, ite_true, hr]
  constructor
  · rintro ⟨Γ, ts, h2, l, h3, h4⟩
    cases h2.det hm
    have : (ts.flatMap extLeaves).any (containsTs S X) = true := List.any_eq_true.mpr ⟨l, h3, h4⟩
    simp [this]
  · intro hn
    rcases r with _ | ⟨j, Γ, ts⟩
    · rfl
    · simp only
      split
      · rename_i h
        simp only [Bool.and_eq_true, beq_iff_eq] at h
        obtain ⟨rfl, h⟩ := h
        obtain ⟨l, h3, h4⟩ := List.any_eq_true.mp h
        exact absurd ⟨Γ, ts, hm, l, h3, h4⟩ hn
      · rfl

/-- **What "other than the type parameters" means for the signature of a snippet block**
    (notation.syntax-error.ts-retry): a signature with type parameters, from `<` at `a` to its end
    `b`, contains other TypeScript syntax exactly when the parser with [TS] false does not read the
    text after the type parameters as the same parameter list. -/
theorem containsTs_signature {P : Parser} (hP : ParametersBy S false X P) {a b c : Nat}
    (ha : S[a]? = some 60) (hc : bracketScan S (S.size + 1) (a + 1) [.angle] = .close c) :
    containsTs S X (.snippetParameters, a, b) = true ↔ ¬ ParameterListAt S P (c + 1) b := by
  have hw := skipWs_run S S.size (c + 1) (Nat.sub_le _ _)
  have hang : angleClose S a = c := by simp [angleClose, hc]
  have h1 : ParameterListAt S P (c + 1) b ↔ ParameterListAt S P (skipWsFrom S S.size (c + 1)) b := by
    have hs : WsRun S (skipWsFrom S S.size (c + 1)) (skipWsFrom S S.size (c + 1)) :=
      ⟨Nat.le_refl _, fun m h1 h2 => by omega, hw.2.2⟩
    constructor
    · rintro ⟨m, h1, h2⟩; obtain rfl := h1.unique hw; exact ⟨_, hs, h2⟩
    · rintro ⟨m, h1, h2⟩; obtain rfl := h1.unique hs; exact ⟨_, hw, h2⟩
  have h2 : X .snippetParameters (skipWsFrom S S.size (c + 1)) = some b ↔
      ParameterListAt S P (skipWsFrom S S.size (c + 1)) b := by
    rw [hP, externalSnippetParameters_iff]; simp
  have hb : (External.snippetParameters == External.snippetParameters) = true := by decide
  unfold containsTs
  simp only [hb, ha, beq_self_eq_true, Bool.and_self, ite_true, hang]
  rw [h1, ← h2, bne_iff_ne]

/-! ## The codes -/

/-- The code of a source text that stops being matchable at a signature
    (snippet.syntax.type-parameters): the source text is rejected, with the code of the signature,
    or that of the second match. -/
theorem signature_code {XT : Ext} (hX : ExtSound External.mayBeEmpty S X)
    (hT : ExtSound External.mayBeEmpty S XT) (hU : UnicodeBy S X) {i k : Nat} {D : DeclOracle}
    (h : SignatureStop S X i k) (hx : X .snippetParameters k = none)
    (hc : S[k]? = some 60 ∨ S[k]? = some 40)
    (hd : NoDeclCode S X D)
    {c : String} (he : extCode S X false .snippetParameters k = c)
    (hcc : c = "expected_token" ∨ c = "js_parse_error") :
    ∃ e, Int.syntaxErrorInt S X (some XT) D = some e ∧ e.pos = k ∧
      (TypeScriptText S X XT → e.code = "js_parse_error") ∧ (¬ TypeScriptText S X XT → e.code = c) := by
  have hk : k < S.size := by rcases hc with h | h <;> exact lt_size h
  have hrej := stops_rejected hX hk (fun p y hy => (h.farthest p y hy).1) (some XT) D
  have hcl := signature_classify (D := D) (ts := false) hX hU h hx hc hd
  have hpos := stops_pos hX (signature_failures hX hU h hx).1
  have hret := retry_code (X := X) hT hcc
  rw [he] at hcl
  unfold Int.syntaxErrorInt Int.syntaxErrorIntWith at hrej ⊢
  generalize hR : runL S X (fuel S.size) = R at hrej hcl hpos ⊢
  obtain ⟨r, fl⟩ := R
  simp only at hrej hcl hpos ⊢
  split at hrej
  · exact absurd rfl hrej
  · rename_i ha
    refine ⟨_, by rw [ite_eq_right ha], hpos, ?_⟩
    simp only [Option.isNone_some, hcl]
    exact hret

/-- **With [TS] false, type parameters are rejected with `expected_token`, or `js_parse_error` when the
    source text contains other TypeScript syntax** (snippet.syntax.type-parameters,
    notation.syntax-error.ts-retry): for every source text that stops being matchable in the
    signature of a snippet block, at the `<` that stands there. -/
theorem typeParameters_code {XT : Ext} {P : Parser} (hX : ExtSound External.mayBeEmpty S X)
    (hT : ExtSound External.mayBeEmpty S XT) (hU : UnicodeBy S X) (hP : ParametersBy S false X P)
    {i k : Nat} {D : DeclOracle} (h : SignatureStop S X i k) (hk : S[k]? = some 60)
    (hd : NoDeclCode S X D) :
    ∃ e, Int.syntaxErrorInt S X (some XT) D = some e ∧ e.pos = k ∧
      (TypeScriptText S X XT → e.code = "js_parse_error") ∧
      (¬ TypeScriptText S X XT → e.code = "expected_token") := by
  obtain ⟨N, hN⟩ := h.opening []
  refine signature_code hX hT hU h (typeParameters_fail hP hN hk) (.inl hk) hd ?_ (.inl rfl)
  refine extCode_snippet_noParen S X false k (.inl rfl) ?_
  have h60 : cpAt S k = 60 := by simp [cpAt, hk]
  have : skipWsFrom S S.size k = k := by
    cases S.size with
    | zero => rfl
    | succ n => simp [skipWsFrom, h60, show isWs 60 = false by decide]
  rw [this, h60]; decide

/-- The parentheses of the text from `a` to `b` are balanced (sec-externalsnippetparameters step 5).
    0x110000 is not a code point. -/
inductive Balanced (S : Array Nat) : Nat → Nat → Prop where
  | nil {a} : Balanced S a a
  | other {a b c} : S[a]? = some c → c ≠ 40 → c ≠ 41 → c ≠ 0x110000 → Balanced S (a + 1) b → Balanced S a b
  | parens {a m b} : S[a]? = some 40 → Balanced S (a + 1) m → S[m]? = some 41 →
      Balanced S (m + 1) b → Balanced S a b

theorem Balanced.le {a b : Nat} (h : Balanced S a b) : a ≤ b := by
  induction h with
  | nil => exact Nat.le_refl _
  | other _ _ _ _ ih => omega
  | parens _ _ _ _ ih₁ ih₂ => omega

theorem Balanced.close {a b : Nat} (h : Balanced S a b) :
    ∀ n d, 1 ≤ d → extCode.close S (b - a + n) a d = extCode.close S n b d := by
  induction h with
  | nil => intro n d _; rw [Nat.sub_self, Nat.zero_add]
  | @other a b c hc h1 h2 h3 hb ih =>
    intro n d hd
    have := hb.le
    rw [show b - a + n = (b - (a + 1) + n) + 1 by omega, extCode.close]
    have hcp : cpAt S a = c := by simp [cpAt, hc]
    simp [hcp, h1, h2, h3, ih n d hd]
  | @parens a m b ho h1 hm h2 ih₁ ih₂ =>
    intro n d hd
    have l1 := h1.le
    have l2 := h2.le
    have c1 : cpAt S a = 40 := by simp [cpAt, ho]
    have c2 : cpAt S m = 41 := by simp [cpAt, hm]
    rw [show b - a + n = (m - (a + 1) + ((b - (m + 1) + n) + 1)) + 1 by omega, extCode.close]
    simp only [c1, Nat.reduceBEq, Bool.false_eq_true, Bool.false_and, ite_false, ite_true]
    rw [ih₁ _ (d + 1) (by omega), extCode.close]
    have hd1 : (d + 1 == 1) = false := beq_eq_false_iff_ne.mpr (by omega)
    simp only [c2, Nat.reduceBEq, Bool.false_eq_true, Bool.true_and, ite_false, ite_true, hd1,
      Nat.add_sub_cancel]
    exact ih₂ n d hd

/-- **With [TS] false, a parameter type annotation is rejected with `js_parse_error`**
    (snippet.syntax.type-parameters): for every source text that stops being matchable in the
    signature of a snippet block, where a parenthesized text stands that the ECMAScript parser does
    not read as a parameter list, as with `(text: string)`. The second match does not change
    the code. -/
theorem annotation_code {XT : Ext} {P : Parser} (hX : ExtSound External.mayBeEmpty S X)
    (hT : ExtSound External.mayBeEmpty S XT) (hU : UnicodeBy S X) (hP : ParametersBy S false X P)
    {i k e : Nat} {D : DeclOracle} (h : SignatureStop S X i k) (hk : S[k]? = some 40)
    (hb : Balanced S (k + 1) e) (he : S[e]? = some 41) (hn : ∀ e', ¬ ParameterListAt S P k e')
    (hd : NoDeclCode S X D) :
    ∃ r, Int.syntaxErrorInt S X (some XT) D = some r ∧ r.pos = k ∧ r.code = "js_parse_error" := by
  have hx : X .snippetParameters k = none := by
    cases hc : X .snippetParameters k with
    | none => rfl
    | some e' =>
      rw [hP, externalSnippetParameters_iff] at hc
      rcases hc with ⟨-, h⟩ | ⟨h, -⟩
      · exact absurd h (hn e')
      · cases h.1
  have h40 : cpAt S k = 40 := by simp [cpAt, hk]
  have h41 : cpAt S e = 41 := by simp [cpAt, he]
  have hcode : extCode S X false .snippetParameters k = "js_parse_error" := by
    have hskip : skipWsFrom S S.size k = k := by
      cases S.size with
      | zero => rfl
      | succ n => simp [skipWsFrom, h40, show isWs 40 = false by decide]
    have hle := hb.le
    have hlt := lt_size he
    have hcl : extCode.close S S.size (k + 1) 1 = true := by
      have := hb.close (S.size - e + (k + 1)) 1 (Nat.le_refl _)
      rw [show e - (k + 1) + (S.size - e + (k + 1)) = S.size by omega] at this
      rw [this, show S.size - e + (k + 1) = (S.size - e + k) + 1 by omega, extCode.close]
      simp [h41]
    simp [extCode, hskip, h40, hcl]
  obtain ⟨r, h1, h2, h3, h4⟩ := signature_code hX hT hU h hx (.inr hk) hd hcode (.inr rfl)
  refine ⟨r, h1, h2, ?_⟩
  by_cases ht : TypeScriptText S X XT
  · exact h3 ht
  · exact h4 ht

/-- **`typeParameters_code` without a hypothesis on the match** (snippet.syntax.type-parameters): for
    every source text that begins with text (no `<` and no `{` before `i`) and the opening tag of a
    snippet block, with `<` after the name, whatever follows the `<`. -/
theorem typeParameters_first {XT : Ext} {P : Parser} (hX : ExtSound External.mayBeEmpty S X)
    (hT : ExtSound External.mayBeEmpty S XT) (hU : UnicodeBy S X) (hP : ParametersBy S false X P)
    (hD : DeclarationsBy S X P) {i k : Nat} (htext : ∀ m, m < i → S[m]? ≠ some 60 ∧ S[m]? ≠ some 123)
    (ho : ∀ Γ, ∃ N, SnippetOpen S X Γ i k N) (hk : S[k]? = some 60) (D : DeclOracle) :
    ∃ e, Int.syntaxErrorInt S X (some XT) D = some e ∧ e.pos = k ∧
      (TypeScriptText S X XT → e.code = "js_parse_error") ∧
      (¬ TypeScriptText S X XT → e.code = "expected_token") := by
  obtain ⟨N, hN⟩ := ho []
  obtain ⟨h1, h2⟩ := signature_first hX hU hD htext ho (typeParameters_fail hP hN hk)
  exact typeParameters_code hX hT hU hP h1 hk (noDeclCode_of hX (h2 D))

/-- **`annotation_code` without a hypothesis on the match** (snippet.syntax.type-parameters). -/
theorem annotation_first {XT : Ext} {P : Parser} (hX : ExtSound External.mayBeEmpty S X)
    (hT : ExtSound External.mayBeEmpty S XT) (hU : UnicodeBy S X) (hP : ParametersBy S false X P)
    (hD : DeclarationsBy S X P) {i k e : Nat} (htext : ∀ m, m < i → S[m]? ≠ some 60 ∧ S[m]? ≠ some 123)
    (ho : ∀ Γ, ∃ N, SnippetOpen S X Γ i k N) (hk : S[k]? = some 40) (hb : Balanced S (k + 1) e)
    (he : S[e]? = some 41) (hn : ∀ e', ¬ ParameterListAt S P k e') (D : DeclOracle) :
    ∃ r, Int.syntaxErrorInt S X (some XT) D = some r ∧ r.pos = k ∧ r.code = "js_parse_error" := by
  have hx : X .snippetParameters k = none := by
    cases hc : X .snippetParameters k with
    | none => rfl
    | some e' =>
      rw [hP, externalSnippetParameters_iff] at hc
      rcases hc with ⟨-, h⟩ | ⟨h, -⟩
      · exact absurd h (hn e')
      · cases h.1
  obtain ⟨h1, h2⟩ := signature_first hX hU hD htext ho hx
  exact annotation_code hX hT hU hP h1 hk hb he hn (noDeclCode_of hX (h2 D))

end

end SvelteSyntax.Pkg10TemplateTags01
