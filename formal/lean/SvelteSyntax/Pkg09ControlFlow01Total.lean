/-
  Annex D.4 (SvelteSyntax), work package 09-control-flow-01: the cases of
  `Pkg09ControlFlow01Theorems` are all the cases (block.expression, block.eof-in-tag, each.pattern,
  each.index-identifier, await.pattern). For a `{`, white space and `#` where the content of any open
  construct is read, either the grammar matches a whole opening tag of a block (`BlockTag`), or the
  source text is rejected with one of the codes of sec-blocks-syntax-errors; the codes
  `unexpected_eof` and `unterminated_string_constant` occur only at a bracket of a pattern, or a `<`
  of type parameters, that is not closed before the end of the source text (`Unclosed`). The same
  for the value of `{:then` and `{:catch`, for the expression of `{:else if`, and for a closing tag
  of the open block.
-/
import SvelteSyntax.Pkg09ControlFlow01Theorems

namespace SvelteSyntax.Pkg09ControlFlow01

open SvelteCore SvelteSyntax SvelteSyntax.Generated SvelteSyntax.Errors SvelteSyntax.Full
  SvelteSyntax.RowsFail SvelteSyntax.Pkg00Front01

variable {S : Array Nat} {X : Ext} {D : DeclOracle} {t u i j pm : Nat} {c : String}
  {XTs : Option Ext} {κ : Kind} {ts : Bool} {Γ : Env}

/-- At `pm` a `{` or `[`, or with [TS] a `<`, is not closed before the end of the source text, and `c`
    is the code of bracket matching (sec-bracket-matching steps 1 and 4). -/
def Unclosed (S : Array Nat) (ts : Bool) (pm : Nat) (c : String) : Prop :=
  ∃ o, (o = .unclosed ∨ o = .inLiteral) ∧ c = o.code ∧
    (BracketAt S pm o ∨ ts = true ∧ S[pm]? = some 60 ∧ Brackets S (pm + 1) [.angle] o)

/-- The codes of an opening tag that is not read (sec-blocks-syntax-errors). -/
def TagCode (S : Array Nat) (ts : Bool) (pm : Nat) (c : String) : Prop :=
  c ∈ ["expected_block_type", "expected_whitespace", "expected_token", "js_parse_error",
    "unexpected_reserved_word", "expected_identifier", "expected_pattern"] ∨ Unclosed S ts pm c

theorem ws_run (hw : WsRun S i j) : Match grammar S X (.ref 0) i Γ (some (j, Γ)) :=
  (jws (P := fun _ _ _ => True) (T := fun _ _ _ => True) (stk := []) (h := false) hw trivial (by simp)).run

theorem req_run (hw : WsRun S i j) (hlt : i < j) : Match grammar S X (.ref 1) i Γ (some (j, Γ)) :=
  (jreq (P := fun _ _ _ => True) (T := fun _ _ _ => True) (stk := []) (h := false) hw hlt trivial (by simp)).run

theorem ext_ok {x : External} (h : X x i = some j) : Match grammar S X (.ext x) i Γ (some (j, Γ)) := by
  have hm : Match grammar S X (.ext x) i Γ _ := .ext
  rwa [h] at hm

theorem run_bound (hw : WsRun S i j) (hi : i ≤ S.size) : j ≤ S.size := by
  rcases run_le hw with h | h <;> omega

theorem ident_total (hA : Answers S X) (hi : i ≤ S.size) :
    (∃ e, i < e ∧ e ≤ S.size ∧ Match grammar S X (.ref NT.Identifier) i [] (some (e, []))) ∨
      ∃ c, IdentCode S X i [] c := by
  obtain ⟨r, hr, -⟩ := Match.total grammar_wellFormed hA.sound (n := 2)
    (Array.getElem?_eq_some_iff.mp r2).1 hi []
  cases r with
  | none => exact .inr (identCode_of_none hr)
  | some p =>
    obtain ⟨e, Γ'⟩ := p
    cases (plain_env hr rfl []).2 _ rfl
    exact .inl ⟨e, IndexRead.apply.jidlt (v := 0) (pm := 0) hA hr, Match.bound hA.sound hr hi rfl, hr⟩

/-- The code of `@Pattern` where it does not match (sec-externalpattern). -/
theorem pattern_code : TagCode S ts i (extCode S X ts .pattern i) := by
  by_cases hs : S[i]? = some 123 ∨ S[i]? = some 91
  · obtain ⟨d, h, hd⟩ : ∃ d, S[i]? = some d ∧ (d = 123 ∨ d = 91) := by
      rcases hs with h | h <;> exact ⟨_, h, by simp⟩
    obtain ⟨o, d', h', hd', hb⟩ := BracketAt.exists h hd
    have hsc := hb.scan (S.size + 1) (by omega)
    have hid := identifierEnd_none (bracket_start (X := X) h' hd')
    have he : extCode S X ts .pattern i = o.code := by
      unfold extCode
      simp only [hid, cpAt_some h', hsc]
      rcases hd' with rfl | rfl <;> cases o <;> rfl
    rw [he]
    cases o with
    | closed => exact .inl (by simp [BracketEnd.code])
    | mismatch => exact .inl (by simp [BracketEnd.code])
    | unclosed => exact .inr ⟨_, .inl rfl, rfl, .inl ⟨_, h', hd', hb⟩⟩
    | inLiteral => exact .inr ⟨_, .inr rfl, rfl, .inl ⟨_, h', hd', hb⟩⟩
  · have h1 : cpAt S i ≠ 123 := fun h => hs (.inl ((cpAt_iff (by omega)).mp h))
    have h2 : cpAt S i ≠ 91 := fun h => hs (.inr ((cpAt_iff (by omega)).mp h))
    refine .inl ?_
    unfold extCode
    simp only
    split
    · split
      · split <;> simp
      · simp
    · simp [h1, h2]

/-- The code of `@SnippetParameters` where it does not match (sec-externalsnippetparameters). -/
theorem params_codes : TagCode S ts i (extCode S X ts .snippetParameters i) := by
  by_cases hs : ts = true ∧ S[i]? = some 60
  · obtain ⟨rfl, h⟩ := hs
    obtain ⟨o, hb⟩ := Brackets.total S _ (i + 1) [.angle] (Nat.le_refl _) (by simp) (by simp [isBracket])
    cases o with
    | closed k =>
      refine .inl ?_
      unfold extCode
      simp only [cpAt_some h, hb.scan (S.size + 1) (by omega), BracketEnd.result]
      simp only [beq_self_eq_true, Bool.and_self, ite_true]
      split
      · simp
      · split <;> simp
    | mismatch =>
      refine .inl ?_
      unfold extCode
      simp [cpAt_some h, hb.scan (S.size + 1) (by omega), BracketEnd.result]
    | unclosed => exact .inr ⟨_, .inl rfl, typeParams_code h hb (.inl rfl), .inr ⟨rfl, h, hb⟩⟩
    | inLiteral => exact .inr ⟨_, .inr rfl, typeParams_code h hb (.inr rfl), .inr ⟨rfl, h, hb⟩⟩
  · refine .inl ?_
    have h1 : (ts && cpAt S i == 60) = false := by
      cases ts with
      | false => rfl
      | true => simpa using fun h => hs ⟨rfl, (cpAt_iff (by omega)).mp h⟩
    unfold extCode
    simp only [h1, Bool.false_eq_true, ite_false]
    split
    · simp
    · split <;> simp

/-- White space and an expression: read, or `ExprBad` (block.expression). -/
theorem expr_total {y : External} (p : Nat) : (∃ i, ExprRead S X y p i) ∨ ∃ q c, ExprBad S X y p q c := by
  by_cases hw : WsAt S p
  · obtain ⟨i₁, hr⟩ := exists_run (S := S) p
    have hlt := hr.lt_iff.mpr hw
    cases hx : X y i₁ with
    | none => exact .inr ⟨_, _, .expr hlt hr hx⟩
    | some i₂ => obtain ⟨i, hi⟩ := exists_run (S := S) i₂; exact .inl ⟨i, i₁, i₂, hlt, hr, hx, hi⟩
  · exact .inr ⟨_, _, .ws hw⟩

theorem ExprBad.code {y : External} {q : Nat} (h : ExprBad S X y i q c) : TagCode S ts q c := by
  cases h <;> exact .inl (by simp)

theorem ValueBad.code {q : Nat} (h : ValueBad S X ts i q c) : TagCode S ts q c := by
  cases h with
  | ws => exact .inl (by simp)
  | pattern => exact pattern_code

/-- White space and a pattern: read, or `ValueBad` (each.pattern, await.pattern). -/
theorem value_total (p : Nat) : (∃ i₁ e, p < i₁ ∧ WsRun S p i₁ ∧ X .pattern i₁ = some e) ∨
    ∃ q c, ValueBad S X ts p q c := by
  by_cases hw : WsAt S p
  · obtain ⟨i₁, hr⟩ := exists_run (S := S) p
    have hlt := hr.lt_iff.mpr hw
    cases hx : X .pattern i₁ with
    | none => exact .inr ⟨_, _, .pattern hlt hr hx⟩
    | some e => exact .inl ⟨i₁, e, hlt, hr, hx⟩
  · exact .inr ⟨_, _, .ws hw⟩

theorem opt_no {a : Expr} (h : Match grammar S X a i Γ none) : Match grammar S X (.opt a) i Γ (some (i, Γ)) :=
  .optNone h
theorem opt_yes {a : Expr} (h : Match grammar S X a i Γ (some (j, Γ))) : Match grammar S X (.opt a) i Γ (some (j, Γ)) :=
  .optOk h

/-- What follows the expression in the opening tag of an each block (sec-each-block-syntax). -/
def eachRest : Expr := seqTo [.opt (.ref NT.EachBlockContext), .opt (.ref NT.EachBlockIndex),
  .opt (.ref NT.EachBlockKey), .ref NT.OptionalWhiteSpace] (.lit [125] false)

theorem index_opt {e f : Nat} (h : IndexRead S X e f) : Match grammar S X (.opt (.ref 73)) e Γ (some (f, Γ)) := by
  cases h with
  | absent hw hn => exact opt_no (.ref r73 (.seqOk (ws_run hw) (.seqFail (lit_norun (litAt_head hn)))))
  | read hw hc hw' hm =>
    exact opt_yes (.ref r73 (.seqOk (ws_run hw) (.seqOk (lit1_run hc) (.seqOk (ws_run hw') (plain_some rfl hm Γ)))))

theorem context_opt {e : Nat} (h : ContextRead S X i e) : Match grammar S X (.opt (.ref 72)) i Γ (some (e, Γ)) := by
  cases h with
  | absent hn => exact opt_no (.ref r72 (.seqFail (lit_norun (litAt_head hn))))
  | read hl hlt hw hp => exact opt_yes (.ref r72 (.seqOk (lit_run hl) (.seqOk (req_run hw hlt) (ext_ok hp))))

/-- **The opening tag of an each block after its expression**: it is read, or one of the cases of
    `EachBad` holds (block.expression, each.pattern, each.index-identifier). -/
theorem each_total (hA : Answers S X) (hi : i ≤ S.size) (hnw : ¬ WsAt S i) :
    (∃ j, ∀ Γ, Match grammar S X eachRest i Γ (some (j, Γ))) ∨ ∃ q c, EachBad S X ts i q c := by
  have hrun : WsRun S i i := ⟨Nat.le_refl _, fun _ h1 h2 => by omega, hnw⟩
  -- the context
  by_cases hcx : (∃ e, ContextRead S X i e ∧ e ≤ S.size ∧ (e = i ∨ i + 2 < e)) ∨ litAt S false [97, 115] i = false
  case neg =>
    have hl : litAt S false [97, 115] i = true := by
      cases h : litAt S false [97, 115] i with
      | true => rfl
      | false => exact absurd (.inr h) hcx
    rcases value_total (S := S) (X := X) (ts := ts) (i + 2) with ⟨i₁, e, h1, h2, h3⟩ | ⟨q, c, h⟩
    · have := hA.sound .pattern _ _ h3
      exact absurd (.inl ⟨e, .read hl h1 h2 h3, this.2.1, .inr (by omega)⟩) hcx
    · exact .inr ⟨q, c, .context hl h⟩
  by_cases hex : litAt S false [97, 115] i = false ∧ S[i]? ≠ some 44 ∧ S[i]? ≠ some 40 ∧ S[i]? ≠ some 125
  · exact .inr ⟨_, _, .extra hex.1 hex.2.1 hex.2.2.1 hex.2.2.2⟩
  obtain ⟨e, hc, he, hie⟩ : ∃ e, ContextRead S X i e ∧ e ≤ S.size ∧ (e = i ∨ i + 2 < e) := by
    rcases hcx with h | h
    · exact h
    · refine ⟨i, .absent fun h97 => hex ⟨h, ?_⟩, hi, .inl rfl⟩
      rw [h97]; simp
  -- the index
  obtain ⟨v, hv⟩ := exists_run (S := S) e
  have hvs := run_bound hv he
  have hix : (∃ f, IndexRead S X e f ∧ f ≤ S.size ∧ (f = e ∨ e < f)) ∨ ∃ q c, EachBad S X ts i q c := by
    by_cases h44 : S[v]? = some 44
    · obtain ⟨q, hq⟩ := exists_run (S := S) (v + 1)
      have hv1 := (Array.getElem?_eq_some_iff.mp h44).1
      rcases ident_total hA (run_bound hq hv1) with ⟨f, h1, h2, h3⟩ | ⟨c, h⟩
      · have := hv.1; have := hq.1
        exact .inl ⟨f, .read hv h44 hq h3, h2, .inr (by omega)⟩
      · exact .inr ⟨q, c, .index hc hv h44 hq h⟩
    · exact .inl ⟨e, .absent hv h44, he, .inl rfl⟩
  rcases hix with ⟨f, hf, hfs, hef⟩ | h
  case inr => exact .inr h
  -- the key
  obtain ⟨w, hw⟩ := exists_run (S := S) f
  have hw1 := hw.1
  by_cases h40 : S[w]? = some 40
  · obtain ⟨i₁, h1⟩ := exists_run (S := S) (w + 1)
    cases hx : X .expression i₁ with
    | none => exact .inr ⟨_, _, .key hc hf hw h40 h1 hx⟩
    | some i₂ =>
    obtain ⟨i₃, h3⟩ := exists_run (S := S) i₂
    by_cases h41 : S[i₃]? = some 41
    · obtain ⟨q, hq⟩ := exists_run (S := S) (i₃ + 1)
      by_cases h125 : S[q]? = some 125
      · exact .inl ⟨q + 1, fun Γ => .seqOk (context_opt hc) (.seqOk (index_opt hf) (.seqOk (opt_yes (.ref r74 (.seqOk (ws_run hw)
          (.seqOk (lit1_run h40) (.seqOk (ws_run h1) (.seqOk (ext_ok hx) (.seqOk (ws_run h3) (lit1_run h41)))))))) (.seqOk (ws_run hq)
          (lit1_run h125))))⟩
      · exact .inr ⟨_, _, .keyRest hc hf hw h40 h1 hx h3 h41 hq h125⟩
    · exact .inr ⟨_, _, .keyEnd hc hf hw h40 h1 hx h3 h41⟩
  · by_cases h125 : S[w]? = some 125
    · exact .inl ⟨w + 1, fun Γ => .seqOk (context_opt hc) (.seqOk (index_opt hf) (.seqOk (opt_no (.ref r74 (.seqOk (ws_run hw)
        (.seqFail (lit_norun (litAt_head h40)))))) (.seqOk (ws_run hw) (lit1_run h125))))⟩
    · refine .inr ⟨_, _, .rest hc hf hw ?_ h40 h125⟩
      -- where nothing is read, `extra` is the case
      apply Decidable.byContradiction
      intro hn
      have hee : e = i := by omega
      have hff : f = i := by omega
      subst hee
      have hww : w = e := by omega
      subst hww
      have hc97 : litAt S false [97, 115] w = false := by
        cases hc with
        | absent h => exact litAt_head h
        | read _ h1 _ h3 => have := (hA.sound .pattern _ _ h3).1; omega
      refine hex ⟨hc97, ?_, h40, h125⟩
      intro h44
      subst hff
      cases hf with
      | absent h1 h2 => rw [h1.unique hrun] at h2; exact h2 h44
      | read h1 _ h2 h3 => have := IndexRead.apply.jidlt (v := 0) (pm := 0) hA h3; have := h1.1; have := h2.1; omega

theorem EachBad.code {q : Nat} (h : EachBad S X ts i q c) : TagCode S ts q c := by
  cases h with
  | context _ h => exact h.code
  | index _ _ _ _ h => cases h <;> exact .inl (by simp)
  | _ => exact .inl (by simp)

/-- What follows the expression in the opening tag of an await block, up to `}` (sec-await-block-syntax). -/
inductive AwaitRest : Expr → Level → Prop
  | plain : AwaitRest (.lit [125] false) .awaitBoth
  | then : AwaitRest (.seq (.lit [116, 104, 101, 110] false) (.seq (.ref NT.AwaitBlockInlineValue) (.lit [125] false))) .awaitCatch
  | catch : AwaitRest (.seq (.lit [99, 97, 116, 99, 104] false) (.seq (.ref NT.AwaitBlockInlineValue) (.lit [125] false))) .awaitThen

/-- **The opening tag of an await block after its expression**: it is read, or one of the cases of
    `AwaitBad` holds (block.expression, await.pattern). -/
theorem await_total (hA : Answers S X) :
    (∃ e L j, AwaitRest e L ∧ ∀ Γ, Match grammar S X e i Γ (some (j, Γ))) ∨ ∃ q c, AwaitBad S X ts i q c := by
  by_cases h125 : S[i]? = some 125
  · exact .inl ⟨_, _, _, .plain, fun Γ => lit1_run h125⟩
  -- a value after the keyword `kw`
  have key : ∀ kw, kw = kThen' ∨ kw = kCatch' → litAt S false kw i = true →
      (∃ j, ∀ Γ, Match grammar S X (.seq (.ref 81) (.lit [125] false)) (i + kw.length) Γ (some (j, Γ))) ∨
        ∃ q c, AwaitBad S X ts i q c := by
    intro kw hkw hl
    obtain ⟨e, he⟩ := exists_run (S := S) (i + kw.length)
    by_cases h : S[e]? = some 125
    · exact .inl ⟨_, fun Γ => .seqOk (.ref r81 (.choiceOk (.seqOk (ws_run he) (.and (r := some _) (lit1_run h))))) (lit1_run h)⟩
    have hn : NotEmptyValue S (i + kw.length) := fun e' he' => by rw [he'.unique he]; exact h
    rcases value_total (S := S) (X := X) (ts := ts) (i + kw.length) with ⟨i₁, i₂, h1, h2, h3⟩ | ⟨q, c, hb⟩
    · obtain ⟨q, hq⟩ := exists_run (S := S) i₂
      have h4 := hA.sound .pattern _ _ h3
      have h5 := hq.1
      have h6 : i₁ ≠ i₂ := fun h => by have := h4.2.2 h.symm; cases this
      by_cases hc : S[q]? = some 125
      · refine .inl ⟨q + 1, fun Γ => .seqOk (.ref r81 (.choiceNext (.seqOk (ws_run he) (.and (r := none) (lit_norun (litAt_head h))))
          (.seqOk (req_run h2 h1) (.seqOk (ext_ok h3) (ws_run hq))))) (lit1_run hc)⟩
      · exact .inr ⟨_, _, .rest hkw hl h1 h2 (hn _ h2) h3 hq (by omega) hc⟩
    · exact .inr ⟨q, c, .value hkw hl hn hb⟩
  cases h1 : litAt S false kThen' i with
  | true =>
    rcases key _ (.inl rfl) h1 with ⟨j, h⟩ | h
    · exact .inl ⟨_, _, j, .then, fun Γ => .seqOk (lit_run h1) (h Γ)⟩
    · exact .inr h
  | false =>
    cases h2 : litAt S false kCatch' i with
    | true =>
      rcases key _ (.inr rfl) h2 with ⟨j, h⟩ | h
      · exact .inl ⟨_, _, j, .catch, fun Γ => .seqOk (lit_run h2) (h Γ)⟩
      · exact .inr h
    | false => exact .inr ⟨_, _, .extra h125 h1 h2⟩

theorem AwaitBad.code {q : Nat} (h : AwaitBad S X ts i q c) : TagCode S ts q c := by
  cases h with
  | value _ _ _ h => exact h.code
  | _ => exact .inl (by simp)

/-- What follows `#snippet` in the opening tag of a snippet block (sec-snippet-block). -/
def snippetRest : Expr := seqTo [.ref NT.RequiredWhiteSpace, .ref NT.Identifier, .ref NT.OptionalWhiteSpace,
  .ext .snippetParameters, .ref NT.OptionalWhiteSpace] (.lit [125] false)

/-- **The opening tag of a snippet block after `#snippet`**: it is read, or one of the cases of
    `SnippetBad` holds. -/
theorem snippet_total (hA : Answers S X) (hi : i ≤ S.size) :
    (∃ j, ∀ Γ, Match grammar S X snippetRest i Γ (some (j, Γ))) ∨ ∃ q c, SnippetBad S X ts i q c := by
  by_cases hw : WsAt S i
  case neg => exact .inr ⟨_, _, .ws hw⟩
  obtain ⟨i₁, hr⟩ := exists_run (S := S) i
  have hlt := hr.lt_iff.mpr hw
  rcases ident_total hA (run_bound hr hi) with ⟨q, h1, h2, h3⟩ | ⟨c, h⟩
  case inr => exact .inr ⟨_, _, .name hlt hr h⟩
  obtain ⟨v, hv⟩ := exists_run (S := S) q
  cases hx : X .snippetParameters v with
  | none => exact .inr ⟨_, _, .params hlt hr h3 h1 hv hx⟩
  | some e =>
    obtain ⟨w, he⟩ := exists_run (S := S) e
    by_cases h125 : S[w]? = some 125
    · exact .inl ⟨w + 1, fun Γ => .seqOk (req_run hr hlt) (.seqOk (plain_some rfl h3 Γ) (.seqOk (ws_run hv) (.seqOk (ext_ok hx)
        (.seqOk (ws_run he) (lit1_run h125)))))⟩
    · exact .inr ⟨_, _, .rest hlt hr h3 h1 hv hx he h125⟩

theorem SnippetBad.code {q : Nat} (h : SnippetBad S X ts i q c) : TagCode S ts q c := by
  cases h with
  | name _ _ h => cases h <;> exact .inl (by simp)
  | params => exact params_codes
  | _ => exact .inl (by simp)

/-- **Every opening tag is read or has its code** (sec-blocks-syntax-errors; block.expression,
    block.eof-in-tag): at `{`, optional white space and `#` where the content of any open construct is
    read, the grammar matches a whole opening tag of a block, or the source text is rejected, and the
    code is `expected_block_type`, `expected_whitespace`, `expected_token`, `js_parse_error` or a code
    of an identifier or pattern; it is `unexpected_eof` or `unterminated_string_constant` only at a
    `{` or `[` of a pattern, or at type parameters, that are not closed at the end of the source
    text. -/
theorem opening_total (hA : Answers S X) (ho : Open S X D t κ) (ht : Tag S t u 35) :
    (∃ e L j, BlockTag e L ∧ ∀ Γ, Match grammar S X e t Γ (some (j, Γ))) ∨
      ∃ pm c, Rejected S X XTs D c pm ∧ TagCode S XTs.isNone pm c := by
  have hus := (Array.getElem?_eq_some_iff.mp ht.marker).1
  -- the beginning of the tag
  have hd : ∀ {kw : List Nat} {es : List Expr} {e : Expr} {j : Nat} {Γ : Env}, litAt S false kw u = true →
      Match grammar S X (seqTo es e) (u + kw.length) Γ (some (j, Γ)) →
      Match grammar S X (tagExpr kw es e) t Γ (some (j, Γ)) := fun hl h =>
    .seqOk (lit1_run ht.brace) (.seqOk (ws_run ht.space) (.seqOk (lit_run hl) h))
  have expr : ∀ {y : External} {p i : Nat} {e : Expr} {j : Nat} {Γ : Env}, ExprRead S X y p i →
      Match grammar S X e i Γ (some (j, Γ)) → Match grammar S X (seqTo (exprPart y) e) p Γ (some (j, Γ)) := by
    intro y p i e j Γ he h
    obtain ⟨i₁, i₂, h1, h2, h3, h4⟩ := he.read
    exact .seqOk (req_run h2 h1) (.seqOk (ext_ok h3) (.seqOk (ws_run h4) h))
  have ends : ∀ {y : External} {p i : Nat}, ExprRead S X y p i → i ≤ S.size ∧ ¬ WsAt S i := by
    intro y p i he
    obtain ⟨i₁, i₂, -, -, h3, h4⟩ := he.read
    exact ⟨run_bound h4 (hA.sound _ _ _ h3).2.1, h4.2.2⟩
  have simple : ∀ {kw : List Nat} {L : Level}, kw = kIf ∨ kw = kKey → litAt S false kw u = true →
      BlockTag (tagExpr kw (exprPart .expression) (.lit [125] false)) L →
      (∃ e L j, BlockTag e L ∧ ∀ Γ, Match grammar S X e t Γ (some (j, Γ))) ∨
        ∃ pm c, Rejected S X XTs D c pm ∧ TagCode S XTs.isNone pm c := by
    intro kw L hkw hl hb
    rcases expr_total (S := S) (X := X) (y := .expression) (u + kw.length) with ⟨i, he⟩ | ⟨q, c, h⟩
    · by_cases h125 : S[i]? = some 125
      · exact .inl ⟨_, _, _, hb, fun Γ => hd hl (expr he (lit1_run h125))⟩
      · exact .inr ⟨_, _, expression_extra hA ho ht hkw hl he h125, .inl (by simp)⟩
    · refine .inr ⟨_, _, ?_, h.code⟩
      rcases hkw with rfl | rfl
      · exact expression_unreadable hA ho ht .ifTag hl h
      · exact expression_unreadable hA ho ht .key hl h
  cases hIf : litAt S false kIf u with
  | true => exact simple (.inl rfl) hIf .ifTag
  | false =>
  cases hKey : litAt S false kKey u with
  | true => exact simple (.inr rfl) hKey .key
  | false =>
  cases hEach : litAt S false kEach u with
  | true =>
    rcases expr_total (S := S) (X := X) (y := .eachBlockExpression) (u + kEach.length) with ⟨i, he⟩ | ⟨q, c, h⟩
    · rcases each_total (ts := XTs.isNone) hA (ends he).1 (ends he).2 with ⟨j, h⟩ | ⟨q, c, h⟩
      · exact .inl ⟨_, _, j, .each, fun Γ => hd hEach (expr he (h Γ))⟩
      · exact .inr ⟨_, _, each_opening hA ho ht hEach he h, h.code⟩
    · exact .inr ⟨_, _, expression_unreadable hA ho ht .each hEach h, h.code⟩
  | false =>
  cases hAwait : litAt S false kAwait u with
  | true =>
    rcases expr_total (S := S) (X := X) (y := .expression) (u + kAwait.length) with ⟨i, he⟩ | ⟨q, c, h⟩
    · rcases await_total (ts := XTs.isNone) (i := i) hA with ⟨e, L, j, hr, h⟩ | ⟨q, c, h⟩
      · cases hr with
        | plain => exact .inl ⟨_, _, j, .await, fun Γ => hd hAwait (expr he (h Γ))⟩
        | «then» => exact .inl ⟨_, _, j, .awaitThen, fun Γ => hd hAwait (expr he (h Γ))⟩
        | «catch» => exact .inl ⟨_, _, j, .awaitCatch, fun Γ => hd hAwait (expr he (h Γ))⟩
      · exact .inr ⟨_, _, await_opening hA ho ht hAwait he h, h.code⟩
    · exact .inr ⟨_, _, expression_unreadable hA ho ht .await hAwait h, h.code⟩
  | false =>
  cases hSn : litAt S false kSnippet u with
  | true =>
    rcases snippet_total (ts := XTs.isNone) (i := u + kSnippet.length) hA (litAt_bound hSn (by omega)) with ⟨j, h⟩ | ⟨q, c, h⟩
    · exact .inl ⟨_, _, j, .snippet, fun Γ => hd hSn (h Γ)⟩
    · exact .inr ⟨_, _, snippet_opening hA ho ht hSn h, h.code⟩
  | false =>
    obtain ⟨L, Γ, j₀, hx, -⟩ := ho
    obtain ⟨pm, -, h⟩ := unknown_block (XTs := XTs) hA hx ht.brace ht.space ht.marker (by
      rw [List.any_eq_false]
      intro w hw
      have hm := ht.marker
      simp only [blockNames, List.mem_cons, List.not_mem_nil, or_false] at hw
      have no : ∀ {cs : List Nat}, litAt S false (35 :: cs) u = false → litAt S false cs (u + 1) = false := by
        intro cs h
        cases hc : litAt S false cs (u + 1) with
        | false => rfl
        | true => rw [litAt_cons.mpr ⟨hm, hc⟩] at h; cases h
      rcases hw with rfl | rfl | rfl | rfl | rfl <;> rw [hasAt_litAt _ (by decide)] <;> simp only [Bool.not_eq_true]
      · exact no hIf
      · exact no hEach
      · exact no hAwait
      · exact no hKey
      · exact no hSn)
    exact .inr ⟨pm, _, h, .inl (by simp)⟩

/-- **Every value of `{:then` and `{:catch` is read or has its code** (await.pattern, block.eof-in-tag),
    where the block allows the clause. -/
theorem clause_total (hA : Answers S X) {L : Level} (ho : OpenAt S X D t L) (ht : Tag S t u 58)
    {kw : List Nat} (hkw : kw = kThen ∧ (L = .awaitBoth ∨ L = .awaitThen) ∨ kw = kCatch ∧ (L = .awaitBoth ∨ L = .awaitCatch))
    (hl : litAt S false kw u = true) :
    (∃ e L' j, ClauseTag e L L' ∧ ∀ Γ, Match grammar S X e t Γ (some (j, Γ))) ∨
      ∃ pm c, Rejected S X XTs D c pm ∧ TagCode S XTs.isNone pm c := by
  have key : (∃ j, ∀ Γ, Match grammar S X (.ref 84) (u + kw.length) Γ (some (j, Γ))) ∨
      ∃ q c, ClauseBad S X XTs.isNone (u + kw.length) q c := by
    by_cases h125 : S[u + kw.length]? = some 125
    · exact .inl ⟨_, fun Γ => .ref r84 (.choiceOk (lit1_run h125))⟩
    rcases value_total (S := S) (X := X) (ts := XTs.isNone) (u + kw.length) with ⟨i₁, i₂, h1, h2, h3⟩ | ⟨q, c, hb⟩
    · obtain ⟨q, hq⟩ := exists_run (S := S) i₂
      by_cases hc : S[q]? = some 125
      · exact .inl ⟨q + 1, fun Γ => .ref r84 (.choiceNext (lit_norun (litAt_head h125)) (.seqOk (req_run h2 h1)
          (.seqOk (ext_ok h3) (.seqOk (ws_run hq) (lit1_run hc)))))⟩
      · exact .inr ⟨_, _, .extra h1 h2 h3 hq hc⟩
    · exact .inr ⟨q, c, .value h125 hb⟩
  have code : ∀ {q c}, ClauseBad S X XTs.isNone (u + kw.length) q c → TagCode S XTs.isNone q c := by
    intro q c h
    cases h with
    | value _ h => exact h.code
    | extra => exact .inl (by simp)
  have hd : ∀ {j : Nat} {Γ : Env}, Match grammar S X (.ref 84) (u + kw.length) Γ (some (j, Γ)) →
      Match grammar S X (tagExpr kw [] (.ref NT.AwaitBlockClauseValue)) t Γ (some (j, Γ)) := fun h =>
    .seqOk (lit1_run ht.brace) (.seqOk (ws_run ht.space) (.seqOk (lit_run hl) h))
  rcases key with ⟨j, h⟩ | ⟨q, c, h⟩
  · rcases hkw with ⟨rfl, rfl | rfl⟩ | ⟨rfl, rfl | rfl⟩
    · exact .inl ⟨_, _, j, .thenFirst, fun Γ => hd (h Γ)⟩
    · exact .inl ⟨_, _, j, .thenSecond, fun Γ => hd (h Γ)⟩
    · exact .inl ⟨_, _, j, .catchFirst, fun Γ => hd (h Γ)⟩
    · exact .inl ⟨_, _, j, .catchSecond, fun Γ => hd (h Γ)⟩
  · refine .inr ⟨q, c, ?_, code h⟩
    obtain ⟨Γ, j₀, hx⟩ := ho
    rcases hkw with ⟨rfl, hL⟩ | ⟨rfl, hL⟩
    · exact then_tag hA hx hL ht.brace ht.space hl h
    · exact catch_tag hA hx hL ht.brace ht.space hl h

/-- **Every `{:else if` is read or has its code** (block.expression, block.eof-in-tag), in an if block that has
    no `{:else}` yet, from the `if` that white space or the end of the source text follows. -/
theorem elseif_total (hA : Answers S X) (ho : OpenAt S X D t .ifMain) (ht : Tag S t u 58)
    (hl : litAt S false kElse u = true) {w : Nat} (hw : WsRun S (u + 5) w) (hlt : u + 5 < w)
    (hl2 : litAt S false [105, 102] w = true) (hs : WsAt S (w + 2) ∨ S.size ≤ w + 2) :
    (∃ e j, ClauseTag e .ifMain .ifMain ∧ ∀ Γ, Match grammar S X e t Γ (some (j, Γ))) ∨
      ∃ pm c, Rejected S X XTs D c pm ∧ (c = "expected_whitespace" ∨ c = "js_parse_error" ∨ c = "expected_token") := by
  rcases expr_total (S := S) (X := X) (y := .expression) (w + 2) with ⟨i, he⟩ | ⟨q, c, h⟩
  · by_cases h125 : S[i]? = some 125
    · obtain ⟨i₁, i₂, h1, h2, h3, h4⟩ := he.read
      exact .inl ⟨_, _, .elseIf, fun Γ => .seqOk (lit1_run ht.brace) (.seqOk (ws_run ht.space) (.seqOk (lit_run hl)
        (.seqOk (req_run hw hlt) (.seqOk (lit_run hl2) (.seqOk (req_run h2 h1) (.seqOk (ext_ok h3) (.seqOk (ws_run h4)
          (lit1_run h125))))))))⟩
    · exact .inr ⟨_, _, elseif_expression hA ho ht hl hw hlt hl2 hs (.inr ⟨rfl, he, h125⟩), .inr (.inr rfl)⟩
  · refine .inr ⟨_, _, elseif_expression hA ho ht hl hw hlt hl2 hs (.inl h), ?_⟩
    cases h <;> simp

/-- **Every closing tag in a block is read or is `expected_token`** (block.close-mismatch, block.eof-in-tag). -/
theorem closing_total (hA : Answers S X) (ho : Open S X D t κ) (hk : κ.isBlock = true) (ht : Tag S t u 47)
    (h1 : S[u + 1]? ≠ some 47) (h2 : S[u + 1]? ≠ some 42) :
    (∃ j, ∀ Γ, Match grammar S X (.ref (closerOf κ).1) t Γ (some (j, Γ))) ∨
      ∃ pm, Rejected S X XTs D "expected_token" pm := by
  cases hl : litAt S false (closerOf κ).2 u with
  | false => exact .inr ⟨_, close_mismatch hA ho hk ht h1 h2 (.name hl)⟩
  | true =>
    obtain ⟨v, hv⟩ := exists_run (S := S) (u + (closerOf κ).2.length)
    by_cases h125 : S[v]? = some 125
    · exact .inl ⟨_, fun Γ => .ref (closer_rule hk) (.seqOk (lit1_run ht.brace) (.seqOk (ws_run ht.space)
        (.seqOk (lit_run hl) (.seqOk (ws_run hv) (lit1_run h125)))))⟩
    · exact .inr ⟨_, close_mismatch hA ho hk ht h1 h2 (.rest hl hv h125)⟩

end SvelteSyntax.Pkg09ControlFlow01
