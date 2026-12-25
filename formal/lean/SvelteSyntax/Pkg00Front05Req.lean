/-
  Annex D.4 (SvelteSyntax), work package 00-front-05: the requirements of sec-external-nonterminals for
  `@Expression`, `@EachBlockExpression` and `@Pattern`, on the recognizer `ecmaExt` that the command `ecma-note` runs, for
  every source text and every ECMAScript parser.

  What an external nonterminal matches is stated with the relations `Run`, `Operands`, `Parsed`, `EachRead` and `Bind`; what
  follows for the source text, with Match of the generated grammar and with the code of the rejection
  (`Pkg00Front04.noteCode`).
-/
import SvelteSyntax.Pkg00Front05Tag

namespace SvelteSyntax.Pkg00Front05

open SvelteCore SvelteSyntax SvelteSyntax.Generated SvelteSyntax.Errors SvelteSyntax.Full
  SvelteSyntax.RowsFail SvelteSyntax.Pkg00Front01 SvelteSyntax.Pkg09ControlFlow01
open SvelteSyntax.Pkg00Front04 (firstCode noteCode Code TsNodes ExpressionEnd BadExpression bad_expression absent_literal
  PatternPlace pattern_brackets bad_parameters Reads declaration_code ErrorAt Condition TagCondition
  js_parse_error_default)
open SvelteSyntax.Pkg10TemplateTags01 (Parser ParametersBy DeclarationsBy tagExt_spec WordAt Balanced)
open SvelteSyntax.Pkg10TemplateTags02 (SnippetTag NameRead)

variable {Es : Ecmas} {S : Array Nat} {ts : Bool} {X : Ext} {D : DeclOracle} {XTs : Option Ext} {T : TsNodes} {κ : Kind}
  {i j k q e f r t u v w p g : Nat} {m n : Node} {ms : List Node} {toks : List Tok} {c : Option Nat} {s : String}

/-- The parser of *AssignmentExpression* that the recognizer uses. -/
abbrev expr (Es : Ecmas) (ts : Bool) : Automaton := (Es .module ts).assignment

theorem run_refl (h : ¬ WsAt S i) : WsRun S i i := ⟨Nat.le_refl _, fun _ h1 h2 => by omega, h⟩

/-- `js_parse_error` before the second match is the code. -/
theorem js_note (h : ∀ ts, XTs.isNone = ts → firstCode S X ts D = some "js_parse_error") : noteCode S X XTs T D = some "js_parse_error" :=
  (Code.of (T := T) (h _ rfl)).exact (by simp)

/-! ## Expression tags -/

/-- **An expression tag begins at `t`, with its content at `u`** (sec-expression-tag-syntax): `{`, optional white space, and
    neither the marker of another tag nor a declaration (sec-externallexicaldeclaration). -/
structure ExprTagAt (S : Array Nat) (X : Ext) (D : DeclOracle) (t u : Nat) : Prop where
  brace : S[t]? = some 123
  space : WsRun S (t + 1) u
  marker : NoMarker S u
  noDecl : X .lexicalDeclaration u = none
  noError : Int.declFailCodeInt S X D u = none

/-- An expression up to `f`, white space and `}`: the expression tag is matched, in every environment. -/
theorem tag_matches (h1 : S[t]? = some 123) (h2 : WsRun S (t + 1) u) (h3 : NoMarker S u) (h4 : X .expression u = some f)
    (h5 : WsRun S f r) (h6 : S[r]? = some 125) (Γ : Env) : Match grammar S X (.ref NT.ExpressionTag) t Γ (some (r + 1, Γ)) := by
  have ws : ∀ {a b}, WsRun S a b → Match grammar S X (.ref 0) a Γ (some (b, Γ)) := fun hw =>
    (jws (P := fun _ _ _ => True) (T := fun _ _ _ => True) (stk := []) (h := false) hw trivial (by simp)).run
  have he : Match grammar S X (.ext .expression) u Γ (some (f, Γ)) := by
    have := ext_run (S := S) (X := X) (x := .expression) (i := u) (Γ := Γ)
    rwa [h4] at this
  exact .ref (r := some (r + 1, Γ)) r19 (.seqOk (lit1_run h1) (.seqOk (ws h2) (.seqOk (Match.not (r := none) h3.match)
    (.seqOk he (.seqOk (ws h5) (lit1_run h6))))))

/-- An expression that is read, in an expression tag. -/
theorem parsed_tag (h1 : S[t]? = some 123) (h2 : WsRun S (t + 1) u) (h3 : NoMarker S u) (h : Parsed (expr Es ts) S u m f r)
    (h6 : S[r]? = some 125) : ecmaExt Es S ts X .expression u = some f ∧
      ∀ Γ, Match grammar S (ecmaExt Es S ts X) (.ref NT.ExpressionTag) t Γ (some (r + 1, Γ)) := by
  have hu : u ≤ S.size := run_bound h2 (lt_of_get h1)
  have he := expression_of (X := X) hu h
  exact ⟨he, fun Γ => tag_matches h1 h2 h3 he (h.bounds hu).2.2.2.1 h6 Γ⟩

/-- **notation.external.expression.comments**: `{`, white space and comments (`Trivia`), the tokens `toks` of an expression `n` up to
    `k`, white space and comments, and `}` are an expression tag, whose expression is `n`, with the range of its
    tokens; the external nonterminal matches up to the end of the last comment. The only condition on
    the comments is that they are ECMAScript comments (`Comment`): whatever code points are in them, `}`
    included, the tag does not end there. -/
theorem expression_comments {c₁ c₂ : Option Nat} (h1 : S[t]? = some 123) (h2 : WsRun S (t + 1) u) (h3 : NoMarker S u)
    (hb : Trivia S u q c₁) (ht : Tokens (expr Es ts) S [] q toks k) (hne : toks ≠ []) (hn : (expr Es ts).finish S toks = .ok n)
    (ha : Trivia S k r c₂) (h6 : S[r]? = some 125) (hends : Ends (expr Es ts) S toks r) :
    parse (expr Es ts) S u = .parsed (spanned toks k n) (c₂.getD k) r ∧
      ecmaExt Es S ts X .expression u = some (c₂.getD k) ∧
      ∀ Γ, Match grammar S (ecmaExt Es S ts X) (.ref NT.ExpressionTag) t Γ (some (r + 1, Γ)) := by
  have hp : Parsed (expr Es ts) S u (spanned toks k n) (c₂.getD k) r :=
    (Parsed.before hb).mpr ⟨_, .last (ht.run.mpr (.stop hne ha hends hn)) (by rw [h6]; simp), rfl⟩
  exact ⟨(parse_iff (run_bound h2 (lt_of_get h1))).mpr hp, parsed_tag h1 h2 h3 hp h6⟩

/-- **notation.external.expression.sequence**: `{`, two or more *AssignmentExpression*s with `,` between them, and `}` are an
    expression tag. Its expression is the comma expression with all of the operands. -/
theorem expression_sequence (h1 : S[t]? = some 123) (h2 : WsRun S (t + 1) u) (h3 : NoMarker S u)
    (h : Operands (expr Es ts) S u ms f r) (hl : 2 ≤ ms.length) (h6 : S[r]? = some 125) :
    (∃ m, parse (expr Es ts) S u = .parsed m f r ∧ m.shape = .sequence ∧ m.parts = ms) ∧
      ecmaExt Es S ts X .expression u = some f ∧
      ∀ Γ, Match grammar S (ecmaExt Es S ts X) (.ref NT.ExpressionTag) t Γ (some (r + 1, Γ)) := by
  have hp : Parsed (expr Es ts) S u (sequenceOf ms) f r := ⟨ms, h, rfl⟩
  refine ⟨⟨_, (parse_iff (run_bound h2 (lt_of_get h1))).mpr hp, ?_⟩, parsed_tag h1 h2 h3 hp h6⟩
  match ms, hl with
  | m :: m' :: l, _ => exact ⟨rfl, rfl⟩

/-- What makes a token invalid at the end of an expression, or of one of the operands of a comma expression, that
    begins at `i`. -/
inductive BadToken (A : Automaton) (S : Array Nat) : Nat → Prop
  | here {i k : Nat} {toks : List Tok} : Tokens A S [] i toks k → BadNext A S toks k → BadToken A S i
  | operand {i f r : Nat} {m : Node} : Run A S [] i m f r → S[r]? = some 44 → BadToken A S (r + 1) → BadToken A S i

theorem BadToken.none {A : Automaton} (h : BadToken A S i) : ∀ m f r, ¬ Parsed A S i m f r := by
  induction h with
  | here h1 h2 => exact fun m f r => bad_next ⟨_, _, h1, h2⟩
  | operand h1 h2 _ ih => exact bad_next_operand h1 h2 ih

/-- **notation.external.expression.next-token**: when the tokens of an expression are read, complete or not, and what follows them is no
    ECMAScript token (`BadNext`: an invalid code point, an unterminated string or template, or a comment that is not
    closed), `@Expression` fails there, for every tag. The code is `js_parse_error` in an expression tag, after the
    name of an if, key or await block, and at every other place of `BadExpression`: after `{:else if`, in the key of an
    each block and after the name of a special tag. -/
theorem expression_next_token (hu : u ≤ S.size) (h : BadToken (expr Es ts) S u) :
    ecmaExt Es S ts X .expression u = none ∧
      (∀ {t κ}, Open S (ecmaExt Es S ts X) D t κ → ExprTagAt S (ecmaExt Es S ts X) D t u → XTs.isNone = ts → u < S.size →
        noteCode S (ecmaExt Es S ts X) XTs T D = some "js_parse_error") ∧
      (∀ {t κ v kw}, Open S (ecmaExt Es S ts X) D t κ → Tag S t v 35 → kw = kIf ∨ kw = kKey ∨ kw = kAwait →
        litAt S false kw v = true → v + kw.length < u → WsRun S (v + kw.length) u → XTs.isNone = ts →
        noteCode S (ecmaExt Es S ts X) XTs T D = some "js_parse_error") ∧
      ∀ {t}, (ecmaExt Es S ts X .expression u = none → BadExpression S (ecmaExt Es S ts X) D t) → XTs.isNone = ts →
        noteCode S (ecmaExt Es S ts X) XTs T D = some "js_parse_error" := by
  have hx := no_expression (X := X) hu h.none
  refine ⟨hx, ?_, ?_, ?_⟩
  · intro t κ ho ht hts hlt
    refine js_note ?_
    rintro _ rfl
    rw [hts]
    exact expression_tag_bad ht.brace ht.space ht.marker ecmaExt_answers ho ht.noDecl ht.noError hx hlt
  · intro t κ v kw ho ht hk hl hlt hw hts
    refine js_note ?_
    rintro _ rfl
    rw [hts]
    have hk' : ExprTag kw .expression := by
      rcases hk with rfl | rfl | rfl
      · exact .ifTag
      · exact .key
      · exact .await
    exact bad_expression ecmaExt_answers (.block ho ht hk' hl hlt hw hx)
  · intro t hb hts
    refine js_note ?_
    rintro _ rfl
    rw [hts]
    exact bad_expression ecmaExt_answers (hb hx)

/-- **notation.external.expression.stops**: the expression in an expression tag ends before `r`, where the first token is that does not
    continue it (`Ends`, `Run`), as `;`; the external nonterminal ends before it. When that token is not `}`,
    the source text is rejected with `expected_token`, before the second match with TypeScript syntax
    (notation.syntax-error.ts-retry). -/
theorem expression_stops (ho : Open S (ecmaExt Es S ts X) D t κ) (ht : ExprTagAt S (ecmaExt Es S ts X) D t u)
    (hr : Tokens (expr Es ts) S [] u toks k) (hne : toks ≠ []) (hn : (expr Es ts).finish S toks = .ok n)
    (ha : Trivia S k r c) (hends : Ends (expr Es ts) S toks r) (h44 : S[r]? ≠ some 44) (h125 : S[r]? ≠ some 125)
    (hE : r < S.size → ExpressionEnd S r) (hts : XTs.isNone = ts) :
    ecmaExt Es S ts X .expression u = some (c.getD k) ∧ c.getD k ≤ r ∧
      Code S (ecmaExt Es S ts X) XTs T D "expected_token" := by
  have hu : u ≤ S.size := run_bound ht.space (lt_of_get ht.brace)
  have hp : Parsed (expr Es ts) S u (spanned toks k n) (c.getD k) r := ⟨_, .last (hr.run.mpr (.stop hne ha hends hn)) h44, rfl⟩
  have hb := hp.bounds hu
  have hx := expression_of (X := X) hu hp
  have hr' := hr
  refine ⟨hx, hb.2.1, .of ?_⟩
  rw [hts]
  by_cases h47 : S[u]? = some 47
  · have h2 : u + 1 < r := by
      cases hr with
      | refl => exact absurd rfl hne
      | step h1 h2 h3 _ _ h4 =>
        have h5 := ht.marker.slash h47
        have h6 : ∀ {q c}, Trivia S u q c → u + 2 ≤ q := by
          intro q c h
          cases h with
          | done _ h => unfold commentAt at h; rcases h5 with h5 | h5 <;> simp [h47, h5] at h
          | space h => obtain ⟨d, h7, h8⟩ := h; rw [h47] at h7; cases h7; exact absurd (isWs_iff.mpr h8) (by decide)
          | comment h h' => have := h.lt; have := h'.le.1; omega
        have := h6 h1
        have h7 := (hr'.run.mpr (.stop hne ha hends hn)).range.2.2.1 rfl
        obtain ⟨h7, c', h8⟩ := h7
        have := h6 h8
        obtain ⟨-, ⟨c'', h9, -⟩, -⟩ := (hr'.run.mpr (.stop hne ha hends hn)).range
        have := h9.le.1
        omega
    exact expression_tag_end_comment ht.brace ht.space ht.marker h47 h2 ecmaExt_answers ho ht.noDecl ht.noError hx hb.2.2.2.1 h125 hE
  · exact absent_literal ecmaExt_answers (.expressionTag ho ht.brace ht.space (by
      rintro m (rfl | rfl | rfl | rfl)
      · exact ht.marker.hash
      · exact ht.marker.colon
      · exact ht.marker.at_
      · exact h47) ht.noDecl ht.noError hx hb.2.2.2.1 h125 hE)

/-! ## The collection of an each block -/

/-- The opening tag of an each block at `t` ends at `w` (sec-each-block-syntax): the block is matched exactly as its
    content and its closing tag from there. -/
def EachOpens (S : Array Nat) (X : Ext) (t w : Nat) : Prop := ∀ Γ r,
  Match grammar S X (.seq (.ref NT.Fragment) (.seq (.opt (.ref NT.EachBlockElse)) (.ref NT.EachBlockClose))) w Γ r →
    Match grammar S X (.ref NT.EachBlock) t Γ (r.map fun p => (p.1, Γ))

/-- The parts of the opening tag: `#each`, the collection from `i` to `e`, the context and the index. -/
theorem each_opens (ht : Tag S t u 35) (hl : litAt S false kEach u = true) (hi : u + 5 < i) (hw : WsRun S (u + 5) i)
    (hx : X .eachBlockExpression i = some e) (h1 : WsRun S e j) (hc : ContextRead S X j g) (hidx : IndexRead S X g f)
    (h2 : WsRun S f w) (h125 : S[w]? = some 125) : EachOpens S X t (w + 1) := by
  intro Γ r hr
  have ws : ∀ {a b}, WsRun S a b → Match grammar S X (.ref 0) a Γ (some (b, Γ)) := fun hw =>
    (jws (P := fun _ _ _ => True) (T := fun _ _ _ => True) (stk := []) (h := false) hw trivial (by simp)).run
  have req : ∀ {a b}, WsRun S a b → a < b → Match grammar S X (.ref 1) a Γ (some (b, Γ)) := fun hw hlt =>
    (jreq (P := fun _ _ _ => True) (T := fun _ _ _ => True) (stk := []) (h := false) hw hlt trivial (by simp)).run
  have ext : ∀ {x : External} {a b : Nat}, X x a = some b → Match grammar S X (.ext x) a Γ (some (b, Γ)) := by
    intro x a b h
    have := ext_run (S := S) (X := X) (Γ := Γ) (x := x) (i := a); rwa [h] at this
  have m1 : Match grammar S X (.opt (.ref 72)) j Γ (some (g, Γ)) := by
    cases hc with
    | absent h => exact .optNone (.ref (r := none) r72 (.seqFail (lit_norun (litAt_head h))))
    | read h1 h2 h3 h4 => exact .optOk (.ref (r := some (g, Γ)) r72 (.seqOk (lit_run h1) (.seqOk (req h3 h2) (ext h4))))
  have m2 : Match grammar S X (.opt (.ref 73)) g Γ (some (f, Γ)) := by
    cases hidx with
    | absent h1 h2 => exact .optNone (.ref (r := none) r73 (.seqOk (ws h1) (.seqFail (lit_norun (litAt_head h2)))))
    | read h1 h2 h3 h4 =>
      exact .optOk (.ref (r := some (f, Γ)) r73 (.seqOk (ws h1) (.seqOk (lit1_run h2) (.seqOk (ws h3) (plain_some rfl h4 Γ)))))
  have m3 : Match grammar S X (.opt (.ref 74)) f Γ (some (f, Γ)) :=
    .optNone (.ref (r := none) r74 (.seqOk (ws h2) (.seqFail (lit_norun (litAt_head (by rw [h125]; simp))))))
  exact .ref r71 (.seqOk (lit1_run ht.brace) (.seqOk (ws ht.space) (.seqOk (lit_run hl) (.seqOk (req hw hi) (.seqOk (ext hx)
    (.seqOk (ws h1) (.seqOk m1 (.seqOk m2 (.seqOk m3 (.seqOk (ws h2) (.seqOk (lit1_run h125) hr)))))))))))

/-- What the recognizer answers for a collection that is read. -/
theorem each_of (hi : i ≤ S.size) (h : EachRead (expr Es ts) S i m e) (hb : i < e ∧ e ≤ S.size) :
    ecmaExt Es S ts X .eachBlockExpression i = some e := by
  rw [ecmaExt_each, (eachExpression_iff hi).mpr h]
  exact within_eq hb

theorem strip'_other (h : m.shape ≠ .paren) : strip' m = m := by
  obtain ⟨s, a, b, l⟩ := m
  cases s with
  | paren => exact absurd rfl h
  | _ => rfl

/-- The first operand of an *Expression* that is no sequence and not in parentheses. -/
theorem first_of (ms' : List Node) (h : m.shape ≠ .paren) (h' : m.shape ≠ .sequence) : firstOperand (sequenceOf (m :: ms')) = m := by
  cases ms' with
  | nil =>
    obtain ⟨s, a, b, l⟩ := m
    cases s with
    | sequence => exact absurd rfl h'
    | paren => exact absurd rfl h
    | _ => rfl
  | cons m' ms' => exact strip'_other h

/-- **notation.external.each-expression.no-as**: `{#each items, i}`. At `i` an *AssignmentExpression* `m` is read, then `,`, other
    operands `ms`, and no `as`: the collection is `m` alone, not the comma expression, and the external
    nonterminal ends with it. When the text after the `,` is an identifier up to `f` and `}`, that identifier
    is the index, and the opening tag of the block is read. -/
theorem each_no_as {ms : List Node} {f' r' j' : Nat} (hi : i ≤ S.size) (hr : Run (expr Es ts) S [] i m f v) (h44 : S[v]? = some 44)
    (hw : WsRun S m.stop v) (hms : Operands (expr Es ts) S (v + 1) ms f' r') (hj : WsRun S f' j') (has : ¬ AsAt S j')
    (hp : m.shape ≠ .paren ∧ m.shape ≠ .sequence) (hno : ¬ HasAs m.stop m) :
    eachExpression (expr Es ts) S i = some (m, m.stop) ∧ ecmaExt Es S ts X .eachBlockExpression i = some m.stop ∧
      ∀ {t u q g w}, Tag S t u 35 → litAt S false kEach u = true → u + 5 < i → WsRun S (u + 5) i → WsRun S (v + 1) q →
        Match grammar S (ecmaExt Es S ts X) (.ref NT.Identifier) q [] (some (g, [])) → WsRun S g w → S[w]? = some 125 →
        EachOpens S (ecmaExt Es S ts X) t (w + 1) := by
  have hf := first_of ms hp.1 hp.2
  have hE : EachRead (expr Es ts) S i m m.stop := by
    have := EachRead.expression (.parsed ⟨m :: ms, .cons hr h44 hms, rfl⟩) hj has (by rw [hf]; exact hno)
    rwa [hf] at this
  obtain ⟨-, ⟨c, h1, -⟩, h2, -⟩ := hr.range
  obtain ⟨h2, c', h3⟩ := h2 rfl
  have h4 := h3.le.1
  have h5 := lt_of_get h44
  have h6 := hw.1
  have hx := each_of (X := X) hi hE ⟨by omega, by omega⟩
  refine ⟨(eachExpression_iff hi).mpr hE, hx, fun ht hl hlt hw' hq hid hg h125 => ?_⟩
  have hv : ¬ WsAt S v := hw.2.2
  exact each_opens ht hl hlt hw' hx hw (.absent (by rw [h44]; simp)) (.read (run_refl hv) h44 hq hid) hg h125

/-- Step 4 (sec-externaleachblockexpression) for every first operand `m`, also one in parentheses: the collection is `m` with
    its parentheses removed, and never the comma expression. In `{#each (items), i}` the match ends at the end of
    `items`, before the `)`. -/
theorem each_no_as_operand {ms : List Node} {f' r' j' : Nat} (hi : i ≤ S.size) (hr : Run (expr Es ts) S [] i m f v)
    (h44 : S[v]? = some 44) (hms : Operands (expr Es ts) S (v + 1) ms f' r') (hj : WsRun S f' j') (has : ¬ AsAt S j')
    (hno : ¬ HasAs (strip' m).stop (strip' m)) :
    eachExpression (expr Es ts) S i = some (strip' m, (strip' m).stop) := by
  have hf : firstOperand (sequenceOf (m :: ms)) = strip' m := by
    cases hms <;> rfl
  have := EachRead.expression (.parsed ⟨m :: ms, .cons hr h44 hms, rfl⟩) hj has (by rw [hf]; exact hno)
  rw [hf] at this
  exact (eachExpression_iff hi).mpr this

/-- Steps 4 to 6 (sec-externaleachblockexpression) without an `as` clause, for every collection expression `m` that does not
    end with a TypeScript `as` expression: the match is `firstOperand m` and ends with it. -/
theorem each_no_as_whole {f' r' j' : Nat} (hi : i ≤ S.size) (hr : Parsed (expr Es ts) S i m f' r')
    (hj : WsRun S f' j') (has : ¬ AsAt S j') (hno : ¬ HasAs (firstOperand m).stop (firstOperand m)) :
    eachExpression (expr Es ts) S i = some (firstOperand m, (firstOperand m).stop) :=
  (eachExpression_iff hi).mpr (.expression (.parsed hr) hj has hno)

/-- **notation.external.each-expression.no-as-parentheses**: `{#each (items)}` and `{#each ((a, b))}`. When the whole
    collection expression is the expression `x` in parentheses and no `as` follows, the match is that of `x` and ends
    with it, before the `)`. -/
theorem each_no_as_parentheses {a b : Nat} {x : Node} {f' r' j' : Nat} (hi : i ≤ S.size)
    (hr : Parsed (expr Es ts) S i (.mk .paren a b [x]) f' r') (hj : WsRun S f' j') (has : ¬ AsAt S j')
    (hno : ¬ HasAs (firstOperand x).stop (firstOperand x)) :
    eachExpression (expr Es ts) S i = some (firstOperand x, (firstOperand x).stop) := by
  have h : firstOperand (.mk .paren a b [x]) = firstOperand x := by simp only [firstOperand, strip']
  have := each_no_as_whole hi hr hj has (by rw [h]; exact hno)
  rwa [h] at this

/-- **notation.external.each-expression.no-as-parentheses**, with TypeScript: `{#each (list as T[])}`. The match ends at the
    `as` in the parentheses. -/
theorem each_no_as_parentheses_ts {a b k e : Nat} {x n : Node} {f' r' j' : Nat} (hi : i ≤ S.size)
    (hr : Parsed (expr Es ts) S i (.mk .paren a b [x]) f' r') (hj : WsRun S f' j') (has : ¬ AsAt S j')
    (hd : DropAs (firstOperand x).stop (firstOperand x) k n) (hl : LastAs S (k - 2) e) :
    eachExpression (expr Es ts) S i = some (n, e) := by
  have h : firstOperand (.mk .paren a b [x]) = firstOperand x := by simp only [firstOperand, strip']
  exact (eachExpression_iff hi).mpr (.typeAs (.parsed hr) hj has (by rw [h]; exact hd) hl)

/-- **notation.external.each-expression.ts-as**: `{#each list as T[] as item}`. At `i` an expression is read whose first operand `E` ends
    with a TypeScript `as` expression (`DropAs`; when `E` is `a as T`, `n` is `a`, which can itself be an `as` expression), whose
    type begins at `k`. When the text between is `as` at `e` and white space, the external nonterminal ends at
    `e`, the collection is `E` without that `as`, and the text of the type is the context: when `@Pattern`
    reads it up to `g`, the opening tag of the block is read. -/
theorem each_ts_as {E : Node} {f' r' j' : Nat} (hi : i ≤ S.size) (hr : Parsed (expr Es ts) S i E f' r') (hj : WsRun S f' j')
    (has : ¬ AsAt S j') (hd : DropAs (firstOperand E).stop (firstOperand E) k n) (he : AsAt S e) (hie : i < e)
    (hek : e + 2 < k) (hw : WsRun S (e + 2) k) :
    eachExpression (expr Es ts) S i = some (n, e) ∧ ecmaExt Es S ts X .eachBlockExpression i = some e ∧
      ∀ {t u g w}, Tag S t u 35 → litAt S false kEach u = true → u + 5 < i → WsRun S (u + 5) i →
        ecmaExt Es S ts X .pattern k = some g → WsRun S g w → S[w]? = some 125 →
        EachOpens S (ecmaExt Es S ts X) t (w + 1) := by
  have hl : LastAs S (k - 2) e := by
    refine ⟨he, by omega, fun l h1 h2 h3 => ?_⟩
    rcases Nat.lt_or_ge l (e + 2) with h | h
    · obtain rfl : l = e + 1 := by omega
      have := he.2; rw [h3.1] at this; cases this
    · obtain ⟨c, h4, h5⟩ := hw.2.1 l h (by omega)
      rw [h3.1] at h4; cases h4
      exact absurd (isWs_iff.mpr h5) (by decide)
  have hE : EachRead (expr Es ts) S i n e := .typeAs (.parsed hr) hj has hd hl
  have hx := each_of (X := X) hi hE ⟨hie, Nat.le_of_lt (lt_of_get he.1)⟩
  refine ⟨(eachExpression_iff hi).mpr hE, hx, fun ht hl hlt hw' hp hg h125 => ?_⟩
  have hv : ¬ WsAt S e := fun ⟨c, h1, h2⟩ => by rw [he.1] at h1; cases h1; exact absurd (isWs_iff.mpr h2) (by decide)
  have has' : litAt S false [97, 115] e = true := litAt_cons.mpr ⟨he.1, litAt_cons.mpr ⟨he.2, rfl⟩⟩
  exact each_opens ht hl hlt hw' hx (run_refl hv) (.read has' hek hw hp) (.absent hg (by rw [h125]; simp)) hg h125

/-- **notation.external.each-expression.hidden-suffix**: `{#each items as { a = 1 }}` with [TS] true. The text from `i` on is no
    expression, and the parser fails at `p`. The last `as` before `p` is at `k`. When an expression `E` is read in the text
    without what follows `k`, up to `k`, the collection is `E`, the external nonterminal ends at `k`, and what
    follows `as` is the context: when `@Pattern` reads it, the opening tag is read. -/
theorem each_hidden_suffix {E : Node} (hi : i ≤ S.size) (hf : parse (expr Es ts) S i = .failed p) (hk : LastAs S (p - 2) k) (hik : i < k)
    (hr : Parsed (expr Es ts) (S.extract 0 k) i E f k) :
    eachExpression (expr Es ts) S i = some (E, k) ∧ ecmaExt Es S ts X .eachBlockExpression i = some k ∧
      ∀ {t u q g w}, Tag S t u 35 → litAt S false kEach u = true → u + 5 < i → WsRun S (u + 5) i → k + 2 < q → WsRun S (k + 2) q →
        ecmaExt Es S ts X .pattern q = some g → WsRun S g w → S[w]? = some 125 →
        EachOpens S (ecmaExt Es S ts X) t (w + 1) := by
  have hks := lt_of_get hk.1.1
  have hsz : (S.extract 0 k).size = k := by simp; omega
  have hv : ¬ WsAt S k := fun ⟨c, h1, h2⟩ => by rw [hk.1.1] at h1; cases h1; exact absurd (isWs_iff.mpr h2) (by decide)
  obtain ⟨-, h1, -, h2, -⟩ := hr.bounds (by omega)
  have hw : WsRun S f k := by
    refine ⟨h1, fun l h3 h4 => ?_, hv⟩
    obtain ⟨c, h5, h6⟩ := h2.2.1 l h3 h4
    refine ⟨c, ?_, h6⟩
    rw [Array.getElem?_extract] at h5
    split at h5
    · simpa using h5
    · cases h5
  have hE : EachRead (expr Es ts) S i E k := .asClause (.hidden hf hk hik (.parsed hr)) hw hk.1
  have hx := each_of (X := X) hi hE ⟨hik, Nat.le_of_lt hks⟩
  refine ⟨(eachExpression_iff hi).mpr hE, hx, fun ht hl hlt hw' hq hwq hp hg h125 => ?_⟩
  have has' : litAt S false [97, 115] k = true := litAt_cons.mpr ⟨hk.1.1, litAt_cons.mpr ⟨hk.1.2, rfl⟩⟩
  exact each_opens ht hl hlt hw' hx (run_refl hv) (.read has' hq hwq hp) (.absent hg (by rw [h125]; simp)) hg h125

/-! ## Patterns -/

/-- No type annotation follows the pattern that ends at `e` (sec-externalpattern step 4). -/
def NoAnnotation (S : Array Nat) (ts : Bool) (e : Nat) : Prop := ts = false ∨ ∃ v, WsRun S e v ∧ S[v]? ≠ some 58

theorem pattern_plain {E : Ecma} (h : NoAnnotation S ts e) (hp : patternEnd E S X i = some e) : externalPattern E S ts X i = some e := by
  unfold externalPattern
  rw [hp]
  simp only
  rw [ite_eq_right]
  rintro ⟨h1, h2⟩
  rcases h with rfl | ⟨v, h3, h4⟩
  · cases h1
  · rw [skipWs_eq h3] at h2; exact h4 h2

/-- Every pattern begins with an identifier or a *BindingPattern*, and without an annotation it ends there. -/
theorem pattern_iff (h : ∀ e, patternEnd (Es .module ts) S (ecmaExt Es S ts X) i = some e → NoAnnotation S ts e) :
    ecmaExt Es S ts X .pattern i = Within S i (patternEnd (Es .module ts) S (ecmaExt Es S ts X) i) := by
  rw [ecmaExt_pattern]
  congr 1
  cases hp : patternEnd (Es .module ts) S (ecmaExt Es S ts X) i with
  | some e => exact pattern_plain (h e hp) hp
  | none => unfold externalPattern; rw [hp]

/-- **notation.external.pattern.identifier**: where an *IdentifierStart* begins the pattern, `@Pattern` without a type annotation is
    `Identifier`: it matches exactly where that production of the grammar does, with the same end; and a pattern
    with an annotation begins with a match of `Identifier`. -/
theorem pattern_identifier (hS : ∀ (i c : Nat), S[i]? = some c → c < 0x110000)
    (hs : isIdentifierStartAt S (ecmaExt Es S ts X) i = true) :
    ((∀ e, Match grammar S (ecmaExt Es S ts X) (.ref NT.Identifier) i [] (some (e, [])) → NoAnnotation S ts e) →
      ∀ e, ecmaExt Es S ts X .pattern i = some e ↔
        Match grammar S (ecmaExt Es S ts X) (.ref NT.Identifier) i [] (some (e, []))) ∧
      ∀ f, ecmaExt Es S ts X .pattern i = some f →
        ∃ e, Match grammar S (ecmaExt Es S ts X) (.ref NT.Identifier) i [] (some (e, [])) := by
  have hU := ecmaExt_unicode (Es := Es) (ts := ts) (X := X) hS
  have key := fun e => patternEnd_name (E := Es .module ts) (e := e) ecmaExt_answers hU hs
  constructor
  · intro h e
    rw [pattern_iff fun e he => h e ((key e).mp he)]
    constructor
    · intro h'
      obtain ⟨e', h1, h2⟩ := Option.bind_eq_some_iff.mp h'
      split at h2
      · cases h2; exact (key e).mp h1
      · cases h2
    · intro h'
      rw [(key e).mpr h']
      have h0 : i ≤ S.size := by
        have : i < S.size := by
          apply Classical.byContradiction
          intro hn
          unfold isIdentifierStartAt cpAt at hs
          simp [Array.getElem?_eq_none (Nat.le_of_not_lt hn)] at hs
        omega
      have h1 := Match.bound ecmaExt_answers.sound h' h0 rfl
      rcases ident_total (ecmaExt_answers (Es := Es) (ts := ts) (X := X)) h0 with ⟨e', h2, h3, h4⟩ | ⟨c, h2⟩
      · cases h'.det h4; exact within_eq ⟨h2, h3⟩
      · exact absurd h' (fun h' => by
          cases h2 with
          | start _ h2 => exact absurd h2 ((start_iff hU).mp hs)
          | reserved h2 =>
            obtain ⟨p, hp⟩ := h2
            obtain ⟨-, Γ₁, h'⟩ := ref_some r2 h'
            obtain ⟨j, Γ₂, h6, -⟩ := seq_some h'
            cases h6.det (Match.not hp))
  · intro f hf
    rw [ecmaExt_pattern] at hf
    obtain ⟨e', h1, -⟩ := Option.bind_eq_some_iff.mp hf
    unfold externalPattern at h1
    cases hp : patternEnd (Es .module ts) S (ecmaExt Es S ts X) i with
    | none => rw [hp] at h1; cases h1
    | some e => exact ⟨e, (key e).mp hp⟩

theorem bracket_begins (h : S[i]? = some 123 ∨ S[i]? = some 91) : isIdentifierStartAt S X i = false := by
  rcases h with h | h
  · exact bracket_start h (.inl rfl)
  · exact bracket_start h (.inr rfl)

/-- **notation.external.pattern.destructuring**: at `{` or `[`, `@Pattern` without a type annotation matches exactly the
    *BindingPattern*s of ECMA-262 (`Bind`): object and array patterns, with nested patterns, default values, computed keys,
    elisions and rest elements. Its end is that of the pattern: no bracket in a string literal or in another token inside
    it ends the pattern, because `Bind` reads tokens and does not count brackets. -/
theorem pattern_destructuring (hs : S[i]? = some 123 ∨ S[i]? = some 91) (h : ∀ e, Bind (Es .module ts) S .pattern i e → NoAnnotation S ts e) :
    ecmaExt Es S ts X .pattern i = some e ↔ Bind (Es .module ts) S .pattern i e := by
  have key := fun e => patternEnd_binding (E := Es .module ts) (e := e) (bracket_begins (X := ecmaExt Es S ts X) hs)
  rw [pattern_iff fun e he => h e ((key e).mp he)]
  constructor
  · intro h'
    obtain ⟨e', h1, h2⟩ := Option.bind_eq_some_iff.mp h'
    split at h2
    · cases h2; exact (key e).mp h1
    · cases h2
  · intro h'
    rw [(key e).mpr h']
    have hi : i ≤ S.size := Nat.le_of_lt (hs.elim lt_of_get lt_of_get)
    have := h'.bounds hi
    exact within_eq ⟨this.2.2 (by simp), this.2.1⟩

/-- **notation.external.pattern.comments**: wherever a token of a pattern can begin, a comment is skipped, whatever is in it: before a
    property, an element or a target the pattern is read as after the comment, and so is the next token after
    a name, a key, a value or a bracket. So `{`, comments, a name, comments and `}` are a pattern that ends
    after the `}`, also when the comments contain brackets. -/
theorem pattern_comments {E : Ecma} :
    (∀ {φ k j e}, φ = .props ∨ φ = .elems ∨ φ = .target ∨ φ = .element → Comment S k j → (Bind E S φ k e ↔ Bind E S φ j e)) ∧
      (∀ {k j}, Comment S k j → tok S k = tok S j) ∧
      ∀ {i q a r : Nat} {c₁ c₂ : Option Nat}, S[i]? = some 123 → Trivia S (i + 1) q c₁ → S[q]? ≠ some 125 → ¬ Dots S q →
        S[q]? ≠ some 91 → leaf S (Es .module ts).bindingIdentifier q = some a → Trivia S a r c₂ → S[r]? = some 125 →
        (leaf S (Es .module ts).propertyName q).bind (tokIs S · 58) = none → NoAnnotation S ts (r + 1) →
        ecmaExt Es S ts X .pattern i = some (r + 1) := by
  refine ⟨fun h h' => bind_comment h h', fun h => tok_comment h, ?_⟩
  intro i q a r c₁ c₂ h1 h2 h3 h4 h5 h6 h7 h8 h9 h10
  have hq := tok_iff.mpr ⟨_, h2⟩
  have hr := tok_iff.mpr ⟨_, h7⟩
  have hb : Bind (Es .module ts) S .pattern i (r + 1) := .object h1 (.lastProp hq h3 h4
    (.short h5 h9 h6 (.noInit hr (by rw [h8]; simp))) (tokIs_iff.mpr ⟨hr, h8⟩))
  exact (pattern_destructuring (.inl h1) fun e he => by
    cases hb.unique he (Nat.le_of_lt (lt_of_get h1)); exact h10).mpr hb

/-- Where no *BindingPattern* is, `@Pattern` does not match, with or without an annotation. -/
theorem no_binding (hs : S[i]? = some 123 ∨ S[i]? = some 91) (h : ∀ e, ¬ Bind (Es .module ts) S .pattern i e) :
    ecmaExt Es S ts X .pattern i = none := by
  rw [ecmaExt_pattern]
  have : patternEnd (Es .module ts) S (ecmaExt Es S ts X) i = none := by
    cases hp : patternEnd (Es .module ts) S (ecmaExt Es S ts X) i with
    | none => rfl
    | some e => exact absurd ((patternEnd_binding (bracket_begins hs)).mp hp) (h e)
  unfold externalPattern
  rw [this]; rfl

/-- **notation.external.pattern.error-invalid**: at every place that requires a pattern (`PatternPlace`), `{` or `[` whose brackets match
    (sec-bracket-matching) and that begins no *BindingPattern* is rejected with `js_parse_error`, whatever follows. -/
theorem pattern_invalid (hS : ∀ (i c : Nat), S[i]? = some c → c < 0x110000) (hp : PatternPlace S (ecmaExt Es S ts X) D t q)
    (hs : S[q]? = some 123 ∨ S[q]? = some 91) (h : ∀ e, ¬ Bind (Es .module ts) S .pattern q e) (hb : BracketAt S q (.closed k))
    (hts : XTs.isNone = ts) : noteCode S (ecmaExt Es S ts X) XTs T D = some "js_parse_error" := by
  refine js_note ?_
  rintro _ rfl
  rw [hts]
  obtain ⟨o, h1, h2, -, -, -, h3⟩ := pattern_brackets (ts := ts) ecmaExt_answers (ecmaExt_unicode hS) hp (no_binding hs h) hs
  exact h3 k (h2 _ hb).symm

/-- **notation.external.pattern.binding**: in a pattern, a target (`Target`: the place of a *BindingIdentifier* or of a nested pattern, reached
    by reading the pattern up to it) where the text is not a binding identifier alone (`NotBinding`: a member
    expression, whose object a `.`, `[`, `(`, `?` or template follows, as `NotBinding.member` says, or a text that begins no
    identifier) makes the pattern invalid: the source text is rejected with `js_parse_error`. That the text is
    an assignment target of ECMA-262 does not matter. -/
theorem pattern_binding (hS : ∀ (i c : Nat), S[i]? = some c → c < 0x110000) (hp : PatternPlace S (ecmaExt Es S ts X) D t q)
    (hs : S[q]? = some 123 ∨ S[q]? = some 91) (h1 : Target (Es .module ts) S .pattern q p) (h2 : NotBinding (Es .module ts) S p)
    (hb : BracketAt S q (.closed k)) (hts : XTs.isNone = ts) :
    ecmaExt Es S ts X .pattern q = none ∧ noteCode S (ecmaExt Es S ts X) XTs T D = some "js_parse_error" :=
  ⟨no_binding hs fun _ => h1.none h2, pattern_invalid hS hp hs (fun _ => h1.none h2) hb hts⟩

theorem typeText_size (h : 5 ≤ j) (h' : j ≤ S.size) : (typeText S j).size = S.size := by
  unfold typeText; simp; omega

/-- The type of an annotation: the text from `j` on, read as `_ as Type` in the text `U` of step 5 (sec-externalpattern), is an
    `as` expression whose type begins at `j` or after it and that ends at `f`. After it, the end of the pattern, `,`
    and an expression (the index and the key of an each block), or `=` and an expression (the initializer of
    `{@const`) can follow. -/
inductive TypeAt (A : Automaton) (S : Array Nat) (j : Nat) : Nat → Prop
  | type {m : Node} {ms : List Node} {k f r : Nat} : Operands A (typeText S j) (j - 5) (m :: ms) f r → m.shape = .asType k →
      j ≤ k → k < m.stop → TypeAt A S j m.stop
  | initializer {m n : Node} {ms : List Node} {b b' k f r f' r' : Nat} : Parsed A (typeText S j) (j - 5) n f' r' →
      n.shape = .assignment b → equalsBefore (typeText S j) b = some b' →
      Operands A ((typeText S j).extract 0 b') (j - 5) (m :: ms) f r → m.shape = .asType k → j ≤ k → k < m.stop → TypeAt A S j m.stop

/-- **notation.external.pattern.type-annotation**: with [TS] true, an identifier or a destructuring pattern up to `e`, white space, `:` and a
    type up to `f` (`TypeAt`) are a pattern up to `f`, the annotation included. With [TS] false, no pattern includes
    an annotation: it ends at `e`. -/
theorem pattern_type_annotation (hp : patternEnd (Es .module ts) S (ecmaExt Es S ts X) i = some e) (hie : i < e ∧ e ≤ S.size)
    (hv : WsRun S e v) (h58 : S[v]? = some 58) :
    (ts = true → 5 ≤ v + 1 → ∀ f, TypeAt (expr Es ts) S (v + 1) f → ecmaExt Es S ts X .pattern i = some f) ∧
      (ts = false → ecmaExt Es S ts X .pattern i = some e) := by
  have hvs := lt_of_get h58
  have hev := hv.1
  constructor
  · intro hts h5 f hf
    have hsz := typeText_size (S := S) h5 hvs
    have stop : ∀ {T : Array Nat} {m : Node} {ms : List Node} {f r : Nat}, T.size ≤ S.size → v + 1 - 5 ≤ T.size →
        Operands (expr Es ts) T (v + 1 - 5) (m :: ms) f r → m.stop ≤ S.size := by
      intro T m ms f r h1 h2 h
      have key : ∀ {f r}, Run (expr Es ts) T [] (v + 1 - 5) m f r → m.stop ≤ S.size := fun h => by
        obtain ⟨-, ⟨c, h3, -⟩, -⟩ := h.range
        have := h3.le.1; have := (h.bounds h2).2.2.1; omega
      cases h with
      | last h => exact key h
      | cons h => exact key h
    have parsedOf : ∀ {T : Array Nat} {m : Node} {ms : List Node} {k f r : Nat}, v + 1 - 5 ≤ T.size →
        Operands (expr Es ts) T (v + 1 - 5) (m :: ms) f r → m.shape = .asType k →
        parse (expr Es ts) T (v + 1 - 5) = .parsed (sequenceOf (m :: ms)) f r ∧ firstOperand (sequenceOf (m :: ms)) = m ∧
          ∀ b, (sequenceOf (m :: ms)).shape ≠ .assignment b := by
      intro T m ms k f r h1 h h2
      refine ⟨(parse_iff h1).mpr ⟨_, h, rfl⟩, first_of ms (by rw [h2]; simp) (by rw [h2]; simp), fun b => ?_⟩
      cases ms with
      | nil => simp [sequenceOf, h2]
      | cons _ _ => simp [sequenceOf, Node.shape]
    rw [ecmaExt_pattern]
    unfold externalPattern
    rw [hp]
    simp only [skipWs_eq hv]
    rw [ite_eq_left ⟨hts, h58⟩]
    cases hf with
    | @type m ms k f r h1 h2 h3 h4 =>
      obtain ⟨g1, g2, g3⟩ := parsedOf (by omega) h1 h2
      have : typeExpression (expr Es ts) (typeText S (v + 1)) (v + 1 - 5) = some (sequenceOf (m :: ms)) := by
        unfold typeExpression
        rw [g1]
        simp only
      have h6 := stop (by omega) (by omega) h1
      rw [this, Option.map_some, g2]
      exact within_eq (by omega)
    | @initializer m n ms b b' k f r f' r' h0 h0' h0'' h1 h2 h3 h4 =>
      have hb' : v + 1 - 5 ≤ ((typeText S (v + 1)).extract 0 b').size := by
        apply Classical.byContradiction
        intro hn
        have : ∀ {f r}, ¬ Run (expr Es ts) ((typeText S (v + 1)).extract 0 b') [] (v + 1 - 5) m f r := by
          intro f r h
          obtain ⟨-, -, h7, -⟩ := h.range
          cases h with
          | stop h => exact h rfl
          | step h8 _ h9 => have := h8.le.1; omega
        cases h1 with
        | last h => exact this h
        | cons h => exact this h
      obtain ⟨g1, g2, g3⟩ := parsedOf hb' h1 h2
      have : typeExpression (expr Es ts) (typeText S (v + 1)) (v + 1 - 5) = some (sequenceOf (m :: ms)) := by
        unfold typeExpression
        rw [(parse_iff (by omega)).mpr h0]
        simp only [h0', h0'', g1]
      have h6 := stop (by simp; omega) hb' h1
      rw [this, Option.map_some, g2]
      exact within_eq (by omega)
  · intro hts
    rw [ecmaExt_pattern, pattern_plain (.inl hts) hp]
    exact within_eq hie

end SvelteSyntax.Pkg00Front05
