/-
  Annex D.4 (SvelteSyntax), work package 09-control-flow-01: a continuation tag that the open block
  allows and that is not read (sec-blocks-syntax-errors): the expression of `{:else if`, the value
  of `{:then` and `{:catch`, the inline values of `{#await`, and the end of the source text after a
  part of a keyword.
-/
import SvelteSyntax.Pkg09ControlFlow01Pattern

namespace SvelteSyntax.Pkg09ControlFlow01

open SvelteCore SvelteSyntax SvelteSyntax.Generated SvelteSyntax.Errors SvelteSyntax.Full
  SvelteSyntax.RowsFail SvelteSyntax.Pkg00Front01

variable {S : Array Nat} {X : Ext} {D : DeclOracle} {stk fs : Stk} {i j j₀ k pm t u e : Nat}
  {c : String} {Γ : Env} {ts : Bool} {XTs : Option Ext} {ex : Expected} {h : Bool} {a b : Expr}
  {r : Option (Nat × Env)} {L : Level}

local notation "𝒫" => Allowed S X D ts pm c
local notation "𝒯" => Gives S X ts pm c

/-! ## Values of then and catch clauses -/

/-- What is wrong with a value after `then` or `catch` (or with a context after `as`) that begins at `i`
    (sec-await-block-syntax, sec-each-block-syntax), with the position and the code: no white space, or no
    pattern after it. -/
inductive ValueBad (S : Array Nat) (X : Ext) (ts : Bool) (i : Nat) : Nat → String → Prop
  | ws : ¬ WsAt S i → ValueBad S X ts i i "expected_whitespace"
  | pattern {q : Nat} : i < q → WsRun S i q → X .pattern q = none →
      ValueBad S X ts i q (extCode S X ts .pattern q)

theorem ValueBad.le {q : Nat} (x : ValueBad S X ts i q c) : i ≤ q := by
  cases x with
  | ws => exact Nat.le_refl _
  | pattern h _ _ => omega

/-- White space and a pattern that are not read. -/
theorem TagCtx.jvalue (x : TagCtx S pm k j fs) (hk : blockTags.contains k = true) (hi : Inside S pm k j)
    (hv : ValueBad S X ts i pm c) : J S X 𝒫 𝒯 fs (.seq (.ref 1) (.seq (.ext .pattern) b)) i Γ none true := by
  cases hv with
  | ws h => exact .seqNo (x.jreqNo hk h hi)
  | pattern hlt hw hp =>
    exact (J.seq (h₂ := true) (x.jreq hw hlt (Nat.le_refl _))
      (.seqNo (x.jext hk rfl (by simp) hp hw.2.2 hi))).flag (by simp)

theorem TagCtx.jcontextValue (x : TagCtx S pm k j fs) (hk : blockTags.contains k = true) (hi : Inside S pm k j)
    (hv : ValueBad S X ts i pm c) : J S X 𝒫 𝒯 fs (.seq (.ref 1) (.ext .pattern)) i Γ none true := by
  cases hv with
  | ws h => exact .seqNo (x.jreqNo hk h hi)
  | pattern hlt hw hp =>
    exact (J.seq (h₂ := true) (x.jreq hw hlt (Nat.le_refl _))
      (x.jext hk rfl (by simp) hp hw.2.2 hi)).flag (by simp)

/-- The code point at a value that is not read is not `}` after optional white space, where the
    pattern or the white space is missing: `then}` and `then }` have no value. -/
def NotEmptyValue (S : Array Nat) (i : Nat) : Prop := ∀ e, WsRun S i e → S[e]? ≠ some 125

/-! ## Await blocks: the opening tag after the expression -/

/-- `then` -/
def kThen' : List Nat := [116, 104, 101, 110]
/-- `catch` -/
def kCatch' : List Nat := [99, 97, 116, 99, 104]

/-- The value of an inline `then` or `catch` that is not read. -/
theorem TagCtx.jinlineBad (x : TagCtx S pm k j fs) (hk : blockTags.contains k = true) (hi : Inside S pm k j)
    (hv : ValueBad S X ts i pm c) (hn : NotEmptyValue S i) : J S X 𝒫 𝒯 fs (.ref 81) i Γ none true := by
  obtain ⟨e, he⟩ := exists_run (S := S) i
  have hle : e ≤ pm := by
    cases hv with
    | ws h => rw [he.unique ⟨Nat.le_refl _, fun k h1 h2 => by omega, h⟩]; omega
    | pattern hlt hw hp => rw [he.unique hw]; omega
  exact x.jinline he hle (hn e he) (fun s hs => hs.jvalue hk hi hv)

/-- `then` or `catch` and a value up to `q`, after which `}` does not follow. -/
theorem TagCtx.jinlineOk (x : TagCtx S pm k j fs) {i₁ q e : Nat} (hw : WsRun S i i₁) (hlt : i < i₁)
    (h1 : i₁ < pm) (hc : S[i₁]? ≠ some 125) (hp : X .pattern i₁ = some q) (hw' : WsRun S q e) (he : e ≤ pm) :
    J S X 𝒫 𝒯 fs (.ref 81) i Γ (some (e, Γ)) false := by
  have x81 : TagCtx S pm k j ((81, i) :: fs) := neutral_ok rfl rfl x
  exact .refS r81 (.choiceR (h₁ := false) (h₂ := false) ((J.seq (h₂ := false) (x81.jws hw (by omega))
    (.andNo (lit_norun (litAt_head hc)))).flag (by simp)) ((J.seq (h₂ := false) (x81.jreq hw hlt (by omega))
      (.seq (h₁ := false) (h₂ := false) (.ext hp) (x81.jws hw' he))).flag (by simp)))

/-- The opening tag of an await block after its expression, at a `then` whose rest fails. -/
theorem TagCtx.jthen (x : TagCtx S pm k j fs) (hl : litAt S false kThen' i = true) (hi : i < pm)
    (hb : ∀ s b, TagCtx S pm k j s → J S X 𝒫 𝒯 s (.seq (.ref 81) (.seq (.lit [125] false) b)) (i + 4) Γ none true) :
    J S X 𝒫 𝒯 fs (.ref 80) i Γ none true := by
  have x80 : TagCtx S pm k j ((80, i) :: fs) := neutral_ok rfl rfl x
  have hc := (litAt_cons.mp hl).1
  exact .refN r80 ((J.choiceR (h₁ := true) (h₂ := false) ((J.seq (h₂ := true) (.lit (litStep_some hl)) (hb _ _ x80)).flag
    (by simp)) (.choiceR (h₁ := false) (h₂ := false) (.seqNo (x80.jhead (by rw [hc]; simp) (by omega) (by simp)))
      (.seqNo (x80.jhead (by rw [hc]; simp) (by omega) (by simp))))).flag (by simp))

/-- The opening tag of an await block after its expression, at a `catch` whose rest fails. -/
theorem TagCtx.jcatch (x : TagCtx S pm k j fs) (hl : litAt S false kCatch' i = true) (hi : i < pm)
    (hb : ∀ s b, TagCtx S pm k j s → J S X 𝒫 𝒯 s (.seq (.ref 81) (.seq (.lit [125] false) b)) (i + 5) Γ none true) :
    J S X 𝒫 𝒯 fs (.ref 80) i Γ none true := by
  have x80 : TagCtx S pm k j ((80, i) :: fs) := neutral_ok rfl rfl x
  have hc := (litAt_cons.mp hl).1
  exact .refN r80 ((J.choiceR (h₁ := false) (h₂ := true) (.seqNo (x80.jhead (by rw [hc]; simp) (by omega) (by simp)))
    (.choiceR (h₁ := true) (h₂ := false) ((J.seq (h₂ := true) (.lit (litStep_some hl)) (hb _ _ x80)).flag
    (by simp)) (.seqNo (x80.jhead (by rw [hc]; simp) (by omega) (by simp))))).flag (by simp))

/-- The opening tag of an await block, where neither `}` nor `then` nor `catch` follows the
    expression (block.expression). -/
theorem TagCtx.jrestNone (hc : c = "expected_token") (x : TagCtx S pm k j fs) (hk : blockTags.contains k = true)
    (hi : Inside S pm k j) (h1 : S[i]? ≠ some 125) (h2 : litAt S false kThen' i = false)
    (h3 : litAt S false kCatch' i = false)
    (hp : pm = i + max (litFailAt S kThen' false i) (litFailAt S kCatch' false i)) :
    J S X 𝒫 𝒯 fs (.ref 80) i Γ none true := by
  have x80 : TagCtx S pm k j ((80, i) :: fs) := neutral_ok rfl rfl x
  refine .refN r80 ((J.choiceR (h₁ := decide (i + litFailAt S kThen' false i = pm))
    (h₂ := decide (i + litFailAt S kCatch' false i = pm))
    (.seqNo (x80.jlit h2 (by omega) hc (fun h => ⟨of_decide_eq_true h, hk, hi⟩)))
    ((J.choiceR (h₂ := false) (.seqNo (x80.jlit h3 (by omega) hc (fun h => ⟨of_decide_eq_true h, hk, hi⟩)))
      (.seqNo (x80.jhead h1 (by omega) (by simp)))).flag (by simp))).flag ?_)
  intro _
  simp only [Bool.or_eq_true, decide_eq_true_eq]
  omega

/-! ## Continuation tags -/

/-- **A continuation tag of the open block that is not read** (sec-blocks-syntax-errors): at `t`,
    `{`, optional white space and `:`, where the block allows a clause and no clause is read. -/
theorem in_clause_tag (hA : Answers S X) (hx : At S X D t L Γ j₀ t t) {c' : Expr} (hc : L.clauses = some c')
    (hb : S[t]? = some 123) (hw : WsRun S (t + 1) u) (hu : S[u]? = some 58) (hp : u < pm)
    (hJ : ∀ s, Base pm s → J S X (Allowed S X D XTs.isNone pm c) (Gives S X XTs.isNone pm c) s c' t Γ
      (some (t, Γ)) true) : Rejected S X XTs D c pm := by
  have hL : Low S X D pm (Allowed S X D XTs.isNone pm c) := allowed_low
  have htu := hw.1
  have hne : S[t]? ≠ some 60 := by rw [hb]; simp
  have hk : L.kind.isBlock = true := by cases L <;> first | rfl | cases hc
  refine code_of_level hA hx (by omega) ?_
  intro s₁ s₂ s₃ hs1 hs2 hs3
  refine ⟨t, false, true, content_ends hne (fun _ _ _ => hL.here (by omega)) (fun s _ _ => node_marker hA hL hb hw
    (.inr (.inl hu)) (by rw [hu]; simp) hp) hs1, ⟨t, true, false, by rw [hc]; exact hJ s₂ hs2.base, ?_, rfl⟩, rfl⟩
  rw [close_eq hk]
  obtain ⟨cs, hcs⟩ : ∃ cs, (closerOf L.kind).2 = 47 :: cs := by
    cases L <;> first | exact ⟨_, rfl⟩ | cases hk
  exact .refN (hcs ▸ closer_rule hk) (tag_marker hL hb hw (by rw [hu]; simp) hp)

theorem clause_ctx {k : Nat} (hs : Base pm fs)
    (h1 : (k != 64 && k != 13 && (k != 3 && k != 18) && !isConstruct k && k != 16) = true) (h2 : blockTags.contains k = true)
    (h3 : blocks.contains k = false) : TagCtx S pm k t ((k, t) :: fs) := by
  refine ⟨hs.push (okFrame_other h1), ?_, .inl h3⟩
  unfold readTag
  rw [List.find?_cons_of_pos (by simp only [h2, Bool.true_or])]

/-- `{`, white space and the keyword of a tag are read, and the rest fails. -/
theorem TagCtx.jtag (x : TagCtx S pm k t fs) {cs : List Nat} (hb : S[t]? = some 123) (hw : WsRun S (t + 1) u)
    (hl : litAt S false cs u = true) (hu : u ≤ pm) (hr : J S X 𝒫 𝒯 fs b (u + cs.length) Γ none h) :
    J S X 𝒫 𝒯 fs (.seq (.lit [123] false) (.seq (.ref 0) (.seq (.lit cs false) b))) t Γ none h :=
  (J.seq (h₂ := h) (jlit1 hb) (.seq (h₁ := false) (h₂ := h) (x.jws hw hu) (.seq (h₁ := false) (h₂ := h)
    (.lit (litStep_some hl)) hr))).flag (by simp)

theorem inside_then (hw : WsRun S (t + 1) u) (hp : u + 5 ≤ pm) : Inside S pm 82 t := by
  intro ex
  unfold inTag
  show (if (false || false) = true then _ else if (NT.AwaitBlockThen == NT.AwaitBlockThen) = true then
    decide (markerOf S t + 5 ≤ pm) else _) = true
  rw [markerOf_eq hw]
  simpa using hp

theorem inside_catch (hw : WsRun S (t + 1) u) (hp : u + 6 ≤ pm) : Inside S pm 83 t := by
  intro ex
  unfold inTag
  show (if (false || false) = true then _ else if false = true then _ else
    if (NT.AwaitBlockCatch == NT.AwaitBlockCatch) = true then decide (markerOf S t + 6 ≤ pm) else _) = true
  rw [markerOf_eq hw]
  simpa using hp

/-- The value of `{:then` or `{:catch` that is not read, or that is not followed by `}`
    (sec-await-block-syntax). -/
inductive ClauseBad (S : Array Nat) (X : Ext) (ts : Bool) (i : Nat) : Nat → String → Prop
  | value {q : Nat} {c : String} : S[i]? ≠ some 125 → ValueBad S X ts i q c → ClauseBad S X ts i q c
  | extra {i₁ q e : Nat} : i < i₁ → WsRun S i i₁ → X .pattern i₁ = some q → WsRun S q e → S[e]? ≠ some 125 →
      ClauseBad S X ts i e "expected_token"

theorem ClauseBad.le {q : Nat} (hA : Answers S X) (x : ClauseBad S X ts i q c) : i ≤ q := by
  cases x with
  | value _ h => exact h.le
  | extra h h1 h2 h3 _ => have := (hA.sound .pattern _ _ h2).1; have := h3.1; omega

theorem TagCtx.jclauseValue (hA : Answers S X) (x : TagCtx S pm k j fs) (hk : blockTags.contains k = true) (hi : Inside S pm k j)
    (hv : ClauseBad S X ts i pm c) : J S X 𝒫 𝒯 fs (.seq (.ref 84) b) i Γ none true := by
  have x84 : TagCtx S pm k j ((84, i) :: fs) := neutral_ok rfl rfl x
  have hle := hv.le hA
  refine .seqNo (.refN r84 ?_)
  cases hv with
  | value h1 h2 =>
    exact (J.choiceR (h₁ := false) (h₂ := true) (x84.jhead h1 hle (by simp)) (x84.jvalue hk hi h2)).flag (by simp)
  | extra h1 h2 h3 h4 h5 =>
    have h6 := (hA.sound .pattern _ _ h3).1
    have h7 := h4.1
    have hws : S[i]? ≠ some 125 := by
      intro h
      obtain ⟨d, hd, hw⟩ := h2.2.1 i (Nat.le_refl _) h1
      rw [h] at hd; cases hd
      exact not_ws (S := S) h rfl ⟨_, h, hw⟩
    exact (J.choiceR (h₁ := false) (h₂ := true) (x84.jhead hws hle (by simp))
      ((J.seq (h₂ := true) (x84.jreq h2 h1 (by omega)) (.seq (h₁ := false) (h₂ := true) (.ext h3)
        (.seq (h₁ := false) (h₂ := true) (x84.jws h4 (Nat.le_refl _))
          (x84.jhead h5 (Nat.le_refl _) (fun _ => ⟨rfl, hk, hi, rfl⟩))))).flag (h₁ := true) (by simp))).flag (by simp)

/-- **A value of `{:then` that is not read** (await.pattern). -/
theorem then_tag (hA : Answers S X) (hx : At S X D t L Γ j₀ t t) (hL : L = .awaitBoth ∨ L = .awaitThen)
    (hb : S[t]? = some 123) (hw : WsRun S (t + 1) u) (hl : litAt S false kThen u = true)
    (hv : ClauseBad S X XTs.isNone (u + 5) pm c) : Rejected S X XTs D c pm := by
  have hle := hv.le hA
  have hu := (litAt_cons.mp hl).1
  have hu1 := (litAt_cons.mp (litAt_cons.mp hl).2).1
  have hJ : ∀ s, Base pm s → J S X (Allowed S X D XTs.isNone pm c) (Gives S X XTs.isNone pm c) s (.ref 82) t Γ none true := by
    intro s hs
    have x := clause_ctx (S := S) (t := t) (k := 82) hs rfl rfl rfl
    exact .refN r82 (x.jtag hb hw hl (by omega) (x.jclauseValue hA rfl (inside_then hw hle) hv))
  rcases hL with rfl | rfl
  · refine in_clause_tag hA hx rfl hb hw hu (by omega) fun s hs => .optNo ((J.choiceR (h₁ := true) (h₂ := false)
      (.seqNo (hJ s hs)) (.seqNo (keyword_no allowed_low r83 hb hw (by rw [hu1]; simp) (by omega)))).flag (by simp))
  · exact in_clause_tag hA hx rfl hb hw hu (by omega) fun s hs => .optNo (hJ s hs)

/-- **A value of `{:catch` that is not read** (await.pattern). -/
theorem catch_tag (hA : Answers S X) (hx : At S X D t L Γ j₀ t t) (hL : L = .awaitBoth ∨ L = .awaitCatch)
    (hb : S[t]? = some 123) (hw : WsRun S (t + 1) u) (hl : litAt S false kCatch u = true)
    (hv : ClauseBad S X XTs.isNone (u + 6) pm c) : Rejected S X XTs D c pm := by
  have hle := hv.le hA
  have hu := (litAt_cons.mp hl).1
  have hu1 := (litAt_cons.mp (litAt_cons.mp hl).2).1
  have hJ : ∀ s, Base pm s → J S X (Allowed S X D XTs.isNone pm c) (Gives S X XTs.isNone pm c) s (.ref 83) t Γ none true := by
    intro s hs
    have x := clause_ctx (S := S) (t := t) (k := 83) hs rfl rfl rfl
    exact .refN r83 (x.jtag hb hw hl (by omega) (x.jclauseValue hA rfl (inside_catch hw hle) hv))
  rcases hL with rfl | rfl
  · refine in_clause_tag hA hx rfl hb hw hu (by omega) fun s hs => .optNo ((J.choiceR (h₁ := false) (h₂ := true)
      (.seqNo (keyword_no allowed_low r82 hb hw (by rw [hu1]; simp) (by omega))) (.seqNo (hJ s hs))).flag (by simp))
  · exact in_clause_tag hA hx rfl hb hw hu (by omega) fun s hs => .optNo (hJ s hs)

/-! ## `{:else if` -/

theorem inside_elseif {w i₁ : Nat} (hw : WsRun S (t + 1) u) (hl : litAt S false kElse u = true)
    (hw1 : WsRun S (u + 5) w) (hlt : u + 5 < w) (hl2 : litAt S false [105, 102] w = true)
    (hw2 : WsRun S (w + 2) i₁) (hn : w + 2 < i₁ ∨ S.size ≤ w + 2) (hp : i₁ ≤ pm) : Inside S pm 68 t := by
  intro ex
  unfold inTag
  show (if (false || false) = true then _ else if false = true then _ else if false = true then _ else
    if (NT.IfBlockElseIf == NT.IfBlockElseIf) = true then (elseIfStart S (markerOf S t)).any (· ≤ pm) else _) = true
  rw [markerOf_eq hw]
  have h1 : hasAt S u ":else" = true := by rw [hasAt_litAt _ (by decide)]; exact hl
  have h2 : hasAt S w "if" = true := by rw [hasAt_litAt _ (by decide)]; exact hl2
  have h3 : (isWs (cpAt S (w + 2)) || decide (w + 2 ≥ S.size)) = true := by
    rcases hn with h | h
    · rw [isWs_cpAt.mpr (hw2.2.1 _ (Nat.le_refl _) h)]; rfl
    · simp [h]
  have h4 : elseIfStart S u = some i₁ := by
    unfold elseIfStart
    simp only [skipWs_eq hw1, h1, h2, h3, skipWs_eq hw2, Bool.true_and]
    have : (w != u + 5) = true := by simp; omega
    simp [this]
  rw [h4]
  simpa using hp

/-- What is wrong with the expression of a block tag that begins at `i` (block.expression), with
    the position and the code: no white space before it, no expression, or something other than `}`
    after it. -/
inductive ExprBad (S : Array Nat) (X : Ext) (y : External) (i : Nat) : Nat → String → Prop
  | ws : ¬ WsAt S i → ExprBad S X y i i "expected_whitespace"
  | expr {q : Nat} : i < q → WsRun S i q → X y q = none → ExprBad S X y i q "js_parse_error"

theorem ExprBad.le {y : External} {q : Nat} (x : ExprBad S X y i q c) : i ≤ q := by
  cases x with
  | ws => exact Nat.le_refl _
  | expr h _ _ => omega

/-- The expression of a tag that is not read. -/
theorem TagCtx.jexprBad (x : TagCtx S pm k j fs) (hk : blockTags.contains k = true) (hi : Inside S pm k j)
    {y : External} (hy : y = .expression ∨ y = .eachBlockExpression) (hv : ExprBad S X y i pm c) :
    J S X 𝒫 𝒯 fs (.seq (.ref 1) (.seq (.ext y) b)) i Γ none true := by
  cases hv with
  | ws h => exact .seqNo (x.jreqNo hk h hi)
  | expr hlt hw hp =>
    have he : parserExternal y = true ∧ y ≠ .lexicalDeclaration ∧ ∀ q, extCode S X ts y q = "js_parse_error" := by
      rcases hy with rfl | rfl <;> exact ⟨rfl, by simp, fun _ => rfl⟩
    have := x.jext (X := X) (D := D) (Γ := Γ) (ts := ts) hk he.1 he.2.1 hp hw.2.2 hi
    rw [he.2.2] at this
    exact (J.seq (h₂ := true) (x.jreq hw hlt (Nat.le_refl _)) (.seqNo this)).flag (by simp)

/-- **The expression of `{:else if` is not read, or is not followed by `}`** (block.expression). -/
theorem elseif_tag (hA : Answers S X) (hx : At S X D t .ifMain Γ j₀ t t) {w i₁ : Nat}
    (hb : S[t]? = some 123) (hw : WsRun S (t + 1) u) (hl : litAt S false kElse u = true)
    (hw1 : WsRun S (u + 5) w) (hlt : u + 5 < w) (hl2 : litAt S false [105, 102] w = true)
    (hw2 : WsRun S (w + 2) i₁) (hn : w + 2 < i₁ ∨ S.size ≤ w + 2)
    (hv : ExprBad S X .expression (w + 2) pm c ∨ (w + 2 < i₁ ∧ c = "expected_token" ∧
      ∃ i₂, X .expression i₁ = some i₂ ∧ WsRun S i₂ pm ∧ S[pm]? ≠ some 125)) :
    Rejected S X XTs D c pm := by
  have hle : i₁ ≤ pm := by
    rcases hv with hv | ⟨h1, -, i₂, h2, h3, -⟩
    · cases hv with
      | ws h => rw [hw2.unique ⟨Nat.le_refl _, fun k h1 h2 => by omega, h⟩]; omega
      | expr h1 h2 _ => rw [hw2.unique h2]; omega
    · have := (hA.sound .expression _ _ h2).1; have := h3.1; omega
  have hle2 := hw2.1
  have hu := (litAt_cons.mp hl).1
  have hw0 := (litAt_cons.mp hl2).1
  refine in_clause_tag hA hx rfl hb hw hu (by omega) fun s hs => .optNo (.refN r67
    ((J.choiceR (h₁ := true) (h₂ := false) ?_ ?_).flag (by simp)))
  · have hs' : Base pm ((67, t) :: s) := hs.push (okFrame_other rfl)
    have x := clause_ctx (S := S) (t := t) (k := 68) hs' rfl rfl rfl
    have hin := inside_elseif (pm := pm) hw hl hw1 hlt hl2 hw2 hn hle
    refine .refN r68 (x.jtag hb hw hl (by omega) ((J.seq (h₂ := true) (x.jreq hw1 hlt (by omega))
      (.seq (h₁ := false) (h₂ := true) (.lit (litStep_some hl2)) ?_)).flag (by simp)))
    rcases hv with hv | ⟨h1, rfl, i₂, h2, h3, h4⟩
    · exact x.jexprBad rfl hin (.inl rfl) hv
    · exact x.jexpr hw2 h1 h2 h3 hle (Nat.le_refl _) (.seqNo (x.jhead h4 (Nat.le_refl _) (fun _ => ⟨rfl, rfl, hin, rfl⟩)))
  · have hs' : Base pm ((67, t) :: s) := hs.push (okFrame_other rfl)
    have x := clause_ctx (S := S) (t := t) (k := 69) hs' rfl rfl rfl
    exact .refN r69 (x.jtag hb hw hl (by omega) (x.jend hw1 (by omega) (by rw [hw0]; simp) (by simp)))

end SvelteSyntax.Pkg09ControlFlow01
