/-
  Annex D.4 (SvelteSyntax), work package 09-control-flow-02: the codes of the continuation tags of if, each
  and await blocks (sec-if-block-syntax-errors, sec-each-block-syntax-errors,
  sec-await-block-syntax-errors) for the executable `syntaxErrorCont`.

  Every theorem is about all source texts `S` and all external matchers `X` (`Answers S X`), at a
  continuation tag (`Tag S t u 58`: `{`, optional white space, `:` at `u`) where the innermost
  open construct is a block of a kind, in which the clauses `ws` have been read
  (`BlockAt S X D t κ ws`). What follows `:` is said with the text alone (`hasAt`, `WsRun`), and
  what the block already has with `ws`. The code of a source text is `.map (·.code)`; where the
  code is `expected_token` or that of an expression, the retry with TypeScript syntax applies
  (notation.syntax-error.ts-retry) and the conclusion is `Rejects`, from which `Rejects.code_ts`
  and `Rejects.code_js` give the code. `if_invalid_code`, `each_invalid_code` and
  `await_invalid_code` give `expected_token` itself where the block is open at the tag for both
  matches (`TsOpen`).
-/
import SvelteSyntax.Pkg09ControlFlow02Clause
import SvelteSyntax.Pkg09ControlFlow01Total

namespace SvelteSyntax.Pkg09ControlFlow02

open SvelteCore SvelteSyntax SvelteSyntax.Generated SvelteSyntax.Errors SvelteSyntax.Full
  SvelteSyntax.Int SvelteSyntax.RowsFail SvelteSyntax.Pkg00Front01 SvelteSyntax.Pkg09ControlFlow01

variable {S : Array Nat} {X : Ext} {D : DeclOracle} {t u v pm : Nat} {c : String}
  {XTs : Option Ext} {ws : List Clause}

/-- The tag at `t` is read, as a clause `w` of the block that is open there: the nonterminal of the
    clause matches from `{` to `}`. -/
def TagRead (S : Array Nat) (X : Ext) (D : DeclOracle) (t : Nat) (w : Clause) : Prop :=
  ∃ e L L' j, OpenAt S X D t L ∧ Adds e L L' w ∧ ∀ Γ, Match grammar S X e t Γ (some (j, Γ))

/-! ## If blocks -/

/-- **if.continuation-invalid, if.continuation-precedence**: a continuation tag in an if block where
    `:` is not immediately followed by `else` (`{:then}`, `{: else}`, `{:}`), whatever clauses the
    block has. -/
theorem if_not_else (hA : Answers S X) (ho : BlockAt S X D t .ifBlock ws) (ht : Tag S t u 58)
    (hn : hasAt S (u + 1) "else" = false) : ∃ pm, Rejects S X XTs D "expected_token" pm := by
  by_cases he : .else_ ∈ ws
  · obtain ⟨Γ, j₀, hx⟩ := ho.ifElse he
    exact ⟨_, closed_tag hA hx (.inl rfl) ht (ifContinuationCode_noElse _ _ _ hn)⟩
  · obtain ⟨Γ, j₀, hx⟩ := ho.ifMain he
    exact ⟨_, if_no_word hA hx ht hn⟩

/-- **if.elseif-spelling**: a continuation tag in an if block where `:` is immediately followed by
    `else` and `else` immediately by `if`, whatever follows (`{:elseif x}`, `{:elseiffy}`), also
    after the else clause (if.continuation-precedence). -/
theorem elseif_spelling (hA : Answers S X) (ho : BlockAt S X D t .ifBlock ws) (ht : Tag S t u 58)
    (h : hasAt S (u + 1) "elseif" = true) :
    (syntaxErrorCont S X XTs D).map (·.code) = some "block_invalid_elseif" := by
  have hc := fun b => ifContinuationCode_elseif S u b h
  by_cases he : .else_ ∈ ws
  · obtain ⟨Γ, j₀, hx⟩ := ho.ifElse he
    exact (closed_tag hA hx (.inl rfl) ht (hc true)).code (by simp) (by simp)
  · obtain ⟨Γ, j₀, hx⟩ := ho.ifMain he
    obtain ⟨h1, h2⟩ := elseif_split.mp h
    have h3 := (litAt_cons.mp (if_lit ▸ h2)).1
    exact (if_word hA hx ht h1 (not_ws h3 rfl) (by rw [h3]; simp) (hc false)
      (.inr (Array.getElem?_eq_some_iff.mp h3).1)).code (by simp) (by simp)

/-- **if.else-duplicate**: after the else clause of an if block, a continuation tag that begins with `:else`
    is `block_duplicate_clause`, whatever follows `else` (`{:else}`, `{:else if c}`,
    `{:elsewhere}`, the end of the source text), unless `if` follows it immediately
    (if.continuation-precedence). -/
theorem if_else_duplicate (hA : Answers S X) (ho : BlockAt S X D t .ifBlock ws) (he : .else_ ∈ ws) (ht : Tag S t u 58)
    (h1 : hasAt S (u + 1) "else" = true) (h2 : hasAt S (u + 1) "elseif" = false) :
    (syntaxErrorCont S X XTs D).map (·.code) = some "block_duplicate_clause" := by
  obtain ⟨Γ, j₀, hx⟩ := ho.ifElse he
  exact (closed_tag hA hx (.inl rfl) ht (ifContinuationCode_afterElse S u h1 h2)).code (by simp) (by simp)

/-- What is wrong after the `else` that ends at `p`, in an if block that has no else clause
    (if.continuation-invalid), with the code: after optional white space neither `}` nor `if`, or `if`
    (after white space: `else` immediately followed by `if` is if.elseif-spelling) that is not
    followed by white space, as in `{:else if(x)}`. -/
inductive ElseBad (S : Array Nat) (p : Nat) : String → Prop
  | other {v : Nat} : WsRun S p v → S[v]? ≠ some 125 → hasAt S v "if" = false → ElseBad S p "expected_token"
  | noSpace {v : Nat} : p < v → WsRun S p v → hasAt S v "if" = true → ¬ WsAt S (v + 2) → ElseBad S p "expected_whitespace"

/-- **if.continuation-invalid**, `{:else` that is neither `{:else}` nor `{:else if` with white space, in an
    if block that has no else clause: never `block_duplicate_clause` (if.else-duplicate). -/
theorem else_invalid (hA : Answers S X) (ho : BlockAt S X D t .ifBlock ws) (he : .else_ ∉ ws) (ht : Tag S t u 58)
    (h1 : hasAt S (u + 1) "else" = true) (hb : ElseBad S (u + 5) c) : ∃ pm, Rejects S X XTs D c pm := by
  obtain ⟨Γ, j₀, hx⟩ := ho.ifMain he
  cases hb with
  | @other v hv h2 h3 =>
    rcases Nat.lt_or_eq_of_le hv.1 with hlt | rfl
    · exact ⟨_, if_other hA hx ht h1 hv hlt h2 h3⟩
    · exact ⟨_, if_word hA hx ht h1 hv.2.2 h2 (rest_code h1 hv h2 h3) (.inl rfl)⟩
  | @noSpace v hlt hv h2 h3 =>
    by_cases hs : v + 2 < S.size
    · exact ⟨_, if_no_space hA hx ht h1 hv hlt h2 h3 hs⟩
    · have hr : WsRun S (v + 2) (v + 2) := ⟨Nat.le_refl _, fun k h1 h2 => by omega, h3⟩
      exact ⟨_, elseif_tag hA hx ht.brace ht.space (else_kw ht.marker ▸ h1) hv hlt (if_lit ▸ h2) hr (.inr (by omega)) (.inl (.ws h3))⟩

/-- `{:else if(x)}` in an if block that has no else clause (if.continuation-invalid): the code. -/
theorem else_if_no_space (hA : Answers S X) (ho : BlockAt S X D t .ifBlock ws) (he : .else_ ∉ ws) (ht : Tag S t u 58)
    (h1 : hasAt S (u + 1) "else" = true) (hlt : u + 5 < v) (hv : WsRun S (u + 5) v)
    (h2 : hasAt S v "if" = true) (h3 : ¬ WsAt S (v + 2)) :
    (syntaxErrorCont S X XTs D).map (·.code) = some "expected_whitespace" := by
  obtain ⟨pm, h⟩ := else_invalid (XTs := XTs) hA ho he ht h1 (.noSpace hlt hv h2 h3)
  exact h.code (by simp) (by simp)

/-- **Every `{:else` in an if block that has no else clause** (if.continuation-invalid): it is read as an else
    clause or an else-if clause, or its code is that of `ElseBad`, or it is `{:else if` and white space, and the
    expression (`js_parse_error`) or the `}` after it (`expected_token`) is missing
    (block.expression). -/
theorem else_total (hA : Answers S X) (ho : BlockAt S X D t .ifBlock ws) (he : .else_ ∉ ws) (ht : Tag S t u 58)
    (h1 : hasAt S (u + 1) "else" = true) (h2 : hasAt S (u + 1) "elseif" = false) :
    TagRead S X D t .else_ ∨ TagRead S X D t .elseIf ∨
      (∃ c, ElseBad S (u + 5) c ∧ ∃ pm, Rejects S X XTs D c pm) ∨
      ∃ v, u + 5 < v ∧ WsRun S (u + 5) v ∧ hasAt S v "if" = true ∧ WsAt S (v + 2) ∧ ∃ pm,
        Rejects S X XTs D "js_parse_error" pm ∨ Rejects S X XTs D "expected_token" pm := by
  have ho' := ho.ifMain he
  have hl := else_kw ht.marker ▸ h1
  obtain ⟨v, hv⟩ := exists_run (S := S) (u + 5)
  by_cases h125 : S[v]? = some 125
  · exact .inl ⟨_, _, _, _, ho', .ifElse, fun Γ => .seqOk (lit1_run ht.brace) (.seqOk (ws_run ht.space) (.seqOk (lit_run hl)
      (.seqOk (ws_run hv) (lit1_run h125))))⟩
  cases hi : hasAt S v "if" with
  | false => exact .inr (.inr (.inl ⟨_, .other hv h125 hi, else_invalid hA ho he ht h1 (.other hv h125 hi)⟩))
  | true =>
    have hlt : u + 5 < v := by
      rcases Nat.lt_or_eq_of_le hv.1 with h | rfl
      · exact h
      · rw [elseif_split.mpr ⟨h1, hi⟩] at h2; cases h2
    by_cases hs : WsAt S (v + 2)
    · obtain ⟨i₁, hr⟩ := exists_run (S := S) (v + 2)
      have hlt' := hr.lt_iff.mpr hs
      have hi' := if_lit ▸ hi
      obtain ⟨Γ, j₀, hx⟩ := ho'
      have bad : ∀ {c pm}, (ExprBad S X .expression (v + 2) pm c ∨ (v + 2 < i₁ ∧ c = "expected_token" ∧
          ∃ i₂, X .expression i₁ = some i₂ ∧ WsRun S i₂ pm ∧ S[pm]? ≠ some 125)) → Rejects S X XTs D c pm := fun h =>
        elseif_tag hA hx ht.brace ht.space hl hv hlt hi' hr (.inl hlt') h
      rcases expr_total (S := S) (X := X) (y := .expression) (v + 2) with ⟨i, he⟩ | ⟨q, c, h⟩
      · obtain ⟨j₁, i₂, h4, h5, h6, h7⟩ := he.read
        cases h5.unique hr
        by_cases hc : S[i]? = some 125
        · exact .inr (.inl ⟨_, _, _, _, ⟨Γ, j₀, hx⟩, .elseIf, fun Γ => .seqOk (lit1_run ht.brace) (.seqOk (ws_run ht.space)
            (.seqOk (lit_run hl) (.seqOk (req_run hv hlt) (.seqOk (lit_run hi') (.seqOk (req_run h5 h4) (.seqOk (ext_ok h6)
              (.seqOk (ws_run h7) (lit1_run hc))))))))⟩)
        · exact .inr (.inr (.inr ⟨v, hlt, hv, hi, hs, _, .inr (bad (.inr ⟨h4, rfl, i₂, h6, h7, hc⟩))⟩))
      · cases h with
        | ws h => exact absurd hs h
        | expr h3 h4 h5 => exact .inr (.inr (.inr ⟨v, hlt, hv, hi, hs, _, .inl (bad (.inl (.expr h3 h4 h5)))⟩))
    · exact .inr (.inr (.inl ⟨_, .noSpace hlt hv hi hs, else_invalid hA ho he ht h1 (.noSpace hlt hv hi hs)⟩))

/-- **if.continuation-precedence**: the four questions about a continuation tag in an if block, in
    their order, decide what it is. The hypotheses of the four cases exclude one another and leave
    out no tag. -/
theorem if_precedence (hA : Answers S X) (ho : BlockAt S X D t .ifBlock ws) (ht : Tag S t u 58) :
    (hasAt S (u + 1) "else" = false ∧ ∃ pm, Rejects S X XTs D "expected_token" pm) ∨
    (hasAt S (u + 1) "elseif" = true ∧ (syntaxErrorCont S X XTs D).map (·.code) = some "block_invalid_elseif") ∨
    (hasAt S (u + 1) "else" = true ∧ hasAt S (u + 1) "elseif" = false ∧ .else_ ∈ ws ∧
      (syntaxErrorCont S X XTs D).map (·.code) = some "block_duplicate_clause") ∨
    (hasAt S (u + 1) "else" = true ∧ hasAt S (u + 1) "elseif" = false ∧ .else_ ∉ ws ∧
      (TagRead S X D t .else_ ∨ TagRead S X D t .elseIf ∨ (∃ c, ElseBad S (u + 5) c ∧ ∃ pm, Rejects S X XTs D c pm) ∨
        ∃ v, u + 5 < v ∧ WsRun S (u + 5) v ∧ hasAt S v "if" = true ∧ WsAt S (v + 2) ∧ ∃ pm,
          Rejects S X XTs D "js_parse_error" pm ∨ Rejects S X XTs D "expected_token" pm)) := by
  cases h1 : hasAt S (u + 1) "else" with
  | false => exact .inl ⟨rfl, if_not_else hA ho ht h1⟩
  | true =>
    cases h2 : hasAt S (u + 1) "elseif" with
    | true => exact .inr (.inl ⟨rfl, elseif_spelling hA ho ht h2⟩)
    | false =>
      by_cases he : .else_ ∈ ws
      · exact .inr (.inr (.inl ⟨rfl, rfl, he, if_else_duplicate hA ho he ht h1 h2⟩))
      · exact .inr (.inr (.inr ⟨rfl, rfl, he, else_total hA ho he ht h1 h2⟩))

/-! ## Each blocks -/

/-- **each.continuation-invalid, each.continuation-precedence**: a continuation tag in an each block where
    `:` is not immediately followed by `else`, whatever clauses the block has: `{:then}` after the
    else clause is `expected_token`. -/
theorem each_not_else (hA : Answers S X) (ho : BlockAt S X D t .eachBlock ws) (ht : Tag S t u 58)
    (hn : hasAt S (u + 1) "else" = false) : ∃ pm, Rejects S X XTs D "expected_token" pm := by
  by_cases he : .else_ ∈ ws
  · obtain ⟨Γ, j₀, hx⟩ := ho.eachElse he
    exact ⟨_, closed_tag hA hx (.inr (.inl rfl)) ht (by
      show eachContinuationCode S u true = _
      unfold eachContinuationCode; rw [hn]; rfl)⟩
  · obtain ⟨Γ, j₀, hx⟩ := ho.eachMain he
    exact ⟨_, each_no_word hA hx ht hn⟩

/-- **each.else-duplicate**: after the else clause of an each block, a continuation tag that begins with
    `:else` is `block_duplicate_clause`, whatever follows `else` (`{:else}`, `{:else if c}`,
    `{:elsewhere}`, the end of the source text; each.continuation-precedence). -/
theorem each_else_duplicate (hA : Answers S X) (ho : BlockAt S X D t .eachBlock ws) (he : .else_ ∈ ws)
    (ht : Tag S t u 58) (h1 : hasAt S (u + 1) "else" = true) :
    (syntaxErrorCont S X XTs D).map (·.code) = some "block_duplicate_clause" := by
  obtain ⟨Γ, j₀, hx⟩ := ho.eachElse he
  refine (closed_tag hA hx (.inr (.inl rfl)) ht ?_).code (by simp) (by simp)
  show eachContinuationCode S u true = _
  unfold eachContinuationCode; rw [h1]; rfl

/-- **each.continuation-invalid**: in an each block that has no else clause, `else` that is not followed by
    optional white space and `}` is `expected_token` (`{:else if c}`, `{:elsewhere}`). -/
theorem each_else_invalid (hA : Answers S X) (ho : BlockAt S X D t .eachBlock ws) (he : .else_ ∉ ws)
    (ht : Tag S t u 58) (h1 : hasAt S (u + 1) "else" = true) (hv : WsRun S (u + 5) v) (h125 : S[v]? ≠ some 125) :
    Rejects S X XTs D "expected_token" v := by
  obtain ⟨Γ, j₀, hx⟩ := ho.eachMain he
  exact each_word hA hx ht h1 hv h125

/-- **each.continuation-precedence**: the questions about a continuation tag in an each block, in their
    order, decide what it is; no other case is left. -/
theorem each_precedence (hA : Answers S X) (ho : BlockAt S X D t .eachBlock ws) (ht : Tag S t u 58) :
    (hasAt S (u + 1) "else" = false ∧ ∃ pm, Rejects S X XTs D "expected_token" pm) ∨
    (hasAt S (u + 1) "else" = true ∧ .else_ ∈ ws ∧
      (syntaxErrorCont S X XTs D).map (·.code) = some "block_duplicate_clause") ∨
    (hasAt S (u + 1) "else" = true ∧ .else_ ∉ ws ∧ ∃ v, WsRun S (u + 5) v ∧
      (S[v]? = some 125 ∧ TagRead S X D t .else_ ∨ S[v]? ≠ some 125 ∧ Rejects S X XTs D "expected_token" v)) := by
  cases h1 : hasAt S (u + 1) "else" with
  | false => exact .inl ⟨rfl, each_not_else hA ho ht h1⟩
  | true =>
    by_cases he : .else_ ∈ ws
    · exact .inr (.inl ⟨rfl, he, each_else_duplicate hA ho he ht h1⟩)
    · obtain ⟨v, hv⟩ := exists_run (S := S) (u + 5)
      refine .inr (.inr ⟨rfl, he, v, hv, ?_⟩)
      by_cases h125 : S[v]? = some 125
      · exact .inl ⟨h125, _, _, _, _, ho.eachMain he, .eachElse, fun Γ => .seqOk (lit1_run ht.brace) (.seqOk (ws_run ht.space)
          (.seqOk (lit_run (else_kw ht.marker ▸ h1)) (.seqOk (ws_run hv) (lit1_run h125))))⟩
      · exact .inr ⟨h125, each_else_invalid hA ho he ht h1 hv h125⟩

/-! ## Await blocks -/

/-- `then` and `catch` do not stand at the same position. -/
theorem not_both {i : Nat} (h1 : hasAt S i "then" = true) (h2 : hasAt S i "catch" = true) : False := by
  rw [hasAt_litAt _ (by decide)] at h1 h2
  have h1 := (litAt_cons.mp h1).1
  have h2 := (litAt_cons.mp h2).1
  rw [h1] at h2; cases h2

/-- **await.continuation-invalid**: a continuation tag in an await block where `:` is not immediately
    followed by `then` or `catch` (`{:else}`, `{: then}`), whatever clauses the block has. -/
theorem await_neither (hA : Answers S X) (ho : BlockAt S X D t .awaitBlock ws) (ht : Tag S t u 58)
    (h1 : hasAt S (u + 1) "then" = false) (h2 : hasAt S (u + 1) "catch" = false) :
    ∃ pm, Rejects S X XTs D "expected_token" pm := by
  obtain ⟨L, ⟨Γ, j₀, hx⟩, h⟩ := ho.await
  rcases h with ⟨rfl, -⟩ | ⟨rfl, -⟩ | ⟨rfl, -⟩ | ⟨rfl, -⟩
  · exact ⟨_, await_none hA hx ht h1 h2⟩
  · have := await_then (XTs := XTs) hA hx ht h1; rw [h2] at this; exact ⟨_, this⟩
  · have := await_catch (XTs := XTs) hA hx ht h2; rw [h1] at this; exact ⟨_, this⟩
  · refine ⟨_, closed_tag hA hx (.inr (.inr rfl)) ht ?_⟩
    show awaitContinuationCode S u true true = _
    unfold awaitContinuationCode; rw [h1, h2]; rfl

/-- **await.clause-duplicate**, the then clause: in an await block that has a then clause, `{:then v}` or
    `{#await p then v}` of the opening tag (`Opens.awaitThen`), a continuation tag that begins with `:then` is
    `block_duplicate_clause`, whatever follows `then` (await.continuation-precedence). -/
theorem then_duplicate (hA : Answers S X) (ho : BlockAt S X D t .awaitBlock ws) (he : .then_ ∈ ws)
    (ht : Tag S t u 58) (h1 : hasAt S (u + 1) "then" = true) :
    (syntaxErrorCont S X XTs D).map (·.code) = some "block_duplicate_clause" := by
  obtain ⟨L, ⟨Γ, j₀, hx⟩, h⟩ := ho.await
  rcases h with ⟨-, h, -⟩ | ⟨-, h, -⟩ | ⟨rfl, -⟩ | ⟨rfl, -⟩
  · exact absurd he h
  · exact absurd he h
  · have h2 : hasAt S (u + 1) "catch" = false := Bool.eq_false_iff.mpr fun h => not_both h1 h
    have := await_catch (XTs := XTs) hA hx ht h2
    rw [h1] at this
    exact this.code (by simp) (by simp)
  · refine (closed_tag hA hx (.inr (.inr rfl)) ht ?_).code (by simp) (by simp)
    show awaitContinuationCode S u true true = _
    unfold awaitContinuationCode; rw [h1]; rfl

/-- **await.clause-duplicate**, the catch clause, `{:catch e}` or `{#await p catch e}` of the opening tag
    (`Opens.awaitCatch`), as `then_duplicate`. -/
theorem catch_duplicate (hA : Answers S X) (ho : BlockAt S X D t .awaitBlock ws) (he : .catch_ ∈ ws)
    (ht : Tag S t u 58) (h2 : hasAt S (u + 1) "catch" = true) :
    (syntaxErrorCont S X XTs D).map (·.code) = some "block_duplicate_clause" := by
  have h1 : hasAt S (u + 1) "then" = false := Bool.eq_false_iff.mpr fun h => not_both h h2
  obtain ⟨L, ⟨Γ, j₀, hx⟩, h⟩ := ho.await
  rcases h with ⟨-, -, h⟩ | ⟨rfl, -⟩ | ⟨-, -, h⟩ | ⟨rfl, -⟩
  · exact absurd he h
  · have := await_then (XTs := XTs) hA hx ht h1
    rw [h2] at this
    exact this.code (by simp) (by simp)
  · exact absurd he h
  · refine (closed_tag hA hx (.inr (.inr rfl)) ht ?_).code (by simp) (by simp)
    show awaitContinuationCode S u true true = _
    unfold awaitContinuationCode; rw [h1, h2]; rfl

/-- The value after `then` or `catch` is read up to `}`, or is wrong (sec-await-block-syntax). -/
theorem value_read (ts : Bool) (p : Nat) : (∃ j, ∀ Γ, Match grammar S X (.ref NT.AwaitBlockClauseValue) p Γ (some (j, Γ))) ∨
    ∃ q c, ClauseBad S X ts p q c := by
  by_cases h125 : S[p]? = some 125
  · exact .inl ⟨_, fun Γ => .ref r84 (.choiceOk (lit1_run h125))⟩
  rcases value_total (S := S) (X := X) (ts := ts) p with ⟨i₁, i₂, h1, h2, h3⟩ | ⟨q, c, hb⟩
  · obtain ⟨q, hq⟩ := exists_run (S := S) i₂
    by_cases hc : S[q]? = some 125
    · exact .inl ⟨q + 1, fun Γ => .ref r84 (.choiceNext (lit_norun (litAt_head h125)) (.seqOk (req_run h2 h1)
        (.seqOk (ext_ok h3) (.seqOk (ws_run hq) (lit1_run hc)))))⟩
    · exact .inr ⟨_, _, .extra h1 h2 h3 hq hc⟩
  · exact .inr ⟨q, c, .value h125 hb⟩

/-- `{:then` in an await block that has no then clause: a value that is not read has the code of
    `Pkg09ControlFlow01.ClauseBad` (await.pattern), never `block_duplicate_clause`
    (await.clause-duplicate). -/
theorem then_value (hA : Answers S X) (ho : BlockAt S X D t .awaitBlock ws) (he : .then_ ∉ ws) (ht : Tag S t u 58)
    (h1 : hasAt S (u + 1) "then" = true) (hb : ClauseBad S X XTs.isNone (u + 5) pm c) : Rejects S X XTs D c pm := by
  obtain ⟨L, ⟨Γ, j₀, hx⟩, h⟩ := ho.await
  refine then_tag hA hx ?_ ht.brace ht.space (then_kw ht.marker ▸ h1) hb
  rcases h with ⟨h, -⟩ | ⟨h, -⟩ | ⟨-, h, -⟩ | ⟨-, h, -⟩
  · exact .inl h
  · exact .inr h
  · exact absurd h he
  · exact absurd h he

/-- `{:catch` in an await block that has no catch clause, as `then_value`. -/
theorem catch_value (hA : Answers S X) (ho : BlockAt S X D t .awaitBlock ws) (he : .catch_ ∉ ws) (ht : Tag S t u 58)
    (h1 : hasAt S (u + 1) "catch" = true) (hb : ClauseBad S X XTs.isNone (u + 6) pm c) : Rejects S X XTs D c pm := by
  obtain ⟨L, ⟨Γ, j₀, hx⟩, h⟩ := ho.await
  refine catch_tag hA hx ?_ ht.brace ht.space (catch_kw ht.marker ▸ h1) hb
  rcases h with ⟨h, -⟩ | ⟨-, -, h⟩ | ⟨h, -⟩ | ⟨-, -, h⟩
  · exact .inl h
  · exact absurd h he
  · exact .inr h
  · exact absurd h he

/-- **await.continuation-precedence**, `{:thenx}` and `{:catchx}` in an await block that does not have that
    clause: the word is `then` (`catch`), and the white space after it is missing. -/
theorem word_no_space (hA : Answers S X) (ho : BlockAt S X D t .awaitBlock ws) (ht : Tag S t u 58) :
    (.then_ ∉ ws → hasAt S (u + 1) "then" = true → S[u + 5]? ≠ some 125 → ¬ WsAt S (u + 5) →
      (syntaxErrorCont S X XTs D).map (·.code) = some "expected_whitespace") ∧
    (.catch_ ∉ ws → hasAt S (u + 1) "catch" = true → S[u + 6]? ≠ some 125 → ¬ WsAt S (u + 6) →
      (syntaxErrorCont S X XTs D).map (·.code) = some "expected_whitespace") :=
  ⟨fun he h1 h2 h3 => (then_value hA ho he ht h1 (.value h2 (.ws h3))).code (by simp) (by simp),
    fun he h1 h2 h3 => (catch_value hA ho he ht h1 (.value h2 (.ws h3))).code (by simp) (by simp)⟩

/-- **await.continuation-precedence**: the questions about a continuation tag in an await block, in their
    order, decide what it is; no other case is left. The word after `:` is asked first, then
    whether the block has the clause, and only then what follows the word. -/
theorem await_precedence (hA : Answers S X) (ho : BlockAt S X D t .awaitBlock ws) (ht : Tag S t u 58) :
    (hasAt S (u + 1) "then" = false ∧ hasAt S (u + 1) "catch" = false ∧ ∃ pm, Rejects S X XTs D "expected_token" pm) ∨
    ((hasAt S (u + 1) "then" = true ∧ .then_ ∈ ws ∨ hasAt S (u + 1) "catch" = true ∧ .catch_ ∈ ws) ∧
      (syntaxErrorCont S X XTs D).map (·.code) = some "block_duplicate_clause") ∨
    (hasAt S (u + 1) "then" = true ∧ .then_ ∉ ws ∧ (TagRead S X D t .then_ ∨
      ∃ pm c, ClauseBad S X XTs.isNone (u + 5) pm c ∧ Rejects S X XTs D c pm)) ∨
    (hasAt S (u + 1) "catch" = true ∧ .catch_ ∉ ws ∧ (TagRead S X D t .catch_ ∨
      ∃ pm c, ClauseBad S X XTs.isNone (u + 6) pm c ∧ Rejects S X XTs D c pm)) := by
  cases h1 : hasAt S (u + 1) "then" with
  | true =>
    by_cases he : .then_ ∈ ws
    · exact .inr (.inl ⟨.inl ⟨rfl, he⟩, then_duplicate hA ho he ht h1⟩)
    · refine .inr (.inr (.inl ⟨rfl, he, ?_⟩))
      rcases value_read (S := S) (X := X) XTs.isNone (u + 5) with ⟨j, hj⟩ | ⟨q, c, hb⟩
      · have hd : ∀ Γ, Match grammar S X (tagExpr kThen [] (.ref NT.AwaitBlockClauseValue)) t Γ (some (j, Γ)) := fun Γ =>
          .seqOk (lit1_run ht.brace) (.seqOk (ws_run ht.space) (.seqOk (lit_run (then_kw ht.marker ▸ h1)) (hj Γ)))
        obtain ⟨L, hx, h⟩ := ho.await
        rcases h with ⟨rfl, -⟩ | ⟨rfl, -⟩ | ⟨-, h, -⟩ | ⟨-, h, -⟩
        · exact .inl ⟨_, _, _, _, hx, .thenFirst, hd⟩
        · exact .inl ⟨_, _, _, _, hx, .thenSecond, hd⟩
        · exact absurd h he
        · exact absurd h he
      · exact .inr ⟨q, c, hb, then_value hA ho he ht h1 hb⟩
  | false =>
    cases h2 : hasAt S (u + 1) "catch" with
    | false => exact .inl ⟨rfl, rfl, await_neither hA ho ht h1 h2⟩
    | true =>
      by_cases he : .catch_ ∈ ws
      · exact .inr (.inl ⟨.inr ⟨rfl, he⟩, catch_duplicate hA ho he ht h2⟩)
      · refine .inr (.inr (.inr ⟨rfl, he, ?_⟩))
        rcases value_read (S := S) (X := X) XTs.isNone (u + 6) with ⟨j, hj⟩ | ⟨q, c, hb⟩
        · have hd : ∀ Γ, Match grammar S X (tagExpr kCatch [] (.ref NT.AwaitBlockClauseValue)) t Γ (some (j, Γ)) := fun Γ =>
            .seqOk (lit1_run ht.brace) (.seqOk (ws_run ht.space) (.seqOk (lit_run (catch_kw ht.marker ▸ h2)) (hj Γ)))
          obtain ⟨L, hx, h⟩ := ho.await
          rcases h with ⟨rfl, -⟩ | ⟨-, -, h⟩ | ⟨rfl, -⟩ | ⟨-, -, h⟩
          · exact .inl ⟨_, _, _, _, hx, .catchFirst, hd⟩
          · exact absurd h he
          · exact .inl ⟨_, _, _, _, hx, .catchSecond, hd⟩
          · exact absurd h he
        · exact .inr ⟨q, c, hb, catch_value hA ho he ht h2 hb⟩

/-! ## The retry with TypeScript syntax

  For `expected_token` the theorems above give the code up to the retry (`Rejects`). Where the
  same block is open at the tag for the match with TypeScript syntax too, that match fails at the
  tag as well, and the code is `expected_token` itself, for a JavaScript and for a TypeScript
  source text. -/

/-- For the match with TypeScript syntax, if there is one (`XTs`, sec-external-nonterminals-ts), a
    block of the kind `κ` is open at `t` too: the text before the tag is read up to `t` with both. -/
def TsOpen (S : Array Nat) (XTs : Option Ext) (t : Nat) (κ : Kind) : Prop :=
  ∀ XT, XTs = some XT → Answers S XT ∧ ∃ D ws, BlockAt S XT D t κ ws

/-- A source text that has a code for the externals `X` is not matched with them. -/
theorem no_match (hA : Answers S X) (h : (syntaxErrorCont S X XTs D).isSome = true) :
    ¬ ∃ Γ, Match grammar S X (.ref goal) 0 [] (some (S.size, Γ)) := by
  rw [← syntaxErrorCont_none_iff S X XTs D hA.sound]
  intro hn; rw [hn] at h; cases h

theorem some_of_code (h : (syntaxErrorCont S X XTs D).map (·.code) = some c) :
    (syntaxErrorCont S X XTs D).isSome = true := by
  cases hs : syntaxErrorCont S X XTs D with
  | none => rw [hs] at h; cases h
  | some _ => rfl

theorem Rejects.isSome (h : Rejects S X XTs D c pm) : (syntaxErrorCont S X XTs D).isSome = true := by
  obtain ⟨e, h, -⟩ := h; rw [h]; rfl

/-- The code of a rejected source text whose match with TypeScript syntax, if there is one, is
    rejected too (notation.syntax-error.ts-retry). -/
theorem Rejects.code_both (x : Rejects S X XTs D c pm)
    (h : ∀ XT, XTs = some XT → Answers S XT ∧ ∃ D', (syntaxErrorCont S XT none D').isSome = true) :
    (syntaxErrorCont S X XTs D).map (·.code) = some c := by
  cases XTs with
  | none => exact x.code_ts
  | some XT =>
    obtain ⟨hA, D', h⟩ := h XT rfl
    exact x.code_js (no_match hA h)

/-- **if.continuation-invalid**, the first sentence: the code of a continuation tag in an if block where
    `:` is not immediately followed by `else`, or where `else` is followed neither by `if` nor by
    optional white space and `}` and the block has no else clause. -/
theorem if_invalid_code (hA : Answers S X) (ho : BlockAt S X D t .ifBlock ws) (hT : TsOpen S XTs t .ifBlock)
    (ht : Tag S t u 58) (h : hasAt S (u + 1) "else" = false ∨
      .else_ ∉ ws ∧ hasAt S (u + 1) "else" = true ∧ ElseBad S (u + 5) "expected_token") :
    (syntaxErrorCont S X XTs D).map (·.code) = some "expected_token" := by
  have hj : ∀ XT, XTs = some XT → Answers S XT ∧ ∃ D', (syntaxErrorCont S XT none D').isSome = true := by
    intro XT hx
    obtain ⟨hA', D', ws', ho'⟩ := hT XT hx
    refine ⟨hA', D', ?_⟩
    rcases h with h | ⟨-, h1, hb⟩
    · obtain ⟨_, h⟩ := if_not_else (XTs := none) hA' ho' ht h; exact h.isSome
    · by_cases he : .else_ ∈ ws'
      · cases h2 : hasAt S (u + 1) "elseif" with
        | true => exact some_of_code (elseif_spelling hA' ho' ht h2)
        | false => exact some_of_code (if_else_duplicate hA' ho' he ht h1 h2)
      · obtain ⟨_, h⟩ := else_invalid (XTs := none) hA' ho' he ht h1 hb; exact h.isSome
  rcases h with h | ⟨he, h1, hb⟩
  · obtain ⟨_, h⟩ := if_not_else (XTs := XTs) hA ho ht h; exact h.code_both hj
  · obtain ⟨_, h⟩ := else_invalid (XTs := XTs) hA ho he ht h1 hb; exact h.code_both hj

/-- **each.continuation-invalid**: the code of a continuation tag in an each block where `:` is not
    immediately followed by `else`, or where `else` is not followed by optional white space and `}` and
    the block has no else clause. -/
theorem each_invalid_code (hA : Answers S X) (ho : BlockAt S X D t .eachBlock ws) (hT : TsOpen S XTs t .eachBlock)
    (ht : Tag S t u 58) (h : hasAt S (u + 1) "else" = false ∨
      .else_ ∉ ws ∧ hasAt S (u + 1) "else" = true ∧ ∃ v, WsRun S (u + 5) v ∧ S[v]? ≠ some 125) :
    (syntaxErrorCont S X XTs D).map (·.code) = some "expected_token" := by
  have hj : ∀ XT, XTs = some XT → Answers S XT ∧ ∃ D', (syntaxErrorCont S XT none D').isSome = true := by
    intro XT hx
    obtain ⟨hA', D', ws', ho'⟩ := hT XT hx
    refine ⟨hA', D', ?_⟩
    rcases h with h | ⟨-, h1, v, hv, h125⟩
    · obtain ⟨_, h⟩ := each_not_else (XTs := none) hA' ho' ht h; exact h.isSome
    · by_cases he : .else_ ∈ ws'
      · exact some_of_code (each_else_duplicate hA' ho' he ht h1)
      · exact (each_else_invalid (XTs := none) hA' ho' he ht h1 hv h125).isSome
  rcases h with h | ⟨he, h1, v, hv, h125⟩
  · obtain ⟨_, h⟩ := each_not_else (XTs := XTs) hA ho ht h; exact h.code_both hj
  · exact (each_else_invalid (XTs := XTs) hA ho he ht h1 hv h125).code_both hj

/-- **await.continuation-invalid**: the code of a continuation tag in an await block where `:` is
    immediately followed by neither `then` nor `catch`, whatever clauses the block has. -/
theorem await_invalid_code (hA : Answers S X) (ho : BlockAt S X D t .awaitBlock ws) (hT : TsOpen S XTs t .awaitBlock)
    (ht : Tag S t u 58) (h1 : hasAt S (u + 1) "then" = false) (h2 : hasAt S (u + 1) "catch" = false) :
    (syntaxErrorCont S X XTs D).map (·.code) = some "expected_token" := by
  obtain ⟨_, h⟩ := await_neither (XTs := XTs) hA ho ht h1 h2
  refine h.code_both fun XT hx => ?_
  obtain ⟨hA', D', ws', ho'⟩ := hT XT hx
  obtain ⟨_, h'⟩ := await_neither (XTs := none) hA' ho' ht h1 h2
  exact ⟨hA', D', h'.isSome⟩

end SvelteSyntax.Pkg09ControlFlow02
