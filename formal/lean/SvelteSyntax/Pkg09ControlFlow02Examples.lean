/-
  Annex D.4 (SvelteSyntax), work package 09-control-flow-02: the hypotheses of the theorems of
  `Pkg09ControlFlow02Theorems` hold for concrete source texts (sec-if-block-syntax-errors,
  sec-each-block-syntax-errors, sec-await-block-syntax-errors), and the theorems give the codes of
  these texts: for each kind of block, a block with and without each clause. The external
  nonterminals are those of `Pkg09ControlFlow01Examples`.
-/
import SvelteSyntax.Pkg09ControlFlow02Theorems
import SvelteSyntax.Pkg09ControlFlow01Examples

namespace SvelteSyntax.Pkg09ControlFlow02.Examples

open SvelteCore SvelteSyntax SvelteSyntax.Generated SvelteSyntax.Errors SvelteSyntax.Full
  SvelteSyntax.RowsFail SvelteSyntax.Pkg00Front01 SvelteSyntax.Pkg09ControlFlow01
  SvelteSyntax.Pkg09ControlFlow01.Examples

variable {S : Array Nat} {i j t u : Nat} {L L' : Level} {s : String}

/-- The empty run of white space. -/
theorem noRun {c : Nat} (h : S[i]? = some c) (hn : isWs c = false) : WsRun S i i :=
  ⟨Nat.le_refl _, fun k h1 h2 => by omega, not_ws h hn⟩

/-- The state `L` at `m`, for every later position `t`. -/
def OpenTo (S : Array Nat) (m : Nat) (L : Level) : Prop := ∀ t, ∃ Γ j₀, At S (exX S) exD t L Γ j₀ m m

/-- After an opening tag at the beginning that is read whole, its block is open. -/
theorem opensAt {e : Expr} {m : Nat} (hb : BlockTag e L) (h0 : S[0]? = some 123)
    (hJ : J S (exX S) (Lows S m) (fun _ _ _ => True) [] e 0 [] (some (m, [])) false) :
    OpenTo S m L :=
  fun _ => ⟨[], _, .block .root (.ref r7 (.seqFail (lit_norun (litAt_head (by rw [h0]; simp))))) hb hJ.run fun fs p ex h => hJ.all _ _ _ h⟩

/-- `{#each a}` -/
theorem openEach (s : String) (h : (src s)[0]? = some 123 ∧ (src s)[1]? = some 35 ∧ litAt (src s) false kEach 1 = true ∧
    skipWsFrom (src s) (src s).size 6 = 7 ∧ (src s)[7]? = some 97 ∧ (src s)[8]? = some 125) :
    OpenTo (src s) 9 .eachMain := by
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := h
  have hL := lows (src s) 9
  have w8 := noRun h6 rfl
  refine opensAt .each h1 ((J.seq (h₂ := false) (jlit1 h1) (.seq (h₁ := false) (h₂ := false)
    (jws (noRun h2 rfl) (hL.cls (by omega)) (by simp)) (.seq (h₁ := false) (h₂ := false) (jlit h3)
    (.seq (h₁ := false) (h₂ := false) (jreq (runOf h4) (by decide) (hL.cls (by omega)) (by simp))
    (.seq (h₁ := false) (h₂ := false) (.ext (j := 8) (by simp [exX, oneOf, h5])) (.seq (h₁ := false) (h₂ := false) (jws w8 (hL.cls (by omega)) (by simp))
    (.seq (h₁ := false) (h₂ := false) (.optNo (.refN r72 (.seqNo (jlitHead hL (by rw [h6]; simp) (by omega)))))
    (.seq (h₁ := false) (h₂ := false) (.optNo (.refN r73 ((J.seq (h₁ := false) (h₂ := false) (jws w8 (hL.cls (by omega)) (by simp))
      (.seqNo (jlitHead hL (by rw [h6]; simp) (by omega)))).flag (by simp))))
    (.seq (h₁ := false) (h₂ := false) (.optNo (.refN r74 ((J.seq (h₁ := false) (h₂ := false) (jws w8 (hL.cls (by omega)) (by simp))
      (.seqNo (jlitHead hL (by rw [h6]; simp) (by omega)))).flag (by simp))))
    (.seq (h₁ := false) (h₂ := false) (jws w8 (hL.cls (by omega)) (by simp)) (jlit1 h6))))))))))).flag (by simp))

/-- `{#await a then}`: the then clause is given in the opening tag. -/
theorem openInline (s : String) (h : (src s)[0]? = some 123 ∧ (src s)[1]? = some 35 ∧ litAt (src s) false kAwait 1 = true ∧
    skipWsFrom (src s) (src s).size 7 = 8 ∧ (src s)[8]? = some 97 ∧ skipWsFrom (src s) (src s).size 9 = 10 ∧
    litAt (src s) false [116, 104, 101, 110] 10 = true ∧ (src s)[14]? = some 125) :
    OpenTo (src s) 15 .awaitCatch := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩ := h
  have hL := lows (src s) 15
  refine opensAt .awaitThen h1 ((J.seq (h₂ := false) (jlit1 h1) (.seq (h₁ := false) (h₂ := false)
    (jws (noRun h2 rfl) (hL.cls (by omega)) (by simp)) (.seq (h₁ := false) (h₂ := false) (jlit h3)
    (.seq (h₁ := false) (h₂ := false) (jreq (runOf h4) (by decide) (hL.cls (by omega)) (by simp))
    (.seq (h₁ := false) (h₂ := false) (.ext (j := 9) (by simp [exX, oneOf, h5])) (.seq (h₁ := false) (h₂ := false) (jws (runOf h6) (hL.cls (by omega)) (by simp))
    (.seq (h₁ := false) (h₂ := false) (jlit h7) (.seq (h₁ := false) (h₂ := false)
      (.refS r81 (.choiceL ((J.seq (h₁ := false) (h₂ := false) (jws (noRun h8 rfl) (hL.cls (by omega)) (by simp))
        (.andYes (lit1_run h8))).flag (by simp)))) (jlit1 h8))))))))).flag (by simp))

/-- `{#if a}` and `{#await a}` -/
theorem openExpr (s : String) {kw : List Nat} (p : Nat) (hb : BlockTag (tagExpr kw (exprPart .expression) (.lit [125] false)) L)
    (h : (src s)[0]? = some 123 ∧ (src s)[1]? = some 35 ∧ litAt (src s) false kw 1 = true ∧ 1 + kw.length < p ∧
      skipWsFrom (src s) (src s).size (1 + kw.length) = p ∧ exX (src s) .expression p = some (p + 1) ∧ (src s)[p + 1]? = some 125) :
    OpenTo (src s) (p + 2) L := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7⟩ := h
  intro t
  obtain ⟨Γ, hx⟩ := opened (t := t) (m := p + 1) hb ⟨h1, noRun h2 rfl, h2⟩ h3 h4 (runOf h5) h6 (noRun h7 rfl) h7
  exact ⟨Γ, _, hx⟩

/-- After a continuation tag that is read whole, the block is in its next state. -/
theorem adds {e : Expr} {m m' : Nat} (ho : OpenTo S m L) (hc : ClauseTag e L L')
    (hJ : ∀ Γ, J S (exX S) (Lows S m') (fun _ _ _ => True) [] e m Γ (some (m', Γ)) false) : OpenTo S m' L' := by
  intro t
  obtain ⟨Γ, j₀, hx⟩ := ho t
  exact ⟨Γ, _, .clause hx hc (hJ Γ).run fun fs p ex h => (hJ Γ).all _ _ _ h⟩

/-- `{:else}` -/
theorem addElse {m : Nat} (ho : OpenTo (src s) m L) (hc : ClauseTag (tagExpr kElse [.ref NT.OptionalWhiteSpace] (.lit [125] false)) L L')
    (h : (src s)[m]? = some 123 ∧ (src s)[m + 1]? = some 58 ∧ litAt (src s) false kElse (m + 1) = true ∧
      (src s)[m + 6]? = some 125) : OpenTo (src s) (m + 7) L' := by
  obtain ⟨h1, h2, h3, h4⟩ := h
  have hL := lows (src s) (m + 7)
  have e5 : kElse.length = 5 := rfl
  exact adds ho hc fun Γ => (J.seq (h₂ := false) (jlit1 h1) (.seq (h₁ := false) (h₂ := false) (jws (noRun h2 rfl) (hL.cls (by omega)) (by simp))
    (.seq (h₁ := false) (h₂ := false) (jlit h3) (.seq (h₁ := false) (h₂ := false) (jws (noRun h4 rfl) (hL.cls (by omega)) (by simp))
      (jlit1 h4))))).flag (by simp)

/-- `{:then}` and `{:catch}` -/
theorem addValue {m : Nat} {cs : List Nat} (ho : OpenTo (src s) m L) (hc : ClauseTag (tagExpr cs [] (.ref NT.AwaitBlockClauseValue)) L L')
    (h : (src s)[m]? = some 123 ∧ (src s)[m + 1]? = some 58 ∧ litAt (src s) false cs (m + 1) = true ∧
      (src s)[m + 1 + cs.length]? = some 125) : OpenTo (src s) (m + 1 + cs.length + 1) L' := by
  obtain ⟨h1, h2, h3, h4⟩ := h
  have hL := lows (src s) (m + 1 + cs.length + 1)
  exact adds ho hc fun Γ => (J.seq (h₂ := false) (jlit1 h1) (.seq (h₁ := false) (h₂ := false) (jws (noRun h2 rfl) (hL.cls (by omega)) (by simp))
    (.seq (h₁ := false) (h₂ := false) (jlit h3) (.refS r84 (.choiceL (jlit1 h4)))))).flag (by simp)

/-- The clauses of an open block of the examples. -/
theorem blockOf {m : Nat} (ho : OpenTo S m L) (hk : L.kind.isBlock = true) : ∃ ws, BlockAt S (exX S) exD m L.kind ws ∧
    (.else_ ∈ ws ↔ L = .ifElse ∨ L = .eachElse) ∧ (.then_ ∈ ws ↔ L = .awaitCatch ∨ L = .awaitDone) ∧
      (.catch_ ∈ ws ↔ L = .awaitThen ∨ L = .awaitDone) := blockAt_of_open (ho m) hk

/-! ## The codes of concrete source texts -/

def codeOf (s : String) : Option String := (syntaxErrorCont (src s) (exX (src s)) none exD).map (·.code)

/-- if.continuation-invalid: `{#if a}{:then}`, no else clause -/
example : codeOf "{#if a}{:then}" = some "expected_token" := by
  obtain ⟨ws, ho, -⟩ := blockOf (openExpr "{#if a}{:then}" 5 .ifTag (by decide +kernel)) rfl
  obtain ⟨pm, h⟩ := if_not_else (XTs := none) (exA _) ho (tagS (u := 8) (by decide +kernel)) (by decide +kernel)
  exact h.code_ts

/-- if.elseif-spelling: `{#if a}{:elseif a}` -/
example : codeOf "{#if a}{:elseif a}" = some "block_invalid_elseif" := by
  obtain ⟨ws, ho, -⟩ := blockOf (openExpr "{#if a}{:elseif a}" 5 .ifTag (by decide +kernel)) rfl
  exact elseif_spelling (exA _) ho (tagS (u := 8) (by decide +kernel)) (by decide +kernel)

/-- if.continuation-invalid: `{#if a}{:elsewhere}` -/
example : codeOf "{#if a}{:elsewhere}" = some "expected_token" := by
  obtain ⟨ws, ho, h, -⟩ := blockOf (openExpr "{#if a}{:elsewhere}" 5 .ifTag (by decide +kernel)) rfl
  obtain ⟨pm, h⟩ := else_invalid (XTs := none) (exA _) ho (by rw [h]; decide) (tagS (u := 8) (by decide +kernel)) (by decide +kernel)
    (.other (v := 13) (runOf (by decide +kernel)) (by decide +kernel) (by decide +kernel))
  exact h.code_ts

/-- if.continuation-invalid: `{#if a}{:else if(a)}` -/
example : codeOf "{#if a}{:else if(a)}" = some "expected_whitespace" := by
  obtain ⟨ws, ho, h, -⟩ := blockOf (openExpr "{#if a}{:else if(a)}" 5 .ifTag (by decide +kernel)) rfl
  exact else_if_no_space (v := 14) (exA _) ho (by rw [h]; decide) (tagS (u := 8) (by decide +kernel)) (by decide +kernel) (by decide)
    (runOf (by decide +kernel)) (by decide +kernel) (not_ws (c := 40) (by decide +kernel) rfl)

/-- if.else-duplicate: `{#if a}{:else}{:else if a}` -/
example : codeOf "{#if a}{:else}{:else if a}" = some "block_duplicate_clause" := by
  obtain ⟨ws, ho, h, -⟩ := blockOf (addElse (openExpr "{#if a}{:else}{:else if a}" 5 .ifTag (by decide +kernel)) .ifElse (by decide +kernel)) rfl
  exact if_else_duplicate (exA _) ho (h.mpr (.inl rfl)) (tagS (u := 15) (by decide +kernel)) (by decide +kernel) (by decide +kernel)

/-- if.continuation-precedence: `{#if a}{:else}{:elseif a}` -/
example : codeOf "{#if a}{:else}{:elseif a}" = some "block_invalid_elseif" := by
  obtain ⟨ws, ho, -⟩ := blockOf (addElse (openExpr "{#if a}{:else}{:elseif a}" 5 .ifTag (by decide +kernel)) .ifElse (by decide +kernel)) rfl
  exact elseif_spelling (exA _) ho (tagS (u := 15) (by decide +kernel)) (by decide +kernel)

/-- if.continuation-precedence: `{#if a}{:else}{:then}` -/
example : codeOf "{#if a}{:else}{:then}" = some "expected_token" := by
  obtain ⟨ws, ho, -⟩ := blockOf (addElse (openExpr "{#if a}{:else}{:then}" 5 .ifTag (by decide +kernel)) .ifElse (by decide +kernel)) rfl
  obtain ⟨pm, h⟩ := if_not_else (XTs := none) (exA _) ho (tagS (u := 15) (by decide +kernel)) (by decide +kernel)
  exact h.code_ts

/-- each.continuation-invalid: `{#each a}{:else if a}` -/
example : codeOf "{#each a}{:else if a}" = some "expected_token" := by
  obtain ⟨ws, ho, h, -⟩ := blockOf (openEach "{#each a}{:else if a}" (by decide +kernel)) rfl
  exact (each_else_invalid (XTs := none) (v := 16) (exA _) ho (by rw [h]; decide) (tagS (u := 10) (by decide +kernel)) (by decide +kernel)
    (runOf (by decide +kernel)) (by decide +kernel)).code_ts

/-- each.else-duplicate: `{#each a}{:else}{:elsewhere}` -/
example : codeOf "{#each a}{:else}{:elsewhere}" = some "block_duplicate_clause" := by
  obtain ⟨ws, ho, h, -⟩ := blockOf (addElse (openEach "{#each a}{:else}{:elsewhere}" (by decide +kernel)) .eachElse (by decide +kernel)) rfl
  exact each_else_duplicate (exA _) ho (h.mpr (.inr rfl)) (tagS (u := 17) (by decide +kernel)) (by decide +kernel)

/-- each.continuation-precedence: `{#each a}{:else}{:then}` -/
example : codeOf "{#each a}{:else}{:then}" = some "expected_token" := by
  obtain ⟨ws, ho, -⟩ := blockOf (addElse (openEach "{#each a}{:else}{:then}" (by decide +kernel)) .eachElse (by decide +kernel)) rfl
  obtain ⟨pm, h⟩ := each_not_else (XTs := none) (exA _) ho (tagS (u := 17) (by decide +kernel)) (by decide +kernel)
  exact h.code_ts

/-- await.continuation-invalid: `{#await a}{:else}`, no clauses -/
example : codeOf "{#await a}{:else}" = some "expected_token" := by
  obtain ⟨ws, ho, -⟩ := blockOf (openExpr "{#await a}{:else}" 8 .await (by decide +kernel)) rfl
  obtain ⟨pm, h⟩ := await_neither (XTs := none) (exA _) ho (tagS (u := 11) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  exact h.code_ts

/-- await.clause-duplicate, the clause in the opening tag: `{#await a then}{:thenx}` -/
example : codeOf "{#await a then}{:thenx}" = some "block_duplicate_clause" := by
  obtain ⟨ws, ho, -, h, -⟩ := blockOf (openInline "{#await a then}{:thenx}" (by decide +kernel)) rfl
  exact then_duplicate (exA _) ho (h.mpr (.inl rfl)) (tagS (u := 16) (by decide +kernel)) (by decide +kernel)

/-- await.clause-duplicate, after both clauses: `{#await a}{:catch}{:then}{:catch}` -/
example : codeOf "{#await a}{:catch}{:then}{:catch}" = some "block_duplicate_clause" := by
  obtain ⟨ws, ho, -, -, h⟩ := blockOf (addValue (addValue (openExpr "{#await a}{:catch}{:then}{:catch}" 8 .await (by decide +kernel))
    .catchFirst (by decide +kernel)) .thenSecond (by decide +kernel)) rfl
  exact catch_duplicate (exA _) ho (h.mpr (.inr rfl)) (tagS (u := 26) (by decide +kernel)) (by decide +kernel)

/-- await.continuation-precedence, no then clause: `{#await a}{:catch}{:thenx}` -/
example : codeOf "{#await a}{:catch}{:thenx}" = some "expected_whitespace" := by
  obtain ⟨ws, ho, -, h, -⟩ := blockOf (addValue (openExpr "{#await a}{:catch}{:thenx}" 8 .await (by decide +kernel))
    .catchFirst (by decide +kernel)) rfl
  exact (word_no_space (exA _) ho (tagS (u := 19) (by decide +kernel))).1 (by rw [h]; decide) (by decide +kernel) (by decide +kernel)
    (not_ws (c := 120) (by decide +kernel) rfl)

/-! ## Blocks with content, and JavaScript source texts -/

/-- The text `b` between two tags is a whole item of the content of a block (`Quiet` holds for it). -/
theorem addText {m : Nat} (ho : OpenTo (src s) m L) (hi : L.iter = .ref NT.Node)
    (h : (src s)[m]? = some 98 ∧ (src s)[m + 1]? = some 123) :
    ∀ t, m + 1 ≤ t → ∃ Γ j₀, At (src s) (exX (src s)) exD t L Γ j₀ (m + 1) (m + 1) := by
  obtain ⟨h1, h2⟩ := h
  intro t ht
  obtain ⟨Γ, j₀, hx⟩ := ho t
  have hL := lows (src s) (m + 2)
  have hs := (Array.getElem?_eq_some_iff.mp h2).1
  have hJ : J (src s) (exX (src s)) (Lows (src s) (m + 2)) (fun _ _ _ => True) [] L.iter m Γ (some (m + 1, Γ)) false := by
    rw [hi]
    exact .refS r16 (.choiceL (.refS r17 (.plus ((J.seq (h₁ := false) (h₂ := false) (.cls (by simp [clsStep, h1, inRanges]))
      (.starEnd (.clsNo (by simp [clsStep, h2, inRanges]) (hL.cls (by omega)) (by simp)))).flag (by simp)))))
  refine ⟨Γ, j₀, .item hx hJ.run fun fs p ex h => ?_⟩
  obtain ⟨h3, h4⟩ := hJ.all _ _ _ h
  exact ⟨by omega, .inl (by omega), h4⟩

/-- if.else-duplicate, with content before both tags: `{#if a}b{:else}b{:else}` -/
example : codeOf "{#if a}b{:else}b{:else}" = some "block_duplicate_clause" := by
  have h1 := addText (openExpr "{#if a}b{:else}b{:else}" 5 .ifTag (by decide +kernel)) rfl (by decide +kernel)
  have h2 : ∀ t, 15 ≤ t → ∃ Γ j₀, At (src "{#if a}b{:else}b{:else}") (exX (src "{#if a}b{:else}b{:else}")) exD t .ifElse Γ j₀ 15 15 := by
    intro t ht
    obtain ⟨Γ, j₀, hx⟩ := h1 t (by omega)
    have hL := lows (src "{#if a}b{:else}b{:else}") 15
    have hJ : J (src "{#if a}b{:else}b{:else}") (exX (src "{#if a}b{:else}b{:else}")) (Lows (src "{#if a}b{:else}b{:else}") 15)
        (fun _ _ _ => True) [] (tagExpr kElse [.ref NT.OptionalWhiteSpace] (.lit [125] false)) 8 Γ (some (15, Γ)) false :=
      (J.seq (h₂ := false) (jlit1 (by decide +kernel)) (.seq (h₁ := false) (h₂ := false) (jws (j := 9) (runOf (by decide +kernel)) (hL.cls (by decide)) (by simp))
        (.seq (h₁ := false) (h₂ := false) (jlit (by decide +kernel)) (.seq (h₁ := false) (h₂ := false)
          (jws (j := 14) (runOf (by decide +kernel)) (hL.cls (by decide)) (by simp)) (jlit1 (by decide +kernel)))))).flag (by simp)
    exact ⟨Γ, _, .clause hx .ifElse hJ.run fun fs p ex h => hJ.all _ _ _ h⟩
  obtain ⟨Γ, j₀, hx⟩ := h2 16 (by decide)
  have hL := lows (src "{#if a}b{:else}b{:else}") 17
  have hJ : J (src "{#if a}b{:else}b{:else}") (exX (src "{#if a}b{:else}b{:else}")) (Lows (src "{#if a}b{:else}b{:else}") 17)
      (fun _ _ _ => True) [] (.ref NT.Node) 15 Γ (some (16, Γ)) false :=
    .refS r16 (.choiceL (.refS r17 (.plus ((J.seq (h₁ := false) (h₂ := false) (.cls (j := 16) (by decide +kernel))
      (.starEnd (.clsNo (by decide +kernel) (hL.cls (by decide)) (by simp)))).flag (by simp)))))
  have ho : OpenAt (src "{#if a}b{:else}b{:else}") (exX (src "{#if a}b{:else}b{:else}")) exD 16 .ifElse :=
    ⟨Γ, j₀, .item hx hJ.run fun fs p ex h => by
      obtain ⟨h3, h4⟩ := hJ.all _ _ _ h
      exact ⟨by omega, .inl (by have : (src "{#if a}b{:else}b{:else}").size = 23 := by decide +kernel
                                omega), h4⟩⟩
  obtain ⟨ws, ho, h, -⟩ := blockAt_of_open ho rfl
  exact if_else_duplicate (exA _) ho (h.mpr (.inl rfl)) (tagS (u := 17) (by decide +kernel)) (by decide +kernel) (by decide +kernel)

/-- The code of a JavaScript source text: the retry has the externals of the small language too. -/
def codeOfJs (s : String) : Option String :=
  (syntaxErrorCont (src s) (exX (src s)) (some (exX (src s))) exD).map (·.code)

theorem tsOpen {κ : Kind} {ws : List Clause} (h : BlockAt (src s) (exX (src s)) exD t κ ws) :
    TsOpen (src s) (some (exX (src s))) t κ := by
  rintro _ ⟨⟩; exact ⟨exA _, _, _, h⟩

/-- if.continuation-invalid, no `lang="ts"`: `{#if a}{:else a}` -/
example : codeOfJs "{#if a}{:else a}" = some "expected_token" := by
  obtain ⟨ws, ho, h, -⟩ := blockOf (openExpr "{#if a}{:else a}" 5 .ifTag (by decide +kernel)) rfl
  exact if_invalid_code (exA _) ho (tsOpen ho) (tagS (u := 8) (by decide +kernel))
    (.inr ⟨by rw [h]; decide, by decide +kernel, .other (v := 14) (runOf (by decide +kernel)) (by decide +kernel) (by decide +kernel)⟩)

/-- each.continuation-invalid, no `lang="ts"`: `{#each a}{:else if a}` -/
example : codeOfJs "{#each a}{:else if a}" = some "expected_token" := by
  obtain ⟨ws, ho, h, -⟩ := blockOf (openEach "{#each a}{:else if a}" (by decide +kernel)) rfl
  exact each_invalid_code (exA _) ho (tsOpen ho) (tagS (u := 10) (by decide +kernel))
    (.inr ⟨by rw [h]; decide, by decide +kernel, 16, runOf (by decide +kernel), by decide +kernel⟩)

/-- await.continuation-invalid, no `lang="ts"`: `{#await a}{:else}` -/
example : codeOfJs "{#await a}{:else}" = some "expected_token" := by
  obtain ⟨ws, ho, -⟩ := blockOf (openExpr "{#await a}{:else}" 8 .await (by decide +kernel)) rfl
  exact await_invalid_code (exA _) ho (tsOpen ho) (tagS (u := 11) (by decide +kernel)) (by decide +kernel) (by decide +kernel)

end SvelteSyntax.Pkg09ControlFlow02.Examples
