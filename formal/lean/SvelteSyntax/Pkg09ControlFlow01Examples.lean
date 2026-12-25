/-
  Annex D.4 (SvelteSyntax), work package 09-control-flow-01: the hypotheses of the theorems of
  `Pkg09ControlFlow01Theorems` and `Pkg09ControlFlow01Invalid` hold for concrete source texts
  (sec-blocks-syntax-errors), and the theorems give the codes of these texts.

  The external nonterminals are those of a small language: `a` is the only expression and pattern (a pattern only where
  no letter follows),
  `()` the only parameter list, and there is no script, no style sheet and no declaration.
-/
import SvelteSyntax.Pkg09ControlFlow01Theorems
import SvelteSyntax.Pkg09ControlFlow01Invalid

namespace SvelteSyntax.Pkg09ControlFlow01.Examples

open SvelteCore SvelteSyntax SvelteSyntax.Generated SvelteSyntax.Errors SvelteSyntax.Full
  SvelteSyntax.RowsFail SvelteSyntax.Pkg00Front01

variable {S : Array Nat} {i j k u : Nat}

/-- The code points of a source text. -/
def src (s : String) : Array Nat := (s.toList.map Char.toNat).toArray

/-- One code point that satisfies `f`. -/
def oneOf (S : Array Nat) (f : Nat → Bool) (i : Nat) : Option Nat :=
  match S[i]? with
  | some c => if f c then some (i + 1) else none
  | none => none

/-- The external nonterminals of the small language (sec-external-nonterminals). -/
def exX (S : Array Nat) : Ext
  | .unicodeIDStart, i => oneOf S isAsciiLetter i
  | .unicodeIDContinue, i => oneOf S (fun c => isAsciiLetter c || (48 ≤ c && c ≤ 57) || c == 95) i
  | .expression, i | .eachBlockExpression, i => oneOf S (· == 97) i
  | .pattern, i => if S[i + 1]?.any isAsciiLetter then none else oneOf S (· == 97) i
  | .snippetParameters, i => if S[i]? = some 40 ∧ S[i + 1]? = some 41 then some (i + 2) else none
  | _, _ => none

def exD : DeclOracle := fun _ => none

theorem oneOf_some {f : Nat → Bool} (h : oneOf S f i = some j) : j = i + 1 ∧ ∃ c, S[i]? = some c ∧ f c = true := by
  unfold oneOf at h
  split at h
  · rename_i c hc
    split at h
    · rename_i hf; cases h; exact ⟨rfl, c, hc, hf⟩
    · cases h
  · cases h

/-- `Answers` holds for the small language. -/
theorem exA (S : Array Nat) : Answers S (exX S) := by
  have one : ∀ {f : Nat → Bool} {i j}, oneOf S f i = some j → i < j ∧ j ≤ S.size := by
    intro f i j h
    obtain ⟨rfl, c, hc, -⟩ := oneOf_some h
    exact ⟨by omega, (Array.getElem?_eq_some_iff.mp hc).1⟩
  refine ⟨fun x i j h => ?_, fun i j h => by cases h⟩
  have key : i < j ∧ j ≤ S.size := by
    unfold exX at h
    split at h
    · exact one h
    · exact one h
    · exact one h
    · exact one h
    · split at h
      · cases h
      · exact one h
    · split at h
      · rename_i hh
        cases h
        exact ⟨by omega, (Array.getElem?_eq_some_iff.mp hh.2).1⟩
      · cases h
    · cases h
  exact ⟨by omega, key.2, by omega⟩

/-- `Unicode` holds for the small language, whose identifiers are ASCII. -/
theorem exU (S : Array Nat) : Unicode S (exX S) := by
  have lt : ∀ c, isAsciiLetter c = true → c < 0x110000 := by
    intro c h; simp only [isAsciiLetter, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at h; omega
  refine ⟨?_, ?_, ?_⟩
  · rintro q e (h | h)
    · obtain ⟨rfl, c, hc, hf⟩ := oneOf_some h
      exact ⟨rfl, c, hc, lt c hf⟩
    · obtain ⟨rfl, c, hc, hf⟩ := oneOf_some h
      refine ⟨rfl, c, hc, ?_⟩
      simp only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hf
      rcases hf with (hf | hf) | hf
      · exact lt c hf
      · omega
      · omega
  · intro q c hc _
    simp [exX, oneOf, hc]
  · intro q c hc _
    have : exX S .unicodeIDContinue q = if (isAsciiLetter c || (48 ≤ c && c ≤ 57) || c == 95) = true then some (q + 1) else none := by
      simp only [exX, oneOf, hc]
    rw [this]
    split <;> rename_i h <;> simp only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq, or_assoc] at h
    · simpa using h
    · simpa using h

/-- The end of a run of white space, computed. -/
theorem runOf (h : skipWsFrom S S.size i = j) : WsRun S i j := by
  obtain ⟨k, hk⟩ := exists_run (S := S) i
  rw [← h, skipWs_eq hk]; exact hk

theorem tagOf {t m : Nat} (h1 : S[t]? = some 123) (h2 : skipWsFrom S S.size (t + 1) = u) (h3 : S[u]? = some m) :
    Tag S t u m := ⟨h1, runOf h2, h3⟩

/-! ## The open constructs -/

/-- The component root is open at the beginning (sec-blocks-syntax-errors). -/
theorem openRoot (S : Array Nat) : OpenAt S (exX S) exD 0 .root := ⟨[], 0, .root⟩

/-- The failures before `m`, with no declaration. -/
def Lows (S : Array Nat) (m : Nat) : FailProp := fun _ p ex => p < m ∧ DeclOk S (exX S) exD ex

theorem lows (S : Array Nat) (m : Nat) : Low S (exX S) exD m (Lows S m) := ⟨fun _ _ _ h1 h2 => ⟨h1, h2⟩⟩

/-- `{#if a}`, `{#await a}` and `{#key a}` are read whole (`Before`), and open their blocks. -/
theorem opened {t : Nat} {L : Level} {kw : List Nat} {i₁ i₂ m : Nat}
    (hb : BlockTag (tagExpr kw (exprPart .expression) (.lit [125] false)) L) (ht : Tag S 0 u 35)
    (hl : litAt S false kw u = true) (h1 : u + kw.length < i₁) (h2 : WsRun S (u + kw.length) i₁)
    (h3 : exX S .expression i₁ = some i₂) (h4 : WsRun S i₂ m) (h5 : S[m]? = some 125) :
    ∃ Γ, At S (exX S) exD t L Γ (m + 1) (m + 1) (m + 1) := by
  have hL := lows S (m + 1)
  have e1 := ht.space.1
  have e2 := h4.1
  have e3 := ((exA S).sound .expression _ _ h3).1
  have hJ : J S (exX S) (Lows S (m + 1)) (fun _ _ _ => True) [] (tagExpr kw (exprPart .expression)
      (.lit [125] false)) 0 [] (some (m + 1, [])) false :=
    (J.seq (h₂ := false) (jlit1 ht.brace) (.seq (h₁ := false) (h₂ := false) (jws ht.space (hL.cls (by omega)) (by simp))
      (.seq (h₁ := false) (h₂ := false) (jlit hl) (.seq (h₁ := false) (h₂ := false) (jreq h2 h1 (hL.cls (by omega)) (by simp))
        (.seq (h₁ := false) (h₂ := false) (.ext h3) (.seq (h₁ := false) (h₂ := false) (jws h4 (hL.cls (by omega)) (by simp))
          (jlit1 h5))))))).flag (by simp)
  refine ⟨[], .block (e := tagExpr kw (exprPart .expression) (.lit [125] false)) .root ?_ hb hJ.run fun fs p ex h => hJ.all _ _ _ h⟩
  exact .ref r7 (.seqFail (lit_norun (litAt_head (by rw [ht.brace]; simp))))

/-- Match, computed (sec-grammar-notation-semantics). -/
theorem matchOf {e : Expr} {Γ : Env} {r : Option (Nat × Env)}
    (h : ((interp grammar S (exX S) 60 e i Γ).map fun r => r.map fun p => (p.1, p.2.1)) = some r) :
    Match grammar S (exX S) e i Γ r := by
  cases hi : interp grammar S (exX S) 60 e i Γ with
  | none => rw [hi] at h; cases h
  | some r' =>
    rw [hi] at h
    cases r' with
    | none => cases h; exact interp_sound_match hi
    | some p => obtain ⟨a, b, c⟩ := p; cases h; exact interp_sound_match hi

/-- The start tag of an element without attributes, up to `>` (sec-elements-syntax). -/
theorem emptyTag {n t : Nat} {Γ : Env} (hgt : S[n]? = some 62) (ht : n < t) :
    Match grammar S (exX S) (.ref NT.StartTag) n Γ (some (n, Γ)) ∧ Quiet S (exX S) exD t (.ref NT.StartTag) n Γ := by
  have hL := lows S (n + 1)
  have hw : WsRun S n n := ⟨Nat.le_refl _, fun _ h1 h2 => by omega, not_ws hgt rfl⟩
  have hs := (Array.getElem?_eq_some_iff.mp hgt).1
  have hJ : J S (exX S) (Lows S (n + 1)) (fun _ _ _ => True) [] (.ref 55) n Γ (some (n, Γ)) false :=
    .refS r55 ((J.seq (h₁ := false) (h₂ := false) (.starEnd ((J.seq (h₁ := false) (h₂ := false) (jws hw (hL.cls (by omega)) (by simp))
      (item_low hL (by omega) (.inr hgt))).flag (by simp))) (jws hw (hL.cls (by omega)) (by simp))).flag (by simp))
  refine ⟨hJ.run, fun fs p ex h => ?_⟩
  obtain ⟨h1, h2⟩ := hJ.all _ _ _ h
  exact ⟨by omega, .inl (by omega), h2⟩

/-! ## The codes of concrete source texts -/

def codeOf (s : String) : Option String := (syntaxErrorBlk (src s) (exX (src s)) none exD).map (·.code)

/-- block.unknown-type: `{# if a}` -/
example : codeOf "{# if a}" = some "expected_block_type" :=
  unknown_type_space (t := 0) (u := 1) (exA _) (openRoot _).kind (tagOf (by decide) (by decide) (by decide))
    ⟨32, by decide, (inRanges_iff 32).mp (by decide)⟩

/-- block.unknown-type: `{#a}` -/
example : codeOf "{#a}" = some "expected_block_type" :=
  unknown_type (t := 0) (u := 1) (exA _) (openRoot _).kind (tagOf (by decide) (by decide) (by decide)) (by decide +kernel)

/-- block.continuation-placement: `{:else}` -/
example : codeOf "{:else}" = some "block_invalid_continuation_placement" :=
  continuation_placement (t := 0) (u := 1) (exA _) (openRoot _).kind (tagOf (by decide) (by decide) (by decide)) (by decide)

/-- block.close-unexpected: `{/if}` -/
example : codeOf "{/if}" = some "block_unexpected_close" :=
  close_unexpected (t := 0) (u := 1) (exA _) (openRoot _).kind (tagOf (by decide) (by decide) (by decide)) (by decide)
    (by decide) (.inl rfl)

/-- After the opening tag of `src s`, whose expression is at `i₁`, the level `L` is open. -/
theorem openedAt {s : String} {L : Level} {kw : List Nat} (i₁ : Nat) {t : Nat}
    (hb : BlockTag (tagExpr kw (exprPart .expression) (.lit [125] false)) L)
    (h : (src s)[0]? = some 123 ∧ skipWsFrom (src s) (src s).size 1 = 1 ∧ (src s)[1]? = some 35 ∧ litAt (src s) false kw 1 = true ∧
      1 + kw.length < i₁ ∧ skipWsFrom (src s) (src s).size (1 + kw.length) = i₁ ∧ exX (src s) .expression i₁ = some (i₁ + 1) ∧
      skipWsFrom (src s) (src s).size (i₁ + 1) = i₁ + 1 ∧ (src s)[i₁ + 1]? = some 125 ∧ t = i₁ + 2) :
    OpenAt (src s) (exX (src s)) exD t L := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, rfl⟩ := h
  obtain ⟨Γ, hx⟩ := opened (t := i₁ + 2) hb (tagOf h1 h2 h3) h4 h5 (runOf h6) h7 (runOf h8) h9
  exact ⟨Γ, _, hx⟩

theorem tagS {s : String} {t u m : Nat} (h : (src s)[t]? = some 123 ∧ skipWsFrom (src s) (src s).size (t + 1) = u ∧
    (src s)[u]? = some m) : Tag (src s) t u m := tagOf h.1 h.2.1 h.2.2

/-- key.no-continuation: `{#key a}{:else}` -/
example : codeOf "{#key a}{:else}" = some "block_invalid_continuation_placement" :=
  key_no_continuation (t := 8) (u := 9) (exA _) (openedAt 6 .key (by decide +kernel)).kind (tagS (by decide +kernel))

/-- block.close-mismatch: `{#key a}{/if}`, rejected at `i` with `expected_token`. -/
example : codeOf "{#key a}{/if}" = some "expected_token" :=
  (close_mismatch (t := 8) (u := 9) (exA _) (openedAt 6 .key (by decide +kernel)).kind rfl (tagS (by decide +kernel))
    (by decide +kernel) (by decide +kernel) (.name (by decide +kernel))).code_ts

/-- block.close-mismatch: `{#key a}{/key a}` -/
example : codeOf "{#key a}{/key a}" = some "expected_token" :=
  (close_mismatch (t := 8) (u := 9) (exA _) (openedAt 6 .key (by decide +kernel)).kind rfl (tagS (by decide +kernel))
    (by decide +kernel) (by decide +kernel) (.rest (v := 14) (by decide +kernel) (runOf (by decide +kernel)) (by decide +kernel))).code_ts

/-- block.unclosed: `{#key a}` -/
example : codeOf "{#key a}" = some "block_unclosed" :=
  unclosed_block (exA _) (openedAt (s := "{#key a}") (t := (src "{#key a}").size) 6 .key (by decide +kernel)).kind rfl

/-- `<b>` opens a regular element (sec-elements-syntax). -/
theorem openB : OpenAt (src "<b>") (exX (src "<b>")) exD (src "<b>").size .plain := by
  have h := emptyTag (S := src "<b>") (n := 2) (t := (src "<b>").size) (Γ := [(0, slice (src "<b>") 1 2)]) (by decide) (by decide)
  exact ⟨_, _, .element (j := 0) (n := 2) (a := 2) .root (matchOf (by decide +kernel)) (by decide) (by decide +kernel)
    (.plain (matchOf (by decide +kernel))) (matchOf (by decide +kernel)) h.1 h.2 (by decide)⟩

/-- block.unclosed: `<b>` -/
example : codeOf "<b>" = some "element_unclosed" := unclosed_regular (exA _) openB.kind

/-- block.expression: `{#if }` -/
example : codeOf "{#if }" = some "js_parse_error" :=
  (expression_unreadable (t := 0) (u := 1) (exA _) (openRoot _).kind (tagS (by decide +kernel)) .ifTag (by decide +kernel)
    (.expr (q := 5) (by decide) (runOf (by decide +kernel)) (by decide +kernel))).code_ts

/-- block.expression: `{#if a a}` -/
example : codeOf "{#if a a}" = some "expected_token" :=
  (expression_extra (t := 0) (u := 1) (pm := 7) (exA _) (openRoot _).kind (tagS (by decide +kernel)) (.inl rfl) (by decide +kernel)
    ⟨5, 6, by decide, runOf (by decide +kernel), by decide +kernel, runOf (by decide +kernel)⟩ (by decide +kernel)).code_ts

/-- block.expression: `{#if a}{:else if }` -/
example : codeOf "{#if a}{:else if }" = some "js_parse_error" :=
  (elseif_expression (t := 7) (u := 8) (w := 14) (exA _) (openedAt 5 .ifTag (by decide +kernel)) (tagS (by decide +kernel))
    (by decide +kernel) (runOf (by decide +kernel)) (by decide) (by decide +kernel) (.inl ⟨32, by decide +kernel, (inRanges_iff 32).mp (by decide)⟩)
    (.inl (.expr (q := 17) (by decide) (runOf (by decide +kernel)) (by decide +kernel)))).code_ts

/-- The expression of an each or await block of a source text is read. -/
theorem readS {s : String} {y : External} {p i₁ i₂ i : Nat} (h : p < i₁ ∧ skipWsFrom (src s) (src s).size p = i₁ ∧
    exX (src s) y i₁ = some i₂ ∧ skipWsFrom (src s) (src s).size i₂ = i) : ExprRead (src s) (exX (src s)) y p i :=
  ⟨i₁, i₂, h.1, runOf h.2.1, h.2.2.1, runOf h.2.2.2⟩

/-- each.index-identifier: `{#each a as a, if}` -/
example : codeOf "{#each a as a, if}" = some "unexpected_reserved_word" := by
  have hr : ReservedAt (src "{#each a as a, if}") (exX (src "{#each a as a, if}")) 15 [] := ⟨(17, []), matchOf (by decide +kernel)⟩
  rcases each_index_identifier (S := src "{#each a as a, if}") (t := 0) (u := 1) (XTs := none) (D := exD) (exA _) (openRoot _).kind (tagS (by decide +kernel)) (by decide +kernel)
    (readS (i₁ := 7) (i₂ := 8) (i := 9) (by decide +kernel)) (.read (i₁ := 12) (e := 13) (by decide +kernel) (by decide) (runOf (by decide +kernel)) (by decide +kernel))
    (v := 13) (runOf (by decide +kernel)) (by decide +kernel) (q := 15) (runOf (by decide +kernel)) (matchOf (by decide +kernel)) with h | h
  · exact h.2
  · exact absurd hr h.1

/-- each.index-identifier: `{#each a, 1}` -/
example : codeOf "{#each a, 1}" = some "expected_identifier" := by
  have hr : Match grammar (src "{#each a, 1}") (exX (src "{#each a, 1}"))
      (.seq (.ref NT.IdentifierReservedWord) (.not (.ref NT.IdentifierPart))) 10 [] none := matchOf (by decide +kernel)
  rcases each_index_identifier (S := src "{#each a, 1}") (t := 0) (u := 1) (XTs := none) (D := exD) (exA _) (openRoot _).kind (tagS (by decide +kernel)) (by decide +kernel)
    (readS (i₁ := 7) (i₂ := 8) (i := 8) (by decide +kernel)) (.absent (by decide +kernel))
    (v := 8) (runOf (by decide +kernel)) (by decide +kernel) (q := 10) (runOf (by decide +kernel)) (matchOf (by decide +kernel)) with h | h
  · obtain ⟨⟨p, hp⟩, -⟩ := h; cases hr.det hp
  · exact h.2

/-- `PatternStart` holds for the small language at `{#each a as if}` and `{#await a then 1}`: `@Pattern` matches only `a`. -/
theorem exP {s : String} (h : (List.range (src s).size).all (fun i => (src s)[i]? != some 97 || (src s)[i + 1]?.any isAsciiLetter ||
      (((interp grammar (src s) (exX (src s)) 60 (.seq (.ref NT.IdentifierReservedWord) (.not (.ref NT.IdentifierPart))) i []).map
          fun r => r.map fun p => (p.1, p.2.1)) == some none &&
        ((interp grammar (src s) (exX (src s)) 60 (.ref NT.IdentifierStart) i []).map fun r => r.map fun p => (p.1, p.2.1)) ==
          some (some (i + 1, [])))) = true) :
    PatternStart (src s) (exX (src s)) := by
  intro i j hx
  have hx' : (if (src s)[i + 1]?.any isAsciiLetter then none else oneOf (src s) (· == 97) i) = some j := hx
  split at hx'
  · cases hx'
  rename_i hl
  obtain ⟨-, c, hc, hf⟩ := oneOf_some hx'
  simp only [beq_iff_eq] at hf
  subst hf
  have h := List.all_eq_true.mp h i (List.mem_range.mpr (Array.getElem?_eq_some_iff.mp hc).1)
  rw [hc] at h
  simp only [bne_self_eq_false, Bool.false_or, Bool.not_eq_true _ ▸ hl, Bool.and_eq_true, beq_iff_eq] at h
  obtain ⟨h1, h2⟩ := h
  refine ⟨fun ⟨p, hp⟩ => ?_, fun hn => ?_⟩
  · cases (matchOf h1).det hp
  · cases (matchOf h2).det hn

/-- block.expression, a second `,` in the opening tag of an each block: `{#each a, a, a}` -/
example : codeOf "{#each a, a, a}" = some "expected_token" :=
  (each_opening (t := 0) (u := 1) (exA _) (openRoot _).kind (tagS (by decide +kernel)) (by decide +kernel)
    (readS (i := 8) (i₁ := 7) (i₂ := 8) (by decide +kernel))
    (.rest (v := 11) (.absent (by decide +kernel)) (.read (runOf (j := 8) (by decide +kernel)) (by decide +kernel) (runOf (j := 10) (by decide +kernel))
      (matchOf (r := some (11, [])) (by decide +kernel))) (runOf (by decide +kernel)) (by decide) (by decide +kernel) (by decide +kernel))).code_ts

/-- each.pattern: `{#each a as if}` -/
example : codeOf "{#each a as if}" = some "unexpected_reserved_word" :=
  (each_pattern_start (t := 0) (u := 1) (exA _) (exU _) (exP (by decide +kernel)) (openRoot _).kind (tagS (by decide +kernel)) (by decide +kernel)
    (readS (i₁ := 7) (i₂ := 8) (i := 9) (by decide +kernel)) (by decide +kernel) (q := 12) (by decide) (runOf (by decide +kernel))).1
    ⟨(14, []), matchOf (by decide +kernel)⟩

/-- await.pattern: `{#await a then 1}` -/
example : codeOf "{#await a then 1}" = some "expected_pattern" :=
  (await_pattern_start (t := 0) (exA _) (exU _) (exP (by decide +kernel)) (.opening (u := 1) (i := 10) (openRoot _).kind (tagS (by decide +kernel)) (by decide +kernel)
    (readS (i₁ := 8) (i₂ := 9) (by decide +kernel)) (.inl rfl) (by decide +kernel)) (q := 15) (by decide) (runOf (by decide +kernel))).2
    (matchOf (by decide +kernel)) (by decide +kernel) (by decide +kernel) (fun _ _ => by decide +kernel)

/-- await.pattern: `{#await a}{:then if}` -/
example : codeOf "{#await a}{:then if}" = some "unexpected_reserved_word" :=
  (await_pattern_start (t := 10) (exA _) (exU _) (exP (by decide +kernel)) (.thenTag (u := 11) (openedAt 8 .await (by decide +kernel)) (.inl rfl)
    (tagS (by decide +kernel)) (by decide +kernel)) (q := 17) (by decide) (runOf (by decide +kernel))).1
    ⟨(19, []), matchOf (by decide +kernel)⟩ (fun _ _ => by decide +kernel)

/-! ### The end of the source text inside a block tag (block.eof-in-tag) -/

/-- `{#` -/
example : ∃ pm, Rejected (src "{#") (exX (src "{#")) none exD "expected_block_type" pm :=
  eof_in_tag (t := 0) (exA _) (exU _) (.hash (u := 1) (openRoot _).kind (tagS (by decide +kernel)) (by decide +kernel))

/-- `{#each` -/
example : ∃ pm, Rejected (src "{#each") (exX (src "{#each")) none exD "expected_whitespace" pm :=
  eof_in_tag (t := 0) (exA _) (exU _) (.keyword (u := 1) (kw := kEach) (openRoot _).kind (tagS (by decide +kernel)) (by decide) (by decide +kernel) (by decide +kernel))

/-- `{#if a` -/
example : ∃ pm, Rejected (src "{#if a") (exX (src "{#if a")) none exD "expected_token" pm :=
  eof_in_tag (t := 0) (exA _) (exU _) (.expression (u := 1) (openRoot _).kind (tagS (by decide +kernel)) (.inl rfl) (by decide +kernel)
    (readS (i₁ := 5) (i₂ := 6) (by decide +kernel)))

/-- `{#await a then a` -/
example : ∃ pm, Rejected (src "{#await a then a") (exX (src "{#await a then a")) none exD "expected_token" pm :=
  eof_in_tag (t := 0) (exA _) (exU _) (.await (u := 1) (i := 10) (openRoot _).kind (tagS (by decide +kernel)) (by decide +kernel)
    (readS (i₁ := 8) (i₂ := 9) (by decide +kernel)) (.rest (.inl rfl) (by decide +kernel) (i₁ := 15) (by decide) (runOf (by decide +kernel)) (by decide +kernel)
      (i₂ := 16) (by decide +kernel) (runOf (by decide +kernel)) (by decide +kernel) (by decide +kernel)))

/-- `{#each a` -/
example : ∃ pm, Rejected (src "{#each a") (exX (src "{#each a")) none exD "expected_token" pm :=
  eof_in_tag (t := 0) (exA _) (exU _) (.each (u := 1) (i := 8) (openRoot _).kind (tagS (by decide +kernel)) (by decide +kernel)
    (readS (i₁ := 7) (i₂ := 8) (by decide +kernel)) (.extra (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)))

/-- `{#snippet a` -/
example : ∃ pm, Rejected (src "{#snippet a") (exX (src "{#snippet a")) none exD "expected_token" pm :=
  eof_in_tag (t := 0) (exA _) (exU _) (.snippet (u := 1) (i₁ := 10) (q := 11) (v := 11) (openRoot _).kind (tagS (by decide +kernel)) (by decide +kernel)
    (by decide) (runOf (by decide +kernel)) (matchOf (by decide +kernel)) (by decide) (runOf (by decide +kernel))
    (.inl ⟨by decide +kernel, 11, .plain (.inl (by decide +kernel)) (runOf (i := 11) (j := 11) (by decide +kernel)).2.2, .inl (by decide +kernel)⟩))

/-- `{#if a}{:el` -/
example : ∃ pm, Rejected (src "{#if a}{:el") (exX (src "{#if a}{:el")) none exD "expected_token" pm :=
  eof_in_tag (t := 7) (exA _) (exU _) (.clause (u := 8) (openedAt 5 .ifTag (by decide +kernel)) (tagS (by decide +kernel)) (kw := kElse) (by simp [clauseKws])
    (by decide +kernel) (by decide +kernel))

/-- `{#if a}{:else` -/
example : ∃ pm, Rejected (src "{#if a}{:else") (exX (src "{#if a}{:else")) none exD "expected_token" pm :=
  eof_in_tag (t := 7) (exA _) (exU _) (.elseEnd (u := 8) (openedAt 5 .ifTag (by decide +kernel)) (.inl rfl) (tagS (by decide +kernel)) (by decide +kernel)
    (runOf (by decide +kernel)))

/-- `{#if a}{:else i` -/
example : ∃ pm, Rejected (src "{#if a}{:else i") (exX (src "{#if a}{:else i")) none exD "expected_token" pm :=
  eof_in_tag (t := 7) (exA _) (exU _) (.elseI (u := 8) (w := 14) (openedAt 5 .ifTag (by decide +kernel)) (tagS (by decide +kernel)) (by decide +kernel)
    (runOf (by decide +kernel)) (by decide) (by decide +kernel) (by decide +kernel))

/-- `{#if a}{:else if` -/
example : ∃ pm, Rejected (src "{#if a}{:else if") (exX (src "{#if a}{:else if")) none exD "expected_whitespace" pm :=
  eof_in_tag (t := 7) (exA _) (exU _) (.elseIf (u := 8) (w := 14) (openedAt 5 .ifTag (by decide +kernel)) (tagS (by decide +kernel)) (by decide +kernel)
    (runOf (by decide +kernel)) (by decide) (by decide +kernel) (by decide +kernel))

/-- `{#if a}{:else if a` -/
example : ∃ pm, Rejected (src "{#if a}{:else if a") (exX (src "{#if a}{:else if a")) none exD "expected_token" pm :=
  eof_in_tag (t := 7) (exA _) (exU _) (.elseIfExpr (u := 8) (w := 14) (openedAt 5 .ifTag (by decide +kernel)) (tagS (by decide +kernel)) (by decide +kernel)
    (runOf (by decide +kernel)) (by decide) (by decide +kernel) (readS (i₁ := 17) (i₂ := 18) (by decide +kernel)))

/-- `{#await a}{:then a` and `{#await a}{:catch` -/
example : ∃ pm, Rejected (src "{#await a}{:then a") (exX (src "{#await a}{:then a")) none exD "expected_token" pm :=
  eof_in_tag (t := 10) (exA _) (exU _) (.thenTag (u := 11) (openedAt 8 .await (by decide +kernel)) (.inl rfl) (tagS (by decide +kernel)) (by decide +kernel)
    (.extra (i₁ := 17) (q := 18) (by decide) (runOf (by decide +kernel)) (by decide +kernel) (runOf (by decide +kernel)) (by decide +kernel)))
example : ∃ pm, Rejected (src "{#await a}{:catch") (exX (src "{#await a}{:catch")) none exD "expected_whitespace" pm :=
  eof_in_tag (t := 10) (exA _) (exU _) (.catchTag (u := 11) (openedAt 8 .await (by decide +kernel)) (.inl rfl) (tagS (by decide +kernel)) (by decide +kernel)
    (.value (by decide +kernel) (.ws not_ws_end)))

/-- `{#key a}{/` -/
example : ∃ pm, Rejected (src "{#key a}{/") (exX (src "{#key a}{/")) none exD "expected_token" pm :=
  eof_in_tag (t := 8) (exA _) (exU _) (.close (u := 9) (openedAt 6 .key (by decide +kernel)).kind rfl (tagS (by decide +kernel))
    (.name (nm := (closerOf .keyBlock).2) (by decide +kernel)))

/-- `{#each a as {a` -/
example : ∃ pm, Rejected (src "{#each a as {a") (exX (src "{#each a as {a")) none exD "unexpected_eof" pm :=
  eof_in_tag (t := 0) (exA _) (exU _) (.contextPattern (u := 1) (i := 9) (q := 12) (o := .unclosed) (openRoot _).kind (tagS (by decide +kernel)) (by decide +kernel)
    (readS (i₁ := 7) (i₂ := 8) (by decide +kernel)) (by decide +kernel) (by decide) (runOf (by decide +kernel)) (by decide +kernel)
    ⟨123, by decide +kernel, .inl rfl, .other (c := 97) (by decide +kernel) (by decide) (.unclosed (by decide +kernel) rfl)⟩ (.inl rfl))

/-- `{#each a as {"` -/
example : ∃ pm, Rejected (src "{#each a as {\"") (exX (src "{#each a as {\"")) none exD "unterminated_string_constant" pm :=
  eof_in_tag (t := 0) (exA _) (exU _) (.contextPattern (u := 1) (i := 9) (q := 12) (o := .inLiteral) (openRoot _).kind (tagS (by decide +kernel)) (by decide +kernel)
    (readS (i₁ := 7) (i₂ := 8) (by decide +kernel)) (by decide +kernel) (by decide) (runOf (by decide +kernel)) (by decide +kernel)
    ⟨123, by decide +kernel, .inl rfl, .quote (q := 34) rfl (by decide +kernel) (.inl rfl) (.inLiteral (by decide +kernel) rfl)⟩ (.inr rfl))

/-- `{#snippet a<a`, with [TS] (there is no other answer of the externals, as for `lang="ts"`) -/
example : ∃ pm, Rejected (src "{#snippet a<a") (exX (src "{#snippet a<a")) none exD "unexpected_eof" pm :=
  eof_in_tag (t := 0) (exA _) (exU _) (.typeParams (u := 1) (i₁ := 10) (q := 11) (v := 11) (o := .unclosed) (openRoot _).kind (tagS (by decide +kernel)) (by decide +kernel)
    (by decide) (runOf (by decide +kernel)) (matchOf (by decide +kernel)) (by decide) (runOf (by decide +kernel)) rfl (by decide +kernel)
    (by decide +kernel) (.otherAngle (c := 97) (by decide +kernel) (by decide) (by decide) (.unclosed (by decide +kernel) rfl)) (.inl rfl))

/-- `{#await a then [` -/
example : ∃ pm, Rejected (src "{#await a then [") (exX (src "{#await a then [")) none exD "unexpected_eof" pm :=
  eof_in_tag (t := 0) (exA _) (exU _) (.valuePattern (q := 15) (o := .unclosed) (.opening (u := 1) (i := 10) (openRoot _).kind (tagS (by decide +kernel)) (by decide +kernel)
    (readS (i₁ := 8) (i₂ := 9) (by decide +kernel)) (.inl rfl) (by decide +kernel)) (by decide) (runOf (by decide +kernel)) (by decide +kernel)
    ⟨91, by decide +kernel, .inr rfl, .unclosed (by decide +kernel) rfl⟩ (.inl rfl))

/-! ### block.invalid-placement -/

/-- `t` is the place of `{#`. -/
theorem hashS {s : String} {t : Nat} (h : (src s)[t]? = some 123 ∧ (src s)[t + 1]? = some 35 ∧ exX (src s) .expression (t + 1) = none) :
    Hash (src s) (exX (src s)) t := ⟨h.1, h.2.1, h.2.2⟩

/-- An attribute of a source text whose value is open, for a name without white space around `=`. -/
theorem attrS {s : String} {Γ : Env} {p e t : Nat} (h : p < e ∧ (∀ k : Fin e, p ≤ k.val → ∃ c : Fin 128, (src s)[k.val]? = some c.val ∧ inRanges c.val nameRs = false) ∧
      (src s)[p]? ≠ some 123 ∧ (src s)[e]? = some 61 ∧ skipWsFrom (src s) (src s).size (e + 1) = e + 1)
    (hv : ValueAt (src s) (exX (src s)) Γ (e + 1) t) : AttrAt (src s) (exX (src s)) Γ p e e (e + 1) t := by
  obtain ⟨h1, h2, h3, h4, h5⟩ := h
  refine ⟨h1, fun k h6 h7 => ?_, h3, fun c hc => ?_, ⟨Nat.le_refl _, fun _ h1 h2 => by omega, not_ws h4 rfl⟩, h4, runOf h5, hv⟩
  · obtain ⟨c, hc⟩ := h2 ⟨k, h7⟩ h6
    exact ⟨_, hc⟩
  · rw [h4] at hc; cases hc; rfl

/-- `<b a="{#if a}">`: a quoted value -/
example : codeOf "<b a=\"{#if a}\">" = some "block_invalid_placement" :=
  invalid_placement (t := 6) (j := 0) (exA _) (exU _) (hashS (by decide +kernel)) .root (matchOf (by decide +kernel))
    (.value (n := 2) (by decide +kernel) (by decide +kernel) (matchOf (by decide +kernel)) (matchOf (by decide +kernel))
      ⟨2, 3, 4, 4, 5, .refl _, runOf (by decide +kernel), attrS (by decide +kernel) (.quoted (.inl rfl) (by decide +kernel) (.refl _))⟩)

/-- `<b use:a|a=a{#if a}>`: a directive with a modifier, and an unquoted value -/
example : codeOf "<b use:a|a=a{#if a}>" = some "block_invalid_placement" :=
  invalid_placement (t := 12) (j := 0) (exA _) (exU _) (hashS (by decide +kernel)) .root (matchOf (by decide +kernel))
    (.value (n := 2) (by decide +kernel) (by decide +kernel) (matchOf (by decide +kernel)) (matchOf (by decide +kernel))
      ⟨2, 3, 10, 10, 11, .refl _, runOf (by decide +kernel), attrS (by decide +kernel) (.unquoted (.step (matchOf (by decide +kernel)) (.refl _)))⟩)

/-- `<svelte:options a="{#if a}">` -/
example : codeOf "<svelte:options a=\"{#if a}\">" = some "block_invalid_placement" :=
  invalid_placement (t := 19) (j := 0) (exA _) (exU _) (hashS (by decide +kernel)) .root (matchOf (by decide +kernel))
    (.options (by decide +kernel) (matchOf (by decide +kernel)) (matchOf (by decide +kernel))
      ⟨15, 16, 17, 17, 18, .refl _, runOf (by decide +kernel), attrS (by decide +kernel) (.quoted (.inl rfl) (by decide +kernel) (.refl _))⟩)

/-- `<textarea>{#if a}`: the content of a `textarea` -/
example : codeOf "<textarea>{#if a}" = some "block_invalid_placement" := by
  have h := emptyTag (S := src "<textarea>{#if a}") (n := 9) (t := 10) (Γ := [(0, slice (src "<textarea>{#if a}") 1 9)]) (by decide +kernel) (by decide)
  exact invalid_placement (t := 10) (j := 0) (exA _) (exU _) (hashS (by decide +kernel)) .root (matchOf (by decide +kernel))
    (.textarea (n := 9) (a := 9) ⟨by decide +kernel, matchOf (by decide +kernel), h.1, h.2, by decide +kernel⟩
      ⟨by decide +kernel, _, matchOf (r := some (10, [])) (by decide +kernel)⟩ (matchOf (by decide +kernel)) (.refl _))

end SvelteSyntax.Pkg09ControlFlow01.Examples
