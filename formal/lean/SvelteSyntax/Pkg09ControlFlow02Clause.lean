/-
  Annex D.4 (SvelteSyntax), work package 09-control-flow-02: the continuation tags that an if, each or
  await block still allows and does not read (if.continuation-invalid, if.elseif-spelling,
  each.continuation-invalid, await.continuation-invalid): the failures of Match in the nonterminals of
  the clauses, for each way in which the tag can be wrong. The codes from the expression of
  `{:else if` and from the value of `{:then` and `{:catch` are those of package 01
  (`Pkg09ControlFlow01.elseif_tag`, `then_tag`, `catch_tag`), here for `syntaxErrorCont`.
-/
import SvelteSyntax.Pkg09ControlFlow02Code

namespace SvelteSyntax.Pkg09ControlFlow02

open SvelteCore SvelteSyntax SvelteSyntax.Generated SvelteSyntax.Errors SvelteSyntax.Full
  SvelteSyntax.Int SvelteSyntax.RowsFail SvelteSyntax.Pkg00Front01 SvelteSyntax.Pkg09ControlFlow01

variable {S : Array Nat} {X : Ext} {D : DeclOracle} {j₀ pm t u v : Nat} {c : String}
  {Γ : Env} {XTs : Option Ext} {L : Level}

/-! ## The codes of package 01 -/

/-- A value of `{:then` that is not read (await.pattern), as `Pkg09ControlFlow01.then_tag`. -/
theorem then_tag (hA : Answers S X) (hx : At S X D t L Γ j₀ t t) (hL : L = .awaitBoth ∨ L = .awaitThen)
    (hb : S[t]? = some 123) (hw : WsRun S (t + 1) u) (hl : litAt S false kThen u = true)
    (hv : ClauseBad S X XTs.isNone (u + 5) pm c) : Rejects S X XTs D c pm := by
  have hle := hv.le hA
  have hu := (litAt_cons.mp hl).1
  have hu1 := (litAt_cons.mp (litAt_cons.mp hl).2).1
  have hJ : ∀ s, Base pm s → J S X (Allowed S X D XTs.isNone pm c) (Gives S X XTs.isNone pm c) s (.ref 82) t Γ none true := by
    intro s hs
    have x := clause_ctx (S := S) (t := t) (k := 82) hs rfl rfl rfl
    exact .refN r82 (x.jtag hb hw hl (by omega) (x.jclauseValue hA rfl (inside_then hw hle) hv))
  rcases hL with rfl | rfl
  · refine code_of_root_blk hA (in_clause hA allowed_low hx rfl ⟨hb, hw, hu⟩ (by omega) fun s hs => .optNo ((J.choiceR (h₁ := true) (h₂ := false)
      (.seqNo (hJ s hs)) (.seqNo (keyword_no allowed_low r83 hb hw (by rw [hu1]; simp) (by omega)))).flag (by simp)))
  · exact code_of_root_blk hA (in_clause hA allowed_low hx rfl ⟨hb, hw, hu⟩ (by omega) fun s hs => .optNo (hJ s hs))

/-- A value of `{:catch` that is not read (await.pattern), as `Pkg09ControlFlow01.catch_tag`. -/
theorem catch_tag (hA : Answers S X) (hx : At S X D t L Γ j₀ t t) (hL : L = .awaitBoth ∨ L = .awaitCatch)
    (hb : S[t]? = some 123) (hw : WsRun S (t + 1) u) (hl : litAt S false kCatch u = true)
    (hv : ClauseBad S X XTs.isNone (u + 6) pm c) : Rejects S X XTs D c pm := by
  have hle := hv.le hA
  have hu := (litAt_cons.mp hl).1
  have hu1 := (litAt_cons.mp (litAt_cons.mp hl).2).1
  have hJ : ∀ s, Base pm s → J S X (Allowed S X D XTs.isNone pm c) (Gives S X XTs.isNone pm c) s (.ref 83) t Γ none true := by
    intro s hs
    have x := clause_ctx (S := S) (t := t) (k := 83) hs rfl rfl rfl
    exact .refN r83 (x.jtag hb hw hl (by omega) (x.jclauseValue hA rfl (inside_catch hw hle) hv))
  rcases hL with rfl | rfl
  · refine code_of_root_blk hA (in_clause hA allowed_low hx rfl ⟨hb, hw, hu⟩ (by omega) fun s hs => .optNo ((J.choiceR (h₁ := false) (h₂ := true)
      (.seqNo (keyword_no allowed_low r82 hb hw (by rw [hu1]; simp) (by omega))) (.seqNo (hJ s hs))).flag (by simp)))
  · exact code_of_root_blk hA (in_clause hA allowed_low hx rfl ⟨hb, hw, hu⟩ (by omega) fun s hs => .optNo (hJ s hs))

/-- The expression of `{:else if` is not read, or is not followed by `}` (block.expression), as
    `Pkg09ControlFlow01.elseif_tag`. -/
theorem elseif_tag (hA : Answers S X) (hx : At S X D t .ifMain Γ j₀ t t) {w i₁ : Nat}
    (hb : S[t]? = some 123) (hw : WsRun S (t + 1) u) (hl : litAt S false kElse u = true)
    (hw1 : WsRun S (u + 5) w) (hlt : u + 5 < w) (hl2 : litAt S false [105, 102] w = true)
    (hw2 : WsRun S (w + 2) i₁) (hn : w + 2 < i₁ ∨ S.size ≤ w + 2)
    (hv : ExprBad S X .expression (w + 2) pm c ∨ (w + 2 < i₁ ∧ c = "expected_token" ∧
      ∃ i₂, X .expression i₁ = some i₂ ∧ WsRun S i₂ pm ∧ S[pm]? ≠ some 125)) :
    Rejects S X XTs D c pm := by
  have hle : i₁ ≤ pm := by
    rcases hv with hv | ⟨h1, -, i₂, h2, h3, -⟩
    · cases hv with
      | ws h => rw [hw2.unique ⟨Nat.le_refl _, fun k h1 h2 => by omega, h⟩]; omega
      | expr h1 h2 _ => rw [hw2.unique h2]; omega
    · have := (hA.sound .expression _ _ h2).1; have := h3.1; omega
  have hle2 := hw2.1
  have hu := (litAt_cons.mp hl).1
  have hw0 := (litAt_cons.mp hl2).1
  refine code_of_root_blk hA (in_clause hA allowed_low hx rfl ⟨hb, hw, hu⟩ (by omega) fun s hs => .optNo (.refN r67
    ((J.choiceR (h₁ := true) (h₂ := false) ?_ ?_).flag (by simp))))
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

/-! ## The text of a continuation tag -/

theorem word_kw {w : String} (hw : (w.toList.map Char.toNat).all (· < 0x110000)) (hu : S[u]? = some 58) :
    hasAt S (u + 1) w = litAt S false (58 :: w.toList.map Char.toNat) u := by
  rw [hasAt_litAt w hw, Bool.eq_iff_iff, litAt_cons]
  simp [hu]

theorem else_kw (hu : S[u]? = some 58) : hasAt S (u + 1) "else" = litAt S false kElse u := word_kw (by decide) hu
theorem then_kw (hu : S[u]? = some 58) : hasAt S (u + 1) "then" = litAt S false kThen u := word_kw (by decide) hu
theorem catch_kw (hu : S[u]? = some 58) : hasAt S (u + 1) "catch" = litAt S false kCatch u := word_kw (by decide) hu
theorem if_lit : hasAt S u "if" = litAt S false [105, 102] u := hasAt_litAt _ (by decide)

/-- `elseif` is `else` and `if` (if.elseif-spelling). -/
theorem elseif_split : hasAt S (u + 1) "elseif" = true ↔ hasAt S (u + 1) "else" = true ∧ hasAt S (u + 5) "if" = true := by
  rw [hasAt_litAt _ (by decide), hasAt_litAt _ (by decide), hasAt_litAt _ (by decide)]
  show litAt S false [101, 108, 115, 101, 105, 102] (u + 1) = true ↔
    litAt S false [101, 108, 115, 101] (u + 1) = true ∧ litAt S false [105, 102] (u + 5) = true
  have key : ∀ (cs ds : List Nat) (i : Nat), litAt S false (cs ++ ds) i = true ↔
      litAt S false cs i = true ∧ litAt S false ds (i + cs.length) = true := by
    intro cs ds
    induction cs with
    | nil => intro i; simp [litAt]
    | cons d cs ih =>
      intro i
      rw [List.cons_append, litAt_cons, litAt_cons, ih, and_assoc, List.length_cons,
        show i + 1 + cs.length = i + (cs.length + 1) by omega]
  exact key [101, 108, 115, 101] [105, 102] (u + 1)

/-- A keyword of which `:` is there fails after `:` and within the keyword (sec-match step 1). -/
theorem fail_kw {ks : List Nat} (hh : ks.head? = some 58) (hu : S[u]? = some 58) (hl : litAt S false ks u = false) :
    1 ≤ litFailAt S ks false u ∧ litFailAt S ks false u < ks.length := by
  obtain ⟨h1, -, h3⟩ := litFailAt_first (litStep_none hl)
  refine ⟨?_, h1⟩
  rcases Nat.eq_zero_or_pos (litFailAt S ks false u) with h | h
  · rw [h] at h3
    cases ks with
    | nil => cases hh
    | cons d ds => cases hh; simp [litAt, hu] at h3
  · exact h

/-! ## The codes of the text, where the block allows a clause -/

/-- `else` and optional white space up to `v`, where neither `}` nor, after white space, `if` stands: the
    code is `expected_token` (if.continuation-invalid). -/
theorem rest_code (he : hasAt S (u + 1) "else" = true) (hw : WsRun S (u + 5) v)
    (h1 : S[v]? ≠ some 125) (h2 : hasAt S v "if" = false) : ifContinuationCode S u false = some "expected_token" := by
  have hn : hasAt S (u + 1) "elseif" = false := by
    cases h : hasAt S (u + 1) "elseif" with
    | false => rfl
    | true =>
      have h3 := (elseif_split.mp h).2
      have h5 := (litAt_cons.mp (if_lit ▸ h3)).1
      have : v = u + 5 := hw.unique ⟨Nat.le_refl _, fun k h1 h2 => by omega, not_ws h5 rfl⟩
      rw [this, h3] at h2; cases h2
  have h3 : (cpAt S v == 125) = false := by
    rw [beq_eq_false_iff_ne]; exact fun h => h1 ((cpAt_iff (by omega)).mp h)
  unfold ifContinuationCode
  simp only [he, hn, Bool.not_true, Bool.false_eq_true, ite_false]
  split
  · rfl
  · unfold elseRest
    simp only [skipWs_eq hw, h3, h2, Bool.and_false, Bool.false_eq_true, ite_false]

/-- `else`, white space, and `if` that no white space follows: `expected_whitespace`
    (if.continuation-invalid), as in `{:else if(x)}`. -/
theorem if_code (he : hasAt S (u + 1) "else" = true) (hw : WsRun S (u + 5) v) (hlt : u + 5 < v)
    (h2 : hasAt S v "if" = true) (h3 : ¬ WsAt S (v + 2)) : ifContinuationCode S u false = some "expected_whitespace" := by
  have hs := hw.lt_iff.mp hlt
  have hn : hasAt S (u + 1) "elseif" = false := by
    cases h : hasAt S (u + 1) "elseif" with
    | false => rfl
    | true => exact absurd hs (not_ws (litAt_cons.mp (if_lit ▸ (elseif_split.mp h).2)).1 rfl)
  have hl : isAsciiLetter (cpAt S (u + 5)) = false := by
    cases h : isAsciiLetter (cpAt S (u + 5)) with
    | false => rfl
    | true => have := isWs_of_letter h; rw [isWs_cpAt.mpr hs] at this; cases this
  have h4 : isWs (cpAt S (v + 2)) = false := by
    cases h : isWs (cpAt S (v + 2)) with
    | false => rfl
    | true => exact absurd (isWs_cpAt.mp h) h3
  have h5 : cpAt S v = 105 := cpAt_some (litAt_cons.mp (if_lit ▸ h2)).1
  have h6 : (v != u + 5) = true := by simp; omega
  unfold ifContinuationCode elseRest
  simp only [he, hn, hl, skipWs_eq hw, h5, h6, h2, h4, Bool.not_true, Bool.false_eq_true, ite_false, Bool.and_self, ite_true]
  rfl

/-- `else` in an each block that has no else clause, and something other than `}` after white space:
    `expected_token` (each.continuation-invalid). -/
theorem each_code (he : hasAt S (u + 1) "else" = true) (hw : WsRun S (u + 5) v)
    (h1 : S[v]? ≠ some 125) : eachContinuationCode S u false = some "expected_token" := by
  have h3 : (cpAt S v == 125) = false := by
    rw [beq_eq_false_iff_ne]; exact fun h => h1 ((cpAt_iff (by omega)).mp h)
  unfold eachContinuationCode
  simp only [he, skipWs_eq hw, h3, Bool.not_true, Bool.false_eq_true, ite_false, ite_self]

/-! ## If blocks -/

/-- `elseIfStart` for a tag whose `if` or whose white space is missing. -/
theorem no_start (hw : WsRun S (u + 5) v)
    (h : hasAt S (u + 1) "else" = false ∨ v = u + 5 ∨ hasAt S v "if" = false ∨ (¬ WsAt S (v + 2) ∧ v + 2 < S.size))
    (hu : S[u]? = some 58) : elseIfStart S u = none := by
  have hk : hasAt S u ":else" = hasAt S (u + 1) "else" := by
    rw [else_kw hu, hasAt_litAt _ (by decide)]; rfl
  unfold elseIfStart
  simp only [skipWs_eq hw, hk]
  rcases h with h | h | h | ⟨h, h'⟩
  · simp [h]
  · simp [h]
  · simp [h]
  · have h4 : isWs (cpAt S (v + 2)) = false := by
      cases h5 : isWs (cpAt S (v + 2)) with
      | false => rfl
      | true => exact absurd (isWs_cpAt.mp h5) h
    simp [h4]; omega

theorem out_elseif (ht : Tag S t u 58) (h : elseIfStart S u = none) : inTag S pm ⟨.cls, [(68, t)]⟩ = false := by
  unfold inTag
  show (if (false || false) = true then _ else if false = true then _ else if false = true then _ else
    if (NT.IfBlockElseIf == NT.IfBlockElseIf) = true then (elseIfStart S (markerOf S t)).any (· ≤ pm) else _) = false
  rw [markerOf_eq ht.space, h]; rfl

local notation "𝒫" => May S X D XTs.isNone pm c
local notation "𝒯" => Has S X XTs.isNone pm c

/-- **The failures in the two nonterminals of the clauses of an if block** (sec-if-block-syntax) at a tag
    that neither reads. -/
theorem if_tag {h₁ h₂ : Bool} (hA : Answers S X) (hx : At S X D t .ifMain Γ j₀ t t) (ht : Tag S t u 58) (hp : u < pm)
    (hs : elseIfStart S u = none) (hc : ifContinuationCode S u false = some c) (he : c = "expected_token" ∨ pm < S.size)
    (h1 : ∀ s, InClause S pm 68 t c s → J S X 𝒫 𝒯 s rule68 t Γ none h₁)
    (h2 : ∀ s, InClause S pm 69 t c s → J S X 𝒫 𝒯 s rule69 t Γ none h₂) (hh : (h₁ || h₂) = true) :
    Rejects S X XTs D c pm := by
  refine code_of_root hA (in_clause hA may_low hx rfl ht hp fun s hs' => .optNo (.refN r67 ?_))
  have hb : Base pm ((67, t) :: s) := hs'.push (okFrame_other rfl)
  have x68 := inClause_mk (c := c) (k := 68) hb ht rfl rfl rfl (out_elseif ht hs) hc hp he
  have x69 := inClause_mk (c := c) (k := 69) hb ht rfl rfl rfl rfl hc hp he
  exact (J.choiceR (.refN r68 (h1 _ x68)) (.refN r69 (h2 _ x69))).flag (by simp [hh])

/-- `:` that `else` does not follow immediately, in an if block that has no else clause
    (if.continuation-invalid). -/
theorem if_no_word (hA : Answers S X) (hx : At S X D t .ifMain Γ j₀ t t) (ht : Tag S t u 58)
    (hl : hasAt S (u + 1) "else" = false) : Rejects S X XTs D "expected_token" (u + litFailAt S kElse false u) := by
  have hl' := else_kw ht.marker ▸ hl
  have hf := (fail_kw rfl ht.marker hl').1
  obtain ⟨v, hv⟩ := exists_run (S := S) (u + 5)
  exact if_tag hA hx ht (by omega) (no_start hv (.inl hl) ht.marker) (ifContinuationCode_noElse _ _ _ hl) (.inl rfl)
    (fun s x => x.kwNo rfl ht (by omega) hl' (Nat.le_refl _)) (fun s x => x.kwNo rfl ht (by omega) hl' (Nat.le_refl _))
    (by simp [kElse])

/-- `else` and no white space, no `}` after it, in an if block that has no else clause
    (if.elseif-spelling, if.continuation-invalid): the failures are after `else`. -/
theorem if_word (hA : Answers S X) (hx : At S X D t .ifMain Γ j₀ t t) (ht : Tag S t u 58)
    (hl : hasAt S (u + 1) "else" = true) (hw : ¬ WsAt S (u + 5)) (h125 : S[u + 5]? ≠ some 125)
    (hc : ifContinuationCode S u false = some c) (he : c = "expected_token" ∨ u + 5 < S.size) :
    Rejects S X XTs D c (u + 5) := by
  have hl' := else_kw ht.marker ▸ hl
  have hv : WsRun S (u + 5) (u + 5) := ⟨Nat.le_refl _, fun k h1 h2 => by omega, hw⟩
  exact if_tag (h₁ := true) (h₂ := true) hA hx ht (by omega) (no_start hv (.inr (.inl rfl)) ht.marker) hc he
    (fun s x => x.kw rfl ht (by omega) hl' (.seqNo (x.reqNo rfl hw)))
    (fun s x => x.kw rfl ht (by omega) hl' ((J.seq (h₂ := true) (x.ws rfl hv (Nat.le_refl _))
      (.seqNo ((x.head rfl h125 (Nat.le_refl _)).flag (by simp)))).flag (by simp))) rfl

/-- `else`, white space, and neither `}` nor `if`, in an if block that has no else clause
    (if.continuation-invalid). -/
theorem if_other (hA : Answers S X) (hx : At S X D t .ifMain Γ j₀ t t) (ht : Tag S t u 58)
    (hl : hasAt S (u + 1) "else" = true) (hw : WsRun S (u + 5) v) (hlt : u + 5 < v) (h125 : S[v]? ≠ some 125)
    (hn : hasAt S v "if" = false) : Rejects S X XTs D "expected_token" (v + litFailAt S [105, 102] false v) := by
  have hl' := else_kw ht.marker ▸ hl
  exact if_tag (h₁ := true) hA hx ht (by omega) (no_start hw (.inr (.inr (.inl hn))) ht.marker) (rest_code hl hw h125 hn) (.inl rfl)
    (fun s x => x.kw rfl ht (by omega) hl' ((J.seq (h₂ := true) (x.req rfl hw hlt (by omega))
      (.seqNo ((x.lit rfl (if_lit ▸ hn) (Nat.le_refl _)).flag (by simp)))).flag (by simp)))
    (fun s x => x.kw rfl ht (by omega) hl' ((J.seq (x.ws rfl hw (by omega))
      (.seqNo (x.head rfl h125 (by omega)))).flag (fun h => h))) (by simp)

/-- `else`, white space, and `if` that neither white space nor the end of the source text follows, in an
    if block that has no else clause (if.continuation-invalid), as in `{:else if(x)}`. -/
theorem if_no_space (hA : Answers S X) (hx : At S X D t .ifMain Γ j₀ t t) (ht : Tag S t u 58)
    (hl : hasAt S (u + 1) "else" = true) (hw : WsRun S (u + 5) v) (hlt : u + 5 < v)
    (hi : hasAt S v "if" = true) (hn : ¬ WsAt S (v + 2)) (he : v + 2 < S.size) :
    Rejects S X XTs D "expected_whitespace" (v + 2) := by
  have hl' := else_kw ht.marker ▸ hl
  have hi' := if_lit ▸ hi
  have h125 : S[v]? ≠ some 125 := by rw [(litAt_cons.mp hi').1]; simp
  exact if_tag (h₁ := true) hA hx ht (by omega) (no_start hw (.inr (.inr (.inr ⟨hn, he⟩))) ht.marker) (if_code hl hw hlt hi hn) (.inr he)
    (fun s x => x.kw rfl ht (by omega) hl' ((J.seq (h₂ := true) (x.req rfl hw hlt (by omega))
      (.seq (h₁ := false) (h₂ := true) (.lit (litStep_some hi')) (.seqNo (x.reqNo rfl hn)))).flag (by simp)))
    (fun s x => x.kw rfl ht (by omega) hl' ((J.seq (x.ws rfl hw (by omega))
      (.seqNo (x.head rfl h125 (by omega)))).flag (fun h => h))) (by simp)

/-! ## Each blocks -/

/-- `:` that `else` does not follow immediately, in an each block that has no else clause
    (each.continuation-invalid). -/
theorem each_no_word (hA : Answers S X) (hx : At S X D t .eachMain Γ j₀ t t) (ht : Tag S t u 58)
    (hl : hasAt S (u + 1) "else" = false) : Rejects S X XTs D "expected_token" (u + litFailAt S kElse false u) := by
  have hl' := else_kw ht.marker ▸ hl
  have hf := (fail_kw rfl ht.marker hl').1
  refine code_of_root hA (in_clause hA may_low hx rfl ht (by omega) fun s hs => .optNo (.refN r75 ?_))
  have x := inClause_mk (S := S) (pm := u + litFailAt S kElse false u) (c := "expected_token") (k := 75) hs ht rfl rfl rfl rfl
    (by unfold clauseCode eachContinuationCode; rw [hl]; rfl) (by omega) (.inl rfl)
  exact (x.kwNo rfl ht (by omega) hl' (Nat.le_refl _)).flag (by simp)

/-- `else` that is not followed by optional white space and `}`, in an each block that has no else clause
    (each.continuation-invalid). -/
theorem each_word (hA : Answers S X) (hx : At S X D t .eachMain Γ j₀ t t) (ht : Tag S t u 58)
    (hl : hasAt S (u + 1) "else" = true) (hw : WsRun S (u + 5) v) (h125 : S[v]? ≠ some 125) :
    Rejects S X XTs D "expected_token" v := by
  have hl' := else_kw ht.marker ▸ hl
  have hle := hw.1
  refine code_of_root hA (in_clause hA may_low hx rfl ht (by omega) fun s hs => .optNo (.refN r75 ?_))
  have x := inClause_mk (S := S) (pm := v) (c := "expected_token") (k := 75) hs ht rfl rfl rfl rfl
    (each_code hl hw h125) (by omega) (.inl rfl)
  exact x.kw rfl ht (by omega) hl' ((J.seq (h₂ := true) (x.ws rfl hw (Nat.le_refl _))
      (.seqNo ((x.head rfl h125 (Nat.le_refl _)).flag (by simp)))).flag (by simp))

/-! ## Await blocks -/

theorem out_then (ht : Tag S t u 58) (hp : pm < u + 5) : inTag S pm ⟨.cls, [(82, t)]⟩ = false := by
  unfold inTag
  show (if (false || false) = true then _ else if (NT.AwaitBlockThen == NT.AwaitBlockThen) = true then
    decide (markerOf S t + 5 ≤ pm) else _) = false
  rw [markerOf_eq ht.space]
  simp; omega

theorem out_catch (ht : Tag S t u 58) (hp : pm < u + 6) : inTag S pm ⟨.cls, [(83, t)]⟩ = false := by
  unfold inTag
  show (if (false || false) = true then _ else if false = true then _ else
    if (NT.AwaitBlockCatch == NT.AwaitBlockCatch) = true then decide (markerOf S t + 6 ≤ pm) else _) = false
  rw [markerOf_eq ht.space]
  simp; omega

/-- The code at a tag where `{:then` is tried and `then` does not follow `:`. -/
theorem then_code (h1 : hasAt S (u + 1) "then" = false) :
    clauseCode S u 82 = some (if hasAt S (u + 1) "catch" then "block_duplicate_clause" else "expected_token") := by
  unfold clauseCode Int.awaitContinuationCode
  rw [h1]; cases hasAt S (u + 1) "catch" <;> rfl

theorem catch_code (h1 : hasAt S (u + 1) "catch" = false) :
    clauseCode S u 83 = some (if hasAt S (u + 1) "then" then "block_duplicate_clause" else "expected_token") := by
  unfold clauseCode Int.awaitContinuationCode
  rw [h1]; cases hasAt S (u + 1) "then" <;> rfl

/-- A tag in an await block that has a catch clause and no then clause, where `then` does not follow `:`
    immediately (await.clause-duplicate, await.continuation-invalid). -/
theorem await_then (hA : Answers S X) (hx : At S X D t .awaitThen Γ j₀ t t) (ht : Tag S t u 58)
    (hl : hasAt S (u + 1) "then" = false) :
    Rejects S X XTs D (if hasAt S (u + 1) "catch" then "block_duplicate_clause" else "expected_token")
      (u + litFailAt S kThen false u) := by
  have hl' := then_kw ht.marker ▸ hl
  obtain ⟨hf, hf'⟩ := fail_kw rfl ht.marker hl'
  have hf' : litFailAt S kThen false u ≤ 4 := Nat.le_of_lt_succ hf'
  refine code_of_root hA (in_clause hA may_low hx rfl ht (by omega) fun s hs => .optNo (.refN r82 ?_))
  have x := inClause_mk (S := S) (pm := u + litFailAt S kThen false u) (k := 82) hs ht rfl rfl rfl (out_then ht (by omega))
    (then_code hl) (by omega) (by
      cases h : hasAt S (u + 1) "catch" with
      | false => exact .inl rfl
      | true =>
        have h1 := (litAt_cons.mp (litAt_cons.mp (catch_kw ht.marker ▸ h)).2).1
        have h2 := litK_diff hl' (m := 1) (by decide) (by rw [h1]; decide) []
        have h3 := (Array.getElem?_eq_some_iff.mp h1).1
        have : litFailAt S kThen false u ≤ 1 := by simpa [litK, inStyle] using h2
        exact .inr (by omega))
  exact (x.kwNo rfl ht (by omega) hl' (Nat.le_refl _)).flag (by simp)

/-- A tag in an await block that has a then clause and no catch clause, where `catch` does not follow `:`
    immediately (await.clause-duplicate, await.continuation-invalid). -/
theorem await_catch (hA : Answers S X) (hx : At S X D t .awaitCatch Γ j₀ t t) (ht : Tag S t u 58)
    (hl : hasAt S (u + 1) "catch" = false) :
    Rejects S X XTs D (if hasAt S (u + 1) "then" then "block_duplicate_clause" else "expected_token")
      (u + litFailAt S kCatch false u) := by
  have hl' := catch_kw ht.marker ▸ hl
  obtain ⟨hf, hf'⟩ := fail_kw rfl ht.marker hl'
  have hf' : litFailAt S kCatch false u ≤ 5 := Nat.le_of_lt_succ hf'
  refine code_of_root hA (in_clause hA may_low hx rfl ht (by omega) fun s hs => .optNo (.refN r83 ?_))
  have x := inClause_mk (S := S) (pm := u + litFailAt S kCatch false u) (k := 83) hs ht rfl rfl rfl (out_catch ht (by omega))
    (catch_code hl) (by omega) (by
      cases h : hasAt S (u + 1) "then" with
      | false => exact .inl rfl
      | true =>
        have h1 := (litAt_cons.mp (litAt_cons.mp (then_kw ht.marker ▸ h)).2).1
        have h2 := litK_diff hl' (m := 1) (by decide) (by rw [h1]; decide) []
        have h3 := (Array.getElem?_eq_some_iff.mp h1).1
        have : litFailAt S kCatch false u ≤ 1 := by simpa [litK, inStyle] using h2
        exact .inr (by omega))
  exact (x.kwNo rfl ht (by omega) hl' (Nat.le_refl _)).flag (by simp)

/-- `{:then` is tried and not read. -/
theorem jthen_no {s : Stk} {b : Expr} (hs : Base pm s) (ht : Tag S t u 58) (h1 : hasAt S (u + 1) "then" = false)
    (h2 : hasAt S (u + 1) "catch" = false) (hp : u < pm) (hp1 : u + litFailAt S kThen false u ≤ pm) (hp2 : pm < u + 5) :
    J S X (May S X D XTs.isNone pm "expected_token") (Has S X XTs.isNone pm "expected_token") s (.seq (.ref 82) b) t Γ none
      (decide (u + litFailAt S kThen false u = pm)) := by
  have c1 := then_code h1
  rw [h2] at c1
  have x := inClause_mk (S := S) (k := 82) hs ht rfl rfl rfl (out_then ht hp2) c1 hp (.inl rfl)
  exact .seqNo (.refN r82 (x.kwNo rfl ht (by omega) (then_kw ht.marker ▸ h1) hp1))

/-- `{:catch` is tried and not read. -/
theorem jcatch_no {s : Stk} {b : Expr} (hs : Base pm s) (ht : Tag S t u 58) (h1 : hasAt S (u + 1) "then" = false)
    (h2 : hasAt S (u + 1) "catch" = false) (hp : u < pm) (hp1 : u + litFailAt S kCatch false u ≤ pm) (hp2 : pm < u + 6) :
    J S X (May S X D XTs.isNone pm "expected_token") (Has S X XTs.isNone pm "expected_token") s (.seq (.ref 83) b) t Γ none
      (decide (u + litFailAt S kCatch false u = pm)) := by
  have c1 := catch_code h2
  rw [h1] at c1
  have x := inClause_mk (S := S) (k := 83) hs ht rfl rfl rfl (out_catch ht hp2) c1 hp (.inl rfl)
  exact .seqNo (.refN r83 (x.kwNo rfl ht (by omega) (catch_kw ht.marker ▸ h2) hp1))

/-- A tag in an await block that has neither clause, where neither `then` nor `catch` follows `:`
    immediately (await.continuation-invalid), as `{:else}`. -/
theorem await_none (hA : Answers S X) (hx : At S X D t .awaitBoth Γ j₀ t t) (ht : Tag S t u 58)
    (h1 : hasAt S (u + 1) "then" = false) (h2 : hasAt S (u + 1) "catch" = false) :
    Rejects S X XTs D "expected_token" (u + max (litFailAt S kThen false u) (litFailAt S kCatch false u)) := by
  obtain ⟨hf, hf'⟩ := fail_kw rfl ht.marker (then_kw ht.marker ▸ h1)
  have h2' := catch_kw ht.marker ▸ h2
  obtain ⟨hg, hg'⟩ := fail_kw rfl ht.marker h2'
  have hf' : litFailAt S kThen false u < 5 := hf'
  have hg' : litFailAt S kCatch false u < 6 := hg'
  refine code_of_root hA (in_clause hA may_low hx rfl ht (by omega) fun s hs => .optNo ?_)
  have j83 := jcatch_no (X := X) (D := D) (XTs := XTs) (Γ := Γ) (b := .opt (.ref NT.AwaitBlockThen)) hs ht h1 h2
    (by omega) (by omega) (by omega)
  by_cases h5 : litFailAt S kCatch false u = 5
  · -- `{:catc`: the word begins otherwise than `then`
    have h99 : S[u + 1]? = some 99 := by
      apply Classical.byContradiction
      intro h
      have := litK_diff h2' (m := 1) (by decide) h []
      have : litFailAt S kCatch false u ≤ 1 := by simpa [litK, inStyle] using this
      omega
    exact (J.choiceR (h₁ := false) (.seqNo (keyword_no may_low r82 ht.brace ht.space (by rw [h99]; simp) (by omega))) j83).flag
      (by simp; omega)
  · exact (J.choiceR (jthen_no hs ht h1 h2 (by omega) (by omega) (by omega)) j83).flag (by simp; omega)

end SvelteSyntax.Pkg09ControlFlow02
