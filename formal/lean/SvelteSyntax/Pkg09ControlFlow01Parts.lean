/-
  Annex D.4 (SvelteSyntax), work package 09-control-flow-01: how the parts of the opening and
  continuation tags fail at the farthest position `pm` (sec-if-block-syntax, sec-each-block-syntax,
  sec-await-block-syntax, sec-snippet-block): the expression, the inline value of an await block,
  the context, the index and the key of an each block, identifiers.
-/
import SvelteSyntax.Pkg09ControlFlow01Place

namespace SvelteSyntax.Pkg09ControlFlow01

open SvelteCore SvelteSyntax SvelteSyntax.Generated SvelteSyntax.Errors SvelteSyntax.Full
  SvelteSyntax.RowsFail SvelteSyntax.Pkg00Front01

variable {S : Array Nat} {X : Ext} {D : DeclOracle} {stk fs : Stk} {i j k pm t u e : Nat}
  {c : String} {Γ : Env} {ts : Bool} {ex : Expected} {h : Bool} {a b : Expr}
  {r : Option (Nat × Env)}

local notation "𝒫" => Allowed S X D ts pm c
local notation "𝒯" => Gives S X ts pm c

/-! ## Identifiers -/

/-- The text at `i` is a template reserved word: `Identifier` fails at its first part
    (sec-identifier-syntax). -/
def ReservedAt (S : Array Nat) (X : Ext) (i : Nat) (Γ : Env) : Prop :=
  ∃ p, Match grammar S X (.seq (.ref NT.IdentifierReservedWord) (.not (.ref NT.IdentifierPart))) i Γ (some p)

/-- The code of an identifier that is not read (sec-identifier-syntax-errors). -/
inductive IdentCode (S : Array Nat) (X : Ext) (i : Nat) (Γ : Env) : String → Prop
  | reserved : ReservedAt S X i Γ → IdentCode S X i Γ "unexpected_reserved_word"
  | start : Match grammar S X (.seq (.ref NT.IdentifierReservedWord) (.not (.ref NT.IdentifierPart))) i Γ none →
      Match grammar S X (.ref NT.IdentifierStart) i Γ none →
      IdentCode S X i Γ "expected_identifier"

/-- A repetition always matches (sec-match step 10). -/
theorem star_ne : ¬ Match grammar S X (.star a) i Γ none := by
  intro hm
  generalize he : Expr.star a = e at hm
  generalize hr : none = r at hm
  induction hm with
  | starDone => cases hr
  | starStep _ _ _ ih => exact ih he hr
  | _ => cases he

/-- An identifier that is not read has one of the two codes (sec-identifier-syntax-errors). -/
theorem identCode_of_none (hm : Match grammar S X (.ref 2) i Γ none) : ∃ c, IdentCode S X i Γ c := by
  have h := ref_none r2 hm
  generalize hr : none = r at h
  unfold rule2 at h
  cases h with
  | seqFail h1 =>
    generalize hr' : none = r' at h1
    cases h1 with
    | @not _ _ _ r'' h1 =>
      cases r'' with
      | none => simp at hr'
      | some p => exact ⟨_, .reserved ⟨p, h1⟩⟩
  | seqOk h1 h2 =>
    subst hr
    generalize hr' : some _ = r' at h1
    cases h1 with
    | @not _ _ _ r'' h1 =>
      cases r'' with
      | some p => simp at hr'
      | none =>
        simp only [Option.isSome_none, Bool.false_eq_true, ite_false, Option.some.injEq, Prod.mk.injEq] at hr'
        obtain ⟨rfl, rfl⟩ := hr'
        refine ⟨_, .start h1 ?_⟩
        cases h2 with
        | seqFail h2 => exact h2
        | seqOk _ h3 => exact absurd h3 star_ne

theorem code_gen {f : Nat × Nat}
    (h1 : f.1 ≠ 64 ∧ f.1 ≠ 16 ∧ f.1 ≠ 19 ∧ f.1 ≠ 18) (h2 : (blockTags.contains f.1 || contents.contains f.1) = false)
    (hu : ∀ ex, unknownType S ⟨ex, fs⟩ = none) (hv : ∀ ex, invalidPlacement S ⟨ex, fs⟩ = none)
    (hn : fs.contains (NT.Node, pm) = false) (hr : readTag fs = some (k, j)) (hk : blockTags.contains k = true)
    (hi : Inside S pm k j) :
    blockCode S X ts pm ⟨ex, f :: fs⟩ = strongCode S X ts pm ⟨ex, f :: fs⟩ := by
  have hr' : readTag (f :: fs) = some (k, j) := by
    unfold readTag at hr ⊢
    rw [List.find?_cons_of_neg (by simpa using h2)]; exact hr
  have g1 : unknownType S ⟨ex, f :: fs⟩ = none := by
    have := hu ex
    unfold unknownType at this ⊢
    simp only [hr, hr'] at this ⊢
    exact this
  have g2 : invalidPlacement S ⟨ex, f :: fs⟩ = none := by
    have := hv ex
    unfold invalidPlacement at this ⊢
    simp only at this ⊢
    rw [List.find?_cons_of_neg (by simpa using h1.1)]; exact this
  have g3 : unclosed S pm ⟨ex, f :: fs⟩ = none := by
    unfold unclosed
    have : (f :: fs).contains (NT.Node, pm) = false := by
      rw [List.contains_cons, hn, Bool.or_false]
      cases hf : ((NT.Node, pm) == f) with
      | false => rfl
      | true => rw [beq_iff_eq] at hf; exact absurd (by rw [← hf]) h1.2.1
    have h0 : inComment pm ⟨ex, f :: fs⟩ = false := by simp [inComment, h1.2.2.2]
    simp only [this, h0, Bool.and_false, Bool.false_eq_true, ite_false]
  have g4 : misplaced S pm ⟨ex, f :: fs⟩ = none := by
    unfold misplaced
    have : ((f :: fs).head?.map (·.1) == some NT.ExpressionTag) = false := by
      simpa using h1.2.2.1
    simp only [this, Bool.and_false, Bool.false_eq_true, ite_false]
  have g5 : Pkg09ControlFlow01.inTag S pm ⟨ex, f :: fs⟩ = true := by
    have := hi ex
    have hr2 : readTag [(k, j)] = some (k, j) := by
      unfold readTag; rw [List.find?_cons_of_pos (by simp only [hk, Bool.true_or])]
    unfold Pkg09ControlFlow01.inTag at this ⊢
    simp only [hr2, hr'] at this ⊢
    exact this
  unfold blockCode
  rw [g1, g2, g3, g4]
  unfold tagStrong
  rw [g5]
  rfl

theorem TagCtx.unknown (x : TagCtx S pm k j fs) (ex : Expected) : unknownType S ⟨ex, fs⟩ = none := by
  unfold unknownType
  simp only [x.tag]
  rcases x.known with h | h | h
  · rw [h]; simp
  · rw [h]; simp
  · rw [show (cpAt S (markerOf S j) == 35) = false by simpa using h]; simp

/-- **An identifier that is not read at `pm`** inside a block tag (sec-identifier-syntax-errors). -/
theorem TagCtx.jident (x : TagCtx S pm k j fs) (hk : blockTags.contains k = true) (hi : Inside S pm k j)
    (hc : IdentCode S X pm Γ c) : J S X 𝒫 𝒯 fs (.ref 2) pm Γ none true := by
  have hn : fs.contains (NT.Node, pm) = false := x.base.not_mem (by simp [okFrame])
  have c2 : ∀ ex, blockCode S X ts pm ⟨ex, (2, pm) :: fs⟩ = strongCode S X ts pm ⟨ex, (2, pm) :: fs⟩ :=
    fun ex => code_gen (by simp) rfl x.unknown (fun _ => x.base.no_ave) hn x.tag hk hi
  refine .refN r2 ?_
  unfold rule2
  cases hc with
  | reserved h =>
    obtain ⟨p, hp⟩ := h
    have hcode : blockCode S X ts pm ⟨.notMatched, (2, pm) :: fs⟩ = some "unexpected_reserved_word" := by
      rw [c2]; rfl
    exact .seqNo (.notNo hp (allowed_at (.inr hcode) (declOk_of fun _ h => by cases h))
      (fun _ => ⟨rfl, .inl hcode⟩))
  | start h1 h2 =>
    have h3 := ref_none r3 h2
    unfold rule3 at h3
    cases h3 with
    | choiceNext h3 h4 =>
    cases h4 with
    | choiceNext h4 h5 =>
    have x2 : TagCtx S pm k j ((2, pm) :: fs) := neutral_ok rfl rfl x
    have c3 : ∀ ex, blockCode S X ts pm ⟨ex, (3, pm) :: (2, pm) :: fs⟩ =
        strongCode S X ts pm ⟨ex, (3, pm) :: (2, pm) :: fs⟩ := fun ex =>
      code_gen (by simp) rfl x2.unknown (fun _ => x2.base.no_ave)
        (x2.base.not_mem (by simp [okFrame])) x2.tag hk hi
    have e1 : blockCode S X ts pm ⟨.ext .unicodeIDStart pm, (3, pm) :: (2, pm) :: fs⟩ = some "expected_identifier" := by
      rw [c3]
      unfold strongCode
      simp [parserExternal]
    have e2 : ∀ cs k, blockCode S X ts pm ⟨.lit cs k, (3, pm) :: (2, pm) :: fs⟩ = some "expected_identifier" := by
      intro cs k
      rw [c3]
      unfold strongCode
      simp
    have hx : X .unicodeIDStart pm = none := by
      cases hx : X .unicodeIDStart pm with
      | none => rfl
      | some q =>
        have hm : Match grammar S X (.ext .unicodeIDStart) pm Γ _ := .ext
        rw [hx] at hm
        cases h3.det hm
    have hlit : ∀ d, Match grammar S X (.lit [d] false) pm Γ none → S[pm]? ≠ some d :=
      fun d hd hs => by cases hd.det (lit1_run hs)
    have jl : ∀ d, S[pm]? ≠ some d → J S X (Allowed S X D ts pm "expected_identifier")
        (Gives S X ts pm "expected_identifier") ((3, pm) :: (2, pm) :: fs) (.lit [d] false) pm Γ none false := by
      intro d hd
      refine .litNo (litStep_none (litAt_head hd)) ?_ (by simp)
      rw [litK_zero hd]
      exact allowed_at (.inr (e2 _ _)) (declOk_of fun _ h => by cases h)
    exact (J.seq (h₁ := false) (h₂ := true) (.notOk h1) (.seqNo (.refN r3 ((J.choiceR (h₁ := true) (h₂ := false)
      (.extNo hx (allowed_at (.inr e1) (declOk_of fun _ h => by cases h)) (fun _ => ⟨rfl, .inl e1⟩))
      (.choiceR (h₁ := false) (h₂ := false) (jl _ (hlit _ h4)) (jl _ (hlit _ h5)))).flag (by simp))))).flag (by simp)

/-- An identifier that is read before or at `pm` inside a block tag. -/
theorem TagCtx.jidentOk (hA : Answers S X) (x : TagCtx S pm k j fs) {e : Nat} {Γ' : Env}
    (hm : Match grammar S X (.ref 2) i Γ (some (e, Γ'))) (he : e ≤ pm) (hie : i < pm) :
    J S X 𝒫 𝒯 fs (.ref 2) i Γ (some (e, Γ)) false := by
  have x2 : TagCtx S pm k j ((2, i) :: fs) := neutral_ok rfl rfl x
  -- the failures of `IdentifierPart` at the end of the identifier
  have part_no : ∀ {q : Nat} {Γ : Env}, q ≤ pm → Match grammar S X (.ref 4) q Γ none →
      J S X 𝒫 𝒯 ((2, i) :: fs) (.ref 4) q Γ none false := by
    intro q Γ hq hm
    have h4 := ref_none r4 hm
    have x4 : TagCtx S pm k j ((4, q) :: (2, i) :: fs) := neutral_ok rfl rfl x2
    unfold rule4 at h4
    cases h4 with | choiceNext h1 h4 =>
    cases h4 with | choiceNext h2 h4 =>
    cases h4 with | choiceNext h3 h4 =>
    have hlit : ∀ d, Match grammar S X (.lit [d] false) q Γ none → S[q]? ≠ some d :=
      fun d hd hs => by cases hd.det (lit1_run hs)
    have hx : X .unicodeIDContinue q = none := by
      cases hx : X .unicodeIDContinue q with
      | none => rfl
      | some e =>
        have hm : Match grammar S X (.ext .unicodeIDContinue) q Γ _ := .ext
        rw [hx] at hm
        cases h1.det hm
    refine .refN r4 (.choiceR (h₁ := false) (h₂ := false) (.extNo hx ?_ (by simp))
      (.choiceR (h₁ := false) (h₂ := false) (x4.jhead (hlit _ h2) hq (by simp))
      (.choiceR (h₁ := false) (h₂ := false) (x4.jhead (hlit _ h3) hq (by simp)) (x4.jhead (hlit _ h4) hq (by simp)))))
    simp only [parserExternal, Bool.false_eq_true, ite_false]
    rcases Nat.lt_or_eq_of_le hq with h | rfl
    · exact allowed_low.low _ _ _ h (declOk_of fun _ h => by cases h)
    · refine allowed_at (.inl ?_) (declOk_of fun _ h => by cases h)
      rw [x4.code (by simp)]
      unfold tagStrong strongCode
      simp only [parserExternal, Bool.false_eq_true, ite_false, x4.no3, Bool.false_and]
      split <;> rfl
  have hL : Low S X D pm 𝒫 := allowed_low
  have hsle : ∀ {q e : Nat} {Γ Γ' : Env}, Match grammar S X (.star (.ref 4)) q Γ (some (e, Γ')) → q ≤ e :=
    fun h => Match.le hA.sound h rfl
  have ex_no : ∀ {q : Nat} {Γ : Env} {ext : External}, Match grammar S X (.ext ext) q Γ none → X ext q = none := by
    intro q Γ ext h1
    cases hx : X ext q with
    | none => rfl
    | some e =>
      have hm : Match grammar S X (.ext ext) q Γ _ := .ext
      rw [hx] at hm
      cases h1.det hm
  have ext_no : ∀ {q : Nat} {Γ : Env} {ext : External} {s : Stk}, parserExternal ext = false →
      ext ≠ .lexicalDeclaration → q < pm → Match grammar S X (.ext ext) q Γ none →
      J S X 𝒫 𝒯 s (.ext ext) q Γ none false := by
    intro q Γ ext s hp hd hq h1
    refine .extNo (ex_no h1) ?_ (by simp)
    rw [hp]
    exact hL.low _ _ _ hq (declOk_of fun d h => by cases h; exact hd rfl)
  have lit_no : ∀ {q d : Nat} {Γ : Env} {s : Stk}, q < pm → Match grammar S X (.lit [d] false) q Γ none →
      J S X 𝒫 𝒯 s (.lit [d] false) q Γ none false :=
    fun hq hd => jlitHead hL (fun hs => by cases hd.det (lit1_run hs)) hq
  have lit_ok : ∀ {q d q' : Nat} {Γ Γ' : Env} {s : Stk}, Match grammar S X (.lit [d] false) q Γ (some (q', Γ')) →
      q' = q + 1 ∧ J S X 𝒫 𝒯 s (.lit [d] false) q Γ (some (q', Γ')) false := by
    intro q d q' Γ Γ' s h
    obtain ⟨h1, rfl, rfl⟩ := lit1_some h
    exact ⟨rfl, jlit1 h1⟩
  have part_ok : ∀ {q q' : Nat} {Γ Γ' : Env} {s : Stk}, q' ≤ pm → Match grammar S X (.ref 4) q Γ (some (q', Γ')) →
      Γ' = Γ ∧ J S X 𝒫 𝒯 s (.ref 4) q Γ (some (q', Γ)) false := by
    intro q q' Γ Γ' s hq hm
    obtain ⟨rfl, Γ'', h4⟩ := ref_some r4 hm
    refine ⟨rfl, .refS r4 (Γ₁ := Γ'') ?_⟩
    unfold rule4 at h4 ⊢
    cases h4 with
    | choiceOk h1 => obtain ⟨hx, rfl⟩ := ext_some h1; exact .choiceL (.ext hx)
    | choiceNext h1 h4 =>
      cases h4 with
      | choiceOk h2 =>
        obtain ⟨hq', h2⟩ := lit_ok h2
        exact .choiceR (h₁ := false) (h₂ := false) (ext_no rfl (by simp) (by omega) h1) (.choiceL h2)
      | choiceNext h2 h4 =>
        cases h4 with
        | choiceOk h3 =>
          obtain ⟨hq', h3⟩ := lit_ok h3
          exact .choiceR (h₁ := false) (h₂ := false) (ext_no rfl (by simp) (by omega) h1)
            (.choiceR (h₁ := false) (h₂ := false) (lit_no (by omega) h2) (.choiceL h3))
        | choiceNext h3 h4 =>
          obtain ⟨hq', h4⟩ := lit_ok h4
          exact .choiceR (h₁ := false) (h₂ := false) (ext_no rfl (by simp) (by omega) h1)
            (.choiceR (h₁ := false) (h₂ := false) (lit_no (by omega) h2)
            (.choiceR (h₁ := false) (h₂ := false) (lit_no (by omega) h3) h4))
  have star_ok : ∀ {q e : Nat} {Γ Γ' : Env}, Match grammar S X (.star (.ref 4)) q Γ (some (e, Γ')) → e ≤ pm →
      J S X 𝒫 𝒯 ((2, i) :: fs) (.star (.ref 4)) q Γ (some (e, Γ')) false := by
    intro q e Γ Γ' hm
    generalize hee : Expr.star (.ref 4) = x at hm
    generalize hr : some (e, Γ') = r at hm
    induction hm with
    | starDone hm => cases hee; cases hr; exact fun he => .starEnd (part_no he hm)
    | starStep h1 h2 _ ih =>
      cases hee
      subst hr
      intro he
      have hle := hsle h2
      obtain ⟨rfl, h1⟩ := part_ok (s := (2, i) :: fs) (by omega) h1
      exact (J.starNext h1 (ih rfl rfl he)).flag (by simp)
    | _ => cases hee
  obtain ⟨-, Γ1, h2⟩ := ref_some r2 hm
  unfold rule2 at h2
  obtain ⟨i1, Γ2, h1, h2⟩ := seq_some h2
  obtain ⟨i2, Γ3, h3, h4⟩ := seq_some h2
  have h1' : i1 = i ∧ Γ2 = Γ ∧ Match grammar S X (.seq (.ref 5) (.not (.ref 4))) i Γ none := by
    generalize hr : some (i1, Γ2) = r at h1
    cases h1 with
    | @not _ _ _ r' h1 =>
      cases r' with
      | some p => simp at hr
      | none =>
        simp only [Option.isSome_none, Bool.false_eq_true, ite_false, Option.some.injEq, Prod.mk.injEq] at hr
        exact ⟨hr.1, hr.2, h1⟩
  obtain ⟨rfl, rfl, h1⟩ := h1'
  have h5 := hsle h4
  obtain ⟨rfl, Γ'', h3⟩ := ref_some r3 h3
  have x3 : J S X 𝒫 𝒯 ((3, i1) :: (2, i1) :: fs) rule3 i1 Γ3 (some (i2, Γ'')) false := by
    unfold rule3 at h3 ⊢
    cases h3 with
    | choiceOk h1 => obtain ⟨hx, rfl⟩ := ext_some h1; exact .choiceL (.ext hx)
    | choiceNext h1 h4 =>
      cases h4 with
      | choiceOk h2 =>
        exact .choiceR (h₁ := false) (h₂ := false) (ext_no rfl (by simp) hie h1) (.choiceL (lit_ok h2).2)
      | choiceNext h2 h3 =>
        exact .choiceR (h₁ := false) (h₂ := false) (ext_no rfl (by simp) hie h1)
          (.choiceR (h₁ := false) (h₂ := false) (lit_no hie h2) (lit_ok h3).2)
  exact .refS r2 ((J.seq (.notOk h1) (.seq (.refS r3 x3) (star_ok h4 he))).flag (by simp))

/-! ## The expression -/

/-- Required white space, an expression and optional white space, all read, and then a rest that
    fails (sec-if-block-syntax). -/
theorem TagCtx.jexpr (x : TagCtx S pm k j fs) {y : External} {i₁ i₂ i₃ : Nat} (hw : WsRun S i i₁) (hlt : i < i₁)
    (hy : X y i₁ = some i₂) (hw' : WsRun S i₂ i₃) (h1 : i₁ ≤ pm) (h3 : i₃ ≤ pm)
    (hb : J S X 𝒫 𝒯 fs b i₃ Γ r h) :
    J S X 𝒫 𝒯 fs (.seq (.ref 1) (.seq (.ext y) (.seq (.ref 0) b))) i Γ r h :=
  (J.seq (x.jreq hw hlt h1) (.seq (h₁ := false) (h₂ := h) (.ext hy) (.seq (h₁ := false) (h₂ := h)
    (x.jws hw' h3) hb))).flag (by simp)

/-! ## Each blocks (sec-each-block-syntax) -/

/-- What follows the index in the opening tag of an each block: an optional key and `}`. -/
def keyPart (tail : Expr) : Expr := .seq (.opt (.ref 74)) (.seq (.ref 0) (.seq (.lit [125] false) tail))

/-- What follows the context: an optional index, then `keyPart`. -/
def indexPart (tail : Expr) : Expr := .seq (.opt (.ref 73)) (keyPart tail)

/-- White space up to `e` and then `}` that is not there. -/
theorem TagCtx.jend (x : TagCtx S pm k j fs) (hw : WsRun S i e) (he : e ≤ pm) (hc : S[e]? ≠ some 125)
    (hh : h = true → e = pm ∧ blockTags.contains k = true ∧ Inside S pm k j ∧ c = "expected_token") :
    J S X 𝒫 𝒯 fs (.seq (.ref 0) (.seq (.lit [125] false) b)) i Γ none h :=
  (J.seq (h₂ := h) (x.jws hw he) (.seqNo (x.jhead hc he hh))).flag (by simp)

/-- `}` where neither `(` nor `}` follows the index. -/
theorem TagCtx.jkeyNone (x : TagCtx S pm k j fs) (hw : WsRun S i e) (he : e ≤ pm) (h1 : S[e]? ≠ some 40)
    (h2 : S[e]? ≠ some 125)
    (hh : h = true → e = pm ∧ blockTags.contains k = true ∧ Inside S pm k j ∧ c = "expected_token") :
    J S X 𝒫 𝒯 fs (keyPart b) i Γ none h := by
  have x74 : TagCtx S pm k j ((74, i) :: fs) := neutral_ok rfl rfl x
  exact (J.seq (h₁ := false) (h₂ := h) (.optNo (.refN r74 ((J.seq (h₂ := false) (x74.jws hw he)
    (.seqNo (x74.jhead h1 he (by simp)))).flag (by simp)))) (x.jend hw he h2 hh)).flag (by simp)

/-- A key whose expression or `)` is not read. -/
theorem TagCtx.jkeyBad (x : TagCtx S pm k j fs) (hw : WsRun S i e) (he : e < pm) (h1 : S[e]? = some 40)
    (hb : ∀ s, TagCtx S pm k j s → J S X 𝒫 𝒯 s (.seq (.ref 0) (.seq (.ext .expression) (.seq (.ref 0) (.lit [41] false))))
      (e + 1) Γ none true) : J S X 𝒫 𝒯 fs (keyPart b) i Γ none true := by
  have x74 : TagCtx S pm k j ((74, i) :: fs) := neutral_ok rfl rfl x
  exact (J.seq (h₁ := true) (h₂ := false) (.optNo (.refN r74 ((J.seq (h₂ := true) (x74.jws hw (by omega))
    (.seq (h₁ := false) (h₂ := true) (jlit1 h1) (hb _ x74))).flag (by simp))))
    (x.jend hw (by omega) (by rw [h1]; simp) (by simp))).flag (by simp)

/-- Where no `,` follows, the index is not read. -/
theorem TagCtx.jindexNone (x : TagCtx S pm k j fs) (hw : WsRun S i e) (he : e ≤ pm) (h1 : S[e]? ≠ some 44)
    (hb : J S X 𝒫 𝒯 fs (keyPart b) i Γ none h) : J S X 𝒫 𝒯 fs (indexPart b) i Γ none h := by
  have x73 : TagCtx S pm k j ((73, i) :: fs) := neutral_ok rfl rfl x
  exact (J.seq (h₁ := false) (h₂ := h) (.optNo (.refN r73 ((J.seq (h₂ := false) (x73.jws hw he)
    (.seqNo (x73.jhead h1 he (by simp)))).flag (by simp)))) hb).flag (by simp)

/-- `,` and no identifier at `pm` (each.index-identifier). -/
theorem TagCtx.jindexBad (x : TagCtx S pm k j fs) (hk : blockTags.contains k = true) (hi : Inside S pm k j)
    (hw : WsRun S i e) (h1 : S[e]? = some 44) (hw' : WsRun S (e + 1) pm) (hc : IdentCode S X pm Γ c) :
    J S X 𝒫 𝒯 fs (indexPart b) i Γ none true := by
  have hlt := hw'.1
  have x73 : TagCtx S pm k j ((73, i) :: fs) := neutral_ok rfl rfl x
  exact (J.seq (h₁ := true) (h₂ := false) (.optNo (.refN r73 ((J.seq (h₂ := true) (x73.jws hw (by omega))
    (.seq (h₁ := false) (h₂ := true) (jlit1 h1) (.seq (h₁ := false) (h₂ := true) (x73.jws hw' (Nat.le_refl _))
      (x73.jident hk hi hc)))).flag (by simp))))
    (x.jkeyNone hw (by omega) (by rw [h1]; simp) (by rw [h1]; simp) (by simp))).flag (by simp)

/-- `,` and an identifier up to `q`: the index is read. -/
theorem TagCtx.jindexOk (hA : Answers S X) (x : TagCtx S pm k j fs) {i₁ q : Nat} {Γ' : Env}
    (hw : WsRun S i e) (h1 : S[e]? = some 44) (hw' : WsRun S (e + 1) i₁) (h2 : i₁ < pm)
    (hm : Match grammar S X (.ref 2) i₁ Γ (some (q, Γ'))) (hq : q ≤ pm)
    (hb : J S X 𝒫 𝒯 fs (keyPart b) q Γ none h) : J S X 𝒫 𝒯 fs (indexPart b) i Γ none h := by
  have hlt := hw'.1
  have x73 : TagCtx S pm k j ((73, i) :: fs) := neutral_ok rfl rfl x
  exact (J.seq (h₁ := false) (h₂ := h) (.optYes (.refS r73 ((J.seq (h₂ := false) (x73.jws hw (by omega))
    (.seq (h₁ := false) (h₂ := false) (jlit1 h1) (.seq (h₁ := false) (h₂ := false) (x73.jws hw' (by omega))
      (x73.jidentOk hA hm hq h2)))).flag (by simp)))) hb).flag (by simp)

/-- What follows the expression in the opening tag of an each block. -/
def contextPart (tail : Expr) : Expr := .seq (.opt (.ref 72)) (indexPart tail)

/-- Where the context is not read and the text there is `as`, nothing else is read either. -/
theorem TagCtx.jcontextBad (x : TagCtx S pm k j fs) (hl : litAt S false [97, 115] i = true) (hi : i < pm)
    (hb : ∀ s, TagCtx S pm k j s → J S X 𝒫 𝒯 s (.seq (.ref 1) (.ext .pattern)) (i + 2) Γ none true) :
    J S X 𝒫 𝒯 fs (contextPart b) i Γ none true := by
  have x72 : TagCtx S pm k j ((72, i) :: fs) := neutral_ok rfl rfl x
  have hc := (litAt_cons.mp hl).1
  have hw : WsRun S i i := ⟨Nat.le_refl _, fun _ h1 h2 => by omega, not_ws hc rfl⟩
  exact (J.seq (h₁ := true) (h₂ := false) (.optNo (.refN r72 ((J.seq (h₂ := true) (.lit (litStep_some hl)) (hb _ x72)).flag
    (by simp)))) (x.jindexNone hw (by omega) (by rw [hc]; simp)
      (x.jkeyNone hw (by omega) (by rw [hc]; simp) (by rw [hc]; simp) (by simp)))).flag (by simp)

/-- `as`, white space and a pattern up to `q`: the context is read. -/
theorem TagCtx.jcontextOk (x : TagCtx S pm k j fs) {i₁ q : Nat} (hl : litAt S false [97, 115] i = true)
    (hw : WsRun S (i + 2) i₁) (h1 : i + 2 < i₁) (h2 : i₁ ≤ pm) (hp : X .pattern i₁ = some q)
    (hb : J S X 𝒫 𝒯 fs (indexPart b) q Γ none h) : J S X 𝒫 𝒯 fs (contextPart b) i Γ none h := by
  have x72 : TagCtx S pm k j ((72, i) :: fs) := neutral_ok rfl rfl x
  exact (J.seq (h₁ := false) (h₂ := h) (.optYes (.refS r72 ((J.seq (h₂ := false) (.lit (litStep_some hl))
    (.seq (h₁ := false) (h₂ := false) (x72.jreq hw h1 h2) (.ext hp))).flag (by simp)))) hb).flag (by simp)

/-- Where the text is not `as`, there is no context (`h`: `as` is begun, and its literal is the
    farthest failure). -/
theorem TagCtx.jcontextNone (x : TagCtx S pm k j fs) (hl : litAt S false [97, 115] i = false)
    (hi : i + litFailAt S [97, 115] false i ≤ pm) (hcc : litFailAt S [97, 115] false i = 0 ∨ c = "expected_token" ∨
      i + litFailAt S [97, 115] false i < pm)
    {h' : Bool} (hh : h' = true → c = "expected_token" ∧ i + litFailAt S [97, 115] false i = pm ∧
      blockTags.contains k = true ∧ Inside S pm k j)
    (hb : J S X 𝒫 𝒯 fs (indexPart b) i Γ none h) : J S X 𝒫 𝒯 fs (contextPart b) i Γ none (h' || h) := by
  have x72 : TagCtx S pm k j ((72, i) :: fs) := neutral_ok rfl rfl x
  have hK : litK S ((72, i) :: fs) [97, 115] false i = litFailAt S [97, 115] false i := by
    simp [litK, x72.base.style]
  refine J.seq (.optNo (.refN r72 (.seqNo (.litNo (litStep_none hl) ?_ ?_)))) hb <;> rw [hK]
  · rcases Nat.lt_or_eq_of_le hi with h | h
    · exact allowed_low.lit h
    · rw [h]
      refine x72.lit fun h0 => ?_
      rcases hcc with h1 | h1 | h1
      · exact absurd h1 h0
      · exact h1
      · omega
  · intro h
    obtain ⟨rfl, h1, h2, h3⟩ := hh h
    rw [h1]
    exact tagWeak_lit ((x72.inTag h2).trans (h3 _))

/-! ## Await blocks (sec-await-block-syntax) -/

/-- An inline `then` or `catch` whose value is not read (await.pattern): the failure is that of the
    white space or of the pattern. -/
theorem TagCtx.jinline (x : TagCtx S pm k j fs) (hc : WsRun S i e) (he : e ≤ pm)
    (hn : S[e]? ≠ some 125) (hb : ∀ s, TagCtx S pm k j s → J S X 𝒫 𝒯 s (.seq (.ref 1) (.seq (.ext .pattern) (.ref 0)))
      i Γ none true) : J S X 𝒫 𝒯 fs (.ref 81) i Γ none true := by
  have x81 : TagCtx S pm k j ((81, i) :: fs) := neutral_ok rfl rfl x
  exact .refN r81 ((J.choiceR (h₁ := false) (h₂ := true) ((J.seq (h₂ := false) (x81.jws hc he)
    (.andNo (lit_norun (litAt_head hn)))).flag (by simp)) (hb _ x81)).flag (by simp))

end SvelteSyntax.Pkg09ControlFlow01
