/-
  Annex D.4 (SvelteSyntax), work package 09-control-flow-01: opening tags that are not read
  (block.expression, each.pattern, each.index-identifier, await.pattern) and the end of the source
  text inside a continuation tag (block.eof-in-tag).
-/
import SvelteSyntax.Pkg09ControlFlow01Clause

namespace SvelteSyntax.Pkg09ControlFlow01

open SvelteCore SvelteSyntax SvelteSyntax.Generated SvelteSyntax.Errors SvelteSyntax.Full
  SvelteSyntax.RowsFail SvelteSyntax.Pkg00Front01

variable {S : Array Nat} {X : Ext} {D : DeclOracle} {stk fs : Stk} {i j j₀ k pm t u e : Nat}
  {c : String} {Γ : Env} {ts : Bool} {XTs : Option Ext} {ex : Expected} {h : Bool} {a b : Expr}
  {r : Option (Nat × Env)} {L : Level}

local notation "𝒫" => Allowed S X D ts pm c
local notation "𝒯" => Gives S X ts pm c

/-! ## The opening tag of an each block after its expression -/

/-- The context of an each block that is read, or that is not there (sec-each-block-syntax): the text at
    `i` is not `as`, or it is `as`, white space and a pattern; `e` is where the index may begin. -/
inductive ContextRead (S : Array Nat) (X : Ext) (i : Nat) : Nat → Prop
  | absent : S[i]? ≠ some 97 → ContextRead S X i i
  | read {i₁ e : Nat} : litAt S false [97, 115] i = true → i + 2 < i₁ → WsRun S (i + 2) i₁ →
      X .pattern i₁ = some e → ContextRead S X i e

/-- The index of an each block that is read, or that is not there: no `,` at the end `v` of the white
    space, or `,`, optional white space and an identifier. -/
inductive IndexRead (S : Array Nat) (X : Ext) (i : Nat) : Nat → Prop
  | absent {v : Nat} : WsRun S i v → S[v]? ≠ some 44 → IndexRead S X i i
  | read {v i₁ e : Nat} : WsRun S i v → S[v]? = some 44 → WsRun S (v + 1) i₁ →
      Match grammar S X (.ref NT.Identifier) i₁ [] (some (e, [])) → IndexRead S X i e

/-- What is wrong in the opening tag of an each block from the end `i` of the white space after its
    expression (sec-each-block-syntax), with the position and the code. -/
inductive EachBad (S : Array Nat) (X : Ext) (ts : Bool) (i : Nat) : Nat → String → Prop
  /-- neither `as`, `,`, `(` nor `}` follows the expression (block.expression) -/
  | extra : litAt S false [97, 115] i = false → S[i]? ≠ some 44 → S[i]? ≠ some 40 → S[i]? ≠ some 125 →
      EachBad S X ts i (i + litFailAt S [97, 115] false i) "expected_token"
  /-- the white space or the pattern after `as` (each.pattern) -/
  | context {q : Nat} {c : String} : litAt S false [97, 115] i = true → ValueBad S X ts (i + 2) q c →
      EachBad S X ts i q c
  /-- the identifier after `,` (each.index-identifier) -/
  | index {e v q : Nat} {c : String} : ContextRead S X i e → WsRun S e v → S[v]? = some 44 →
      WsRun S (v + 1) q → IdentCode S X q [] c → EachBad S X ts i q c
  /-- neither `(` nor `}` follows the context and the index (also a second `,`) -/
  | rest {e f v : Nat} : ContextRead S X i e → IndexRead S X e f → WsRun S f v → i < v →
      S[v]? ≠ some 40 → S[v]? ≠ some 125 → EachBad S X ts i v "expected_token"
  /-- the expression of the key (block.expression) -/
  | key {e f v q : Nat} : ContextRead S X i e → IndexRead S X e f → WsRun S f v → S[v]? = some 40 →
      WsRun S (v + 1) q → X .expression q = none → EachBad S X ts i q "js_parse_error"
  /-- something other than `)` after the expression of the key -/
  | keyEnd {e f v i₁ i₂ q : Nat} : ContextRead S X i e → IndexRead S X e f → WsRun S f v → S[v]? = some 40 →
      WsRun S (v + 1) i₁ → X .expression i₁ = some i₂ → WsRun S i₂ q → S[q]? ≠ some 41 →
      EachBad S X ts i q "expected_token"
  /-- something other than `}` after the key -/
  | keyRest {e f v i₁ i₂ i₃ q : Nat} : ContextRead S X i e → IndexRead S X e f → WsRun S f v →
      S[v]? = some 40 → WsRun S (v + 1) i₁ → X .expression i₁ = some i₂ → WsRun S i₂ i₃ → S[i₃]? = some 41 →
      WsRun S (i₃ + 1) q → S[q]? ≠ some 125 → EachBad S X ts i q "expected_token"

theorem ContextRead.le (hA : Answers S X) (x : ContextRead S X i e) : i ≤ e := by
  cases x with
  | absent => exact Nat.le_refl _
  | read _ h1 _ h2 => have := (hA.sound .pattern _ _ h2).1; omega

theorem IndexRead.le (hA : Answers S X) (x : IndexRead S X i e) : i ≤ e := by
  cases x with
  | absent => exact Nat.le_refl _
  | read h1 _ h2 h3 => have := Match.le hA.sound h3 rfl; have := h1.1; have := h2.1; omega

/-- The context, then the rest. -/
theorem ContextRead.apply (hA : Answers S X) (hr : ContextRead S X i e) (x : TagCtx S pm k j fs) (he : e ≤ pm)
    (hb : J S X 𝒫 𝒯 fs (indexPart b) e Γ none h) : J S X 𝒫 𝒯 fs (contextPart b) i Γ none h := by
  cases hr with
  | absent hn =>
    have hl : litAt S false [97, 115] i = false := litAt_head hn
    have h0 : litFailAt S [97, 115] false i = 0 := by
      have := litK_zero (cs := [115]) hn []
      simpa [litK, inStyle] using this
    exact (x.jcontextNone (h' := false) hl (by omega) (.inl h0) (by simp) hb).flag (by simp)
  | read hl h1 hw hp =>
    have := (hA.sound .pattern _ _ hp).1
    exact x.jcontextOk hl hw h1 (by omega) hp hb

/-- The index, then the rest. -/
theorem IndexRead.apply (hA : Answers S X) (hr : IndexRead S X i e) (x : TagCtx S pm k j fs) {v : Nat} (hv : WsRun S e v)
    (he : v ≤ pm) (hb : J S X 𝒫 𝒯 fs (keyPart b) e Γ none h) : J S X 𝒫 𝒯 fs (indexPart b) i Γ none h := by
  have hv1 := hv.1
  cases hr with
  | absent hw hn => cases hw.unique hv; exact x.jindexNone hw he hn hb
  | read hw hc hw' hm =>
    have hlt : ∀ {p q : Nat}, Match grammar S X (.ref 2) p [] (some (q, [])) → p < q := by
      intro p q h
      have h1 := (jidlt hA h)
      exact h1
    exact x.jindexOk hA hw hc hw' (by have := hlt hm; omega) (plain_some rfl hm Γ) (by omega) hb
where
  jidlt {p q : Nat} (hA : Answers S X) (h : Match grammar S X (.ref 2) p [] (some (q, []))) : p < q := by
    obtain ⟨-, Γ', h⟩ := ref_some r2 h
    unfold rule2 at h
    obtain ⟨p1, Γ1, h1, h2⟩ := seq_some h
    have hp1 : p1 = p := by
      generalize hr : some (p1, Γ1) = r at h1
      cases h1 with
      | @not _ _ _ r' _ => cases r' <;> simp at hr; exact hr.1
    subst hp1
    obtain ⟨p2, Γ2, h3, h4⟩ := seq_some h2
    have h5 := Match.le hA.sound h4 rfl
    obtain ⟨-, Γ3, h3⟩ := ref_some r3 h3
    unfold rule3 at h3
    have h6 : p1 < p2 := by
      cases h3 with
      | choiceOk h =>
        have := ext_some h
        have hs := hA.sound .unicodeIDStart _ _ this.1
        rcases Nat.lt_or_eq_of_le hs.1 with h | h
        · exact h
        · cases hs.2.2 h.symm
      | choiceNext _ h3 =>
        cases h3 with
        | choiceOk h => have := (lit1_some h).2.1; omega
        | choiceNext _ h => have := (lit1_some h).2.1; omega
    omega

theorem IdentCode.env {c : String} (x : IdentCode S X i [] c) (Γ : Env) : IdentCode S X i Γ c := by
  cases x with
  | reserved h =>
    obtain ⟨⟨p, Γ'⟩, h⟩ := h
    exact .reserved ⟨_, (plain_env h rfl Γ).1⟩
  | start h1 h2 => exact .start (plain_none rfl h1 Γ) (plain_none rfl h2 Γ)

/-- What is wrong is after the expression, and at or before the end of the source text. -/
theorem EachBad.le (hA : Answers S X) (x : EachBad S X ts i pm c) : i ≤ pm := by
  cases x with
  | extra => omega
  | context _ h => have := h.le; omega
  | index h1 h2 _ h3 _ => have := h1.le hA; have := h2.1; have := h3.1; omega
  | rest _ _ _ h _ _ => omega
  | key h1 h2 h3 _ h4 _ => have := h1.le hA; have := h2.le hA; have := h3.1; have := h4.1; omega
  | keyEnd h1 h2 h3 _ h4 h5 h6 _ =>
    have := h1.le hA; have := h2.le hA; have := h3.1; have := h4.1; have := h6.1
    have := (hA.sound .expression _ _ h5).1; omega
  | keyRest h1 h2 h3 _ h4 h5 h6 _ h7 _ =>
    have := h1.le hA; have := h2.le hA; have := h3.1; have := h4.1; have := h6.1; have := h7.1
    have := (hA.sound .expression _ _ h5).1; omega

theorem not_ws_lit {d : Nat} (hd : S[i]? = some d) (h : isWs d = false) : WsRun S i i :=
  ⟨Nat.le_refl _, fun _ h1 h2 => by omega, not_ws hd h⟩

/-- **The opening tag of an each block after its expression** (sec-each-block-syntax). -/
theorem TagCtx.jeach (hA : Answers S X) (x : TagCtx S pm k j fs) (hk : blockTags.contains k = true)
    (hi : Inside S pm k j) (hnw : ¬ WsAt S i) (hv : EachBad S X ts i pm c) :
    J S X 𝒫 𝒯 fs (contextPart b) i Γ none true := by
  have hrun : WsRun S i i := ⟨Nat.le_refl _, fun _ h1 h2 => by omega, hnw⟩
  cases hv with
  | extra hl h1 h2 h3 =>
    by_cases h0 : litFailAt S [97, 115] false i = 0
    · refine (x.jcontextNone (h' := false) (h := true) hl (Nat.le_refl _) (.inl h0) (by simp) (x.jindexNone hrun (by omega) h1
        (x.jkeyNone hrun (by omega) h2 h3 (fun _ => ⟨by omega, hk, hi, rfl⟩)))).flag (by simp)
    · exact (x.jcontextNone (h' := true) (h := false) hl (Nat.le_refl _) (.inr (.inl rfl)) (fun _ => ⟨rfl, rfl, hk, hi⟩)
        (x.jindexNone hrun (by omega) h1 (x.jkeyNone hrun (by omega) h2 h3 (by simp)))).flag (by simp)
  | context hl hb =>
    exact x.jcontextBad hl (by have := hb.le; omega) (fun s hs => hs.jcontextValue hk hi hb)
  | index h1 h2 h3 h4 h5 =>
    exact h1.apply hA x (by have := h2.1; have := h4.1; omega) (x.jindexBad hk hi h2 h3 h4 (h5.env Γ))
  | rest h1 h2 h3 _ h5 h6 =>
    refine h1.apply hA x ?_ (h2.apply hA x h3 (Nat.le_refl _) (x.jkeyNone h3 (Nat.le_refl _) h5 h6 (fun _ => ⟨rfl, hk, hi, rfl⟩)))
    have := h2.le hA; have := h3.1; omega
  | key h1 h2 h3 h4 h5 h6 =>
    have h7 := h5.1
    refine h1.apply hA x ?_ (h2.apply hA x h3 (by omega) (x.jkeyBad h3 (by omega) h4 fun s hs => ?_))
    · have := h2.le hA; have := h3.1; omega
    · exact (J.seq (h₂ := true) (hs.jws h5 (Nat.le_refl _)) (.seqNo (hs.jext hk rfl (by simp) h6 h5.2.2 hi))).flag (by simp)
  | keyEnd h1 h2 h3 h4 h5 h6 h7 h8 =>
    have h9 := h5.1
    have h10 := h7.1
    have h11 := (hA.sound .expression _ _ h6).1
    refine h1.apply hA x ?_ (h2.apply hA x h3 (by omega) (x.jkeyBad h3 (by omega) h4 fun s hs => ?_))
    · have := h2.le hA; have := h3.1; omega
    · exact (J.seq (h₂ := true) (hs.jws h5 (by omega)) (.seq (h₁ := false) (h₂ := true) (.ext h6)
        (.seq (h₁ := false) (h₂ := true) (hs.jws h7 (Nat.le_refl _)) (hs.jhead h8 (Nat.le_refl _)
          (fun _ => ⟨rfl, hk, hi, rfl⟩))))).flag (by simp)
  | @keyRest e f v i₁ i₂ i₃ _ h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 =>
    have g1 := h5.1
    have g2 := h7.1
    have g3 := (hA.sound .expression _ _ h6).1
    have g4 := h9.1
    refine h1.apply hA x ?_ (h2.apply hA x h3 (by omega) ?_)
    · have := h2.le hA; have := h3.1; omega
    · have x74 : TagCtx S pm k j ((74, f) :: fs) := neutral_ok rfl rfl x
      exact (J.seq (h₁ := false) (h₂ := true) (.optYes (.refS r74 ((J.seq (h₂ := false) (x74.jws h3 (by omega))
        (.seq (h₁ := false) (h₂ := false) (jlit1 h4) (.seq (h₁ := false) (h₂ := false) (x74.jws h5 (by omega))
        (.seq (h₁ := false) (h₂ := false) (.ext h6) (.seq (h₁ := false) (h₂ := false) (x74.jws h7 (by omega))
          (jlit1 h8)))))).flag (by simp))))
        (x.jend h9 (Nat.le_refl _) h10 (fun _ => ⟨rfl, hk, hi, rfl⟩))).flag (by simp)

/-! ## The opening tag of an await block after its expression -/

/-- What is wrong in the opening tag of an await block from the end `i` of the white space after its
    expression (sec-await-block-syntax), with the position and the code. -/
inductive AwaitBad (S : Array Nat) (X : Ext) (ts : Bool) (i : Nat) : Nat → String → Prop
  /-- neither `then`, `catch` nor `}` follows the expression (block.expression) -/
  | extra : S[i]? ≠ some 125 → litAt S false kThen' i = false → litAt S false kCatch' i = false →
      AwaitBad S X ts i (i + max (litFailAt S kThen' false i) (litFailAt S kCatch' false i)) "expected_token"
  /-- the value after `then` or `catch` (await.pattern) -/
  | value {kw : List Nat} {q : Nat} {c : String} : kw = kThen' ∨ kw = kCatch' → litAt S false kw i = true →
      NotEmptyValue S (i + kw.length) → ValueBad S X ts (i + kw.length) q c → AwaitBad S X ts i q c
  /-- something other than `}` after the value -/
  | rest {kw : List Nat} {i₁ i₂ q : Nat} : kw = kThen' ∨ kw = kCatch' → litAt S false kw i = true →
      i + kw.length < i₁ → WsRun S (i + kw.length) i₁ → S[i₁]? ≠ some 125 → X .pattern i₁ = some i₂ →
      WsRun S i₂ q → i₁ < q → S[q]? ≠ some 125 → AwaitBad S X ts i q "expected_token"

theorem AwaitBad.le (x : AwaitBad S X ts i pm c) : i ≤ pm := by
  cases x with
  | extra => omega
  | value _ _ _ h => have := h.le; omega
  | rest _ _ h1 _ _ _ _ h2 _ => omega

theorem TagCtx.jawait (x : TagCtx S pm k j fs) (hk : blockTags.contains k = true)
    (hi : Inside S pm k j) (hv : AwaitBad S X ts i pm c) : J S X 𝒫 𝒯 fs (.ref 80) i Γ none true := by
  cases hv with
  | extra h1 h2 h3 => exact x.jrestNone rfl hk hi h1 h2 h3 rfl
  | value hkw hl hn hb =>
    have hle := hb.le
    rcases hkw with rfl | rfl
    · exact x.jthen hl (by simp [kThen'] at hle; omega) fun s b hs => .seqNo (hs.jinlineBad hk hi hb hn)
    · exact x.jcatch hl (by simp [kCatch'] at hle; omega) fun s b hs => .seqNo (hs.jinlineBad hk hi hb hn)
  | rest hkw hl h1 h2 h3 h4 h5 h6 h7 =>
    have go : ∀ s b, TagCtx S pm k j s → J S X (Allowed S X D ts pm "expected_token") (Gives S X ts pm "expected_token") s
        (.seq (.ref 81) (.seq (.lit [125] false) b)) _ Γ none true := fun s b hs =>
      (J.seq (h₂ := true) (hs.jinlineOk h2 h1 h6 h3 h4 h5 (Nat.le_refl _)) (.seqNo (hs.jhead h7 (Nat.le_refl _)
        (fun _ => ⟨rfl, hk, hi, rfl⟩)))).flag (by simp)
    rcases hkw with rfl | rfl
    · exact x.jthen hl (by omega) go
    · exact x.jcatch hl (by omega) go

/-! ## The end of the source text in a continuation tag -/

theorem litAt_bound {cs : List Nat} (hl : litAt S false cs i = true) (hi : i ≤ S.size) : i + cs.length ≤ S.size := by
  cases cs with
  | nil => simpa using hi
  | cons d cs =>
    have := litAt_get hl cs.length (by simp)
    have := (Array.getElem?_eq_some_iff.mp this).1
    simp only [List.length_cons]; omega

theorem gives_eof (x : TagCtx S pm k t fs) (hw : WsRun S (t + 1) u) (hu : u < pm) (hp : pm = S.size)
    (hk : [NT.IfBlockElseIf, NT.IfBlockElse, NT.EachBlockElse, NT.AwaitBlockThen, NT.AwaitBlockCatch].contains k = true)
    {cs : List Nat} {m : Nat} : Gives S X ts pm "expected_token" fs pm (.lit cs m) := by
  refine ⟨rfl, .inr ⟨rfl, ?_⟩⟩
  have h : eofInClause S pm ⟨.lit cs m, fs⟩ = true := by
    unfold eofInClause
    simp only [x.tag, hk, markerOf_eq hw]
    simp [hp, hp ▸ hu]
  unfold tagWeak
  rw [h, Bool.or_true]
  rfl

/-- A part of a clause keyword at the end of the source text. -/
theorem TagCtx.jpart (x : TagCtx S pm k t fs) {cs : List Nat} (hb : S[t]? = some 123) (hw : WsRun S (t + 1) u)
    (hu : u < pm) (hp : pm = S.size)
    (hk : [NT.IfBlockElseIf, NT.IfBlockElse, NT.EachBlockElse, NT.AwaitBlockThen, NT.AwaitBlockCatch].contains k = true)
    (hl : litAt S false cs u = false) (hc : c = "expected_token") :
    J S X 𝒫 𝒯 fs (.seq (.lit [123] false) (.seq (.ref 0) (.seq (.lit cs false) b))) t Γ none
      (decide (u + litFailAt S cs false u = pm)) := by
  have hK : litK S fs cs false u = litFailAt S cs false u := by simp [litK, x.base.style]
  obtain ⟨h1, h2, -⟩ := litFailAt_first (litStep_none hl)
  have h3 := litAt_bound h2 (by omega)
  rw [List.length_take, Nat.min_eq_left (Nat.le_of_lt h1)] at h3
  refine (J.seq (h₂ := decide (u + litFailAt S cs false u = pm)) (jlit1 hb) (.seq (h₁ := false)
    (h₂ := decide (u + litFailAt S cs false u = pm)) (x.jws hw (by omega)) (.seqNo
    (.litNo (litStep_none hl) ?_ ?_)))).flag (by simp) <;> rw [hK]
  · rcases Nat.lt_or_eq_of_le (Nat.le_trans h3 (Nat.le_of_eq hp.symm)) with h | h
    · exact allowed_low.lit h
    · rw [h]; exact x.lit fun _ => hc
  · intro h
    rw [of_decide_eq_true h, hc]
    exact gives_eof x hw hu hp hk

/-- The clause keywords that the open block still allows (sec-if-block-syntax, sec-each-block-syntax,
    sec-await-block-syntax). -/
def clauseKws : Level → List (List Nat)
  | .ifMain | .eachMain => [kElse]
  | .awaitBoth => [kThen, kCatch]
  | .awaitThen => [kThen]
  | .awaitCatch => [kCatch]
  | _ => []

/-- **The end of the source text in a clause keyword** (block.eof-in-tag). -/
theorem eof_clause_kw (hA : Answers S X) (hx : At S X D t L Γ j₀ t t) {kw : List Nat} (hkw : kw ∈ clauseKws L)
    (hb : S[t]? = some 123) (hw : WsRun S (t + 1) u) (hu : S[u]? = some 58)
    (hl : litAt S false kw u = false) (hp : u + litFailAt S kw false u = S.size) :
    Rejected S X XTs D "expected_token" S.size := by
  have hus := (Array.getElem?_eq_some_iff.mp hu).1
  have hL : Low S X D S.size (Allowed S X D XTs.isNone S.size "expected_token") := allowed_low
  cases L with
  | ifMain =>
    simp only [clauseKws, List.mem_singleton] at hkw; subst hkw
    refine in_clause_tag hA hx rfl hb hw hu hus fun s hs => .optNo (.refN r67 ?_)
    have hs' : Base S.size ((67, t) :: s) := hs.push (okFrame_other rfl)
    exact (J.choiceR (.refN r68 ((clause_ctx (S := S) (t := t) (k := 68) hs' rfl rfl rfl).jpart hb hw hus rfl rfl hl rfl))
      (.refN r69 ((clause_ctx (S := S) (t := t) (k := 69) hs' rfl rfl rfl).jpart hb hw hus rfl rfl hl rfl))).flag
        (fun _ => by
        first | exact decide_eq_true hp | (simp only [Bool.or_eq_true, decide_eq_true_eq]; exact .inl hp))
  | eachMain =>
    simp only [clauseKws, List.mem_singleton] at hkw; subst hkw
    exact in_clause_tag hA hx rfl hb hw hu hus fun s hs => .optNo ((J.refN r75
      ((clause_ctx (S := S) (t := t) (k := 75) hs rfl rfl rfl).jpart hb hw hus rfl rfl hl rfl)).flag (fun _ => by
        first | exact decide_eq_true hp | (simp only [Bool.or_eq_true, decide_eq_true_eq]; exact .inl hp)))
  | awaitThen =>
    simp only [clauseKws, List.mem_singleton] at hkw; subst hkw
    exact in_clause_tag hA hx rfl hb hw hu hus fun s hs => .optNo ((J.refN r82
      ((clause_ctx (S := S) (t := t) (k := 82) hs rfl rfl rfl).jpart hb hw hus rfl rfl hl rfl)).flag (fun _ => by
        first | exact decide_eq_true hp | (simp only [Bool.or_eq_true, decide_eq_true_eq]; exact .inl hp)))
  | awaitCatch =>
    simp only [clauseKws, List.mem_singleton] at hkw; subst hkw
    exact in_clause_tag hA hx rfl hb hw hu hus fun s hs => .optNo ((J.refN r83
      ((clause_ctx (S := S) (t := t) (k := 83) hs rfl rfl rfl).jpart hb hw hus rfl rfl hl rfl)).flag (fun _ => by
        first | exact decide_eq_true hp | (simp only [Bool.or_eq_true, decide_eq_true_eq]; exact .inl hp)))
  | awaitBoth =>
    simp only [clauseKws, List.mem_cons, List.not_mem_nil, or_false] at hkw
    -- the other keyword is not read either: the text ends where this one fails
    have oth : ∀ {c1 c2 : Nat} {l1 l2 : List Nat}, c1 ≠ c2 → litAt S false (58 :: c1 :: l1) u = false →
        u + litFailAt S (58 :: c1 :: l1) false u = S.size → litAt S false (58 :: c2 :: l2) u = false := by
      intro c1 c2 l1 l2 hne h1 h2
      cases h : litAt S false (58 :: c2 :: l2) u with
      | false => rfl
      | true =>
        have h3 := (litAt_cons.mp (litAt_cons.mp h).2).1
        have h4 := litK_diff h1 (m := 1) (by simp) (by simpa [h3] using fun h => hne h.symm) []
        simp only [litK, inStyle, List.any_nil, Bool.false_eq_true, ite_false] at h4
        have := (Array.getElem?_eq_some_iff.mp h3).1
        omega
    have both : litAt S false kThen u = false ∧ litAt S false kCatch u = false := by
      rcases hkw with rfl | rfl
      · exact ⟨hl, oth (by simp) hl hp⟩
      · exact ⟨oth (by simp) hl hp, hl⟩
    refine in_clause_tag hA hx rfl hb hw hu hus fun s hs => .optNo ((J.choiceR (.seqNo (.refN r82
      ((clause_ctx (S := S) (t := t) (k := 82) hs rfl rfl rfl).jpart hb hw hus rfl rfl both.1 rfl))) (.seqNo (.refN r83
      ((clause_ctx (S := S) (t := t) (k := 83) hs rfl rfl rfl).jpart hb hw hus rfl rfl both.2 rfl)))).flag ?_)
    intro _
    simp only [Bool.or_eq_true, decide_eq_true_eq]
    rcases hkw with rfl | rfl
    · exact .inl hp
    · exact .inr hp
  | _ => cases hkw

/-- `{:else if` begins only after white space. -/
theorem not_inside_else (hw : WsRun S (t + 1) u) (hn : ¬ WsAt S (u + 5)) (x : TagCtx S pm 68 t fs) :
    inTag S pm ⟨ex, fs⟩ = false := by
  have h1 : elseIfStart S u = none := by
    unfold elseIfStart
    have : skipWsFrom S S.size (u + 5) = u + 5 := skipWs_eq ⟨Nat.le_refl _, fun _ h1 h2 => by omega, hn⟩
    simp only [this]
    simp
  unfold inTag
  simp only [x.tag, markerOf_eq hw, h1, Option.any_none]
  rfl

/-- **The end of the source text after `{:else`** (block.eof-in-tag): `}` is missing. -/
theorem eof_else (hA : Answers S X) (hx : At S X D t L Γ j₀ t t) (hL : L = .ifMain ∨ L = .eachMain)
    (hb : S[t]? = some 123) (hw : WsRun S (t + 1) u) (hl : litAt S false kElse u = true)
    (hw1 : WsRun S (u + 5) S.size) : Rejected S X XTs D "expected_token" S.size := by
  have hle := hw1.1
  have hu := (litAt_cons.mp hl).1
  have hend : ∀ d, S[S.size]? ≠ some d := fun d h => by simp at h
  have brace : ∀ {k : Nat} {s : Stk} {b : Expr}, TagCtx S S.size k t s →
      [NT.IfBlockElseIf, NT.IfBlockElse, NT.EachBlockElse, NT.AwaitBlockThen, NT.AwaitBlockCatch].contains k = true →
      J S X (Allowed S X D XTs.isNone S.size "expected_token") (Gives S X XTs.isNone S.size "expected_token") s
        (.seq (.ref 0) (.seq (.lit [125] false) b)) (u + 5) Γ none true := by
    intro k s b x hk
    refine (J.seq (h₂ := true) (x.jws hw1 (Nat.le_refl _)) (.seqNo (.litNo (litStep_none (litAt_head (hend _))) ?_ ?_))).flag (by simp)
      <;> rw [litK_zero (hend _)]
    · exact x.lit0
    · exact fun _ => gives_eof x hw (by omega) rfl hk
  rcases hL with rfl | rfl
  · refine in_clause_tag hA hx rfl hb hw hu (by omega) fun s hs => .optNo (.refN r67
      ((J.choiceR (h₁ := false) (h₂ := true) ?_ ?_).flag (by simp)))
    · have hs' : Base S.size ((67, t) :: s) := hs.push (okFrame_other rfl)
      have x := clause_ctx (S := S) (t := t) (k := 68) hs' rfl rfl rfl
      refine .refN r68 (x.jtag hb hw hl (by omega) ?_)
      rcases Nat.lt_or_eq_of_le hle with hlt | heq
      · exact (J.seq (h₂ := false) (x.jreq hw1 hlt (Nat.le_refl _)) (.seqNo (x.jhead (hend _) (Nat.le_refl _) (by simp)))).flag (by simp)
      · show J S X _ _ _ _ (u + 5) Γ none false
        have hn : ¬ WsAt S (u + 5) := by rw [heq]; exact hw1.2.2
        refine .seqNo (jreqNo hn ?_ (by simp))
        rw [heq]
        have x1 : TagCtx S S.size 68 t ((1, S.size) :: (68, t) :: (67, t) :: s) := neutral_ok rfl rfl x
        refine allowed_at (.inl ?_) (declOk_of fun _ h => by cases h)
        rw [x1.code (by simp)]
        unfold tagStrong
        rw [not_inside_else hw hn x1]
        rfl
    · have hs' : Base S.size ((67, t) :: s) := hs.push (okFrame_other rfl)
      have x := clause_ctx (S := S) (t := t) (k := 69) hs' rfl rfl rfl
      exact .refN r69 (x.jtag hb hw hl (by omega) (brace x rfl))
  · refine in_clause_tag hA hx rfl hb hw hu (by omega) fun s hs => .optNo ?_
    have x := clause_ctx (S := S) (t := t) (k := 75) hs rfl rfl rfl
    exact .refN r75 (x.jtag hb hw hl (by omega) (brace x rfl))

/-- **The end of the source text after `{:else i`** (block.eof-in-tag). -/
theorem eof_else_i (hA : Answers S X) (hx : At S X D t .ifMain Γ j₀ t t) {w : Nat}
    (hb : S[t]? = some 123) (hw : WsRun S (t + 1) u) (hl : litAt S false kElse u = true)
    (hw1 : WsRun S (u + 5) w) (hlt : u + 5 < w) (hi : S[w]? = some 105) (hs : S.size = w + 1) :
    Rejected S X XTs D "expected_token" S.size := by
  have hu := (litAt_cons.mp hl).1
  have hl2 : litAt S false [105, 102] w = false := by
    cases h : litAt S false [105, 102] w with
    | false => rfl
    | true => have := (Array.getElem?_eq_some_iff.mp (litAt_cons.mp (litAt_cons.mp h).2).1).1; omega
  have hK : litFailAt S [105, 102] false w = 1 := by
    obtain ⟨h1, -, h3⟩ := litFailAt_first (litStep_none hl2)
    simp only [List.length_cons, List.length_nil] at h1
    apply Classical.byContradiction
    intro hn
    have h0 : litFailAt S [105, 102] false w = 0 := by omega
    rw [h0, Nat.zero_add, List.take_succ_cons, List.take_zero,
      show litAt S false [105] w = true from litAt_cons.mpr ⟨hi, rfl⟩] at h3
    cases h3
  refine in_clause_tag hA hx rfl hb hw hu (by omega) fun s hs => .optNo (.refN r67
    ((J.choiceR (h₁ := true) (h₂ := false) ?_ ?_).flag (by simp)))
  · have hs' : Base S.size ((67, t) :: s) := hs.push (okFrame_other rfl)
    have x := clause_ctx (S := S) (t := t) (k := 68) hs' rfl rfl rfl
    refine .refN r68 (x.jtag hb hw hl (by omega) ((J.seq (h₂ := true) (x.jreq hw1 hlt (by omega))
      (.seqNo (.litNo (litStep_none hl2) ?_ ?_))).flag (by simp)))
      <;> rw [show litK S ((68, t) :: (67, t) :: s) [105, 102] false w = 1 by simp [litK, x.base.style, hK],
        show w + 1 = S.size by omega]
    · exact x.lit fun _ => rfl
    · exact fun _ => gives_eof x hw (by omega) rfl rfl
  · have hs' : Base S.size ((67, t) :: s) := hs.push (okFrame_other rfl)
    have x := clause_ctx (S := S) (t := t) (k := 69) hs' rfl rfl rfl
    exact .refN r69 (x.jtag hb hw hl (by omega) (x.jend hw1 (by omega) (by rw [hi]; simp) (by simp)))

end SvelteSyntax.Pkg09ControlFlow01
