/-
  Annex D.4 (SvelteSyntax), work package 14-element-directives-02: an element whose start tag cannot
  be read past an item at `q` that begins with `{` does not match (sec-elements-syntax), for every
  kind of element, and then neither does the open construct around it. The proofs follow those of
  `Pkg09ControlFlow01Dead.lean` and `Pkg09ControlFlow01Invalid.lean` for a `>` and a `=` at `q`; the
  property `P` of the failures and the farthest position `pm` are arbitrary here.
-/
import SvelteSyntax.Pkg14ElementDirectives02Code

namespace SvelteSyntax.Pkg14ElementDirectives02

open SvelteCore SvelteSyntax SvelteSyntax.Generated SvelteSyntax.Errors SvelteSyntax.Full
  SvelteSyntax.RowsFail SvelteSyntax.Pkg00Front01 SvelteSyntax.Pkg09ControlFlow01

variable {S : Array Nat} {X : Ext} {D : DeclOracle} {P T : FailProp} {stk : Stk} {i j k pm t : Nat}
  {Γ Γ₁ : Env} {r : Option (Nat × Env)} {h h₁ h₂ : Bool} {a b : Expr}

/-- The text of an element at `b` (sec-elements-syntax): `<`, a name, and a `{` after it before `g`. -/
def NameAt (S : Array Nat) (b g : Nat) : Prop :=
  S[b]? = some 60 ∧ (∃ c, S[b + 1]? = some c ∧ c ≠ 47) ∧ ∃ q, b < q ∧ q < g ∧ S[q]? = some 123

theorem NameAt.lt {b g : Nat} (x : NameAt S b g) : b + 1 ≤ g ∧ b < S.size := by
  obtain ⟨h, -, q, h1, h2, -⟩ := x
  exact ⟨by omega, (Array.getElem?_eq_some_iff.mp h).1⟩

/-- At an element, no closing or continuation tag of a block is read (sec-blocks-syntax). -/
theorem open_tag (hL : Low S X D pm P) {b' : Nat} (x : NameAt S b' pm) {k c : Nat} {cs : List Nat}
    {e : Expr} (hk : grammar.rules[k]? = some (.seq (.lit [123] false) (.seq (.ref 0)
      (.seq (.lit (c :: cs) false) e)))) (_hc : c ≠ 35) :
    J S X P T stk (.ref k) b' Γ none false := by
  obtain ⟨h, -, q, h1, h3, -⟩ := x
  exact brace_no hk (hL.here (by omega)) (by rw [h]; simp)

/-- At an element, no end tag is read (sec-elements-syntax). -/
theorem open_slash (hL : Low S X D pm P) {b' : Nat} (x : NameAt S b' pm) {cs : List Nat} :
    litAt S false (60 :: 47 :: cs) b' = false ∧
      J S X P T stk (.lit (60 :: 47 :: cs) false) b' Γ none false := by
  obtain ⟨h, ⟨c, hc, h47⟩, q, h1, h3, -⟩ := x
  have hf : litAt S false (60 :: 47 :: cs) b' = false := by
    cases hl : litAt S false (60 :: 47 :: cs) b' with
    | false => rfl
    | true =>
      have := (litAt_cons.mp (litAt_cons.mp hl).2).1
      rw [hc] at this; cases this; exact absurd rfl h47
  refine ⟨hf, .litNo (litStep_none hf) (hL.lit ?_) (by simp)⟩
  have hk : litK S stk (60 :: 47 :: cs) false b' ≤ 1 := by
    unfold litK
    split
    · omega
    · obtain ⟨-, h2, -⟩ := litFailAt_first (litStep_none hf)
      apply Classical.byContradiction
      intro hn
      obtain ⟨m, hm⟩ : ∃ m, litFailAt S (60 :: 47 :: cs) false b' = m + 2 :=
        ⟨litFailAt S (60 :: 47 :: cs) false b' - 2, by omega⟩
      rw [hm, List.take_succ_cons, List.take_succ_cons, litAt_cons, litAt_cons] at h2
      have := h2.2.1
      rw [hc] at this; cases this; exact h47 rfl
  omega

theorem open_endTag (hL : Low S X D pm P) {b' : Nat} (x : NameAt S b' pm) :
    J S X P T stk (.ref 24) b' Γ none false := .refN r24 (.seqNo (open_slash hL x).2)

/-- At an element, nothing that follows the content of the level is read (`Level.clauses`, `Level.close`). -/
theorem open_end (hL : Low S X D pm P) {L : Level} {b' : Nat} (x : NameAt S b' pm)
    (he : Enter S X L Γ b') (s₂ s₃ : Stk) : EndDead S X P T L s₂ s₃ b' Γ false := by
  have hs : ∀ cs, J S X P T s₃ (.lit (60 :: 47 :: cs) false) b' Γ none false :=
    fun cs => (open_slash hL x).2
  have hm := mismatched_no (P := P) (T := T) (X := X) (stk := s₃) (Γ := Γ)
    (open_slash (X := X) (T := T) (stk := s₃) (Γ := Γ) hL x (cs := [])).1
  have hend := open_endTag (stk := s₃) (Γ := Γ) (T := T) hL x
  have w : ∀ {c : Expr}, L.clauses = none → L.close = some c →
      J S X P T s₃ c b' Γ none false → EndDead S X P T L s₂ s₃ b' Γ false := by
    intro c h1 h2 h3
    exact ⟨b', false, false, by rw [h1]; exact ⟨rfl, rfl⟩, by rw [h2]; exact h3, rfl⟩
  have w2 : ∀ {c c' : Expr}, L.clauses = some (.opt c') → L.close = some c →
      J S X P T s₂ c' b' Γ none false → J S X P T s₃ c b' Γ none false →
      EndDead S X P T L s₂ s₃ b' Γ false := by
    intro c c' h1 h2 h3 h4
    exact ⟨b', false, false, by rw [h1]; exact .optNo h3, by rw [h2]; exact h4, rfl⟩
  cases L with
  | root => exact ⟨b', false, false, ⟨rfl, rfl⟩, ⟨by have := x.lt; omega, rfl⟩, rfl⟩
  | options => exact w rfl rfl (.seqNo (hs _))
  | tagged => exact w rfl rfl hend
  | plain => exact w rfl rfl (.choiceR (h₁ := false) (h₂ := false) hend hm)
  | fam n => exact w rfl rfl (.choiceR (h₁ := false) (h₂ := false) hend
      (.choiceR (h₁ := false) (h₂ := false) (.andNo he) hm))
  | ifMain =>
    exact w2 rfl rfl (.refN r67 (.choiceR (h₁ := false) (h₂ := false)
      (open_tag hL x r68 (by omega)) (open_tag hL x r69 (by omega)))) (open_tag hL x r70 (by omega))
  | ifElse => exact w rfl rfl (open_tag hL x r70 (by omega))
  | eachMain => exact w2 rfl rfl (open_tag hL x r75 (by omega)) (open_tag hL x r76 (by omega))
  | eachElse => exact w rfl rfl (open_tag hL x r76 (by omega))
  | key => exact w rfl rfl (open_tag hL x r78 (by omega))
  | snippet => exact w rfl rfl (open_tag hL x r88 (by omega))
  | awaitBoth =>
    exact w2 rfl rfl (.choiceR (h₁ := false) (h₂ := false) (.seqNo (open_tag hL x r82 (by omega)))
      (.seqNo (open_tag hL x r83 (by omega)))) (open_tag hL x r85 (by omega))
  | awaitThen => exact w2 rfl rfl (open_tag hL x r82 (by omega)) (open_tag hL x r85 (by omega))
  | awaitCatch => exact w2 rfl rfl (open_tag hL x r83 (by omega)) (open_tag hL x r85 (by omega))
  | awaitDone => exact w rfl rfl (open_tag hL x r85 (by omega))

/-- At an element that is not a top-level `script` or `style`, neither is read (sec-component-syntax). -/
theorem open_raw (hL : Low S X D pm P) {b' : Nat} (x : NameAt S b' pm)
    (he : Match grammar S X (.ref 7) b' Γ none) :
    J S X P T stk (.ref 9) b' Γ none false ∧ J S X P T stk (.ref 13) b' Γ none false := by
  obtain ⟨h, -, q, h1, h3, h4⟩ := x
  have key : ∀ {k : Nat} {w : List Nat} {e : Expr}, grammar.rules[k]? = some (.seq (.lit w false)
      (.seq (.not (.ref 8)) e)) → (∀ c ∈ w, c ≠ 123) →
      (litAt S false w b' = true → ∃ p, Match grammar S X (.ref 8) (b' + w.length) Γ (some p)) →
      J S X P T stk (.ref k) b' Γ none false := by
    intro k w e hk hw h8
    refine .refN hk ?_
    cases hl : litAt S false w b' with
    | false =>
      exact .seqNo (jlitLow hL hl (q := q) (by omega)
        (fun c hc => by
          have := hw c hc
          rw [h4]; simp only [ne_eq, Option.some.injEq]; omega) (by omega))
    | true =>
      obtain ⟨p, hp⟩ := h8 hl
      have : b' + w.length < pm := by
        apply Classical.byContradiction
        intro hn
        have := litAt_get hl (q - b') (by omega)
        rw [show b' + (q - b') = q by omega] at this
        have hm := hw _ (List.getElem_mem (l := w) (n := q - b') (by omega))
        rw [h4] at this; have := Option.some.inj this; omega
      exact (J.seq (h₂ := false) (jlit hl) (.seqNo (.notNo hp (hL.not this) (by simp)))).flag (by simp)
  have not8 : ∀ {w : List Nat}, litAt S false (60 :: w) b' = true →
      Match grammar S X (.choice (.lit [115, 99, 114, 105, 112, 116] false)
        (.lit [115, 116, 121, 108, 101] false)) (b' + 1) Γ (some (b' + (60 :: w).length, Γ)) →
      ∃ p, Match grammar S X (.ref 8) (b' + (60 :: w).length) Γ (some p) := by
    intro w hl hm
    rcases nameEnd_cases (S := S) (X := X) (b' + (60 :: w).length) Γ with ⟨-, h5⟩ | ⟨-, h5⟩
    · -- then `ComponentRawTextStart` matches
      exfalso
      have h8 : Match grammar S X (.ref 8) (b' + (60 :: w).length) Γ none := by
        have hm8 : Match grammar S X rule8 (b' + (60 :: w).length) Γ _ := .cls
        have hs : ∀ rs, rule8 = .cls true rs → clsStep S true rs (b' + (60 :: w).length) = none := by
          rintro _ ⟨⟩
          unfold clsStep
          cases hc : S[b' + (60 :: w).length]? with
          | none => rfl
          | some c =>
            have hw := h5 c hc
            rw [← inRanges_iff] at hw
            have : inRanges c [(9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (32, 32), (47, 47), (62, 62), (160, 160), (5760, 5760), (8192, 8202), (8232, 8232), (8233, 8233), (8239, 8239), (8287, 8287), (12288, 12288), (65279, 65279)] = true := by
              simp only [inRanges, wsRanges, rule0, List.any_cons, List.any_nil, Bool.or_false, Bool.or_eq_true,
                Bool.and_eq_true, decide_eq_true_eq] at hw ⊢
              omega
            simp [this]
        rw [hs _ rfl] at hm8
        exact .ref r8 hm8
      cases (Match.ref r7 (.seqOk (lit1_run h) (.seqOk hm (.not h8)))).det he
    · exact h5
  refine ⟨key r9 (by decide) (fun hl => not8 hl ?_), key r13 (by decide) (fun hl => not8 hl ?_)⟩
  · exact .choiceOk (lit_run (litAt_cons.mp hl).2)
  · have h5 := (litAt_cons.mp hl).2
    refine .choiceNext (lit_norun ?_) (lit_run h5)
    cases hl' : litAt S false [115, 99, 114, 105, 112, 116] (b' + 1) with
    | false => rfl
    | true => exact absurd (litAt_agree hl' h5) (by decide)

/-- **A content item that cannot be read ends the content** (sec-fragments): at an element that does
    not match, the open construct is not read to its end. -/
theorem level_of_open (hL : Low S X D pm P) {L : Level} {j₀ b' : Nat} (hop : NameAt S b' pm)
    (he : Enter S X L Γ b') (hd : TailDead S X P T pm L Γ b') : LevelDead S X P T pm L Γ j₀ b' := by
  intro s₁ s₂ s₃ h1 h2 h3
  have hd' := hd _ (h1.around j₀)
  refine ⟨b', true, false, .starEnd ?_, open_end hL hop he s₂ s₃, rfl⟩
  cases L with
  | root =>
    obtain ⟨h9, h13⟩ := open_raw (T := T) (stk := (Level.root.content, j₀) :: s₁) hL hop he
    exact (J.choiceR (h₁ := false) (h₂ := true) h9 (.choiceR (h₁ := false) (h₂ := true) h13
      (.seq (h₁ := false) (h₂ := true) (.notOk he) hd'))).flag (by simp)
  | fam n =>
    obtain ⟨e, h₁, h₂, h4, h5, h6⟩ := hd'
    exact (J.seq (.notOk he) (.seq h4 h5)).flag (by simpa using h6)
  | _ => exact hd'

/-- No text, no comment, no block and no tag begins with the `<` of an element (sec-fragments). -/
theorem node_of_open (hL : Low S X D pm P) (hj : j < pm) (hlt : S[j]? = some 60)
    (hcm : litAt S false [60, 33, 45, 45] j = false) {a : Nat}
    (ha : S[a]? = some 123) (hja : j ≤ a)
    (hap : a < pm) (h1 : J S X P T ((21, j) :: (16, j) :: stk) rule21 j Γ none h) :
    J S X P T stk (.ref 16) j Γ none h := by
  have hh : Here S X D P ((16, j) :: stk) j := hL.here hj
  exact .refN r16 ((J.choiceR (h₁ := false) (h₂ := h) (text_no hh (by rw [hlt]; simp))
    (.choiceR (h₁ := false) (h₂ := h) (.refN r18 (.seqNo (jlitLow hL hcm hja (by rw [ha]; simp) hap)))
    ((J.choiceR (h₁ := h) (h₂ := false) (.refN r21 h1) (braces_no hh (by rw [hlt]; simp))).flag
      (h₁ := h) (by simp)))).flag (by simp))

/-- **An element whose start tag is not read past `q` does not match** (sec-elements-syntax), for every
    name but `svelte:options`: `H` says it of the part of the production after `<`. -/
theorem named_open {q : Nat} (hL : Low S X D pm P) (hA : Answers S X) (hlt : S[j]? = some 60) (hcm : litAt S false [60, 33, 45, 45] j = false)
    (ho : Match grammar S X (.seq (.lit [60, 115, 118, 101, 108, 116, 101, 58, 111, 112, 116, 105, 111, 110, 115]
        false) (.not (.ref NT.ComponentTagNameChar))) j Γ none)
    (hq : S[q]? = some 123) (hjq : j < q) (hqt : q < pm)
    (H : ∀ {stk b}, Around pm stk → AfterTag b →
      J S X P T stk (.seq (.capture 0 (.ref 22)) (.seq (.ref 55) b)) (j + 1) Γ none true) :
    NodeDead S X P T pm Γ j := by
  have hjs : j + 1 ≤ S.size := by have := (Array.getElem?_eq_some_iff.mp hlt).1; omega
  -- after `<svelte:options`, the name goes on
  have h8 : litAt S false ([60, 115, 118, 101, 108, 116, 101, 58] ++ [111, 112, 116, 105, 111, 110, 115]) j = true →
      ∃ p, Match grammar S X (.ref 8) (j + 15) Γ (some p) := by
    intro hl
    cases ho with
    | seqFail h => cases (lit_run (X := X) (Γ := Γ) hl).det h
    | seqOk h1 h2 =>
      obtain ⟨-, rfl, rfl⟩ := lit_some h1
      generalize hr : none = r at h2
      cases h2 with
      | @not _ _ _ r' hm =>
        cases r' with
        | none => simp at hr
        | some p => exact ⟨p, hm⟩
  intro stk hs
  have hsn := hs.node (j := j) (by omega)
  have o14 : J S X P T ((21, j) :: (16, j) :: stk) (.ref 14) j Γ none false := by
    refine .refN r14 ?_
    cases hl : litAt S false [60, 115, 118, 101, 108, 116, 101, 58, 111, 112, 116, 105, 111, 110, 115] j with
    | false => exact .seqNo (jlitLow hL hl (q := q) (by omega) (by rw [hq]; simp) (by omega))
    | true =>
      obtain ⟨p, hp⟩ := h8 hl
      have : j + 15 ≤ q := by
        apply Classical.byContradiction
        intro hn
        have := litAt_get hl (q - j) (by simp; omega)
        rw [show j + (q - j) = q by omega, hq] at this
        have hm := List.getElem_mem (l := [60, 115, 118, 101, 108, 116, 101, 58, 111, 112, 116, 105, 111, 110, 115])
          (n := q - j) (by simp; omega)
        rw [← Option.some.inj this] at hm
        simp at hm
      exact (J.seq (h₂ := false) (jlit hl) (.seqNo (.notNo hp (hL.not (by simp; omega)) (by simp)))).flag (by simp)
  have b126 : ∀ k, (k != 64 && k != 13 && (k != 3 && k != 18) && !isConstruct k && k != 16) = true →
      (blockTags.contains k && !contents.contains k) = false →
      J S X P T ((k, j) :: (118, j) :: (21, j) :: (16, j) :: stk) (.ref 126) j Γ none true := fun k h1 h2 =>
    .refN r126 ((J.seq (jlit1 hlt) (H (((hsn.push (f := (118, j)) (okFrame_lt rfl (by omega)) rfl).push
      (okFrame_other h1) h2).push (f := (126, j)) (okFrame_lt rfl (by omega)) rfl) .both)).flag (by simp))
  have far : ∀ {k : Nat}, (∃ w a b, grammar.rules[k]? = some (.seq (.and (.seq (.lit w false) a)) b) ∧
      w.take 8 = 60 :: kSvelte) → litAt S false kSvelte (j + 1) = false →
      ∃ h, J S X P T ((118, j) :: (21, j) :: (16, j) :: stk) (.ref k) j Γ none h ∧ (false = true → h = true) := by
    rintro k ⟨w, a, b, hk, hw⟩ hns
    refine ⟨false, .refN hk (.seqNo (.andNo (.seqFail (lit_norun ?_)))), by simp⟩
    cases hl : litAt S false w j with
    | false => rfl
    | true =>
      rw [← List.take_append_drop 8 w, lit_append, hw] at hl
      rw [(litAt_cons.mp hl.1).2] at hns; cases hns
  have x118 : ∃ h, J S X P T ((21, j) :: (16, j) :: stk) (.ref 118) j Γ none h ∧
      (litAt S false kSvelte (j + 1) = true → h = true) := by
    cases hsv : litAt S false kSvelte (j + 1) with
    | false =>
      obtain ⟨h, h1, -⟩ := or_step (far ⟨_, _, _, r119, rfl⟩ hsv) (or_step (far ⟨_, _, _, r120, rfl⟩ hsv)
        (or_step (far ⟨_, _, _, r121, rfl⟩ hsv) (or_step (far ⟨_, _, _, r122, rfl⟩ hsv) (or_step (far ⟨_, _, _, r123, rfl⟩ hsv)
        (or_step (far ⟨_, _, _, r124, rfl⟩ hsv) (or_step (far ⟨_, _, _, r127, rfl⟩ hsv) (or_step (far ⟨_, _, _, r128, rfl⟩ hsv)
        (or_step (far ⟨_, _, _, r129, rfl⟩ hsv) (far ⟨_, _, _, r125, rfl⟩ hsv)))))))))
      exact ⟨h, .refN r118 h1, by simp⟩
    | true =>
      have hsv' : litAt S false [60, 115, 118, 101, 108, 116, 101, 58] j = true := litAt_cons.mpr ⟨hlt, hsv⟩
      have hopt : Match grammar S X (.seq (.lit [111, 112, 116, 105, 111, 110, 115] false) (.ref 23)) (j + 8) Γ none := by
        cases hl : litAt S false [111, 112, 116, 105, 111, 110, 115] (j + 8) with
        | false => exact .seqFail (lit_norun hl)
        | true =>
          obtain ⟨p, hp⟩ := h8 (lit_append.mpr ⟨hsv', hl⟩)
          rcases nameEnd_cases (S := S) (X := X) (j + 15) Γ with ⟨⟨p', hp'⟩, -⟩ | ⟨hp', -⟩
          · exact (nameEnd_excl hp' hp).elim
          · exact .seqOk (lit_run hl) hp'
      have hlast : ∃ h, J S X P T ((118, j) :: (21, j) :: (16, j) :: stk) (.ref 125) j Γ none h ∧
          (true = true → h = true) :=
        ⟨true, .refN r125 ((J.seq (.andYes (.seqOk (lit_run hsv') (.not hopt))) (b126 125 rfl rfl)).flag (by simp)),
          fun _ => rfl⟩
      obtain ⟨h, h1, h2⟩ := or_step (wrapper r119 fun _ => b126 _ rfl rfl)
        (or_step (wrapper r120 fun _ => b126 _ rfl rfl) (or_step (wrapper r121 fun _ => b126 _ rfl rfl)
        (or_step (wrapper r122 fun _ => b126 _ rfl rfl) (or_step (wrapper r123 fun _ => b126 _ rfl rfl)
        (or_step (wrapper r124 fun _ => b126 _ rfl rfl) (or_step (wrapper r127 fun _ => b126 _ rfl rfl)
        (or_step (wrapper r128 fun _ => b126 _ rfl rfl) (or_step (wrapper r129 fun _ => b126 _ rfl rfl)
        hlast))))))))
      exact ⟨h, .refN r118 h1, fun _ => h2 rfl⟩
  have x117 : ∃ h, J S X P T ((21, j) :: (16, j) :: stk) (.ref 117) j Γ none h ∧
      ((∃ p, Match grammar S X (.ref 29) (j + 1) Γ (some p)) → h = true) := by
    obtain ⟨r, hr⟩ := comp_total (Γ := Γ) hA hjs
    cases r with
    | none =>
      exact ⟨false, .refN r117 ((J.seq (h₂ := false) (jlit1 hlt) (.seqNo (.andNo hr))).flag (by simp)),
        fun ⟨p, hp⟩ => by cases hr.det hp⟩
    | some p =>
      exact ⟨true, .refN r117 ((J.seq (h₂ := true) (jlit1 hlt) (.seq (h₁ := false) (h₂ := true) (.andYes hr)
        (H (hsn.push (f := (117, j)) (okFrame_lt rfl (by omega)) rfl) .both))).flag (by simp)), fun _ => rfl⟩
  -- the productions of the regular elements: each guard that matches leads to the start tag
  have reg : ∀ {stk g b}, Around pm stk → AfterTag b →
      (Match grammar S X g (j + 1) Γ none ∨ ∃ p, Match grammar S X g (j + 1) Γ (some p)) →
      ∃ h, J S X P T stk (.seq (.and (.seq (.lit [60] false) g)) (.seq (.lit [60] false) (.seq (.capture 0 (.ref 22))
        (.seq (.ref 55) b)))) j Γ none h ∧ ((∃ p, Match grammar S X g (j + 1) Γ (some p)) → h = true) := by
    intro stk g b hs hb hg
    exact regular_alt hlt (hg.imp id fun h => ⟨h, H hs hb⟩)
  have tot : ∀ {n b}, grammar.rules[n]? = some b → Match grammar S X (.ref n) (j + 1) Γ none ∨
      ∃ p, Match grammar S X (.ref n) (j + 1) Γ (some p) := by
    intro n b hn
    obtain ⟨r, hr, -⟩ := Match.total grammar_wellFormed hA.sound (n := n)
      (Array.getElem?_eq_some_iff.mp hn).1 hjs Γ
    cases r with
    | none => exact .inl hr
    | some p => exact .inr ⟨p, hr⟩
  have tf : ∀ m : Fin 10, Match grammar S X (.seq (famName m) (.ref 23)) (j + 1) Γ none ∨
      ∃ p, Match grammar S X (.seq (famName m) (.ref 23)) (j + 1) Γ (some p) := fun m =>
    (picks_fam m).name.imp id fun ⟨_, _, _, h⟩ => h
  have x44 : J S X P T stk (.ref 44) j Γ none false := by
    have g2 : ∀ m : Fin 10, ∃ h, J S X P T ((44, j) :: stk) (.seq (.and (.seq (.lit [60] false)
        (.seq (famName m) (.ref 23)))) (.seq (.lit [60] false) (.seq (.capture 0 (.ref 22)) (.seq (.ref 55)
        (.seq (.lit [62] false) (.seq (.ref (Level.fam m).content) (.and (.ref (34 + m))))))))) j Γ none h ∧
        (false = true → h = true) := by
      intro m
      obtain ⟨h, h1, -⟩ := reg (hs.push (f := (44, j)) (okFrame_lt rfl (by omega)) rfl) .gt (tf m)
      exact ⟨h, h1, by simp⟩
    obtain ⟨h, h1, -⟩ := or_step (g2 0) (or_step (g2 1) (or_step (g2 2) (or_step (g2 3)
      (or_step (g2 4) (or_step (g2 5) (or_step (g2 6) (or_step (g2 7) (or_step (g2 8) (g2 9)))))))))
    exact (J.refN r44 h1).flag (by simp)
  refine ⟨?_, x44⟩
  have hs25 : Around pm ((25, j) :: (21, j) :: (16, j) :: stk) := hsn.push (okFrame_lt rfl (by omega)) rfl
  obtain ⟨h26, y26, z26⟩ := reg hs25 .void (tot r26)
  obtain ⟨h27, y27, z27⟩ := reg hs25 .both (tot r27)
  obtain ⟨ht, yt, zt⟩ := reg hs25 .both ((picks_lit (S := S) (X := X) (i := j + 1) (Γ := Γ) kTextarea).name.imp id
    fun ⟨_, _, _, h⟩ => h)
  obtain ⟨f, hf⟩ := Classical.skolem.mp fun m : Fin 10 => reg (b := .choice (.lit [47, 62] false) (.seq (.lit [62] false)
    (.seq (.ref (Level.fam m).content) (.choice (.ref 24) (.choice (.and (.ref (34 + m))) (.ref 31)))))) hs25 .both (tf m)
  have hplain : ∃ h, J S X P T ((25, j) :: (21, j) :: (16, j) :: stk) (.seq (.lit [60] false) (.seq (.not (.ref 28))
      (.seq (.capture 0 (.ref 22)) (.seq (.ref 55) (.choice (.lit [47, 62] false)
        (.seq (.lit [62] false) (.seq (.ref 15) (.choice (.ref 24) (.ref 31))))))))) j Γ none h ∧
      (Match grammar S X (.ref 28) (j + 1) Γ none → h = true) := by
    rcases tot r28 with hp | ⟨p, hp⟩
    · exact ⟨true, (J.seq (jlit1 hlt) (.seq (.notOk hp) (H hs25 .both))).flag (by simp), fun _ => rfl⟩
    · exact ⟨false, (J.seq (h₂ := false) (jlit1 hlt) (.seqNo (.notNo hp (hL.not (by omega)) (by simp)))).flag (by simp),
        fun h => by cases h.det hp⟩
  obtain ⟨hl, yl, zl⟩ := hplain
  have hall : ∃ h, J S X P T ((25, j) :: (21, j) :: (16, j) :: stk) rule25 j Γ none h ∧ (_ = true → h = true) :=
    or_step ⟨h26, y26, (id : h26 = true → h26 = true)⟩ (or_step ⟨h27, y27, (id : h27 = true → h27 = true)⟩
      (or_step ⟨ht, yt, (id : ht = true → ht = true)⟩ (or_step ⟨f 0, (hf 0).1, (id : f 0 = true → f 0 = true)⟩
      (or_step ⟨f 1, (hf 1).1, (id : f 1 = true → f 1 = true)⟩ (or_step ⟨f 2, (hf 2).1, (id : f 2 = true → f 2 = true)⟩
      (or_step ⟨f 3, (hf 3).1, (id : f 3 = true → f 3 = true)⟩ (or_step ⟨f 4, (hf 4).1, (id : f 4 = true → f 4 = true)⟩
      (or_step ⟨f 5, (hf 5).1, (id : f 5 = true → f 5 = true)⟩ (or_step ⟨f 6, (hf 6).1, (id : f 6 = true → f 6 = true)⟩
      (or_step ⟨f 7, (hf 7).1, (id : f 7 = true → f 7 = true)⟩ (or_step ⟨f 8, (hf 8).1, (id : f 8 = true → f 8 = true)⟩
      (or_step ⟨f 9, (hf 9).1, (id : f 9 = true → f 9 = true)⟩ ⟨hl, yl, (id : hl = true → hl = true)⟩))))))))))))
  obtain ⟨h25, y25, z25⟩ := hall
  obtain ⟨h118, y118, z118⟩ := x118
  obtain ⟨h117, y117, z117⟩ := x117
  refine node_of_open hL (by omega) hlt hcm hq (by omega) (by omega)
    ((J.choiceR o14 (.choiceR y118 (.choiceR y117 (.refN r25 y25)))).flag fun _ => ?_)
  -- one production of the element applies
  have hor : h118 = true ∨ h117 = true ∨ h25 = true := by
    rcases tot r28 with hp | ⟨p, hp⟩
    · refine .inr (.inr (z25 ?_))
      simp [zl hp]
    · obtain ⟨-, Γ', hp⟩ := ref_some (j := p.1) (Γ₁ := p.2) r28 hp
      cases hp with
      | choiceOk h => exact absurd (lit_some h).1 (by rw [bang_of_lt hlt hcm]; simp)
      | choiceNext _ hp =>
      cases hp with
      | choiceOk h => exact .inl (z118 (lit_some h).1)
      | choiceNext _ hp =>
        cases hp with
        | choiceOk h => exact .inr (.inl (z117 ⟨_, h⟩))
        | choiceNext _ h =>
          refine .inr (.inr (z25 ?_))
          rcases own_guard h with h | h | h | ⟨m, h⟩
          · simp [z26 h]
          · simp [z27 h]
          · obtain ⟨p, hp⟩ := h.2
            simp [zt ⟨_, .seqOk (lit_run h.1) hp⟩]
          · simp only [or_any f m ((hf m).2 h), Bool.or_true]
  rcases hor with h | h | h <;> simp [h]

/-- **`<svelte:options>` whose start tag is not read past `q` does not match** (sec-svelte-options-syntax). -/
theorem options_open {q : Nat} (hL : Low S X D pm P) (hl : litAt S false [60, 115, 118, 101, 108, 116, 101, 58, 111, 112, 116, 105, 111, 110,
        115] j = true) (h8 : Match grammar S X (.ref NT.ComponentTagNameChar) (j + 15) Γ none)
    (hc : Match grammar S X (.ref NT.RegularElementComponentName) (j + 1) Γ none)
    (hq : S[q]? = some 123) (hjq : j + 15 ≤ q) (hqt : q < pm)
    (H : ∀ {stk b}, Around pm stk → AfterTag b → J S X P T stk (.seq (.ref 55) b) (j + 15) Γ none true) :
    NodeDead S X P T pm Γ j := by
  have hlt : S[j]? = some 60 := (litAt_cons.mp hl).1
  have h23 : ∃ p, Match grammar S X (.ref 23) (j + 15) Γ (some p) := by
    rcases nameEnd_cases (S := S) (X := X) (j + 15) Γ with ⟨h, -⟩ | ⟨-, p, hp⟩
    · exact h
    · cases h8.det hp
  obtain ⟨p, hp⟩ := h23
  intro stk hs
  have hsn := hs.node (j := j) (by omega)
  have hl8 := (lit_append (u := [60, 115, 118, 101, 108, 116, 101, 58]) (v := [111, 112, 116, 105, 111, 110, 115])).mp hl
  have hsv : litAt S false kSvelte (j + 1) = true := (litAt_cons.mp hl8.1).2
  have h28 : ∃ p, Match grammar S X (.ref 28) (j + 1) Γ (some p) := ⟨_, .ref r28 (.choiceNext (lit_norun (no_bang (litAt_cons.mp hsv).1 (by decide))) (.choiceOk (lit_run hsv)))⟩
  have x14 : J S X P T ((21, j) :: (16, j) :: stk) (.ref 14) j Γ none true :=
    .refN r14 ((J.seq (h₂ := true) (jlit hl) (.seq (h₁ := false) (h₂ := true) (.notOk h8)
      (H (hsn.push (f := (14, j)) (okFrame_lt rfl (by omega)) rfl) .both))).flag (by simp))
  have w1 : ∀ {k : Nat} {w a b}, grammar.rules[k]? = some (.seq (.and (.seq (.lit w false) a)) b) →
      w.take 15 ≠ [60, 115, 118, 101, 108, 116, 101, 58, 111, 112, 116, 105, 111, 110, 115].take w.length →
      J S X P T ((118, j) :: (21, j) :: (16, j) :: stk) (.ref k) j Γ none false := by
    intro k w a b hk hw
    refine .refN hk (.seqNo (.andNo (.seqFail (lit_norun ?_))))
    cases hl' : litAt S false w j with
    | false => rfl
    | true => exact absurd (litAt_agree hl' hl) hw
  have x125 : J S X P T ((118, j) :: (21, j) :: (16, j) :: stk) (.ref 125) j Γ none false :=
    .refN r125 (.seqNo (.andNo (.seqOk (lit_run hl8.1) (.not (.seqOk (lit_run hl8.2) hp)))))
  have x118 : J S X P T ((21, j) :: (16, j) :: stk) (.ref 118) j Γ none false :=
    .refN r118 (.choiceR (h₁ := false) (h₂ := false) (w1 r119 (by decide))
      (.choiceR (h₁ := false) (h₂ := false) (w1 r120 (by decide)) (.choiceR (h₁ := false) (h₂ := false) (w1 r121 (by decide))
      (.choiceR (h₁ := false) (h₂ := false) (w1 r122 (by decide)) (.choiceR (h₁ := false) (h₂ := false) (w1 r123 (by decide))
      (.choiceR (h₁ := false) (h₂ := false) (w1 r124 (by decide)) (.choiceR (h₁ := false) (h₂ := false) (w1 r127 (by decide))
      (.choiceR (h₁ := false) (h₂ := false) (w1 r128 (by decide)) (.choiceR (h₁ := false) (h₂ := false) (w1 r129 (by decide))
      x125)))))))))
  have x117 : J S X P T ((21, j) :: (16, j) :: stk) (.ref 117) j Γ none false :=
    .refN r117 ((J.seq (h₂ := false) (jlit1 hlt) (.seqNo (.andNo hc))).flag (by simp))
  have x25 : ∀ {stk}, Around pm stk → (∃ h, J S X P T stk (.ref 25) j Γ none h ∧ _) ∧
      J S X P T stk (.ref 44) j Γ none false := fun hs =>
    regular_dead hL (by omega) hlt (names_svelte hsv) (hs.element rfl rfl rfl rfl (by omega))
      (hs.element rfl rfl rfl rfl (by omega)) (by simp) (.inl h28)
  obtain ⟨h, x25', -⟩ := (x25 hsn).1
  refine ⟨node_of_open hL (by omega) hlt ?_ hq (by omega) (by omega)
    ((J.choiceR x14 (.choiceR x118 (.choiceR x117 x25'))).flag (by simp)), (x25 hs).2⟩
  cases hc : litAt S false [60, 33, 45, 45] j with
  | false => rfl
  | true => exact absurd (litAt_agree hc hl) (by decide)

end SvelteSyntax.Pkg14ElementDirectives02
