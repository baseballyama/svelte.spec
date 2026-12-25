/-
  Annex D.4 (SvelteSyntax), work package 09-control-flow-01: if what follows the open construct at
  `t` does not match, the source text does not match (`dead_of_at`), by induction on the
  derivation of the open constructs (`At`, sec-blocks-syntax-errors).
-/
import SvelteSyntax.Pkg09ControlFlow01Elements

namespace SvelteSyntax.Pkg09ControlFlow01

open SvelteCore SvelteSyntax SvelteSyntax.Generated SvelteSyntax.Errors SvelteSyntax.Full
  SvelteSyntax.RowsFail SvelteSyntax.Pkg00Front01

variable {S : Array Nat} {X : Ext} {D : DeclOracle} {P T : FailProp} {stk : Stk} {i j k pm t : Nat}
  {Γ Γ₁ : Env} {r : Option (Nat × Env)} {h h₁ h₂ : Bool} {a b : Expr}

theorem lit_append {u v : List Nat} : ∀ {i : Nat}, litAt S false (u ++ v) i = true ↔
    litAt S false u i = true ∧ litAt S false v (i + u.length) = true := by
  induction u with
  | nil => intro i; simp [litAt]
  | cons c u ih =>
    intro i
    rw [List.cons_append, litAt_cons, litAt_cons, ih, List.length_cons,
      show i + 1 + u.length = i + (u.length + 1) by omega, and_assoc]

theorem comp_total (hA : Answers S X) (hj : j ≤ S.size) : ∃ r, Match grammar S X (.ref 29) j Γ r := by
  obtain ⟨r, hr, -⟩ := Match.total grammar_wellFormed hA.sound (n := 29)
    (Array.getElem?_eq_some_iff.mp r29).1 hj Γ
  exact ⟨r, hr⟩

/-- No text, no comment, no block and no tag begins with the `<` of an element (sec-fragments). -/
theorem node_of_element (hL : Low S X D pm P) (hj : j < pm) (hlt : S[j]? = some 60)
    (hcm : litAt S false [60, 33, 45, 45] j = false) {a : Nat}
    (ha : S[a]? = some 62 ∨ S[a]? = some 61) (hja : j ≤ a)
    (hap : a < pm) (h1 : J S X P T ((21, j) :: (16, j) :: stk) rule21 j Γ none h) :
    J S X P T stk (.ref 16) j Γ none h := by
  have hh : Here S X D P ((16, j) :: stk) j := hL.here hj
  exact .refN r16 ((J.choiceR (h₁ := false) (h₂ := h) (text_no hh (by rw [hlt]; simp))
    (.choiceR (h₁ := false) (h₂ := h) (.refN r18 (.seqNo (jlitLow hL hcm hja (by rcases ha with ha | ha <;> rw [ha] <;> simp) hap)))
    ((J.choiceR (h₁ := h) (h₂ := false) (.refN r21 h1) (braces_no hh (by rw [hlt]; simp))).flag
      (h₁ := h) (by simp)))).flag (by simp))

/-- The frames of `Node` and `Element` around an element (sec-fragments). -/
theorem Around.node (hs : Around pm stk) (hj : j < pm) : Around pm ((21, j) :: (16, j) :: stk) :=
  (hs.push (okFrame_lt rfl hj) rfl).push (okFrame_other rfl) rfl

/-- A special element with a name of its own (sec-special-elements-syntax-grammar): its guard fails, or it
    is read as every special element. -/
theorem wrapper {k : Nat} {w : List Nat}
    (hk : grammar.rules[k]? = some (.seq (.and (.seq (.lit w false) (.ref 23))) (.ref 126)))
    (hb : litAt S false w j = true → J S X P T ((k, j) :: stk) (.ref 126) j Γ none true) :
    ∃ h, J S X P T stk (.ref k) j Γ none h ∧ (false = true → h = true) := by
  cases hl : litAt S false w j with
  | false => exact ⟨false, .refN hk (.seqNo (.andNo (.seqFail (lit_norun hl)))), by simp⟩
  | true =>
    rcases nameEnd_cases (S := S) (X := X) (j + w.length) Γ with ⟨⟨p, hp⟩, -⟩ | ⟨hp, -⟩
    · exact ⟨true, .refN hk ((J.seq (.andYes (.seqOk (lit_run hl) hp)) (hb hl)).flag (by simp)), by simp⟩
    · exact ⟨false, .refN hk (.seqNo (.andNo (.seqOk (lit_run hl) hp))), by simp⟩

/-- **An element whose content cannot be read to its end does not match** (sec-elements-syntax),
    for every kind of element. -/
theorem element_dead {n a : Nat} {L : Level} (hA : Answers S X) (hG : Good S X D t pm P)
    (ha : a + 1 ≤ t) (hk : ElementKind S X j Γ L) (hcm : litAt S false [60, 33, 45, 45] j = false)
    (x : Opened S X D t j n a Γ)
    (hd : LevelDead S X P T pm L ((0, slice S (j + 1) n) :: Γ) (a + 1) (a + 1)) :
    NodeDead S X P T pm Γ j := by
  have hle := hG.le
  obtain ⟨hn1, hn2⟩ := x.lts hA
  have hL := hG.low
  have hlt := x.lt
  have hj : j < pm := by omega
  have hjs : j + 1 ≤ S.size := by have := (Array.getElem?_eq_some_iff.mp hlt).1; omega
  intro stk hs
  have hsn := hs.node hj
  have c25 : Ctx pm .regular ((25, j) :: (21, j) :: (16, j) :: stk) := hsn.element rfl rfl rfl rfl hj
  have c44 : ∀ {stk}, Around pm stk → Ctx pm .regular ((44, j) :: stk) := fun h => h.element rfl rfl rfl rfl hj
  have c117 : Ctx pm .element ((117, j) :: (21, j) :: (16, j) :: stk) := hsn.element rfl rfl rfl rfl hj
  have c118 : Ctx pm .element ((118, j) :: (21, j) :: (16, j) :: stk) := hsn.element rfl rfl rfl rfl hj
  have hne : S[a]? = some 62 := x.gt
  -- the parts of `Element`
  have o14 : ∀ {stk}, (litAt S false ([60, 115, 118, 101, 108, 116, 101, 58] ++
        [111, 112, 116, 105, 111, 110, 115]) j = true →
        ∃ p, Match grammar S X (.ref 8) (j + 15) Γ (some p)) →
      J S X P T stk (.ref 14) j Γ none false := by
    intro stk h8
    refine .refN r14 ?_
    cases hl : litAt S false [60, 115, 118, 101, 108, 116, 101, 58, 111, 112, 116, 105, 111, 110, 115] j with
    | false => exact .seqNo (jlitLow hL hl (q := a) (by omega) (by rw [hne]; simp) (by omega))
    | true =>
      obtain ⟨p, hp⟩ := h8 hl
      have : j + 15 ≤ a := by
        apply Classical.byContradiction
        intro hn
        have := litAt_get hl (a - j) (by simp; omega)
        rw [show j + (a - j) = a by omega, hne] at this
        have hm := List.getElem_mem (l := [60, 115, 118, 101, 108, 116, 101, 58, 111, 112, 116, 105, 111, 110, 115])
          (n := a - j) (by simp; omega)
        rw [← Option.some.inj this] at hm
        simp at hm
      exact (J.seq (h₂ := false) (jlit hl) (.seqNo (.notNo hp (hL.not (by simp; omega)) (by simp)))).flag (by simp)
  -- the end of the proof, from what each part does
  have fin : ∀ {h14 h118 h117 : Bool},
      J S X P T ((21, j) :: (16, j) :: stk) (.ref 14) j Γ none h14 →
      J S X P T ((21, j) :: (16, j) :: stk) (.ref 118) j Γ none h118 →
      J S X P T ((21, j) :: (16, j) :: stk) (.ref 117) j Γ none h117 →
      (∃ h, J S X P T ((21, j) :: (16, j) :: stk) (.ref 25) j Γ none h ∧
        ((h14 = true ∨ h118 = true ∨ h117 = true) ∨ h = true)) →
      J S X P T stk (.ref 16) j Γ none true := by
    rintro h14 h118 h117 x1 x2 x3 ⟨h, x4, hor⟩
    refine node_of_element hL hj hlt hcm (.inl hne) (by omega) (by omega)
      ((J.choiceR x1 (.choiceR x2 (.choiceR x3 x4))).flag ?_)
    intro _
    rcases hor with (h | h | h) | h <;> simp [h]
  have far118 : litAt S false kSvelte (j + 1) = false →
      J S X P T ((21, j) :: (16, j) :: stk) (.ref 118) j Γ none false := by
    intro hns
    have w0 : ∀ {w : List Nat}, w.take 8 = 60 :: kSvelte → litAt S false w j = false := by
      intro w hw
      cases hl : litAt S false w j with
      | false => rfl
      | true =>
        rw [← List.take_append_drop 8 w, lit_append, hw] at hl
        rw [(litAt_cons.mp hl.1).2] at hns; cases hns
    have w1 : ∀ {k : Nat} {w a b}, grammar.rules[k]? = some (.seq (.and (.seq (.lit w false) a)) b) →
        w.take 8 = 60 :: kSvelte →
        J S X P T ((118, j) :: (21, j) :: (16, j) :: stk) (.ref k) j Γ none false :=
      fun hk hw => .refN hk (.seqNo (.andNo (.seqFail (lit_norun (w0 hw)))))
    exact .refN r118 (.choiceR (h₁ := false) (h₂ := false) (w1 r119 rfl)
      (.choiceR (h₁ := false) (h₂ := false) (w1 r120 rfl) (.choiceR (h₁ := false) (h₂ := false) (w1 r121 rfl)
      (.choiceR (h₁ := false) (h₂ := false) (w1 r122 rfl) (.choiceR (h₁ := false) (h₂ := false) (w1 r123 rfl)
      (.choiceR (h₁ := false) (h₂ := false) (w1 r124 rfl) (.choiceR (h₁ := false) (h₂ := false) (w1 r127 rfl)
      (.choiceR (h₁ := false) (h₂ := false) (w1 r128 rfl) (.choiceR (h₁ := false) (h₂ := false) (w1 r129 rfl)
      (w1 r125 rfl))))))))))
  have far14 : litAt S false kSvelte (j + 1) = false → litAt S false ([60, 115, 118, 101, 108, 116, 101, 58] ++
        [111, 112, 116, 105, 111, 110, 115]) j = true → ∃ p, Match grammar S X (.ref 8) (j + 15) Γ (some p) := by
    intro hns hl
    have h1 := (litAt_cons.mp (lit_append.mp hl).1).2
    rw [show litAt S false [115, 118, 101, 108, 116, 101, 58] (j + 1) = false from hns] at h1
    cases h1
  have no117 : Match grammar S X (.ref 29) (j + 1) Γ none →
      J S X P T ((21, j) :: (16, j) :: stk) (.ref 117) j Γ none false := fun h29 =>
    .refN r117 ((J.seq (h₂ := false) (jlit1 hlt) (.seqNo (.andNo h29))).flag (by simp))
  have o44 : ∀ {stk}, Around pm stk → ∀ {n?}, Names S X (j + 1) Γ n? → (∀ m, n? = some m → L = .fam m) →
      ((∃ p, Match grammar S X (.ref 28) (j + 1) Γ (some p)) ∨
        (Match grammar S X (.ref 28) (j + 1) Γ none ∧ n? = none ∧ L = .plain)) →
      Ctx pm .regular ((25, j) :: stk) →
      (∃ h, J S X P T stk (.ref 25) j Γ none h ∧ ((n?.isSome = true ∨
        Match grammar S X (.ref 28) (j + 1) Γ none) → h = true)) ∧ J S X P T stk (.ref 44) j Γ none false := by
    intro stk hs n? hnm hL' hp h25
    refine regular_dead hL (by omega) hlt hnm h25 (c44 hs) ?_ ?_
    · rintro m hm stk hs
      cases hL' m hm
      refine ⟨x.body (L := .fam m) hA hG ha hs rfl rfl rfl hd, ?_⟩
      obtain ⟨e, h₁, h₂, h4, ⟨e₂, h3, h5, ⟨h6, -⟩, h7, h8⟩, h9⟩ := hd.run hs hs hs
      subst h6
      have h34 : Match grammar S X (.and (.ref (34 + m))) e₂ ((0, slice S (j + 1) n) :: Γ) none := by
        cases h7.run with | choiceNext _ h7 => cases h7 with | choiceNext h7 _ => exact h7
      exact x.head hA hG ha (hs.out rfl) ((J.seq (h₁ := false) (jlit1 x.gt) (.seq h4 (.and h34))).flag (by simp))
    · rcases hp with hp | ⟨hp, hn, rfl⟩
      · exact .inl hp
      · exact .inr ⟨hp, hn, fun stk hs => x.body (L := .plain) hA hG ha hs rfl rfl rfl hd⟩
  cases hk with
  | special hsv hopt =>
    have hsv' : litAt S false [60, 115, 118, 101, 108, 116, 101, 58] j = true := litAt_cons.mpr ⟨hlt, hsv⟩
    have h28 : ∃ p, Match grammar S X (.ref 28) (j + 1) Γ (some p) :=
      ⟨_, .ref r28 (.choiceNext (lit_norun (no_bang (litAt_cons.mp hsv).1 (by decide))) (.choiceOk (lit_run hsv)))⟩
    have b126 : ∀ k, (k != 64 && k != 13 && (k != 3 && k != 18) && !isConstruct k && k != 16) = true →
        (blockTags.contains k && !contents.contains k) = false →
        J S X P T ((k, j) :: (118, j) :: (21, j) :: (16, j) :: stk) (.ref 126) j Γ none true := fun k h1 h2 =>
      .refN r126 ((J.seq (jlit1 hlt) (x.body (L := .tagged) hA hG ha
        (((c118.out rfl).push (okFrame_other h1) h2).element rfl rfl rfl rfl hj) rfl rfl rfl hd)).flag (by simp))
    have h118 : J S X P T ((21, j) :: (16, j) :: stk) (.ref 118) j Γ none true := by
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
      exact .refN r118 (h1.flag fun _ => h2 rfl)
    have h14 := o14 (stk := (21, j) :: (16, j) :: stk) (fun hl => by
      have h2 := (lit_append.mp hl).2
      rcases nameEnd_cases (S := S) (X := X) (j + 15) Γ with ⟨⟨p, hp⟩, -⟩ | ⟨-, hp⟩
      · cases (Match.seqOk (lit_run h2) hp).det hopt
      · exact hp)
    obtain ⟨h, h25, -⟩ := (o44 hsn (names_svelte hsv) (by simp) (.inl h28) c25).1
    refine ⟨?_, (o44 hs (names_svelte hsv) (by simp) (.inl h28) (hs.element rfl rfl rfl rfl hj)).2⟩
    obtain ⟨r, hr⟩ := comp_total (Γ := Γ) hA hjs
    cases r with
    | none => exact fin h14 h118 (no117 hr) ⟨h, h25, .inl (.inr (.inl rfl))⟩
    | some p =>
      exact fin h14 h118 (.refN r117 ((J.seq (jlit1 hlt) (.seq (.andYes hr) (x.body (L := .tagged) hA hG ha
        c117 rfl rfl rfl hd))).flag (h₁ := true) (by simp))) ⟨h, h25, .inl (.inr (.inl rfl))⟩
  | component hns hc hown =>
    have h28 : ∃ p, Match grammar S X (.ref 28) (j + 1) Γ (some p) :=
      ⟨_, .ref r28 (.choiceNext (lit_norun (bang_of_lt hlt hcm)) (.choiceNext (lit_norun hns) (.choiceOk hc)))⟩
    obtain ⟨h, h25, -⟩ := (o44 hsn (names_own hown) (by simp) (.inl h28) c25).1
    exact ⟨fin (o14 (far14 hns)) (far118 hns) (.refN r117 ((J.seq (jlit1 hlt) (.seq (.andYes hc)
      (x.body (L := .tagged) hA hG ha c117 rfl rfl rfl hd))).flag (h₁ := true) (by simp)))
      ⟨h, h25, .inl (.inr (.inr rfl))⟩,
      (o44 hs (names_own hown) (by simp) (.inl h28) (hs.element rfl rfl rfl rfl hj)).2⟩
  | @fam m _ hc hf =>
    have hnm := names_fam hf
    obtain ⟨w, hw, hn⟩ : ∃ w ∈ famWords m, NameIs S X (j + 1) Γ w := by
      rcases (picks_fam (S := S) (X := X) (i := j + 1) (Γ := Γ) m).name with h | ⟨w, hw, hn, -⟩
      · cases h.det hf
      · exact ⟨w, hw, hn⟩
    have hns : litAt S false kSvelte (j + 1) = false := by
      cases hl : litAt S false kSvelte (j + 1) with
      | false => rfl
      | true =>
        exact absurd (litAt_agree hn.1 hl)
          ((by decide : ∀ m : Fin 10, ∀ w ∈ famWords m, w.take kSvelte.length ≠ kSvelte.take w.length) m w hw)
    have h28 : ∃ p, Match grammar S X (.ref 28) (j + 1) Γ (some p) := by
      obtain ⟨p, hp⟩ := hn.2
      have h3 := choice_picks (e := .lit [116, 104] false) hn (by decide) (by decide) (by decide)
        (by intro v hv; simp [thirdWords] at hv; subst hv; rfl)
        ((by decide : ∀ m : Fin 10, ∀ w ∈ famWords m, w ∈ thirdWords) m w hw)
      exact ⟨_, .ref r28 (.choiceNext (lit_norun (bang_of_lt hlt hcm)) (.choiceNext (lit_norun hns) (.choiceNext hc
        (.choiceNext hnm.void (.choiceNext hnm.raw (.seqOk h3 hp))))))⟩
    obtain ⟨h, h25, h2⟩ := (o44 hsn hnm (by intro m h; cases h; rfl) (.inl h28) c25).1
    exact ⟨fin (o14 (far14 hns)) (far118 hns) (no117 hc) ⟨h, h25, .inr (h2 (.inl rfl))⟩,
      (o44 hs hnm (by intro m h; cases h; rfl) (.inl h28) (hs.element rfl rfl rfl rfl hj)).2⟩
  | plain h28 =>
    have h28' := ref_none r28 h28
    cases h28' with
    | choiceNext _ h28' =>
    cases h28' with
    | choiceNext h1 h2 =>
    cases h2 with
    | choiceNext hc hown =>
    have hns : litAt S false kSvelte (j + 1) = false := by
      cases hl : litAt S false kSvelte (j + 1) with
      | false => rfl
      | true => cases (lit_run (X := X) (Γ := Γ) hl).det h1
    obtain ⟨h, h25, h2⟩ := (o44 hsn (names_own hown) (by simp) (.inr ⟨h28, rfl, rfl⟩) c25).1
    exact ⟨fin (o14 (far14 hns)) (far118 hns) (no117 hc) ⟨h, h25, .inr (h2 (.inr h28))⟩,
      (o44 hs (names_own hown) (by simp) (.inr ⟨h28, rfl, rfl⟩) (hs.element rfl rfl rfl rfl hj)).2⟩

/-- **`<svelte:options>` whose content cannot be read to its end does not match**
    (sec-svelte-options-syntax). -/
theorem options_dead {a : Nat} (hA : Answers S X) (hG : Good S X D t pm P) (ha : a + 1 ≤ t)
    (hm : Match grammar S X (.seq (.lit [60, 115, 118, 101, 108, 116, 101, 58, 111, 112, 116, 105, 111, 110, 115]
        false) (.not (.ref NT.ComponentTagNameChar))) j Γ (some (j + 15, Γ)))
    (hc : Match grammar S X (.ref NT.RegularElementComponentName) (j + 1) Γ none)
    (hst : Match grammar S X (.ref NT.StartTag) (j + 15) Γ (some (a, Γ)))
    (hq : Quiet S X D t (.ref NT.StartTag) (j + 15) Γ) (hgt : S[a]? = some 62)
    (hd : LevelDead S X P T pm .options Γ (a + 1) (a + 1)) : NodeDead S X P T pm Γ j := by
  have hle := hG.le
  have hL := hG.low
  obtain ⟨j1, Γ1, h1, h2⟩ := seq_some hm
  obtain ⟨hl, rfl, rfl⟩ := lit_some h1
  have hja := Match.le hA.sound hst rfl
  have hlt : S[j]? = some 60 := (litAt_cons.mp hl).1
  have h8 : Match grammar S X (.ref 8) (j + 15) Γ1 none := by
    generalize hr : some (j + 15, Γ1) = r at h2
    cases h2 with
    | @not _ _ _ r' hm' =>
      cases r' with
      | none => exact hm'
      | some p => simp at hr
  have h23 : ∃ p, Match grammar S X (.ref 23) (j + 15) Γ1 (some p) := by
    rcases nameEnd_cases (S := S) (X := X) (j + 15) Γ1 with ⟨h, -⟩ | ⟨-, p, hp⟩
    · exact h
    · cases h8.det hp
  obtain ⟨p, hp⟩ := h23
  have hj : j < pm := by omega
  intro stk hs
  have hsn := hs.node hj
  have hsv : litAt S false kSvelte (j + 1) = true := by
    have := (litAt_cons.mp hl).2
    exact (lit_append (u := kSvelte) (v := [111, 112, 116, 105, 111, 110, 115])).mp this |>.1
  have h28 : ∃ p, Match grammar S X (.ref 28) (j + 1) Γ1 (some p) :=
    ⟨_, .ref r28 (.choiceNext (lit_norun (no_bang (litAt_cons.mp hsv).1 (by decide))) (.choiceOk (lit_run hsv)))⟩
  have c14 : Ctx pm .element ((14, j) :: (21, j) :: (16, j) :: stk) := hsn.element rfl rfl rfl rfl hj
  have x14 : J S X P T ((21, j) :: (16, j) :: stk) (.ref 14) j Γ1 none true := by
    refine .refN r14 ((J.seq (h₂ := true) (jlit hl) (.seq (.notOk h8) ((J.seq (h₂ := true)
      (quiet_J hG (c14.out rfl) hst hq) ?_).flag (h₁ := true) (by simp)))).flag (by simp))
    exact (J.choiceR (h₁ := false) (h₂ := true) (jlitHead hL (by rw [hgt]; simp) (by omega))
      ((J.seq (jlit1 hgt) (hd.closed rfl rfl c14)).flag (h₁ := true) (by simp))).flag (by simp)
  have w1 : ∀ {k : Nat} {w a b}, grammar.rules[k]? = some (.seq (.and (.seq (.lit w false) a)) b) →
      w.take 15 ≠ [60, 115, 118, 101, 108, 116, 101, 58, 111, 112, 116, 105, 111, 110, 115].take w.length →
      J S X P T ((118, j) :: (21, j) :: (16, j) :: stk) (.ref k) j Γ1 none false := by
    intro k w a b hk hw
    refine .refN hk (.seqNo (.andNo (.seqFail (lit_norun ?_))))
    cases hl' : litAt S false w j with
    | false => rfl
    | true => exact absurd (litAt_agree hl' hl) hw
  have hl8 := (lit_append (u := [60, 115, 118, 101, 108, 116, 101, 58])
    (v := [111, 112, 116, 105, 111, 110, 115])).mp hl
  have x125 : J S X P T ((118, j) :: (21, j) :: (16, j) :: stk) (.ref 125) j Γ1 none false :=
    .refN r125 (.seqNo (.andNo (.seqOk (lit_run hl8.1) (.not (.seqOk (lit_run hl8.2) hp)))))
  have x118 : J S X P T ((21, j) :: (16, j) :: stk) (.ref 118) j Γ1 none false :=
    .refN r118 (.choiceR (h₁ := false) (h₂ := false) (w1 r119 (by decide))
      (.choiceR (h₁ := false) (h₂ := false) (w1 r120 (by decide)) (.choiceR (h₁ := false) (h₂ := false) (w1 r121 (by decide))
      (.choiceR (h₁ := false) (h₂ := false) (w1 r122 (by decide)) (.choiceR (h₁ := false) (h₂ := false) (w1 r123 (by decide))
      (.choiceR (h₁ := false) (h₂ := false) (w1 r124 (by decide)) (.choiceR (h₁ := false) (h₂ := false) (w1 r127 (by decide))
      (.choiceR (h₁ := false) (h₂ := false) (w1 r128 (by decide)) (.choiceR (h₁ := false) (h₂ := false) (w1 r129 (by decide))
      x125)))))))))
  have x117 : J S X P T ((21, j) :: (16, j) :: stk) (.ref 117) j Γ1 none false :=
    .refN r117 ((J.seq (h₂ := false) (jlit1 hlt) (.seqNo (.andNo hc))).flag (by simp))
  have x25 : ∀ {stk}, Around pm stk → (∃ h, J S X P T stk (.ref 25) j Γ1 none h ∧ _) ∧
      J S X P T stk (.ref 44) j Γ1 none false := fun hs =>
    regular_dead hL (by omega) hlt (names_svelte hsv) (hs.element rfl rfl rfl rfl hj)
      (hs.element rfl rfl rfl rfl hj) (by simp) (.inl h28)
  obtain ⟨h, x25', -⟩ := (x25 hsn).1
  refine ⟨node_of_element hL hj hlt ?_ (.inl hgt) (by omega) (by omega)
    ((J.choiceR x14 (.choiceR x118 (.choiceR x117 x25'))).flag (by simp)), (x25 hs).2⟩
  cases hc : litAt S false [60, 33, 45, 45] j with
  | false => rfl
  | true => exact absurd (litAt_agree hc hl) (by decide)

/-! ## From the tag to the source text -/

/-- What `Enter` says at the root, at a text that begins a construct: no `script` or `style`
    element is read there (sec-component-syntax). -/
theorem raw_no (hL : Low S X D pm P) {b' : Nat} (x : Opener S b' pm)
    (he : Match grammar S X (.ref 7) b' Γ none) :
    J S X P T stk (.ref 9) b' Γ none false ∧ J S X P T stk (.ref 13) b' Γ none false := by
  rcases x with ⟨h, u, hw, hu, h2⟩ | ⟨h, -, q, h1, h3, h4⟩
  · have hne : S[b']? ≠ some 60 := by rw [h]; simp
    have hb : b' < pm := by have := hw.1; omega
    exact ⟨.refN r9 (.seqNo (jlitHead hL hne hb)), .refN r13 (.seqNo (jlitHead hL hne hb))⟩
  · have key : ∀ {k : Nat} {w : List Nat} {e : Expr}, grammar.rules[k]? = some (.seq (.lit w false)
        (.seq (.not (.ref 8)) e)) → (∀ c ∈ w, c ≠ 62 ∧ c ≠ 61) →
        (litAt S false w b' = true → ∃ p, Match grammar S X (.ref 8) (b' + w.length) Γ (some p)) →
        J S X P T stk (.ref k) b' Γ none false := by
      intro k w e hk hw h8
      refine .refN hk ?_
      cases hl : litAt S false w b' with
      | false =>
        exact .seqNo (jlitLow hL hl (q := q) (by omega)
          (fun c hc => by
            have := hw c hc
            rcases h4 with h4 | h4 <;> rw [h4] <;> simp only [ne_eq, Option.some.injEq] <;> omega) (by omega))
      | true =>
        obtain ⟨p, hp⟩ := h8 hl
        have : b' + w.length < pm := by
          apply Classical.byContradiction
          intro hn
          have := litAt_get hl (q - b') (by omega)
          rw [show b' + (q - b') = q by omega] at this
          have hm := hw _ (List.getElem_mem (l := w) (n := q - b') (by omega))
          rcases h4 with h4 | h4 <;> rw [h4] at this <;> have := Option.some.inj this <;> omega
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

/-- **A content item that cannot be read ends the content** (sec-fragments): at a text that begins
    a construct, if the item does not match, the open construct is not read to its end. -/
theorem level_of_tail (hL : Low S X D pm P) {L : Level} {j₀ b' : Nat} (hop : Opener S b' pm)
    (he : Enter S X L Γ b') (hd : TailDead S X P T pm L Γ b') : LevelDead S X P T pm L Γ j₀ b' := by
  intro s₁ s₂ s₃ h1 h2 h3
  have hd' := hd _ (h1.around j₀)
  refine ⟨b', true, false, .starEnd ?_, opener_end hL hop he s₂ s₃, rfl⟩
  cases L with
  | root =>
    obtain ⟨h9, h13⟩ := raw_no (T := T) (stk := (Level.root.content, j₀) :: s₁) hL hop he
    exact (J.choiceR (h₁ := false) (h₂ := true) h9 (.choiceR (h₁ := false) (h₂ := true) h13
      (.seq (h₁ := false) (h₂ := true) (.notOk he) hd'))).flag (by simp)
  | fam n =>
    obtain ⟨e, h₁, h₂, h4, h5, h6⟩ := hd'
    exact (J.seq (.notOk he) (.seq h4 h5)).flag (by simpa using h6)
  | _ => exact hd'

/-- An element with an omitted end tag begins with `<`, a name and `>` (sec-closed-by-start-tag). -/
theorem omitted_opener {p : Nat × Env} (hA : Answers S X)
    (hm : Match grammar S X (.ref 44) j Γ (some p)) : Opener S j p.1 := by
  have key : ∀ {g c d : Expr} {p : Nat × Env}, Match grammar S X (.seq (.and g) (.seq (.lit [60] false)
      (.seq (.capture 0 (.ref 22)) (.seq (.ref 55) (.seq (.lit [62] false) (.seq c d)))))) j Γ (some p) →
      Opener S j p.1 := by
    intro g c d p hm
    obtain ⟨j1, Γ1, h1, x1⟩ := seq_some hm
    have hj1 : j1 = j := by
      generalize hr : some (j1, Γ1) = r at h1
      cases h1 with
      | @and _ _ _ r' _ => cases r' <;> simp at hr; exact hr.1
    subst hj1
    obtain ⟨j2, Γ2, h2, x2⟩ := seq_some x1
    obtain ⟨hlt, rfl, rfl⟩ := lit1_some h2
    obtain ⟨j3, Γ3, h3, x3⟩ := seq_some x2
    obtain ⟨j4, Γ4, h4, x4⟩ := seq_some x3
    obtain ⟨j5, Γ5, h5, x5⟩ := seq_some x4
    obtain ⟨hgt, rfl, -⟩ := lit1_some h5
    have h6 : ∃ Γ', Match grammar S X (.ref 22) (j1 + 1) Γ2 (some (j3, Γ')) := by
      generalize hr : some (j3, Γ3) = r at h3
      cases h3 with
      | @capture _ _ _ _ r' hm' =>
        cases r' with
        | none => simp at hr
        | some q =>
          simp only [Option.map_some, Option.some.injEq, Prod.mk.injEq] at hr
          exact ⟨q.2, by rw [hr.1]; exact hm'⟩
    obtain ⟨Γ', h6⟩ := h6
    obtain ⟨h7, -, c', hc, h47, -⟩ := jname (P := fun _ _ _ => True) (T := fun _ _ _ => True) h6
    have h8 := Match.le hA.sound h4 rfl
    have h9 := Match.le hA.sound x5 rfl
    exact .inr ⟨hlt, ⟨c', hc, h47⟩, j4, by omega, by omega, .inl hgt⟩
  have ch : ∀ {a b : Expr} {p : Nat × Env}, (Match grammar S X a j Γ (some p) → Opener S j p.1) →
      (Match grammar S X b j Γ (some p) → Opener S j p.1) →
      Match grammar S X (.choice a b) j Γ (some p) → Opener S j p.1 := by
    intro a b p h1 h2 hm
    cases hm with
    | choiceOk hm => exact h1 hm
    | choiceNext _ hm => exact h2 hm
  obtain ⟨p1, p2⟩ := p
  obtain ⟨-, Γ', hm⟩ := ref_some r44 hm
  unfold rule44 at hm
  have hx := ch key (ch key (ch key (ch key (ch key (ch key (ch key (ch key (ch key key)))))))) hm
  exact hx

/-- What the derivation of an open construct gives (sec-blocks-syntax-errors): the current item of
    the content begins a construct, unless nothing of it is read; if the rest of the item does not
    match, the item does not; and if the open construct cannot be read to its end, the source text
    does not match. -/
theorem dead_of_at (hA : Answers S X) (hG : Good S X D t pm P) {L : Level} {j₀ b j : Nat}
    (x : At S X D t L Γ j₀ b j) : b ≤ j ∧ (b = j ∨ Opener S b j) ∧
      (j ≤ t → TailDead S X P T pm L Γ j → TailDead S X P T pm L Γ b) ∧
      (b ≤ t → LevelDead S X P T pm L Γ j₀ b → RootDead S X P T) := by
  have hle := hG.le
  induction x with
  | root =>
    refine ⟨Nat.le_refl _, .inl rfl, fun _ h => h, fun _ hd => ?_⟩
    have hc : Ctx pm Level.root.kind [] := ⟨by simp [Base], rfl, fun _ f hf => by cases hf⟩
    obtain ⟨e, h₁, h₂, h4, ⟨e₂, h3, h5, ⟨rfl, rfl⟩, ⟨h7, rfl⟩, h8⟩, h9⟩ := hd [] [] [] hc hc hc
    exact ⟨_, h7, .refS r6 (h4.flag fun _ => by simpa [h8] using h9)⟩
  | @item L Γ j₀ b b' _ hm hq ih =>
    have hbb := Match.le hA.sound hm rfl
    refine ⟨Nat.le_refl _, .inl rfl, fun _ h => h, fun ht hd => ih.2.2.2 (by omega) ?_⟩
    intro s₁ s₂ s₃ h1 h2 h3
    obtain ⟨e, h₁, h₂, h4, h5, h6⟩ := hd s₁ s₂ s₃ h1 h2 h3
    exact ⟨e, h₁, h₂, (J.starNext (quiet_J hG (h1.around j₀) hm hq) h4).flag (by simp), h5, h6⟩
  | @omitted n Γ j₀ b j j' _ he hm hq ih =>
    have hbb := Match.le hA.sound hm rfl
    have hop := omitted_opener hA hm
    refine ⟨by omega, ?_, fun ht hd => ih.2.2.1 (by omega) ?_, ih.2.2.2⟩
    · rcases ih.2.1 with rfl | h
      · exact .inr hop
      · exact .inr (h.mono hbb)
    · intro stk hs
      obtain ⟨e, h₁, h₂, h4, h5, h6⟩ := hd stk hs
      exact ⟨e, h₁, h₂, (J.starNext (quiet_J hG hs hm hq) h4).flag (by simp), h5, h6⟩
  | @block L Γ j₀ b j j' e L' _ he hb hm hB ih =>
    refine ⟨Nat.le_refl _, .inl rfl, fun _ h => h, fun ht hd => ?_⟩
    have hx : ∃ u, S[j]? = some 123 ∧ WsRun S (j + 1) u ∧ S[u]? = some 35 ∧ u < j' := by
      have key : ∀ (c : Nat) cs es e', Match grammar S X (tagExpr (35 :: c :: cs) es e') j Γ (some (j', Γ)) →
          ∃ u, S[j]? = some 123 ∧ WsRun S (j + 1) u ∧ S[u]? = some 35 ∧ u < j' := by
        intro c cs es e' hm
        obtain ⟨u, h1, h2, h3, h4⟩ := tagExpr_some hm
        have hle := Match.le hA.sound h4 rfl
        simp only [List.length_cons] at hle
        exact ⟨u, h1, h2, (litAt_cons.mp h3).1, by omega⟩
      cases hb <;> exact key _ _ _ _ hm
    obtain ⟨u, h1, h2, h3, h4⟩ := hx
    have := h2.1
    have hnd := block_dead hA hG.low hb hm hB (by omega) (by omega) hd
    have hop : Opener S j pm := .inl ⟨h1, u, h2, by omega, h3⟩
    have hop' : Opener S b pm := by
      rcases ih.2.1 with rfl | h
      · exact hop
      · exact h.mono (by omega)
    exact ih.2.2.2 (by omega) (level_of_tail hG.low hop' he (ih.2.2.1 (by omega) hnd.tail))
  | @clause L Γ j₀ b j' e L' _ hc hm hB ih =>
    refine ⟨Nat.le_refl _, .inl rfl, fun _ h => h, fun ht hd => ih.2.2.2 ?_ (clause_dead hA hG.low hc hm hB (by omega) hd)⟩
    have := Match.le hA.sound hm rfl
    omega
  | @element L Γ j₀ b j n a L' _ he hlt hcm hk hn hst hq hgt ih =>
    refine ⟨Nat.le_refl _, .inl rfl, fun _ h => h, fun ht hd => ?_⟩
    have hx : Opened S X D t j n a Γ := ⟨hlt, hn, hst, hq, hgt⟩
    obtain ⟨h1, h2⟩ := hx.lts hA
    have hnd := element_dead hA hG ht hk hcm hx hd
    obtain ⟨-, -, c, hc, h47, -⟩ := jname (P := fun _ _ _ => True) (T := fun _ _ _ => True) hn
    have hop : Opener S j pm := .inr ⟨hlt, ⟨c, hc, h47⟩, a, by omega, by omega, .inl hgt⟩
    have hop' : Opener S b pm := by
      rcases ih.2.1 with rfl | h
      · exact hop
      · exact h.mono (by omega)
    have := ih.1
    exact ih.2.2.2 (by omega) (level_of_tail hG.low hop' he (ih.2.2.1 (by omega) hnd.tail))
  | @options L Γ j₀ b j a _ he hm hc hst hq hgt ih =>
    refine ⟨Nat.le_refl _, .inl rfl, fun _ h => h, fun ht hd => ?_⟩
    have h2 := Match.le hA.sound hst rfl
    have hnd := options_dead hA hG ht hm hc hst hq hgt hd
    obtain ⟨j1, Γ1, h1, -⟩ := seq_some hm
    obtain ⟨hl, -, -⟩ := lit_some h1
    have hop : Opener S j pm := .inr ⟨(litAt_cons.mp hl).1, ⟨115, (litAt_cons.mp (litAt_cons.mp hl).2).1, by simp⟩,
      a, by omega, by omega, .inl hgt⟩
    have hop' : Opener S b pm := by
      rcases ih.2.1 with rfl | h
      · exact hop
      · exact h.mono (by omega)
    have := ih.1
    exact ih.2.2.2 (by omega) (level_of_tail hG.low hop' he (ih.2.2.1 (by omega) hnd.tail))

end SvelteSyntax.Pkg09ControlFlow01
