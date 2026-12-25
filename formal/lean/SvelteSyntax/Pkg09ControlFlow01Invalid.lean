/-
  Annex D.4 (SvelteSyntax), work package 09-control-flow-01: `{#` in an attribute value and in the
  content of a `textarea` element, on source texts (block.invalid-placement, `invalid_placement`).
-/
import SvelteSyntax.Pkg09ControlFlow01AttrTag

namespace SvelteSyntax.Pkg09ControlFlow01

open SvelteCore SvelteSyntax SvelteSyntax.Generated SvelteSyntax.Errors SvelteSyntax.Full
  SvelteSyntax.RowsFail SvelteSyntax.Pkg00Front01

variable {S : Array Nat} {X : Ext} {D : DeclOracle} {stk fs : Stk} {i j k t : Nat}
  {Γ Γ₁ : Env} {ts : Bool} {h : Bool} {a b : Expr} {r : Option (Nat × Env)}

local notation "𝒫" => Allowed S X D ts (t + 1) cPlace
local notation "𝒯" => Gives S X ts (t + 1) cPlace

/-! ## Names -/

/-- The end of a name is not a code point of a tag name (sec-elements-syntax). -/
theorem nameEnd_excl {p q : Nat × Env} (h1 : Match grammar S X (.ref 23) k Γ (some p))
    (h2 : Match grammar S X (.ref 8) k Γ (some q)) : False := by
  rcases nameEnd_cases (S := S) (X := X) k Γ with ⟨-, h⟩ | ⟨h, -⟩
  · obtain ⟨-, Γ', h2⟩ := ref_some (j := q.1) (Γ₁ := q.2) r8 h2
    have hc := cls_some h2
    cases hs : S[k]? with
    | none => simp [clsStep, hs] at hc
    | some c =>
      have hw := h c hs
      rw [← inRanges_iff] at hw
      simp only [clsStep, hs] at hc
      simp only [inRanges, wsRanges, rule0, List.any_cons, List.any_nil, Bool.or_false, Bool.or_eq_true,
        Bool.and_eq_true, decide_eq_true_eq] at hw
      simp only [inRanges, List.any_cons, List.any_nil, Bool.or_false] at hc
      split at hc
      · rename_i hh
        simp only [bne_iff_ne, ne_eq, Bool.not_eq_true, Bool.or_eq_false_iff, Bool.and_eq_false_iff,
          decide_eq_false_iff_not] at hh
        omega
      · cases hc
  · cases h.det h1

theorem fam_choice (m : Fin 10) :
    famName m = choiceTo ((famWords m).dropLast.map (.lit · false)) (.lit ((famWords m).getLast?.getD []) false) := by
  revert m; decide

/-- At a name of a family, the guard of the family matches (sec-elements-syntax). -/
theorem fam_guard {m : Fin 10} {v : List Nat} (hv : v ∈ famWords m) (hx : NameIs S X i Γ v) :
    ∃ p, Match grammar S X (.seq (famName m) (.ref 23)) i Γ (some p) := by
  obtain ⟨p, hp⟩ := hx.2
  have h := choice_picks (e := .lit ((famWords m).getLast?.getD []) false) hx
    ((by decide : ∀ m : Fin 10, ∀ v ∈ famWords m, lower v = true) m)
    ((by decide : ∀ m : Fin 10, (famWords m).Pairwise fun u v => u ≠ v.take u.length) m)
    ((by decide : ∀ m : Fin 10, famWords m ≠ []) m)
    (fun v hv => congrArg (Expr.lit · false)
      ((by decide : ∀ m : Fin 10, ∀ v ∈ (famWords m).getLast?, (famWords m).getLast?.getD [] = v) m v hv)) hv
  rw [← fam_choice] at h
  exact ⟨_, .seqOk h hp⟩

theorem picks_third : Picks S X i Γ thirdWords (choiceTo [.lit [116, 101, 120, 116, 97, 114, 101, 97] false, .lit [108, 105] false,
      .lit [100, 116] false, .lit [100, 100] false, .lit [112] false, .lit [114, 116] false,
      .lit [114, 112] false, .lit [111, 112, 116, 103, 114, 111, 117, 112] false,
      .lit [111, 112, 116, 105, 111, 110] false, .lit [116, 104, 101, 97, 100] false,
      .lit [116, 98, 111, 100, 121] false, .lit [116, 102, 111, 111, 116] false,
      .lit [116, 114] false, .lit [116, 100] false] (.lit [116, 104] false)) :=
  .choice _ (.choice _ (.choice _ (.choice _ (.choice _ (.choice _ (.choice _ (.choice _ (.choice _ (.choice _
    (.choice _ (.choice _ (.choice _ (.choice _ (picks_lit _))))))))))))))

/-- At `textarea`, only the guard of that production matches (sec-elements-syntax). -/
theorem names_textarea (hn : NameIs S X i Γ kTextarea) :
    Match grammar S X (.ref 26) i Γ none ∧ Match grammar S X (.ref 27) i Γ none ∧
      (∀ m, Match grammar S X (.seq (famName m) (.ref 23)) i Γ none) ∧
      ∃ p, Match grammar S X ownNames i Γ (some p) := by
  have hc : S[i]? ≠ some 33 := by rw [(litAt_cons.mp hn.1).1]; simp
  obtain ⟨_, h1, h2⟩ := picks_void (X := X) (Γ := Γ) hc
  obtain ⟨_, h3, h4⟩ := picks_raw (S := S) (X := X) (i := i) (Γ := Γ)
  have e1 : Match grammar S X (.ref 26) i Γ none := .ref r26 (h1 ▸ h2.other hn (by decide) (by decide))
  have e2 : Match grammar S X (.ref 27) i Γ none := .ref r27 (h3 ▸ h4.other hn (by decide) (by decide))
  refine ⟨e1, e2, fun m => (picks_fam m).other hn (by decide)
    ((by decide : ∀ m : Fin 10, ∀ v ∈ famWords m, lower v = true ∧ v ≠ kTextarea) m), ?_⟩
  obtain ⟨p, hp⟩ := hn.2
  exact ⟨_, .choiceNext e1 (.choiceNext e2 (.seqOk (.choiceOk (lit_run hn.1)) hp))⟩

/-- A name that `RegularElementExcludedName` excludes only because it has a production of its own
    (sec-elements-syntax) is matched by the guard of that production. -/
theorem own_guard {p : Nat × Env} (hx : Match grammar S X ownNames i Γ (some p)) :
    (∃ p, Match grammar S X (.ref 26) i Γ (some p)) ∨ (∃ p, Match grammar S X (.ref 27) i Γ (some p)) ∨
      NameIs S X i Γ kTextarea ∨ ∃ m, ∃ p, Match grammar S X (.seq (famName m) (.ref 23)) i Γ (some p) := by
  unfold ownNames at hx
  cases hx with
  | choiceOk h => exact .inl ⟨_, h⟩
  | choiceNext _ hx =>
    cases hx with
    | choiceOk h => exact .inr (.inl ⟨_, h⟩)
    | choiceNext _ h =>
      rcases picks_third.name with h' | ⟨v, hv, hn, -⟩
      · cases h'.det h
      · rcases (by decide : ∀ v ∈ thirdWords, v = kTextarea ∨ ∃ m, v ∈ famWords m) v hv with rfl | ⟨m, hm⟩
        · exact .inr (.inr (.inl hn))
        · exact .inr (.inr (.inr ⟨m, fam_guard hm hn⟩))

theorem or_any (f : Fin 10 → Bool) (m : Fin 10) (hm : f m = true) (x : Bool) :
    (f 0 || (f 1 || (f 2 || (f 3 || (f 4 || (f 5 || (f 6 || (f 7 || (f 8 || (f 9 || x)))))))))) = true := by
  match m with
  | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 | 9 => simp_all

/-! ## An element whose start tag is open at `{#` -/

/-- **An element whose start tag is open at `{#` does not match** (sec-elements-syntax), for every
    name but `svelte:options`: `H` says it of the part of the production after `<`. -/
theorem named_dead {q : Nat} (hA : Answers S X) (hlt : S[j]? = some 60) (hcm : litAt S false [60, 33, 45, 45] j = false)
    (ho : Match grammar S X (.seq (.lit [60, 115, 118, 101, 108, 116, 101, 58, 111, 112, 116, 105, 111, 110, 115]
        false) (.not (.ref NT.ComponentTagNameChar))) j Γ none)
    (hq : S[q]? = some 61) (hjq : j < q) (hqt : q < t)
    (H : ∀ {stk b}, Around (t + 1) stk → AfterTag b →
      J S X 𝒫 𝒯 stk (.seq (.capture 0 (.ref 22)) (.seq (.ref 55) b)) (j + 1) Γ none true) :
    NodeDead S X 𝒫 𝒯 (t + 1) Γ j := by
  have hL : Low S X D (t + 1) 𝒫 := allowed_low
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
  have o14 : J S X 𝒫 𝒯 ((21, j) :: (16, j) :: stk) (.ref 14) j Γ none false := by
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
      J S X 𝒫 𝒯 ((k, j) :: (118, j) :: (21, j) :: (16, j) :: stk) (.ref 126) j Γ none true := fun k h1 h2 =>
    .refN r126 ((J.seq (jlit1 hlt) (H (((hsn.push (f := (118, j)) (okFrame_lt rfl (by omega)) rfl).push
      (okFrame_other h1) h2).push (f := (126, j)) (okFrame_lt rfl (by omega)) rfl) .both)).flag (by simp))
  have far : ∀ {k : Nat}, (∃ w a b, grammar.rules[k]? = some (.seq (.and (.seq (.lit w false) a)) b) ∧
      w.take 8 = 60 :: kSvelte) → litAt S false kSvelte (j + 1) = false →
      ∃ h, J S X 𝒫 𝒯 ((118, j) :: (21, j) :: (16, j) :: stk) (.ref k) j Γ none h ∧ (false = true → h = true) := by
    rintro k ⟨w, a, b, hk, hw⟩ hns
    refine ⟨false, .refN hk (.seqNo (.andNo (.seqFail (lit_norun ?_)))), by simp⟩
    cases hl : litAt S false w j with
    | false => rfl
    | true =>
      rw [← List.take_append_drop 8 w, lit_append, hw] at hl
      rw [(litAt_cons.mp hl.1).2] at hns; cases hns
  have x118 : ∃ h, J S X 𝒫 𝒯 ((21, j) :: (16, j) :: stk) (.ref 118) j Γ none h ∧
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
      have hlast : ∃ h, J S X 𝒫 𝒯 ((118, j) :: (21, j) :: (16, j) :: stk) (.ref 125) j Γ none h ∧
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
  have x117 : ∃ h, J S X 𝒫 𝒯 ((21, j) :: (16, j) :: stk) (.ref 117) j Γ none h ∧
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
  have reg : ∀ {stk g b}, Around (t + 1) stk → AfterTag b →
      (Match grammar S X g (j + 1) Γ none ∨ ∃ p, Match grammar S X g (j + 1) Γ (some p)) →
      ∃ h, J S X 𝒫 𝒯 stk (.seq (.and (.seq (.lit [60] false) g)) (.seq (.lit [60] false) (.seq (.capture 0 (.ref 22))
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
  have x44 : J S X 𝒫 𝒯 stk (.ref 44) j Γ none false := by
    have g2 : ∀ m : Fin 10, ∃ h, J S X 𝒫 𝒯 ((44, j) :: stk) (.seq (.and (.seq (.lit [60] false)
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
  have hs25 : Around (t + 1) ((25, j) :: (21, j) :: (16, j) :: stk) := hsn.push (okFrame_lt rfl (by omega)) rfl
  obtain ⟨h26, y26, z26⟩ := reg hs25 .void (tot r26)
  obtain ⟨h27, y27, z27⟩ := reg hs25 .both (tot r27)
  obtain ⟨ht, yt, zt⟩ := reg hs25 .both ((picks_lit (S := S) (X := X) (i := j + 1) (Γ := Γ) kTextarea).name.imp id
    fun ⟨_, _, _, h⟩ => h)
  obtain ⟨f, hf⟩ := Classical.skolem.mp fun m : Fin 10 => reg (b := .choice (.lit [47, 62] false) (.seq (.lit [62] false)
    (.seq (.ref (Level.fam m).content) (.choice (.ref 24) (.choice (.and (.ref (34 + m))) (.ref 31)))))) hs25 .both (tf m)
  have hplain : ∃ h, J S X 𝒫 𝒯 ((25, j) :: (21, j) :: (16, j) :: stk) (.seq (.lit [60] false) (.seq (.not (.ref 28))
      (.seq (.capture 0 (.ref 22)) (.seq (.ref 55) (.choice (.lit [47, 62] false)
        (.seq (.lit [62] false) (.seq (.ref 15) (.choice (.ref 24) (.ref 31))))))))) j Γ none h ∧
      (Match grammar S X (.ref 28) (j + 1) Γ none → h = true) := by
    rcases tot r28 with hp | ⟨p, hp⟩
    · exact ⟨true, (J.seq (jlit1 hlt) (.seq (.notOk hp) (H hs25 .both))).flag (by simp), fun _ => rfl⟩
    · exact ⟨false, (J.seq (h₂ := false) (jlit1 hlt) (.seqNo (.notNo hp (hL.not (by omega)) (by simp)))).flag (by simp),
        fun h => by cases h.det hp⟩
  obtain ⟨hl, yl, zl⟩ := hplain
  have hall : ∃ h, J S X 𝒫 𝒯 ((25, j) :: (21, j) :: (16, j) :: stk) rule25 j Γ none h ∧ (_ = true → h = true) :=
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
  refine node_of_element hL (by omega) hlt hcm (.inr hq) (by omega) (by omega)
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

/-- **`<svelte:options>` whose start tag is open at `{#` does not match** (sec-svelte-options-syntax). -/
theorem named_options {q : Nat} (hl : litAt S false [60, 115, 118, 101, 108, 116, 101, 58, 111, 112, 116, 105, 111, 110,
        115] j = true) (h8 : Match grammar S X (.ref NT.ComponentTagNameChar) (j + 15) Γ none)
    (hc : Match grammar S X (.ref NT.RegularElementComponentName) (j + 1) Γ none)
    (hq : S[q]? = some 61) (hjq : j + 15 ≤ q) (hqt : q < t)
    (H : ∀ {stk b}, Around (t + 1) stk → AfterTag b → J S X 𝒫 𝒯 stk (.seq (.ref 55) b) (j + 15) Γ none true) :
    NodeDead S X 𝒫 𝒯 (t + 1) Γ j := by
  have hL : Low S X D (t + 1) 𝒫 := allowed_low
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
  have x14 : J S X 𝒫 𝒯 ((21, j) :: (16, j) :: stk) (.ref 14) j Γ none true :=
    .refN r14 ((J.seq (h₂ := true) (jlit hl) (.seq (h₁ := false) (h₂ := true) (.notOk h8)
      (H (hsn.push (f := (14, j)) (okFrame_lt rfl (by omega)) rfl) .both))).flag (by simp))
  have w1 : ∀ {k : Nat} {w a b}, grammar.rules[k]? = some (.seq (.and (.seq (.lit w false) a)) b) →
      w.take 15 ≠ [60, 115, 118, 101, 108, 116, 101, 58, 111, 112, 116, 105, 111, 110, 115].take w.length →
      J S X 𝒫 𝒯 ((118, j) :: (21, j) :: (16, j) :: stk) (.ref k) j Γ none false := by
    intro k w a b hk hw
    refine .refN hk (.seqNo (.andNo (.seqFail (lit_norun ?_))))
    cases hl' : litAt S false w j with
    | false => rfl
    | true => exact absurd (litAt_agree hl' hl) hw
  have x125 : J S X 𝒫 𝒯 ((118, j) :: (21, j) :: (16, j) :: stk) (.ref 125) j Γ none false :=
    .refN r125 (.seqNo (.andNo (.seqOk (lit_run hl8.1) (.not (.seqOk (lit_run hl8.2) hp)))))
  have x118 : J S X 𝒫 𝒯 ((21, j) :: (16, j) :: stk) (.ref 118) j Γ none false :=
    .refN r118 (.choiceR (h₁ := false) (h₂ := false) (w1 r119 (by decide))
      (.choiceR (h₁ := false) (h₂ := false) (w1 r120 (by decide)) (.choiceR (h₁ := false) (h₂ := false) (w1 r121 (by decide))
      (.choiceR (h₁ := false) (h₂ := false) (w1 r122 (by decide)) (.choiceR (h₁ := false) (h₂ := false) (w1 r123 (by decide))
      (.choiceR (h₁ := false) (h₂ := false) (w1 r124 (by decide)) (.choiceR (h₁ := false) (h₂ := false) (w1 r127 (by decide))
      (.choiceR (h₁ := false) (h₂ := false) (w1 r128 (by decide)) (.choiceR (h₁ := false) (h₂ := false) (w1 r129 (by decide))
      x125)))))))))
  have x117 : J S X 𝒫 𝒯 ((21, j) :: (16, j) :: stk) (.ref 117) j Γ none false :=
    .refN r117 ((J.seq (h₂ := false) (jlit1 hlt) (.seqNo (.andNo hc))).flag (by simp))
  have x25 : ∀ {stk}, Around (t + 1) stk → (∃ h, J S X 𝒫 𝒯 stk (.ref 25) j Γ none h ∧ _) ∧
      J S X 𝒫 𝒯 stk (.ref 44) j Γ none false := fun hs =>
    regular_dead hL (by omega) hlt (names_svelte hsv) (hs.element rfl rfl rfl rfl (by omega))
      (hs.element rfl rfl rfl rfl (by omega)) (by simp) (.inl h28)
  obtain ⟨h, x25', -⟩ := (x25 hsn).1
  refine ⟨node_of_element hL (by omega) hlt ?_ (.inr hq) (by omega) (by omega)
    ((J.choiceR x14 (.choiceR x118 (.choiceR x117 x25'))).flag (by simp)), (x25 hs).2⟩
  cases hc : litAt S false [60, 33, 45, 45] j with
  | false => rfl
  | true => exact absurd (litAt_agree hc hl) (by decide)

/-! ## The content of a `textarea` -/

/-- One piece of the content of a `textarea` (`RegularElementTextareaContent`, sec-elements-syntax). -/
def textareaPiece : Expr := .choice (.ref NT.AttributeValueExpression)
  (.seq (.not (.ref NT.RegularElementTextareaEnd)) (.cls true [(123, 123)]))

/-- Whole pieces of the content of a `textarea` from `i` to `p`, none of which is the place where
    the source text stops being matchable (`Quiet`). -/
inductive Pieces (S : Array Nat) (X : Ext) (D : DeclOracle) (t : Nat) (Γ : Env) : Nat → Nat → Prop
  | refl (i : Nat) : Pieces S X D t Γ i i
  | step {i k p : Nat} : Match grammar S X textareaPiece i Γ (some (k, Γ)) → Quiet S X D t textareaPiece i Γ →
      Pieces S X D t Γ k p → Pieces S X D t Γ i p

theorem Pieces.le (hA : Answers S X) {n p : Nat} (x : Pieces S X D t Γ n p) : n ≤ p := by
  induction x with
  | refl => exact Nat.le_refl _
  | step h _ _ ih => have := Match.le hA.sound h rfl; omega

/-- The content of a `textarea` that is open at `{#` (sec-elements-syntax, block.invalid-placement): it ends
    at `t`, no end tag is there, and the failures at `#` have the code. -/
theorem textarea_content (hh : Hash S X t) {n : Nat} (hx : Pieces S X D t Γ n t)
    (hs : Around (t + 1) stk) : J S X 𝒫 𝒯 stk (.seq (.ref 32) (.ref 33)) n Γ none true := by
  have hL : Low S X D (t + 1) 𝒫 := allowed_low
  have hG : Good S X D t (t + 1) 𝒫 := ⟨hL, by omega, fun h => by omega⟩
  have hs32 : Around (t + 1) ((32, n) :: stk) := hs.push (okFrame_other rfl) rfl
  have hne : S[t]? ≠ some 60 := by rw [hh.brace]; simp
  have h33 : Match grammar S X (.ref 33) t Γ none := .ref r33 (.seqFail (lit_norun (litAt_head hne)))
  have hend : J S X 𝒫 𝒯 ((32, n) :: stk) textareaPiece t Γ none true :=
    (J.choiceR (h₁ := true) (h₂ := false) (ave_no hh hs32.free) (.seq (h₁ := false) (h₂ := false) (.notOk h33)
      (.clsNo (clsStep_out fun c hc => by rw [hh.brace] at hc; cases hc; rfl) (hL.cls (by omega)) (by simp)))).flag (by simp)
  have hstar : ∀ {q}, Pieces S X D t Γ q t → J S X 𝒫 𝒯 ((32, n) :: stk) (.star textareaPiece) q Γ (some (t, Γ)) true := by
    intro q hq
    generalize ht : t = t' at hq
    have : Pieces S X D t Γ q t' := by rw [← ht] at hq ⊢; exact hq
    clear hq
    induction this with
    | refl => subst ht; exact .starEnd hend
    | step h1 h2 _ ih => subst ht; exact (J.starNext (h₁ := false) (h₂ := true) (quiet_J hG hs32 h1 h2) (ih rfl)).flag (by simp)
  exact (J.seq (h₁ := true) (h₂ := false) (.refS r32 (hstar hx)) (.refN r33 (.seqNo (jlitHead hL hne (by omega))))).flag (by simp)

/-- **A `textarea` whose content is open at `{#` does not match** (sec-elements-syntax). -/
theorem textarea_dead {n a : Nat} (hA : Answers S X) (hh : Hash S X t) (x : Opened S X D t j n a Γ)
    (hn : NameIs S X (j + 1) Γ kTextarea) (hc : Match grammar S X (.ref NT.RegularElementComponentName) (j + 1) Γ none)
    (hp : Pieces S X D t ((0, slice S (j + 1) n) :: Γ) (a + 1) t) : NodeDead S X 𝒫 𝒯 (t + 1) Γ j := by
  have hL : Low S X D (t + 1) 𝒫 := allowed_low
  have hG : Good S X D t (t + 1) 𝒫 := ⟨hL, by omega, fun h => by omega⟩
  have hat := hp.le hA
  obtain ⟨hn1, hn2⟩ := x.lts hA
  have hlt := x.lt
  have hag : ∀ {w : List Nat}, w.take 9 ≠ (60 :: kTextarea).take w.length → litAt S false w j = false := by
    intro w hw
    cases hl : litAt S false w j with
    | false => rfl
    | true => exact absurd (litAt_agree hl (litAt_cons.mpr ⟨hlt, hn.1⟩)) hw
  obtain ⟨n26, n27, nf, h28⟩ := names_textarea hn
  have hns : litAt S false kSvelte (j + 1) = false := by
    cases hl : litAt S false kSvelte (j + 1) with
    | false => rfl
    | true => exact absurd (litAt_agree hl hn.1) (by decide)
  obtain ⟨p28, h28⟩ := h28
  have h28 : Match grammar S X (.ref 28) (j + 1) Γ _ :=
    .ref r28 (.choiceNext (lit_norun (no_bang (litAt_cons.mp hn.1).1 (by decide))) (.choiceNext (lit_norun hns) (.choiceNext hc h28)))
  have g1 : ∀ {g b : Expr} {s : Stk}, Match grammar S X g (j + 1) Γ none →
      ∃ h, J S X 𝒫 𝒯 s (.seq (.and (.seq (.lit [60] false) g)) (.seq (.lit [60] false) b)) j Γ none h ∧
        (false = true → h = true) := fun hg => ⟨false, jand (.seqOk (lit1_run hlt) hg), by simp⟩
  intro stk hs
  have hsn := hs.node (j := j) (by omega)
  have hs25 : Around (t + 1) ((25, j) :: (21, j) :: (16, j) :: stk) := hsn.push (okFrame_lt rfl (by omega)) rfl
  constructor
  · have hta : ∃ h, J S X 𝒫 𝒯 ((25, j) :: (21, j) :: (16, j) :: stk) (.seq (.and (.seq (.lit [60] false)
        (.seq (.lit [116, 101, 120, 116, 97, 114, 101, 97] false) (.ref 23)))) (.seq (.lit [60] false) (.seq (.capture 0 (.ref 22)) (.seq (.ref 55)
        (.choice (.lit [47, 62] false) (.seq (.lit [62] false) (.seq (.ref 32) (.ref 33)))))))) j Γ none h ∧ (true = true → h = true) := by
      obtain ⟨p, hp'⟩ := hn.2
      have hbody : J S X 𝒫 𝒯 ((25, j) :: (21, j) :: (16, j) :: stk) (.choice (.lit [47, 62] false) (.seq (.lit [62] false) (.seq (.ref 32) (.ref 33))))
          a ((0, slice S (j + 1) n) :: Γ) none true :=
        (J.choiceR (h₁ := false) (h₂ := true) (jlitHead hL (by rw [x.gt]; simp) (by omega))
          ((J.seq (h₁ := false) (h₂ := true) (jlit1 x.gt) (textarea_content hh hp hs25)).flag (h₁ := true) (by simp))).flag (by simp)
      exact ⟨true, (J.seq (h₁ := false) (h₂ := true) (.andYes (.seqOk (lit1_run hlt) (.seqOk (lit_run hn.1) hp')))
        ((J.seq (h₁ := false) (h₂ := true) (jlit1 hlt) (x.head hA hG hat hs25 hbody)).flag (h₁ := true) (by simp))).flag (by simp), fun _ => rfl⟩
    have hplain : ∃ h, J S X 𝒫 𝒯 ((25, j) :: (21, j) :: (16, j) :: stk) (.seq (.lit [60] false) (.seq (.not (.ref 28))
        (.seq (.capture 0 (.ref 22)) (.seq (.ref 55) (.choice (.lit [47, 62] false)
          (.seq (.lit [62] false) (.seq (.ref 15) (.choice (.ref 24) (.ref 31))))))))) j Γ none h ∧ (false = true → h = true) :=
      ⟨false, (J.seq (h₂ := false) (jlit1 hlt) (.seqNo (.notNo h28 (hL.not (by omega)) (by simp)))).flag (by simp), by simp⟩
    obtain ⟨h, h1, h2⟩ := or_step (g1 n26) (or_step (g1 n27) (or_step hta (or_step (g1 (nf 0)) (or_step (g1 (nf 1))
      (or_step (g1 (nf 2)) (or_step (g1 (nf 3)) (or_step (g1 (nf 4)) (or_step (g1 (nf 5)) (or_step (g1 (nf 6))
      (or_step (g1 (nf 7)) (or_step (g1 (nf 8)) (or_step (g1 (nf 9)) hplain))))))))))))
    have x25 : J S X 𝒫 𝒯 ((21, j) :: (16, j) :: stk) (.ref 25) j Γ none true := .refN r25 (h1.flag fun _ => h2 rfl)
    have x14 : J S X 𝒫 𝒯 ((21, j) :: (16, j) :: stk) (.ref 14) j Γ none false :=
      .refN r14 (.seqNo (jlitLow hL (hag (by decide)) (q := a) (by omega) (by rw [x.gt]; simp) (by omega)))
    have x117 : J S X 𝒫 𝒯 ((21, j) :: (16, j) :: stk) (.ref 117) j Γ none false :=
      .refN r117 ((J.seq (h₂ := false) (jlit1 hlt) (.seqNo (.andNo hc))).flag (by simp))
    have w1 : ∀ {k : Nat} {w a b}, grammar.rules[k]? = some (.seq (.and (.seq (.lit w false) a)) b) →
        w.take 9 ≠ (60 :: kTextarea).take w.length →
        J S X 𝒫 𝒯 ((118, j) :: (21, j) :: (16, j) :: stk) (.ref k) j Γ none false := fun hk hw =>
      .refN hk (.seqNo (.andNo (.seqFail (lit_norun (hag hw)))))
    have x118 : J S X 𝒫 𝒯 ((21, j) :: (16, j) :: stk) (.ref 118) j Γ none false :=
      .refN r118 (.choiceR (h₁ := false) (h₂ := false) (w1 r119 (by decide))
        (.choiceR (h₁ := false) (h₂ := false) (w1 r120 (by decide)) (.choiceR (h₁ := false) (h₂ := false) (w1 r121 (by decide))
        (.choiceR (h₁ := false) (h₂ := false) (w1 r122 (by decide)) (.choiceR (h₁ := false) (h₂ := false) (w1 r123 (by decide))
        (.choiceR (h₁ := false) (h₂ := false) (w1 r124 (by decide)) (.choiceR (h₁ := false) (h₂ := false) (w1 r127 (by decide))
        (.choiceR (h₁ := false) (h₂ := false) (w1 r128 (by decide)) (.choiceR (h₁ := false) (h₂ := false) (w1 r129 (by decide))
        (w1 r125 (by decide)))))))))))
    exact node_of_element hL (by omega) hlt (hag (by decide)) (.inl x.gt) (by omega) (by omega)
      ((J.choiceR (h₁ := false) (h₂ := true) x14 (.choiceR (h₁ := false) (h₂ := true) x118 (.choiceR (h₁ := false) (h₂ := true) x117 x25))).flag (by simp))
  · obtain ⟨h, h1, -⟩ := or_step (g1 (nf 0)) (or_step (g1 (nf 1)) (or_step (g1 (nf 2)) (or_step (g1 (nf 3))
      (or_step (g1 (nf 4)) (or_step (g1 (nf 5)) (or_step (g1 (nf 6)) (or_step (g1 (nf 7)) (or_step (g1 (nf 8))
      (g1 (s := (44, j) :: stk) (nf 9))))))))))
    exact (J.refN r44 h1).flag (by simp)

/-! ## Source texts -/

/-- `t` is inside an attribute value of the element that begins at `j`, or inside the content of the
    `textarea` that begins at `j` (block.invalid-placement).

    - `value`: the start tag of an element (sec-attributes) with any name, up to the open value;
    - `options`: the same for `<svelte:options>`, whose name is not captured by its production;
    - `textarea`: the start tag of a `textarea` and a part of its content. -/
inductive InText (S : Array Nat) (X : Ext) (D : DeclOracle) (t : Nat) (Γ : Env) (j : Nat) : Prop
  | value {n : Nat} : S[j]? = some 60 → litAt S false [60, 33, 45, 45] j = false →
      Match grammar S X (.seq (.lit [60, 115, 118, 101, 108, 116, 101, 58, 111, 112, 116, 105, 111, 110, 115]
        false) (.not (.ref NT.ComponentTagNameChar))) j Γ none →
      Match grammar S X (.ref NT.ElementName) (j + 1) Γ (some (n, Γ)) →
      ValueOpen S X D ((0, slice S (j + 1) n) :: Γ) n t → InText S X D t Γ j
  | options : litAt S false [60, 115, 118, 101, 108, 116, 101, 58, 111, 112, 116, 105, 111, 110, 115] j = true →
      Match grammar S X (.ref NT.ComponentTagNameChar) (j + 15) Γ none →
      Match grammar S X (.ref NT.RegularElementComponentName) (j + 1) Γ none →
      ValueOpen S X D Γ (j + 15) t → InText S X D t Γ j
  | textarea {n a : Nat} : Opened S X D t j n a Γ → NameIs S X (j + 1) Γ kTextarea →
      Match grammar S X (.ref NT.RegularElementComponentName) (j + 1) Γ none →
      Pieces S X D t ((0, slice S (j + 1) n) :: Γ) (a + 1) t → InText S X D t Γ j

theorem ValueOpen.eq_at (hA : Answers S X) (hh : Hash S X t) {n : Nat} (x : ValueOpen S X D Γ n t) :
    ∃ q, n ≤ q ∧ q < t ∧ S[q]? = some 61 := by
  obtain ⟨p₀, p, e, w, i, h1, h2, h3⟩ := x
  have := h1.le hA
  have := h2.1
  have := h3.lt
  have := h3.le hA hh
  exact ⟨w, by omega, this.2, h3.eq⟩

/-- The element around `t` does not match, and the failures at `#` have the code. -/
theorem InText.dead (hA : Answers S X) (hU : Unicode S X) (hh : Hash S X t) (x : InText S X D t Γ j) :
    NodeDead S X 𝒫 𝒯 (t + 1) Γ j ∧ Opener S j (t + 1) := by
  have hL : Low S X D (t + 1) 𝒫 := allowed_low
  cases x with
  | value hlt hcm ho hn hv =>
    obtain ⟨q, h1, h2, h3⟩ := hv.eq_at hA hh
    obtain ⟨h4, h5, c, hc, h47, -⟩ := jname (P := 𝒫) (T := 𝒯) hn
    refine ⟨named_dead hA hlt hcm ho h3 (by omega) h2 fun hs hb => ?_,
      .inr ⟨hlt, ⟨c, hc, h47⟩, q, by omega, by omega, .inr h3⟩⟩
    exact (J.seq (h₁ := false) (h₂ := true) (h5 _ (hL.cls (by omega))).capture (tag_dead hA hU hh hv hs hb)).flag (by simp)
  | options hl h8 hc hv =>
    obtain ⟨q, h1, h2, h3⟩ := hv.eq_at hA hh
    exact ⟨named_options hl h8 hc h3 h1 h2 fun hs hb => tag_dead hA hU hh hv hs hb,
      .inr ⟨(litAt_cons.mp hl).1, ⟨115, (litAt_cons.mp (litAt_cons.mp hl).2).1, by simp⟩, q, by omega, by omega, .inr h3⟩⟩
  | textarea x hn hc hp =>
    have := hp.le hA
    obtain ⟨h1, h2⟩ := x.lts hA
    obtain ⟨-, -, c, hc', h47, -⟩ := jname (P := 𝒫) (T := 𝒯) x.name
    exact ⟨textarea_dead hA hh x hn hc hp, .inr ⟨x.lt, ⟨c, hc', h47⟩, _, by omega, by omega, .inl x.gt⟩⟩

/-- **block.invalid-placement**: `{` immediately followed by `#` at `t` (`Hash`), inside a quoted or unquoted
    value of an attribute or directive, or inside the content of a `textarea` (`InText`), of an element
    that begins at `j` where the content of any open construct is read (`At`): the code is
    `block_invalid_placement`. -/
theorem invalid_placement {XTs : Option Ext} {L : Level} {j₀ b : Nat} (hA : Answers S X) (hU : Unicode S X) (hh : Hash S X t)
    (ha : At S X D t L Γ j₀ b j) (he : Enter S X L Γ b) (hx : InText S X D t Γ j) :
    (syntaxErrorBlk S X XTs D).map (·.code) = some "block_invalid_placement" := by
  obtain ⟨hd, hop⟩ := hx.dead (ts := XTs.isNone) hA hU hh
  have hjt := hop.lt.1
  have hG : Good S X D t (t + 1) (Allowed S X D XTs.isNone (t + 1) cPlace) := ⟨allowed_low, by omega, fun h => by omega⟩
  obtain ⟨h1, h2, h3, h4⟩ := dead_of_at (T := Gives S X XTs.isNone (t + 1) cPlace) hA hG ha
  have hop' : Opener S b (t + 1) := by
    rcases h2 with rfl | h
    · exact hop
    · exact h.mono (by omega)
  have : Rejected S X XTs D cPlace (t + 1) := code_of_root hA (h4 (by omega)
    (level_of_tail allowed_low hop' he (h3 (by omega) hd.tail)))
  exact this.code (by simp [cPlace]) (by simp [cPlace])

end SvelteSyntax.Pkg09ControlFlow01
