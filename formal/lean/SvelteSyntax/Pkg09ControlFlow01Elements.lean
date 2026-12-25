/-
  Annex D.4 (SvelteSyntax), work package 09-control-flow-01: an element whose content cannot be
  read to its end does not match (sec-elements-syntax, sec-svelte-options-syntax), for every kind
  of element (`ElementKind`), and no other production of a node matches there.
-/
import SvelteSyntax.Pkg09ControlFlow01Blocks

namespace SvelteSyntax.Pkg09ControlFlow01

open SvelteCore SvelteSyntax SvelteSyntax.Generated SvelteSyntax.Errors SvelteSyntax.Full
  SvelteSyntax.RowsFail SvelteSyntax.Pkg00Front01

variable {S : Array Nat} {X : Ext} {D : DeclOracle} {P T : FailProp} {stk : Stk} {i j k pm t : Nat}
  {Γ Γ₁ : Env} {r : Option (Nat × Env)} {h h₁ h₂ : Bool} {a b : Expr}

/-! ## The ends of names -/

/-- The end of an element name (sec-elements-syntax `ElementNameEnd`): it matches at white space,
    `/`, `>` and the end of the source text, and otherwise a tag name character is there. -/
theorem nameEnd_cases (k : Nat) (Γ : Env) :
    ((∃ p, Match grammar S X (.ref 23) k Γ (some p)) ∧
      ∀ c, S[k]? = some c → (WhiteSpace c ∨ c = 47 ∨ c = 62)) ∨
    (Match grammar S X (.ref 23) k Γ none ∧ ∃ p, Match grammar S X (.ref 8) k Γ (some p)) := by
  by_cases hw : WsAt S k
  · obtain ⟨j, hj⟩ := exists_run (S := S) k
    have hlt : k < j := hj.lt_iff.mpr hw
    refine .inl ⟨⟨_, .ref r23 (.choiceOk ((required_iff k Γ _).mpr (.inl ⟨j, rfl, hlt, hj⟩)))⟩, ?_⟩
    intro c hc
    obtain ⟨d, hd, hwd⟩ := hw
    rw [hc] at hd; cases hd
    exact .inl hwd
  · have h1 : Match grammar S X (.ref 1) k Γ none := (required_iff k Γ _).mpr (.inr ⟨rfl, hw⟩)
    cases hc : S[k]? with
    | none =>
      have hn : ∀ c, S[k]? ≠ some c := by simp [hc]
      refine .inl ⟨⟨_, .ref r23 (.choiceNext h1 (.choiceNext (lit_norun (litAt_head (hn _)))
        (.choiceNext (lit_norun (litAt_head (hn _))) (.not (r := none) ?_))))⟩, by simp⟩
      have hm : Match grammar S X .any k Γ _ := .any
      have hs : anyStep S k = none := by
        have := Array.getElem?_eq_none_iff.mp hc
        simp [anyStep]; omega
      rw [hs] at hm
      exact hm
    | some c =>
      by_cases h47 : c = 47
      · subst h47
        exact .inl ⟨⟨_, .ref r23 (.choiceNext h1 (.choiceOk (lit1_run hc)))⟩, by simp⟩
      by_cases h62 : c = 62
      · subst h62
        exact .inl ⟨⟨_, .ref r23 (.choiceNext h1 (.choiceNext (lit_norun (litAt_head (by rw [hc]; simp)))
          (.choiceOk (lit1_run hc))))⟩, by simp⟩
      refine .inr ⟨.ref r23 (.choiceNext h1 (.choiceNext (lit_norun (litAt_head (by rw [hc]; simpa using h47)))
        (.choiceNext (lit_norun (litAt_head (by rw [hc]; simpa using h62))) (.not (r := some (k + 1, Γ)) ?_)))), ?_⟩
      · have hm : Match grammar S X .any k Γ _ := .any
        have hs : anyStep S k = some (k + 1) := by
          have := (Array.getElem?_eq_some_iff.mp hc).1
          simp [anyStep, this]
        rw [hs] at hm
        exact hm
      · have hm : Match grammar S X rule8 k Γ _ := .cls
        have hw' : ¬ WhiteSpace c := fun hh => hw ⟨c, hc, hh⟩
        rw [← inRanges_iff] at hw'
        simp only [inRanges, wsRanges, rule0, List.any_cons, List.any_nil, Bool.or_false, Bool.or_eq_true,
          Bool.and_eq_true, decide_eq_true_eq] at hw'
        have hs : ∀ rs, rule8 = .cls true rs → clsStep S true rs k = some (k + 1) := by
          rintro _ ⟨⟩
          have : inRanges c [(9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (32, 32), (47, 47), (62, 62), (160, 160), (5760, 5760), (8192, 8202), (8232, 8232), (8233, 8233), (8239, 8239), (8287, 8287), (12288, 12288), (65279, 65279)] = false := by
            simp only [inRanges, List.any_cons, List.any_nil, Bool.or_false, Bool.or_eq_false_iff,
              Bool.and_eq_false_iff, decide_eq_false_iff_not]
            omega
          simp [clsStep, hc, this]
        rw [hs _ rfl] at hm
        exact ⟨_, .ref r8 hm⟩

theorem ws_not_lower {c : Nat} (h : WhiteSpace c ∨ c = 47 ∨ c = 62) : ¬ (97 ≤ c ∧ c ≤ 122) := by
  rcases h with h | h | h
  · rw [← inRanges_iff] at h
    simp only [inRanges, wsRanges, rule0, List.any_cons, List.any_nil, Bool.or_false, Bool.or_eq_true,
      Bool.and_eq_true, decide_eq_true_eq] at h
    omega
  · omega
  · omega

/-! ## Names -/

/-- A word of one or more lower case letters. -/
def lower (w : List Nat) : Bool := !w.isEmpty && w.all fun c => 97 ≤ c && c ≤ 122

/-- The name at `i` is `w` (sec-elements-syntax): the text `w` and the end of the name. -/
def NameIs (S : Array Nat) (X : Ext) (i : Nat) (Γ : Env) (w : List Nat) : Prop :=
  litAt S false w i = true ∧ ∃ p, Match grammar S X (.ref 23) (i + w.length) Γ (some p)

/-- Two texts at the same position agree on their common length (sec-match step 1). -/
theorem litAt_agree {w v : List Nat} : ∀ {i : Nat}, litAt S false w i = true → litAt S false v i = true →
    w.take v.length = v.take w.length := by
  induction w generalizing v with
  | nil => intro i _ _; simp
  | cons c w ih =>
    intro i h1 h2
    cases v with
    | nil => simp
    | cons d v =>
      obtain ⟨h3, h4⟩ := litAt_cons.mp h1
      obtain ⟨h5, h6⟩ := litAt_cons.mp h2
      rw [h3] at h5; cases h5
      simp only [List.length_cons, List.take_succ_cons, ih h4 h6]

/-- No word of letters is longer than the name (sec-elements-syntax). -/
theorem NameIs.longest {w v : List Nat} (x : NameIs S X i Γ w) (hv : litAt S false v i = true)
    (hl : lower v = true) : v.length ≤ w.length := by
  obtain ⟨-, p, hp⟩ := x
  apply Classical.byContradiction
  intro hn
  have h1 := litAt_get hv w.length (by omega)
  rcases nameEnd_cases (S := S) (X := X) (i + w.length) Γ with ⟨-, h2⟩ | ⟨h2, -⟩
  · simp only [lower, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at hl
    exact ws_not_lower (h2 _ h1) (hl.2 _ (List.getElem_mem _))
  · have := h2.det hp; cases this

/-- A position has one name (sec-elements-syntax). -/
theorem NameIs.unique {w v : List Nat} (x : NameIs S X i Γ w) (y : NameIs S X i Γ v)
    (hw : lower w = true) (hv : lower v = true) : w = v := by
  have h1 := x.longest y.1 hv
  have h2 := y.longest x.1 hw
  have h3 := litAt_agree x.1 y.1
  rwa [List.take_of_length_le h2, List.take_of_length_le h1] at h3

/-- What an ordered choice of words does (sec-match step 8). -/
def Picks (S : Array Nat) (X : Ext) (i : Nat) (Γ : Env) (ws : List (List Nat)) (e : Expr) : Prop :=
  Match grammar S X e i Γ none ∨
    ∃ w ∈ ws, litAt S false w i = true ∧ Match grammar S X e i Γ (some (i + w.length, Γ))

theorem picks_lit (w : List Nat) : Picks S X i Γ [w] (.lit w false) := by
  cases hl : litAt S false w i with
  | false => exact .inl (lit_norun hl)
  | true => exact .inr ⟨w, by simp, hl, lit_run hl⟩

theorem Picks.choice {ws : List (List Nat)} (w : List Nat) (x : Picks S X i Γ ws b) :
    Picks S X i Γ (w :: ws) (.choice (.lit w false) b) := by
  cases hl : litAt S false w i with
  | true => exact .inr ⟨w, by simp, hl, .choiceOk (lit_run hl)⟩
  | false =>
    rcases x with x | ⟨v, h1, h2, h3⟩
    · exact .inl (.choiceNext (lit_norun hl) x)
    · exact .inr ⟨v, List.mem_cons_of_mem _ h1, h2, .choiceNext (lit_norun hl) h3⟩

/-- A choice of words and the end of a name matches only at a name that is one of the words. -/
theorem Picks.name {ws : List (List Nat)} (x : Picks S X i Γ ws a) :
    Match grammar S X (.seq a (.ref 23)) i Γ none ∨
      ∃ w ∈ ws, NameIs S X i Γ w ∧ ∃ p, Match grammar S X (.seq a (.ref 23)) i Γ (some p) := by
  rcases x with x | ⟨w, h1, h2, h3⟩
  · exact .inl (.seqFail x)
  · rcases nameEnd_cases (S := S) (X := X) (i + w.length) Γ with ⟨⟨p, hp⟩, -⟩ | ⟨hp, -⟩
    · exact .inr ⟨w, h1, ⟨h2, p, hp⟩, p, .seqOk h3 hp⟩
    · exact .inl (.seqOk h3 hp)

/-- At the name `w`, a choice of other words and the end of a name does not match. -/
theorem Picks.other {ws : List (List Nat)} {w : List Nat} (x : Picks S X i Γ ws a)
    (y : NameIs S X i Γ w) (hw : lower w = true) (hn : ∀ v ∈ ws, lower v = true ∧ v ≠ w) :
    Match grammar S X (.seq a (.ref 23)) i Γ none := by
  rcases x.name with h | ⟨v, h1, h2, -⟩
  · exact h
  · exact absurd (h2.unique y (hn v h1).1 hw) (hn v h1).2

/-- At a text that no word of the list begins with or continues, the choice does not match. -/
theorem Picks.far {ws : List (List Nat)} {v : List Nat} (x : Picks S X i Γ ws a)
    (y : litAt S false v i = true) (hn : ∀ w ∈ ws, w.take v.length ≠ v.take w.length) :
    Match grammar S X (.seq a (.ref 23)) i Γ none := by
  rcases x.name with h | ⟨w, h1, h2, -⟩
  · exact h
  · exact absurd (litAt_agree h2.1 y) (hn w h1)

/-- If a word of a choice is the name, the choice and the end of a name match, where no word before
    it in the choice is a prefix of it. -/
theorem choice_picks {ws : List (List Nat)} {e : Expr} {w : List Nat} (hx : NameIs S X i Γ w)
    (hl : ∀ v ∈ ws, lower v = true)
    (hp : ws.Pairwise fun u v => u ≠ v.take u.length)
    (he : ws ≠ []) (hf : ∀ v ∈ ws.getLast?, e = .lit v false) (hm : w ∈ ws) :
    Match grammar S X (choiceTo (ws.dropLast.map (.lit · false)) e) i Γ (some (i + w.length, Γ)) := by
  induction ws with
  | nil => exact absurd rfl he
  | cons v ws ih =>
    cases ws with
    | nil =>
      simp only [List.mem_singleton] at hm; subst hm
      rw [hf w (by simp)]
      exact lit_run hx.1
    | cons v' ws =>
      rw [List.dropLast_cons_of_ne_nil (by simp), List.map_cons]
      rcases List.mem_cons.mp hm with rfl | hm'
      · exact .choiceOk (lit_run hx.1)
      · refine .choiceNext (lit_norun ?_) (ih (fun u hu => hl u (List.mem_cons_of_mem _ hu))
          (List.pairwise_cons.mp hp).2 (by simp) (by simpa using hf) hm')
        cases hv : litAt S false v i with
        | false => rfl
        | true =>
          have h1 := hx.longest hv (hl v List.mem_cons_self)
          have h2 := litAt_agree hv hx.1
          rw [List.take_of_length_le h1] at h2
          exact absurd h2 ((List.pairwise_cons.mp hp).1 w hm')

/-- The words of `famName` (sec-elements-syntax). -/
def famWords : Fin 10 → List (List Nat)
  | 0 => [[108, 105]]
  | 1 => [[100, 116], [100, 100]]
  | 2 => [[112]]
  | 3 => [[114, 116], [114, 112]]
  | 4 => [[111, 112, 116, 103, 114, 111, 117, 112]]
  | 5 => [[111, 112, 116, 105, 111, 110]]
  | 6 => [[116, 104, 101, 97, 100], [116, 98, 111, 100, 121]]
  | 7 => [[116, 102, 111, 111, 116]]
  | 8 => [[116, 114]]
  | 9 => [[116, 100], [116, 104]]

/-- `textarea` -/
def kTextarea : List Nat := [116, 101, 120, 116, 97, 114, 101, 97]

/-- The words of the third alternative of `ownNames` (sec-elements-syntax). -/
def thirdWords : List (List Nat) :=
  [kTextarea, [108, 105], [100, 116], [100, 100], [112], [114, 116], [114, 112],
    [111, 112, 116, 103, 114, 111, 117, 112], [111, 112, 116, 105, 111, 110], [116, 104, 101, 97, 100],
    [116, 98, 111, 100, 121], [116, 102, 111, 111, 116], [116, 114], [116, 100], [116, 104]]

/-- The names of the void elements but `!doctype` (sec-elements-syntax). -/
def voidWords : List (List Nat) :=
  [[97, 114, 101, 97], [98, 97, 115, 101], [98, 114], [99, 111, 108], [99, 111, 109, 109, 97, 110, 100],
    [101, 109, 98, 101, 100], [104, 114], [105, 109, 103], [105, 110, 112, 117, 116],
    [107, 101, 121, 103, 101, 110], [108, 105, 110, 107], [109, 101, 116, 97], [112, 97, 114, 97, 109],
    [115, 111, 117, 114, 99, 101], [116, 114, 97, 99, 107], [119, 98, 114]]

/-- `script`, `style` -/
def rawWords : List (List Nat) := [[115, 99, 114, 105, 112, 116], [115, 116, 121, 108, 101]]

theorem picks_fam (n : Fin 10) : Picks S X i Γ (famWords n) (famName n) := by
  match n with
  | 0 | 2 | 4 | 5 | 7 | 8 => exact picks_lit _
  | 1 | 3 | 6 | 9 => exact (picks_lit _).choice _

theorem picks_void (hc : S[i]? ≠ some 33) : ∃ e, rule26 = .seq e (.ref 23) ∧ Picks S X i Γ voidWords e := by
  refine ⟨_, rfl, ?_⟩
  unfold voidWords
  refine Picks.choice _ (Picks.choice _ (Picks.choice _ (Picks.choice _ (Picks.choice _ (Picks.choice _
    (Picks.choice _ (Picks.choice _ (Picks.choice _ (Picks.choice _ (Picks.choice _ (Picks.choice _
    (Picks.choice _ (Picks.choice _ (Picks.choice _ (Picks.choice _ (.inl ?_))))))))))))))))
  have hm : Match grammar S X (.lit [33, 100, 111, 99, 116, 121, 112, 101] true) i Γ _ := .lit
  have hs : litStep S [33, 100, 111, 99, 116, 121, 112, 101] true i = none := by
    have : litAt S true [33, 100, 111, 99, 116, 121, 112, 101] i = false := by
      simp only [litAt]
      cases hd : S[i]? with
      | none => rfl
      | some d =>
        have hd' : d ≠ 33 := by rintro rfl; exact hc hd
        simp only [Bool.and_eq_false_imp]
        intro h33
        exfalso
        apply hd'
        simp only [ite_true, beq_iff_eq, lowerAscii] at h33
        split at h33 <;> simp at h33 <;> omega
    simp [litStep, this]
  rw [hs] at hm
  exact hm

theorem picks_raw : ∃ e, rule27 = .seq e (.ref 23) ∧ Picks S X i Γ rawWords e :=
  ⟨_, rfl, (picks_lit _).choice _⟩

/-- What the guards of the productions of a regular element find at the name at `i`
    (sec-elements-syntax, sec-closed-by-start-tag): only the names of the family `n?`, if any. -/
structure Names (S : Array Nat) (X : Ext) (i : Nat) (Γ : Env) (n? : Option (Fin 10)) : Prop where
  void : Match grammar S X (.ref 26) i Γ none
  raw : Match grammar S X (.ref 27) i Γ none
  textarea : Match grammar S X (.seq (.lit kTextarea false) (.ref 23)) i Γ none
  fam : ∀ m, n? ≠ some m → Match grammar S X (.seq (famName m) (.ref 23)) i Γ none
  own : ∀ m, n? = some m → ∃ p, Match grammar S X (.seq (famName m) (.ref 23)) i Γ (some p)

/-- At a name with no production of its own (`ownNames`), no guard matches. -/
theorem names_own (hx : Match grammar S X ownNames i Γ none) : Names S X i Γ none := by
  cases hx with
  | choiceNext h1 hx =>
  cases hx with
  | choiceNext h2 hx =>
  have hno : ∀ w ∈ thirdWords, ¬ NameIs S X i Γ w := by
    intro w hw hn
    have h3 := choice_picks (e := .lit [116, 104] false) hn (by decide) (by decide) (by decide)
      (by intro v hv; simp [thirdWords] at hv; subst hv; rfl) hw
    obtain ⟨p, hp⟩ := hn.2
    have := (Match.seqOk h3 hp).det hx
    cases this
  refine ⟨h1, h2, ?_, fun m _ => ?_, by simp⟩
  · rcases (picks_lit (S := S) (X := X) (i := i) (Γ := Γ) kTextarea).name with h | ⟨w, hw, hn, -⟩
    · exact h
    · exact absurd hn (hno w ((by decide : ∀ w ∈ [kTextarea], w ∈ thirdWords) w hw))
  · rcases (picks_fam (S := S) (X := X) (i := i) (Γ := Γ) m).name with h | ⟨w, hw, hn, -⟩
    · exact h
    · exact absurd hn (hno w ((by decide : ∀ m : Fin 10, ∀ w ∈ famWords m, w ∈ thirdWords) m w hw))

/-- At a name of a family, only the guard of that family matches. -/
theorem names_fam {n : Fin 10} {p : Nat × Env}
    (hx : Match grammar S X (.seq (famName n) (.ref 23)) i Γ (some p)) : Names S X i Γ (some n) := by
  rcases (picks_fam (S := S) (X := X) (i := i) (Γ := Γ) n).name with h | ⟨w, hw, hn, -⟩
  · cases h.det hx
  have hl : lower w = true := (by decide : ∀ m : Fin 10, ∀ w ∈ famWords m, lower w = true) n w hw
  have hc : S[i]? ≠ some 33 := by
    cases w with
    | nil => cases hl
    | cons c w =>
      rw [(litAt_cons.mp hn.1).1]
      simp only [lower, Bool.and_eq_true, List.all_cons, decide_eq_true_eq] at hl
      simp only [ne_eq, Option.some.injEq]; omega
  obtain ⟨_, h1, h2⟩ := picks_void (X := X) (Γ := Γ) hc
  obtain ⟨_, h3, h4⟩ := picks_raw (S := S) (X := X) (i := i) (Γ := Γ)
  have e1 := (by decide : ∀ m : Fin 10, ∀ w ∈ famWords m, ∀ v ∈ voidWords, lower v = true ∧ v ≠ w) n w hw
  have e2 := (by decide : ∀ m : Fin 10, ∀ w ∈ famWords m, ∀ v ∈ rawWords, lower v = true ∧ v ≠ w) n w hw
  have e3 := (by decide : ∀ m : Fin 10, ∀ w ∈ famWords m, ∀ v ∈ [kTextarea], lower v = true ∧ v ≠ w) n w hw
  have e4 := (by decide : ∀ n m : Fin 10, some n ≠ some m → ∀ w ∈ famWords n, ∀ v ∈ famWords m,
    lower v = true ∧ v ≠ w) n
  exact ⟨.ref r26 (h1 ▸ h2.other hn hl e1), .ref r27 (h3 ▸ h4.other hn hl e2),
    (picks_lit _).other hn hl e3, fun m hm => (picks_fam m).other hn hl (e4 m hm w hw),
    fun m hm => by cases hm; exact ⟨_, hx⟩⟩

/-- `svelte:` -/
def kSvelte : List Nat := [115, 118, 101, 108, 116, 101, 58]

/-- At `svelte:`, no guard of a regular element matches (sec-elements-syntax). -/
theorem names_svelte (hx : litAt S false kSvelte i = true) : Names S X i Γ none := by
  obtain ⟨_, h1, h2⟩ := picks_void (S := S) (i := i) (X := X) (Γ := Γ) (by rw [(litAt_cons.mp hx).1]; simp)
  obtain ⟨_, h3, h4⟩ := picks_raw (S := S) (X := X) (i := i) (Γ := Γ)
  exact ⟨.ref r26 (h1 ▸ h2.far hx (by decide)), .ref r27 (h3 ▸ h4.far hx (by decide)),
    (picks_lit _).far hx (by decide), fun m _ => (picks_fam m).far hx
      ((by decide : ∀ m : Fin 10, ∀ w ∈ famWords m, w.take kSvelte.length ≠ kSvelte.take w.length) m), by simp⟩

/-! ## Elements -/

/-- The frame of an element (sec-blocks-syntax-errors). -/
theorem Around.element {κ : Kind} (hs : Around pm stk) (hk : isConstruct k = true) (hk' : kindOfNT k = κ)
    (hn : (k != 64 && k != 13 && (k != 3 && k != 18)) = true)
    (hb : (blockTags.contains k && !contents.contains k) = false) (hj : j < pm) :
    Ctx pm κ ((k, j) :: stk) :=
  ⟨hs.base.push (okFrame_lt hn hj), (kindOf_construct hk).trans hk', fun _ => hs.outside.push hb⟩

/-- What is around the parts of an element. -/
theorem Ctx.out {κ : Kind} (hs : Ctx pm κ stk) (hk : κ.isBlock = false) : Around pm stk :=
  ⟨hs.base, hs.outside hk⟩

/-- What is known of an element that is open: its name from `j + 1` to `n`, and its start tag up to
    the `>` at `a` (sec-elements-syntax). -/
structure Opened (S : Array Nat) (X : Ext) (D : DeclOracle) (t j n a : Nat) (Γ : Env) : Prop where
  lt : S[j]? = some 60
  name : Match grammar S X (.ref NT.ElementName) (j + 1) Γ (some (n, Γ))
  tag : Match grammar S X (.ref NT.StartTag) n ((0, slice S (j + 1) n) :: Γ)
    (some (a, (0, slice S (j + 1) n) :: Γ))
  quiet : Quiet S X D t (.ref NT.StartTag) n ((0, slice S (j + 1) n) :: Γ)
  gt : S[a]? = some 62

theorem Opened.lts {n a : Nat} (hA : Answers S X) (x : Opened S X D t j n a Γ) : j + 1 < n ∧ n ≤ a :=
  ⟨(jname (P := fun _ _ _ => True) (T := fun _ _ _ => True) x.name).1, Match.le hA.sound x.tag rfl⟩

/-- The name and the start tag of an open element are read (sec-elements-syntax). -/
theorem Opened.head {n a : Nat} (hA : Answers S X) (hG : Good S X D t pm P) (ha : a + 1 ≤ t)
    (x : Opened S X D t j n a Γ) (hs : Around pm stk)
    (hd : J S X P T stk b a ((0, slice S (j + 1) n) :: Γ) none h) :
    J S X P T stk (.seq (.capture 0 (.ref 22)) (.seq (.ref 55) b)) (j + 1) Γ none h := by
  obtain ⟨h1, h2⟩ := x.lts hA
  have := hG.le
  have hn := (jname (T := T) x.name).2.1 stk (hG.low.cls (by omega))
  exact (J.seq (h₁ := false) (h₂ := h) hn.capture ((J.seq (quiet_J hG hs x.tag x.quiet) hd).flag
    (h₁ := h) (by simp))).flag (by simp)

/-- An open element whose content cannot be read to its end (sec-elements-syntax): the part of its
    production after `<`, with the content `L.content` and the end `L.close`. -/
theorem Opened.body {n a : Nat} {L : Level} {c : Expr} (hA : Answers S X) (hG : Good S X D t pm P)
    (ha : a + 1 ≤ t) (x : Opened S X D t j n a Γ) (hs : Ctx pm L.kind stk)
    (hk : L.kind.isBlock = false) (hc : L.clauses = none) (hl : L.close = some c)
    (hd : LevelDead S X P T pm L ((0, slice S (j + 1) n) :: Γ) (a + 1) (a + 1)) :
    J S X P T stk (.seq (.capture 0 (.ref 22)) (.seq (.ref 55) (.choice (.lit [47, 62] false)
      (.seq (.lit [62] false) (.seq (.ref L.content) c))))) (j + 1) Γ none true := by
  have := hG.le
  refine x.head hA hG ha (hs.out hk) ((J.choiceR (h₁ := false) (h₂ := true)
    (jlitHead hG.low (by rw [x.gt]; simp) (by omega)) ?_).flag (by simp))
  exact (J.seq (jlit1 x.gt) (hd.closed hc hl hs)).flag (by simp)

theorem jand (x : Match grammar S X (.seq (.lit [60] false) a) j Γ none) :
    J S X P T stk (.seq (.and (.seq (.lit [60] false) a)) b) j Γ none false := .seqNo (.andNo x)

/-- An alternative of a regular element (sec-elements-syntax): its guard fails, or it is the
    production of the element and fails after its content. -/
theorem regular_alt {g : Expr} (hlt : S[j]? = some 60)
    (h0 : Match grammar S X g (j + 1) Γ none ∨ ((∃ p, Match grammar S X g (j + 1) Γ (some p)) ∧
      J S X P T stk b (j + 1) Γ none true)) :
    ∃ h, J S X P T stk (.seq (.and (.seq (.lit [60] false) g)) (.seq (.lit [60] false) b)) j Γ none h ∧
      ((∃ p, Match grammar S X g (j + 1) Γ (some p)) → h = true) := by
  rcases h0 with h1 | ⟨⟨p, hp⟩, h2⟩
  · exact ⟨false, .seqNo (.andNo (.seqOk (lit1_run hlt) h1)), fun ⟨p, hp⟩ => by cases h1.det hp⟩
  · exact ⟨true, (J.seq (.andYes (.seqOk (lit1_run hlt) hp)) (.seq (jlit1 hlt) h2)).flag (by simp),
      fun _ => rfl⟩

/-- Two choices, one after the other. -/
theorem or_step (x : ∃ h, J S X P T stk a j Γ none h ∧ (h₁ = true → h = true))
    (y : ∃ h, J S X P T stk b j Γ none h ∧ (h₂ = true → h = true)) :
    ∃ h, J S X P T stk (.choice a b) j Γ none h ∧ ((h₁ || h₂) = true → h = true) := by
  obtain ⟨h, x, hx⟩ := x
  obtain ⟨h', y, hy⟩ := y
  refine ⟨_, .choiceR x y, ?_⟩
  cases h₁ <;> cases h₂ <;> simp_all

/-- Whether the element is of the family `m` (sec-elements-syntax). -/
def isFam (n? : Option (Fin 10)) (m : Fin 10) : Bool := n? == some m

theorem or_fams (n : Fin 10) : (false || (false || (false || (isFam (some n) 0 || (isFam (some n) 1 ||
    (isFam (some n) 2 || (isFam (some n) 3 || (isFam (some n) 4 || (isFam (some n) 5 ||
    (isFam (some n) 6 || (isFam (some n) 7 || (isFam (some n) 8 || (isFam (some n) 9 || h))))))))))))) = true := by
  have : ∀ n : Fin 10, (isFam (some n) 0 || (isFam (some n) 1 ||
    (isFam (some n) 2 || (isFam (some n) 3 || (isFam (some n) 4 || (isFam (some n) 5 ||
    (isFam (some n) 6 || (isFam (some n) 7 || (isFam (some n) 8 || (isFam (some n) 9))))))))))  = true := by decide
  have := this n
  revert this
  simp only [Bool.or_eq_true, Bool.false_eq_true, false_or]
  intro h
  rcases h with h | h | h | h | h | h | h | h | h | h <;> simp [h]

/-- **The regular elements** (sec-elements-syntax, sec-closed-by-start-tag): at an open element whose
    content cannot be read to its end, or that is not a regular element, neither `RegularElement`
    nor `RegularElementOmittedEnd` matches. -/
theorem regular_dead {n? : Option (Fin 10)} (hL : Low S X D pm P) (hj : j + 1 < pm)
    (hlt : S[j]? = some 60) (hn : Names S X (j + 1) Γ n?)
    (hs : Ctx pm .regular ((25, j) :: stk)) (hs' : Ctx pm .regular ((44, j) :: stk))
    (hf : ∀ m, n? = some m → ∀ stk, Ctx pm .regular stk →
      J S X P T stk (.seq (.capture 0 (.ref 22)) (.seq (.ref 55) (.choice (.lit [47, 62] false)
        (.seq (.lit [62] false) (.seq (.ref (Level.fam m).content) (.choice (.ref 24) (.choice
          (.and (.ref (34 + m))) (.ref 31)))))))) (j + 1) Γ none true ∧
      J S X P T stk (.seq (.capture 0 (.ref 22)) (.seq (.ref 55)
        (.seq (.lit [62] false) (.seq (.ref (Level.fam m).content) (.and (.ref (34 + m)))))))
        (j + 1) Γ none false)
    (hp : (∃ p, Match grammar S X (.ref 28) (j + 1) Γ (some p)) ∨
      (Match grammar S X (.ref 28) (j + 1) Γ none ∧ n? = none ∧ ∀ stk, Ctx pm .regular stk →
        J S X P T stk (.seq (.capture 0 (.ref 22)) (.seq (.ref 55) (.choice (.lit [47, 62] false)
          (.seq (.lit [62] false) (.seq (.ref 15) (.choice (.ref 24) (.ref 31))))))) (j + 1) Γ none true)) :
    (∃ h, J S X P T stk (.ref 25) j Γ none h ∧ ((n?.isSome = true ∨
      Match grammar S X (.ref 28) (j + 1) Γ none) → h = true)) ∧
      J S X P T stk (.ref 44) j Γ none false := by
  have g1 : ∀ {g b : Expr} {s : Stk}, Match grammar S X g (j + 1) Γ none →
      ∃ h, J S X P T s (.seq (.and (.seq (.lit [60] false) g)) (.seq (.lit [60] false) b)) j Γ none h ∧
        (false = true → h = true) := fun hg => ⟨false, jand (.seqOk (lit1_run hlt) hg), by simp⟩
  constructor
  · have g2 : ∀ (m : Fin 10), ∃ h, J S X P T ((25, j) :: stk) (.seq (.and (.seq (.lit [60] false)
        (.seq (famName m) (.ref 23)))) (.seq (.lit [60] false) (.seq (.capture 0 (.ref 22)) (.seq (.ref 55)
        (.choice (.lit [47, 62] false) (.seq (.lit [62] false) (.seq (.ref (Level.fam m).content)
        (.choice (.ref 24) (.choice (.and (.ref (34 + m))) (.ref 31))))))))) ) j Γ none h ∧
        (isFam n? m = true → h = true) := by
      intro m
      by_cases hm : n? = some m
      · obtain ⟨h, h1, h2⟩ := regular_alt hlt (.inr ⟨hn.own m hm, (hf m hm _ hs).1⟩)
        exact ⟨h, h1, fun _ => h2 (hn.own m hm)⟩
      · obtain ⟨h, h1, -⟩ := g1 (s := (25, j) :: stk) (hn.fam m hm)
        exact ⟨h, h1, fun hi => absurd (by simpa [isFam] using hi) hm⟩
    have hplain : ∃ h, J S X P T ((25, j) :: stk) (.seq (.lit [60] false) (.seq (.not (.ref 28))
        (.seq (.capture 0 (.ref 22)) (.seq (.ref 55) (.choice (.lit [47, 62] false)
          (.seq (.lit [62] false) (.seq (.ref 15) (.choice (.ref 24) (.ref 31))))))))) j Γ none h ∧
        ((n? = none ∧ Match grammar S X (.ref 28) (j + 1) Γ none) → h = true) := by
      rcases hp with ⟨p, hp⟩ | ⟨hp, -, hb⟩
      · refine ⟨false, (J.seq (h₂ := false) (jlit1 hlt) (.seqNo (.notNo hp (hL.not hj) (by simp)))).flag (by simp), ?_⟩
        rintro ⟨-, h⟩; cases h.det hp
      · exact ⟨true, (J.seq (jlit1 hlt) (.seq (.notOk hp) (hb _ hs))).flag (by simp), fun _ => rfl⟩
    obtain ⟨hl, hq, hql⟩ := hplain
    have hall : ∃ h, J S X P T ((25, j) :: stk) rule25 j Γ none h ∧ (_ = true → h = true) := or_step (g1 hn.void) (or_step (g1 hn.raw)
      (or_step (g1 hn.textarea) (or_step (g2 0) (or_step (g2 1) (or_step (g2 2) (or_step (g2 3)
      (or_step (g2 4) (or_step (g2 5) (or_step (g2 6) (or_step (g2 7) (or_step (g2 8) (or_step (g2 9)
      ⟨hl, hq, (id : hl = true → hl = true)⟩))))))))))))
    obtain ⟨h, h1, h2⟩ := hall
    refine ⟨h, .refN r25 h1, fun hx => h2 ?_⟩
    cases n? with
    | some n => exact or_fams n
    | none =>
      have : hl = true := hql ⟨rfl, by simpa using hx⟩
      simp [this]
  · have g2 : ∀ (m : Fin 10), ∃ h, J S X P T ((44, j) :: stk) (.seq (.and (.seq (.lit [60] false)
        (.seq (famName m) (.ref 23)))) (.seq (.lit [60] false) (.seq (.capture 0 (.ref 22)) (.seq (.ref 55)
        (.seq (.lit [62] false) (.seq (.ref (Level.fam m).content) (.and (.ref (34 + m))))))))) j Γ none h ∧
        (false = true → h = true) := by
      intro m
      by_cases hm : n? = some m
      · obtain ⟨p, hp⟩ := hn.own m hm
        exact ⟨false, (J.seq (.andYes (.seqOk (lit1_run hlt) hp)) (.seq (jlit1 hlt) (hf m hm _ hs').2)).flag
          (by simp), by simp⟩
      · exact g1 (hn.fam m hm)
    obtain ⟨h, h1, -⟩ := or_step (g2 0) (or_step (g2 1) (or_step (g2 2) (or_step (g2 3)
      (or_step (g2 4) (or_step (g2 5) (or_step (g2 6) (or_step (g2 7) (or_step (g2 8) (g2 9)))))))))
    exact (J.refN r44 h1).flag (by simp)

end SvelteSyntax.Pkg09ControlFlow01
