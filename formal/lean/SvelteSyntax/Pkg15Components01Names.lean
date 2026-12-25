/-
  Annex D.4 (SvelteSyntax), work package 15-components-01: the names of components
  (sec-component-elements-syntax `RegularElementComponentName`) as names of elements
  (sec-elements-syntax `ElementName`): the two readings of a name end at the same position, and no
  name of a component is a name of another element.
-/
import SvelteSyntax.Pkg15Components01Core

namespace SvelteSyntax.Pkg15Components01

open SvelteCore SvelteSyntax SvelteSyntax.Generated SvelteSyntax.Errors SvelteSyntax.Full
  SvelteSyntax.RowsFail SvelteSyntax.Pkg00Front01 SvelteSyntax.Pkg09ControlFlow01

variable {S : Array Nat} {X : Ext} {D : DeclOracle} {stk : Stk} {i j k n m pm t : Nat}
  {Γ Γ₁ : Env} {a b : Expr}

/-- The answers of the Unicode nonterminals (sec-external-unicode) that this package reads: each
    matches one code point, which is not white space, `/` or `>`; an ASCII code point with the
    property Uppercase_Letter is one of `A` to `Z`, one with ID_Start is a letter, and one with
    ID_Continue is a letter, a digit or `_`. -/
structure Letters (S : Array Nat) (X : Ext) : Prop where
  upper : ∀ q e, X .unicodeUppercaseLetter q = some e → e = q + 1 ∧
    ∃ c, S[q]? = some c ∧ isNameEnd c = false ∧ (c < 128 → 65 ≤ c ∧ c ≤ 90)
  start : ∀ q e, X .unicodeIDStart q = some e → e = q + 1 ∧
    ∃ c, S[q]? = some c ∧ isNameEnd c = false ∧ (c < 128 → isAsciiLetter c = true)
  part : ∀ q e, X .unicodeIDContinue q = some e → e = q + 1 ∧
    ∃ c, S[q]? = some c ∧ isNameEnd c = false ∧ (c < 128 → isAsciiLetter c = true ∨ (48 ≤ c ∧ c ≤ 57) ∨ c = 95)

/-- A code point of the name of a component: not the end of a name, nor `!` or `:`. -/
def Okc (c : Nat) : Prop := isNameEnd c = false ∧ c ≠ 58 ∧ c ≠ 33

/-- A code point that is in the name of a component and in no name of another element of the
    grammar: `.`, an uppercase ASCII letter, or a code point outside ASCII. -/
def Farc (c : Nat) : Prop := c = 46 ∨ (65 ≤ c ∧ c ≤ 90) ∨ 128 ≤ c

/-- Every code point from `i` to `m` satisfies `f`. -/
def Run (S : Array Nat) (f : Nat → Prop) (i m : Nat) : Prop := ∀ r, i ≤ r → r < m → ∃ c, S[r]? = some c ∧ f c

theorem Run.trans {f : Nat → Prop} (x : Run S f i j) (y : Run S f j m) : Run S f i m := by
  intro r h1 h2
  by_cases h : r < j
  · exact x r h1 h
  · exact y r (by omega) h2

theorem Run.one {f : Nat → Prop} {c : Nat} (hc : S[i]? = some c) (hf : f c) : Run S f i (i + 1) := by
  intro r h1 h2
  have : r = i := by omega
  subst this
  exact ⟨c, hc, hf⟩

theorem Run.mono {f g : Nat → Prop} (x : Run S f i m) (h : ∀ c, f c → g c) : Run S g i m := by
  intro r h1 h2
  obtain ⟨c, hc, hf⟩ := x r h1 h2
  exact ⟨c, hc, h c hf⟩

/-- The end of a name is at `m` (sec-elements-syntax `ElementNameEnd`): white space, `/`, `>`, or the
    end of the source text. -/
def NameStop (S : Array Nat) (m : Nat) : Prop := ∀ c, S[m]? = some c → isNameEnd c = true

/-- The run and the end of a name determine its end. -/
theorem stop_unique {f g : Nat → Prop} (hf : ∀ c, f c → isNameEnd c = false) (hg : ∀ c, g c → isNameEnd c = false)
    (h1 : Run S f i m) (h2 : NameStop S m) (h3 : Run S g i n) (h4 : NameStop S n) (hm : i ≤ m) (hn : i ≤ n) :
    m = n := by
  rcases Nat.lt_trichotomy m n with h | h | h
  · obtain ⟨c, hc, hg'⟩ := h3 m hm h
    exact absurd (h2 c hc) (by simp [hg c hg'])
  · exact h
  · obtain ⟨c, hc, hf'⟩ := h1 n hn h
    exact absurd (h4 c hc) (by simp [hf c hf'])

/-! ## `ElementName` and `ElementNameEnd` -/

theorem nameEnd_iff (c : Nat) : isNameEnd c = inRanges c [(9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (32, 32), (47, 47), (62, 62), (160, 160), (5760, 5760), (8192, 8202), (8232, 8232), (8233, 8233), (8239, 8239), (8287, 8287), (12288, 12288), (65279, 65279)] := by
  rw [Bool.eq_iff_iff]
  simp only [isNameEnd, Bool.or_eq_true, beq_iff_eq, isWs_iff, ← inRanges_iff]
  simp only [inRanges, wsRanges, rule0, List.any_cons, List.any_nil, Bool.or_false, Bool.or_eq_true,
    Bool.and_eq_true, decide_eq_true_eq]
  omega

theorem ref23_stop {p : Nat × Env} (h : Match grammar S X (.ref 23) k Γ (some p)) : NameStop S k := by
  rcases nameEnd_cases (S := S) (X := X) k Γ with ⟨-, h2⟩ | ⟨h2, -⟩
  · intro c hc
    rcases h2 c hc with h | h | h
    · simp [isNameEnd, isWs_iff.mpr h]
    · subst h; rfl
    · subst h; rfl
  · cases h2.det h

theorem ref23_of_stop (h : NameStop S k) : ∃ p, Match grammar S X (.ref 23) k Γ (some p) := by
  rcases nameEnd_cases (S := S) (X := X) k Γ with ⟨h1, -⟩ | ⟨-, p, hp⟩
  · exact h1
  · exfalso
    obtain ⟨p1, p2⟩ := p
    obtain ⟨-, Γ', hm⟩ := ref_some r8 hp
    generalize hr : some (p1, Γ') = r at hm
    unfold rule8 at hm
    cases hm with
    | cls =>
      unfold clsStep at hr
      split at hr
      · rename_i c hc
        have := h c hc
        rw [nameEnd_iff] at this
        rw [this] at hr
        simp at hr
      · simp at hr

/-- `ElementName` reads the code points up to the end of a name (sec-elements-syntax). -/
theorem name_run (h : Match grammar S X (.ref 22) i Γ (some (n, Γ₁))) :
    i < n ∧ Run S (isNameEnd · = false) i n ∧ NameStop S n := by
  obtain ⟨-, Γ', hm⟩ := ref_some r22 h
  have key : ∀ {e : Expr} {i : Nat} {Γ : Env} {r}, Match grammar S X e i Γ r → ∀ rs j Γ', e = .star (.cls true rs) →
      (∀ c, isNameEnd c = inRanges c rs) → r = some (j, Γ') → i ≤ j ∧ Run S (isNameEnd · = false) i j ∧ NameStop S j := by
    intro e i Γ r hm
    induction hm with
    | @starDone e' i Γ hm _ =>
      rintro rs j Γ' he hrs hr
      cases he
      simp only [Option.some.injEq, Prod.mk.injEq] at hr
      obtain ⟨rfl, rfl⟩ := hr
      refine ⟨Nat.le_refl _, fun r h1 h2 => by omega, ?_⟩
      generalize hr : none = r at hm
      cases hm with
      | cls =>
        intro c hc
        rw [hrs]
        cases h : inRanges c rs with
        | true => rfl
        | false => simp [clsStep, hc, h] at hr
    | @starStep e' i Γ k Γ₁ r hm hm2 _ ih =>
      rintro rs j Γ' he hrs hr
      cases he
      obtain ⟨h1, h2, h3⟩ := ih rs j Γ' rfl hrs hr
      generalize hr' : some (k, Γ₁) = r' at hm
      cases hm with
      | cls =>
        cases hc : clsStep S true rs i with
        | none => rw [hc] at hr'; simp at hr'
        | some k' =>
          have hc' := hc
          obtain ⟨rfl, hi⟩ := clsStep_eq hc
          rw [hc'] at hr'
          simp only [Option.map_some, Option.some.injEq, Prod.mk.injEq] at hr'
          obtain ⟨rfl, -⟩ := hr'
          refine ⟨by omega, (Run.one (c := S[i]) (by simp [hi]) ?_).trans h2, h3⟩
          rw [hrs]
          cases h : inRanges S[i] rs with
          | false => rfl
          | true => simp [clsStep, hi, h] at hc'
    | _ => rintro _ _ _ he; cases he
  generalize hr : some (n, Γ') = r at hm
  cases hm with
  | plus hm =>
    subst hr
    obtain ⟨k, Γ2, h1, h2⟩ := seq_some hm
    have h3 := key (.starStep h1 h2 ) _ n Γ' rfl nameEnd_iff rfl
    refine ⟨?_, h3.2⟩
    have h4 := key h2 _ n Γ' rfl nameEnd_iff rfl
    generalize hr' : some (k, Γ2) = r' at h1
    cases h1 with
    | cls =>
      cases hc : clsStep S true _ i with
      | none => rw [hc] at hr'; simp at hr'
      | some k' =>
        rw [hc] at hr'
        simp only [Option.map_some, Option.some.injEq, Prod.mk.injEq] at hr'
        obtain ⟨rfl, rfl⟩ := hr'
        obtain ⟨rfl, -⟩ := clsStep_eq hc
        omega

/-- `ElementName` matches a run of code points up to the end of a name (sec-elements-syntax). -/
theorem name_of_run (hi : i < n) (h : Run S (isNameEnd · = false) i n) (hs : NameStop S n) :
    Match grammar S X (.ref 22) i Γ (some (n, Γ)) := by
  have step : ∀ {i}, (∃ c, S[i]? = some c ∧ isNameEnd c = false) → ∀ rs, (∀ c, isNameEnd c = inRanges c rs) →
      Match grammar S X (.cls true rs) i Γ (some (i + 1, Γ)) := by
    rintro i ⟨c, hc, he⟩ rs hrs
    have hm : Match grammar S X (.cls true rs) i Γ _ := .cls
    have : clsStep S true rs i = some (i + 1) := by simp [clsStep, hc, ← hrs, he]
    rw [this] at hm; exact hm
  have star : ∀ (d i : Nat), n = i + d → Run S (isNameEnd · = false) i n → ∀ rs, (∀ c, isNameEnd c = inRanges c rs) →
      Match grammar S X (.star (.cls true rs)) i Γ (some (n, Γ)) := by
    intro d
    induction d with
    | zero =>
      rintro i hi - rs hrs
      obtain rfl : n = i := hi
      refine .starDone ?_
      have hm : Match grammar S X (.cls true rs) n Γ _ := .cls
      have : clsStep S true rs n = none := by
        unfold clsStep
        split
        · rename_i c hc
          have := hs c hc
          rw [hrs] at this
          simp [this]
        · rfl
      rw [this] at hm; exact hm
    | succ d ih =>
      intro i hi h rs hrs
      exact .starStep (step (h i (Nat.le_refl _) (by omega)) rs hrs)
        (ih (i + 1) (by omega) (fun r h1 h2 => h r (by omega) h2) rs hrs)
  have hm := Match.plus (.seqOk (step (h i (Nat.le_refl _) hi) _ nameEnd_iff)
    (star (n - (i + 1)) (i + 1) (by omega) (fun r h1 h2 => h r (by omega) h2) _ nameEnd_iff))
  exact .ref r22 hm

/-! ## Names of components -/

theorem isWs_ascii {c : Nat} (hc : c < 128) (h : isAsciiLetter c = true ∨ (48 ≤ c ∧ c ≤ 57) ∨ c = 95 ∨ c = 46 ∨ c = 36) :
    Okc c := by
  simp only [isAsciiLetter, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at h
  refine ⟨?_, by omega, by omega⟩
  simp only [isNameEnd, isWs, Bool.or_eq_false_iff, Bool.and_eq_false_imp, beq_eq_false_iff_ne, decide_eq_true_eq,
    decide_eq_false_iff_not]
  omega

/-- `RegularElementComponentNamePart` reads one code point of a name. -/
theorem part_run (hU : Letters S X) (h : Match grammar S X (.ref 30) i Γ (some (k, Γ₁))) :
    k = i + 1 ∧ ∃ c, S[i]? = some c ∧ Okc c := by
  obtain ⟨-, Γ', h⟩ := ref_some r30 h
  unfold rule30 at h
  cases h with
  | choiceOk h =>
    obtain ⟨rfl, c, hc, h1, h2⟩ := hU.part _ _ (ext_some h).1
    refine ⟨rfl, c, hc, ?_⟩
    by_cases h128 : c < 128
    · exact isWs_ascii h128 (by rcases h2 h128 with h | h | h <;> simp [h])
    · exact ⟨h1, by omega, by omega⟩
  | choiceNext _ h =>
  cases h with
  | choiceOk h => obtain ⟨h1, h2, -⟩ := lit1_some h; exact ⟨h2, _, h1, isWs_ascii (by omega) (by simp)⟩
  | choiceNext _ h =>
  cases h with
  | choiceOk h => obtain ⟨h1, h2, -⟩ := lit1_some h; exact ⟨h2, _, h1, by decide, by omega, by omega⟩
  | choiceNext _ h => obtain ⟨h1, h2, -⟩ := lit1_some h; exact ⟨h2, _, h1, by decide, by omega, by omega⟩

/-- A repetition of an expression that reads code points that satisfy `f`. -/
theorem star_chars {f : Nat → Prop} (ha : ∀ {i Γ k Γ₁}, Match grammar S X a i Γ (some (k, Γ₁)) → i ≤ k ∧ Run S f i k)
    (h : Match grammar S X (.star a) i Γ (some (k, Γ₁))) : i ≤ k ∧ Run S f i k := by
  generalize he : Expr.star a = e at h
  generalize hr : some (k, Γ₁) = r at h
  induction h with
  | starDone => cases hr; exact ⟨Nat.le_refl _, fun r h1 h2 => by omega⟩
  | starStep h1 _ _ ih =>
    cases he
    obtain ⟨h2, h3⟩ := ha h1
    obtain ⟨h4, h5⟩ := ih rfl hr
    exact ⟨by omega, h3.trans h5⟩
  | _ => cases he

theorem plus_chars {f : Nat → Prop} (ha : ∀ {i Γ k Γ₁}, Match grammar S X a i Γ (some (k, Γ₁)) → i ≤ k ∧ Run S f i k)
    (h : Match grammar S X (.plus a) i Γ (some (k, Γ₁))) :
    i ≤ k ∧ Run S f i k ∧ ∃ j Γ', Match grammar S X a i Γ (some (j, Γ')) ∧ j ≤ k := by
  generalize hr : some (k, Γ₁) = r at h
  cases h with
  | plus h =>
    subst hr
    obtain ⟨j, Γ', h1, h2⟩ := seq_some h
    obtain ⟨h3, h4⟩ := ha h1
    obtain ⟨h5, h6⟩ := star_chars ha h2
    exact ⟨by omega, h4.trans h6, j, Γ', h1, h5⟩

/-- **The name of a component is the name of an element** (component.syntax, component.syntax.end-tag):
    where `RegularElementComponentName` matches at `i`, `ElementName` reads the same name, up to a
    position `n` at which a name ends, and a code point of it (at `q`) is in no other name of the
    grammar. -/
theorem comp_name (hU : Letters S X) (h : Match grammar S X (.ref 29) i Γ (some (k, Γ₁))) :
    ∃ n q c, Run S Okc i n ∧ NameStop S n ∧ i ≤ q ∧ q < n ∧ S[q]? = some c ∧ Farc c := by
  have hp : ∀ {i Γ k Γ₁}, Match grammar S X (.ref 30) i Γ (some (k, Γ₁)) → i ≤ k ∧ Run S Okc i k := by
    intro i Γ k Γ₁ h
    obtain ⟨rfl, c, hc, ho⟩ := part_run hU h
    exact ⟨by omega, .one hc ho⟩
  have hd : ∀ {i Γ k Γ₁}, Match grammar S X (.lit [46] false) i Γ (some (k, Γ₁)) → k = i + 1 ∧ S[i]? = some 46 ∧ Run S Okc i k := by
    intro i Γ k Γ₁ h
    obtain ⟨h1, rfl, -⟩ := lit1_some h
    exact ⟨rfl, h1, .one h1 (isWs_ascii (by omega) (by simp))⟩
  obtain ⟨-, Γ', h⟩ := ref_some r29 h
  unfold rule29 at h
  cases h with
  | choiceOk h =>
    obtain ⟨j1, Γ1, h1, x1⟩ := seq_some h
    obtain ⟨j2, Γ2, h2, x2⟩ := seq_some x1
    obtain ⟨rfl, c, hc, he, hc'⟩ := hU.upper _ _ (ext_some h1).1
    have hs : i + 1 ≤ j2 ∧ Run S Okc (i + 1) j2 := by
      refine star_chars ?_ h2
      intro i Γ k Γ₁ h
      cases h with
      | choiceOk h => exact hp h
      | choiceNext _ h => obtain ⟨rfl, -, h⟩ := hd h; exact ⟨by omega, h⟩
    have hf : Farc c := by
      by_cases h : c < 128
      · exact .inr (.inl (hc' h))
      · exact .inr (.inr (by omega))
    have ho : Okc c := by
      refine ⟨he, ?_, ?_⟩ <;> (rintro rfl; have := hc' (by omega); omega)
    exact ⟨j2, i, c, (Run.one hc ho).trans hs.2, ref23_stop x2, Nat.le_refl _, by omega, hc, hf⟩
  | choiceNext _ h =>
    obtain ⟨j1, Γ1, h1, x1⟩ := seq_some h
    obtain ⟨j2, Γ2, h2, x2⟩ := seq_some x1
    obtain ⟨j3, Γ3, h3, x3⟩ := seq_some x2
    obtain ⟨rfl, c, hc, he, hc'⟩ := hU.start _ _ (ext_some h1).1
    obtain ⟨h4, h5⟩ := star_chars hp h2
    have hq : ∀ {i Γ k Γ₁}, Match grammar S X (.seq (.lit [46] false) (.plus (.ref 30))) i Γ (some (k, Γ₁)) →
        i + 1 ≤ k ∧ S[i]? = some 46 ∧ Run S Okc i k := by
      intro i Γ k Γ₁ h
      obtain ⟨j1, Γ1, h1, x1⟩ := seq_some h
      obtain ⟨rfl, h2, h3⟩ := hd h1
      obtain ⟨h4, h5, -⟩ := plus_chars hp x1
      exact ⟨h4, h2, h3.trans h5⟩
    obtain ⟨h6, h7, j4, Γ4, h8, h9⟩ := plus_chars (f := Okc) (fun h => ⟨by have := (hq h).1; omega, (hq h).2.2⟩) h3
    obtain ⟨h10, h11, -⟩ := hq h8
    have ho : Okc c := by
      by_cases h : c < 128
      · exact isWs_ascii h (.inl (hc' h))
      · exact ⟨he, by omega, by omega⟩
    exact ⟨j3, j2, 46, ((Run.one hc ho).trans h5).trans h7, ref23_stop x3, by omega, by omega, h11, .inl rfl⟩

/-- What is known at the name of a component at `i` that ends at `n` (component.syntax). -/
structure CompName (S : Array Nat) (X : Ext) (i n : Nat) : Prop where
  run : Run S Okc i n
  stop : NameStop S n
  far : ∃ q c, i ≤ q ∧ q < n ∧ S[q]? = some c ∧ Farc c

theorem CompName.lt (x : CompName S X i n) : i < n := by obtain ⟨q, c, h1, h2, -⟩ := x.far; omega

/-- The name of the component is read by `ElementName` (component.syntax). -/
theorem CompName.name (x : CompName S X i n) (Γ : Env) : Match grammar S X (.ref 22) i Γ (some (n, Γ)) :=
  name_of_run x.lt (x.run.mono fun _ h => h.1) x.stop

theorem CompName.unique (x : CompName S X i n) (h : Match grammar S X (.ref 22) i Γ (some (m, Γ₁))) : m = n := by
  cases h.det (x.name Γ); rfl

theorem compName_of (hU : Letters S X) (h : Match grammar S X (.ref 29) i Γ (some (k, Γ₁))) :
    ∃ n, CompName S X i n := by
  obtain ⟨n, q, c, h1, h2, h3, h4, h5, h6⟩ := comp_name hU h
  exact ⟨n, h1, h2, q, c, h3, h4, h5, h6⟩

/-- A word of lower case letters and digits. -/
def plainWord (w : List Nat) : Bool := w.all fun c => (97 ≤ c && c ≤ 122) || (48 ≤ c && c ≤ 57)

/-- No name of a component is a word of lower case letters and digits (component.syntax). -/
theorem CompName.not_word (x : CompName S X i n) {w : List Nat} (hw : plainWord w = true) : ¬ NameIs S X i Γ w := by
  rintro ⟨h1, p, hp⟩
  obtain ⟨q, c, h2, h3, h4, h5⟩ := x.far
  have hs := ref23_stop hp
  by_cases h : i + w.length ≤ q
  · obtain ⟨d, hd, ho⟩ := x.run (i + w.length) (by omega) (by omega)
    exact absurd (hs d hd) (by simp [ho.1])
  · have := litAt_get h1 (q - i) (by omega)
    rw [show i + (q - i) = q by omega, h4] at this
    simp only [plainWord, Bool.or_eq_true, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at hw
    have h6 := hw _ (List.getElem_mem (l := w) (n := q - i) (by omega))
    rw [← Option.some.inj this] at h6
    unfold Farc at h5; omega

/-- No name of a component begins with `svelte:` (component.syntax, sec-special-elements-syntax-grammar). -/
theorem CompName.not_svelte (x : CompName S X i n) : litAt S false kSvelte i = false := by
  cases hl : litAt S false kSvelte i with
  | false => rfl
  | true =>
    exfalso
    have h1 := litAt_get hl 6 (by decide)
    have hlt := x.lt
    by_cases h : i + 6 < n
    · obtain ⟨c, hc, ho⟩ := x.run (i + 6) (by omega) h
      rw [h1] at hc; cases hc; exact ho.2.1 rfl
    · have h2 := litAt_get hl (n - i) (by simp only [kSvelte, List.length_cons, List.length_nil]; omega)
      rw [show i + (n - i) = n by omega] at h2
      have h3 := x.stop _ h2
      have h4 := (by decide : ∀ c ∈ kSvelte, isNameEnd c = false) _ (List.getElem_mem (l := kSvelte) (n := n - i) (by simp only [kSvelte, List.length_cons, List.length_nil]; omega))
      rw [h4] at h3; cases h3

/-- No name of a component has a production of another regular element (component.syntax,
    sec-elements-syntax). -/
theorem CompName.not_own (x : CompName S X i n) (Γ : Env) : Match grammar S X ownNames i Γ none := by
  have hc : S[i]? ≠ some 33 := by
    obtain ⟨c, hc, ho⟩ := x.run i (Nat.le_refl _) x.lt
    rw [hc]; simpa using ho.2.2
  have no : ∀ {ws : List (List Nat)} {e : Expr}, Picks S X i Γ ws e → (∀ w ∈ ws, plainWord w = true) →
      Match grammar S X (.seq e (.ref 23)) i Γ none := by
    intro ws e hx hw
    rcases hx.name with h | ⟨w, h1, h2, -⟩
    · exact h
    · exact absurd h2 (x.not_word (hw w h1))
  obtain ⟨_, h1, h2⟩ := picks_void (S := S) (i := i) (X := X) (Γ := Γ) hc
  obtain ⟨_, h3, h4⟩ := picks_raw (S := S) (X := X) (i := i) (Γ := Γ)
  refine .choiceNext (.ref r26 (h1 ▸ no h2 (by decide))) (.choiceNext (.ref r27 (h3 ▸ no h4 (by decide)))
    (no (ws := thirdWords) ?_ (by decide)))
  exact Picks.choice _ (Picks.choice _ (Picks.choice _ (Picks.choice _ (Picks.choice _ (Picks.choice _
    (Picks.choice _ (Picks.choice _ (Picks.choice _ (Picks.choice _ (Picks.choice _ (Picks.choice _
    (Picks.choice _ (Picks.choice _ (picks_lit _))))))))))))))

/-- An open component is an element of the level `tagged` (component.syntax). -/
theorem kind_of_comp (hU : Letters S X) (h : Match grammar S X (.ref 29) (j + 1) Γ (some (k, Γ))) :
    ElementKind S X j Γ .tagged := by
  obtain ⟨n, x⟩ := compName_of hU h
  exact .component x.not_svelte h (x.not_own Γ)

/-! ## End tags -/

/-- An end tag at `t` with the name `w`, up to its `>` at `g` (component.syntax.end-tag): `</`, the
    name, which holds no white space, `/` or `>`, optional white space and `>`. -/
structure EndTagAt (S : Array Nat) (t : Nat) (w : List Nat) (g : Nat) : Prop where
  lt : S[t]? = some 60
  slash : S[t + 1]? = some 47
  name : litAt S false w (t + 2) = true
  chars : ∀ c ∈ w, isNameEnd c = false
  space : WsRun S (t + 2 + w.length) g
  gt : S[g]? = some 62

theorem EndTagAt.stop {w : List Nat} {g : Nat} (x : EndTagAt S t w g) : NameStop S (t + 2 + w.length) := by
  intro c hc
  rcases Nat.lt_or_eq_of_le x.space.1 with h | h
  · obtain ⟨d, hd, hw⟩ := x.space.2.1 _ (Nat.le_refl _) h
    rw [hc] at hd; cases hd
    simp [isNameEnd, isWs_iff.mpr hw]
  · rw [h, x.gt] at hc; cases hc; rfl

/-- The name that the classifier reads is the name of the end tag. -/
theorem nameFrom_eq {w : List Nat} (h1 : ∀ c ∈ w, isNameEnd c = false) : ∀ {i n : Nat}, litAt S false w i = true →
    NameStop S (i + w.length) → w.length ≤ n → nameFrom S n i = w := by
  induction w with
  | nil =>
    intro i n _ hs _
    cases n with
    | zero => rfl
    | succ n =>
      unfold nameFrom
      split
      · rename_i c hc; simp [hs c hc]
      · rfl
  | cons c w ih =>
    intro i n hl hs hn
    cases n with
    | zero => simp at hn
    | succ n =>
      obtain ⟨h2, h3⟩ := litAt_cons.mp hl
      unfold nameFrom
      simp only [h2, h1 c List.mem_cons_self, Bool.false_eq_true, ite_false]
      rw [ih (fun d hd => h1 d (List.mem_cons_of_mem _ hd)) h3
        (by simpa [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using hs) (by simpa using hn)]

theorem EndTagAt.endName {w : List Nat} {g : Nat} (x : EndTagAt S t w g) : endName S t = w := by
  have hg := (Array.getElem?_eq_some_iff.mp x.gt).1
  have := x.space.1
  exact nameFrom_eq x.chars x.name x.stop (by omega)

/-- **The code of a well-formed end tag that closes no open element** (component.syntax.end-tag). -/
theorem EndTagAt.text {w : List Nat} {g : Nat} (x : EndTagAt S t w g) (last : Option AutoClosed) :
    endText S t last = if isVoidWord w then "void_element_invalid_content"
      else if autoWords.contains w && last.any (fun a => a.tag == cpsToString w) then
        "element_invalid_closing_tag_autoclosed"
      else "element_invalid_closing_tag" := by
  have hg := (Array.getElem?_eq_some_iff.mp x.gt).1
  have := x.space.1
  unfold endText
  rw [x.endName]
  simp only [skipWs_eq x.space, cpAt_some x.gt]
  rw [ite_eq_right (by omega), ite_eq_right (by decide)]

/-- The code of an end tag whose name is neither that of a void element nor that of an element that
    a start tag may close (component.syntax.end-tag). -/
theorem EndTagAt.text_other {w : List Nat} {g : Nat} (x : EndTagAt S t w g) (h1 : isVoidWord w = false)
    (h2 : autoWords.contains w = false) (last : Option AutoClosed) :
    endText S t last = "element_invalid_closing_tag" := by
  rw [x.text, h1, h2]; rfl

/-- A name with a code point that is `.`, an uppercase ASCII letter or outside ASCII is neither the
    name of a void element nor that of an element that a start tag may close, unless it is a spelling
    of `!doctype`. -/
theorem word_far {w : List Nat} {c : Nat} (hc : c ∈ w) (hf : Farc c) (hd : w.head? ≠ some 33) :
    isVoidWord w = false ∧ autoWords.contains w = false := by
  have key : ∀ ws : List (List Nat), (∀ v ∈ ws, ∀ d ∈ v, 97 ≤ d ∧ d ≤ 122) → ws.contains w = false := by
    intro ws h
    cases hw : ws.contains w with
    | false => rfl
    | true =>
      have := h w (List.contains_iff_mem.mp hw) c hc
      unfold Farc at hf; omega
  refine ⟨?_, key _ (by decide)⟩
  unfold isVoidWord
  rw [key _ (by decide), Bool.false_or, beq_eq_false_iff_ne]
  cases w with
  | nil => cases hc
  | cons d w =>
    intro h
    simp only [List.map_cons, List.cons.injEq] at h
    apply hd
    have := h.1
    unfold lowerAscii at this
    split at this
    · rename_i hh; omega
    · exact congrArg some this

end SvelteSyntax.Pkg15Components01
