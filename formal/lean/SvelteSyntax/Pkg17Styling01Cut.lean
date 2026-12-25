/-
  Annex D.4 (SvelteSyntax), work package 17-styling-01: the content of a `style` element, read as
  a text of its own and read inside the component (css.syntax.accept). This file has the
  comparison of two source texts that agree up to a position `m`, where the shorter one ends and
  the longer one continues with `</` (`Cut`), for the productions of values.

  `SAME e i` says that both texts give the same result; `SREL e i` that they do, or that the short
  text gives a failure and the long text does not come back into the content: it fails or ends
  after `m` (that second part under `N`: no `CssValue` that begins in the content ends after `m`).
-/
import SvelteSyntax.Pkg17Styling01Rules
import SvelteSyntax.Pkg00Front01

namespace SvelteSyntax.Pkg17Styling01

open SvelteSyntax SvelteCore Generated Pkg00Front01

/-- `U` is the text of `T` before the position `m`, at which `T` continues with `</`, as at the
    end tag of a `style` element (sec-style-element). -/
structure Cut (U T : Array Nat) (m : Nat) : Prop where
  size : U.size = m
  same : ∀ k, k < m → U[k]? = T[k]?
  lt : T[m]? = some 60
  slash : T[m + 1]? = some 47
  /-- The content does not end in `\`; no style sheet does (`last_css`). -/
  nb : ∀ k, k + 1 = m → T[k]? ≠ some 92

theorem Cut.none {U T : Array Nat} {m : Nat} (C : Cut U T m) {k : Nat} (h : m ≤ k) : U[k]? = none :=
  Array.getElem?_eq_none (C.size ▸ h)

theorem Cut.lt_of {U T : Array Nat} {m : Nat} (C : Cut U T m) {k c : Nat} (h : U[k]? = some c) : k < m := by
  have := lt_of_getElem? h
  rwa [C.size] at this

/-! ## White space, characters -/

section basics
variable {S : Array Nat}

/-- `_` matches the longest run of white space (sec-white-space-syntax). -/
theorem ws_iff (i j : Nat) : run S (.ref 0) i = some j ↔ WsRun S i j := by
  rw [← match_some (X := noExt) (Γ := []) (okE_ref rfl), show (0 : Nat) = NT.OptionalWhiteSpace from rfl, optional_iff]
  simp

theorem ws_some (i : Nat) : ∃ j, run S (.ref 0) i = some j ∧ WsRun S i j := by
  obtain ⟨j, hj, _⟩ := star_run (S := S) (X := noExt) i []
  exact ⟨j, (ws_iff i j).mpr hj, hj⟩

theorem ws_self {i : Nat} (h : ¬ WsAt S i) : run S (.ref 0) i = some i :=
  (ws_iff i i).mpr ⟨Nat.le_refl _, fun _ h1 h2 => absurd h2 (Nat.not_lt.mpr h1), h⟩

/-- `__` fails exactly where no white space is (sec-white-space-syntax). -/
theorem ws1_none {i : Nat} : run S (.ref 1) i = none ↔ ¬ WsAt S i := by
  rw [← match_none (X := noExt) (Γ := []) (okE_ref rfl), show (1 : Nat) = NT.RequiredWhiteSpace from rfl, required_iff]
  simp

theorem ws1_some {i j : Nat} : run S (.ref 1) i = some j ↔ i < j ∧ WsRun S i j := by
  rw [← match_some (X := noExt) (Γ := []) (okE_ref rfl), show (1 : Nat) = NT.RequiredWhiteSpace from rfl, required_iff]
  simp

/-- A code point is white space as a Boolean (sec-white-space). -/
def wsB (c : Nat) : Bool := inRanges c wsRanges

theorem wsAt_iff {i : Nat} : WsAt S i ↔ ∃ c, S[i]? = some c ∧ wsB c = true := by
  simp only [WsAt, wsB, inRanges_iff]

theorem not_ws {i c : Nat} (h : S[i]? = some c) (hc : wsB c = false) : ¬ WsAt S i := by
  rw [wsAt_iff]
  rintro ⟨d, hd, hw⟩
  rw [h] at hd; cases hd; rw [hc] at hw; cases hw

theorem not_ws_none {i : Nat} (h : S[i]? = none) : ¬ WsAt S i := by
  rintro ⟨d, hd, _⟩
  rw [h] at hd; cases hd

theorem ch_some {c i j : Nat} : ch S c i = some j ↔ S[i]? = some c ∧ j = i + 1 := by
  unfold ch; split <;> simp_all [eq_comm]

theorem ch_none {c i : Nat} : ch S c i = none ↔ S[i]? ≠ some c := by
  unfold ch; split <;> simp_all

theorem ch_eq {c i : Nat} (h : S[i]? = some c) : ch S c i = some (i + 1) := by simp [ch, h]
theorem ch_ne {c d i : Nat} (h : S[i]? = some d) (hd : d ≠ c) : ch S c i = none := by simp [ch, h, hd]
theorem ch_end {c i : Nat} (h : S[i]? = none) : ch S c i = none := by simp [ch, h]

theorem cls_some {neg rs i j} : clsStep S neg rs i = some j ↔
    ∃ c, S[i]? = some c ∧ (inRanges c rs != neg) = true ∧ j = i + 1 := by
  unfold clsStep
  cases S[i]? with
  | none => simp
  | some c => simp only [Option.some.injEq]; constructor
              · intro h; split at h <;> simp_all
              · rintro ⟨_, rfl, h, rfl⟩; simp [h]

theorem cls_end {neg rs i} (h : S[i]? = none) : clsStep S neg rs i = none := by simp [clsStep, h]

theorem any_end {i} (h : S[i]? = none) : anyStep S i = none := by
  unfold anyStep; split
  · rename_i hh; simp [hh] at h
  · rfl

theorem any_eq {i c} (h : S[i]? = some c) : anyStep S i = some (i + 1) := by
  unfold anyStep; simp [lt_of_getElem? h]

theorem lit2_some {a b i j : Nat} : litStep S [a, b] false i = some j ↔
    S[i]? = some a ∧ S[i + 1]? = some b ∧ j = i + 2 := by
  unfold litStep
  cases h : S[i]? with
  | none => simp [litAt, h]
  | some c =>
    cases h' : S[i + 1]? with
    | none => simp [litAt, h, h']
    | some d => simp only [litAt, h, h']; constructor <;> (intro hh; simp_all)

end basics

/-! ## Expressions that see no difference -/

/-- The productions of a style sheet that read only literals and positive character classes
    (sec-style-sheet-syntax). -/
def safeNT (n : Nat) : Bool := [0, 1, 141, 148, 156, 157, 160, 168, 170, 174, 176, 177].contains n

/-- A literal that does not begin at, or run over, `</` (sec-style-element). -/
def safeLit (cps : List Nat) : Bool := !cps.contains 60 || cps == [60, 33, 45, 45]

/-- An expression in which every step reads a literal or a positive class without `<`. -/
def safeE : Expr → Bool
  | .lit cps ci => safeLit cps && (!ci || !cps.contains 60)
  | .cls neg rs => !neg && !inRanges 60 rs
  | .any | .ext _ | .backref _ | .capture _ _ => false
  | .ref n => safeNT n
  | .opt e | .star e | .plus e | .and e | .not e => safeE e
  | .seq a b | .choice a b => safeE a && safeE b

theorem safe_rules : ∀ n, safeNT n = true → ∀ b, grammar.rules[n]? = some b → safeE b = true := by
  have h : ((List.range grammar.rules.size).all fun n =>
      !safeNT n || ((grammar.rules[n]?).map safeE).getD true) = true := by decide +kernel
  intro n hn b hb
  have := List.all_eq_true.mp h n (List.mem_range.mpr (lt_of_getElem? hb))
  simpa [hn, hb] using this

section cut
variable {U T : Array Nat} {m : Nat}

theorem lowerAscii_60 {c : Nat} (h : c ≠ 60) : lowerAscii c ≠ 60 := by
  unfold lowerAscii; split <;> omega

theorem litAt_same (C : Cut U T m) (ci : Bool) : ∀ (l : List Nat) (i : Nat), i ≤ m →
    l.contains 60 = false → litAt U ci l i = litAt T ci l i ∧ (litAt T ci l i = true → i + l.length ≤ m)
  | [], i, hi, _ => by simp [litAt, hi]
  | c :: l, i, hi, h => by
    simp only [List.contains_cons, Bool.or_eq_false_iff, beq_eq_false_iff_ne, ne_eq] at h
    rcases Nat.lt_or_eq_of_le hi with hlt | rfl
    · have ih := litAt_same C ci l (i + 1) hlt h.2
      simp only [litAt, C.same i hlt]
      split
      · rw [ih.1]
        refine ⟨rfl, fun hh => ?_⟩
        have := ih.2 (Bool.and_eq_true _ _ ▸ hh).2
        simp only [List.length_cons]; omega
      · simp
    · have hU : U[i]? = none := C.none (Nat.le_refl _)
      have hc : c ≠ 60 := fun e => h.1 e.symm
      have hl := lowerAscii_60 hc
      have h60 : lowerAscii 60 = 60 := rfl
      cases ci <;> simp [litAt, hU, C.lt, h60, Ne.symm hc, Ne.symm hl]

theorem litStep_same (C : Cut U T m) {ci : Bool} {l : List Nat} {i : Nat} (hi : i ≤ m)
    (h : safeE (.lit l ci) = true) :
    litStep U l ci i = litStep T l ci i ∧ ∀ j, litStep T l ci i = some j → j ≤ m := by
  simp only [safeE, safeLit, Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true', beq_iff_eq] at h
  by_cases hc : l.contains 60 = false
  · have := litAt_same C ci l i hi hc
    unfold litStep
    rw [this.1]
    refine ⟨rfl, fun j hj => ?_⟩
    split at hj
    · cases hj; exact this.2 (by assumption)
    · cases hj
  · obtain rfl := h.1.resolve_left hc
    have : ci = false := h.2.resolve_right (by decide)
    subst this
    have step : ∀ (l : List Nat) (k : Nat), k ≤ m → l.contains 60 = false →
      litAt U false l k = litAt T false l k ∧ (litAt T false l k = true → k + l.length ≤ m) :=
      fun l k => litAt_same C false l k
    have hU : U[m]? = none := C.none (Nat.le_refl _)
    rcases Nat.lt_or_eq_of_le hi with hlt | rfl
    · have ih := step [33, 45, 45] (i + 1) hlt (by decide)
      have e : litAt U false [60, 33, 45, 45] i = litAt T false [60, 33, 45, 45] i := by
        have e1 : ∀ S : Array Nat, litAt S false [60, 33, 45, 45] i = (match S[i]? with
            | some d => (if false = true then lowerAscii d == lowerAscii 60 else d == 60) &&
                litAt S false [33, 45, 45] (i + 1)
            | none => false) := fun _ => rfl
        rw [e1, e1, C.same i hlt, ih.1]
      unfold litStep
      rw [e]
      refine ⟨rfl, fun j hj => ?_⟩
      split at hj
      · rename_i hh
        cases hj
        have e1 : litAt T false [60, 33, 45, 45] i = (match T[i]? with
            | some d => (if false = true then lowerAscii d == lowerAscii 60 else d == 60) &&
                litAt T false [33, 45, 45] (i + 1)
            | none => false) := rfl
        rw [e1] at hh
        split at hh
        · have := ih.2 (Bool.and_eq_true _ _ ▸ hh).2
          simp only [List.length_cons, List.length_nil] at this ⊢; omega
        · cases hh
      · cases hj
    · simp [litStep, litAt, hU, C.lt, C.slash]

/-- **An expression that reads only literals and positive classes has the same result in both
    texts**, and does not reach over `m` (sec-match). -/
theorem safe_match (C : Cut U T m) {e : Expr} {i : Nat} {Γ : Env} {r : Option (Nat × Env)}
    (h : Match grammar U noExt e i Γ r) (he : safeE e = true) (hi : i ≤ m) :
    Match grammar T noExt e i Γ r ∧ ∀ p, r = some p → p.1 ≤ m := by
  induction h with
  | lit =>
    have := litStep_same C hi he
    rw [this.1]
    refine ⟨.lit, fun p hp => ?_⟩
    obtain ⟨k, hk, rfl⟩ := Option.map_eq_some_iff.mp hp
    exact this.2 k hk
  | cls =>
    rename_i neg rs i Γ
    simp only [safeE, Bool.and_eq_true, Bool.not_eq_true'] at he
    obtain ⟨rfl, h60⟩ := he
    have e : clsStep U false rs i = clsStep T false rs i := by
      rcases Nat.lt_or_eq_of_le hi with hlt | rfl
      · simp [clsStep, C.same i hlt]
      · simp [clsStep, C.none (Nat.le_refl _), C.lt, h60]
    refine ⟨e ▸ .cls, fun p hp => ?_⟩
    obtain ⟨k, hk, rfl⟩ := Option.map_eq_some_iff.mp hp
    have := clsStep_eq hk
    rw [C.size] at this
    simp only; omega
  | any | ext | backref | capture => simp [safeE] at he
  | ref hb _ ih =>
    have := ih (safe_rules _ he _ hb) hi
    refine ⟨.ref hb this.1, fun p hp => ?_⟩
    obtain ⟨q, hq, rfl⟩ := Option.map_eq_some_iff.mp hp
    exact this.2 q hq
  | seqFail _ ih =>
    simp only [safeE, Bool.and_eq_true] at he
    exact ⟨.seqFail (ih he.1 hi).1, fun p hp => (by cases hp)⟩
  | seqOk _ _ ih₁ ih₂ =>
    simp only [safeE, Bool.and_eq_true] at he
    have h1 := ih₁ he.1 hi
    have h2 := ih₂ he.2 (h1.2 _ rfl)
    exact ⟨.seqOk h1.1 h2.1, h2.2⟩
  | choiceOk _ ih =>
    simp only [safeE, Bool.and_eq_true] at he
    exact ⟨.choiceOk (ih he.1 hi).1, (ih he.1 hi).2⟩
  | choiceNext _ _ ih₁ ih₂ =>
    simp only [safeE, Bool.and_eq_true] at he
    exact ⟨.choiceNext (ih₁ he.1 hi).1 (ih₂ he.2 hi).1, (ih₂ he.2 hi).2⟩
  | optOk _ ih => exact ⟨.optOk (ih he hi).1, (ih he hi).2⟩
  | optNone _ ih => exact ⟨.optNone (ih he hi).1, fun p hp => (by cases hp; exact hi)⟩
  | starDone _ ih => exact ⟨.starDone (ih he hi).1, fun p hp => (by cases hp; exact hi)⟩
  | starStep _ _ ih₁ ih₂ =>
    have h1 := ih₁ he hi
    have h2 := ih₂ he (h1.2 _ rfl)
    exact ⟨.starStep h1.1 h2.1, h2.2⟩
  | plus _ ih =>
    have := ih (by simpa [safeE] using he) hi
    exact ⟨.plus this.1, this.2⟩
  | and _ ih =>
    refine ⟨.and (ih he hi).1, fun p hp => ?_⟩
    obtain ⟨q, hq, rfl⟩ := Option.map_eq_some_iff.mp hp
    exact hi
  | not _ ih =>
    refine ⟨.not (ih he hi).1, fun p hp => ?_⟩
    split at hp
    · cases hp
    · cases hp; exact hi

/-! ## The comparison -/

/-- Both texts give the same result, at most `m` (sec-match). -/
def SAME (U T : Array Nat) (m : Nat) (e : Expr) (i : Nat) : Prop :=
  run U e i = run T e i ∧ ∀ j, run T e i = some j → j ≤ m

/-- No `CssValue` that begins in the content of the element ends after it
    (sec-style-sheet-syntax-values): the text after the end tag does not finish a comment, a
    string or a URL of the content. -/
def NoCross (T : Array Nat) (m : Nat) : Prop :=
  ∀ i j, i ≤ m → run T (.ref 142) i = some j → j ≤ m

/-- The long text does not come back into the content: it fails or ends after `m`. -/
def Far (T : Array Nat) (m : Nat) (e : Expr) (i : Nat) : Prop := ∀ j, run T e i = some j → m < j

/-- Both texts give the same result, or the short one fails and the long one is `Far`. -/
def SREL (U T : Array Nat) (m : Nat) (e : Expr) (i : Nat) : Prop :=
  SAME U T m e i ∨ (run U e i = none ∧ (NoCross T m → Far T m e i))

/-- `e` ends in the short text at a position from which `k` fails, and is `Far` in the long
    text. -/
def DEAD (U T : Array Nat) (m : Nat) (k e : Expr) (i : Nat) : Prop :=
  (∀ j, run U e i = some j → run U k j = none) ∧ (NoCross T m → Far T m e i)

theorem safe_same (C : Cut U T m) {e : Expr} (hs : safeE e = true := by decide +kernel)
    (ho : okE e = true := by decide +kernel) {i : Nat} (hi : i ≤ m) : SAME U T m e i := by
  obtain ⟨h1, h2⟩ := safe_match C (of_run (S := U) ho i) hs hi
  have e1 := (match_iff ho i [] _).mp h1
  have : run U e i = run T e i := by
    cases h3 : run U e i <;> cases h4 : run T e i <;> simp_all
  exact ⟨this, fun j hj => h2 (j, []) (by rw [this, hj]; rfl)⟩

theorem SAME.srel {e i} (h : SAME U T m e i) : SREL U T m e i := .inl h

theorem SREL.dead {e k i} (h : ¬ SAME U T m e i) (h' : SREL U T m e i) : DEAD U T m k e i := by
  rcases h' with h' | h'
  · exact absurd h' h
  · exact ⟨fun j hj => (by rw [h'.1] at hj; cases hj), h'.2⟩

theorem same_seq {a b i} (ho : okE (.seq a b) = true) (ha : SAME U T m a i)
    (hb : ∀ j, j ≤ m → run U a i = some j → run T a i = some j → SAME U T m b j) :
    SAME U T m (.seq a b) i := by
  unfold SAME
  rw [run_seq ho, run_seq ho, ha.1]
  cases h : run T a i with
  | none => simp
  | some j => exact hb j (ha.2 j h) (ha.1 ▸ h) h

theorem srel_seq {a b i} (ho : okE (.seq a b) = true) (ha : SAME U T m a i ∨ DEAD U T m b a i)
    (hb : ∀ j, j ≤ m → run U a i = some j → run T a i = some j → SREL U T m b j) :
    SREL U T m (.seq a b) i := by
  have hob : okE b = true := by rw [okE_seq, Bool.and_eq_true] at ho; exact ho.2
  unfold SREL SAME Far
  rw [run_seq ho, run_seq ho]
  rcases ha with ha | ha
  · rw [ha.1]
    cases h : run T a i with
    | none => simp
    | some j => exact hb j (ha.2 j h) (ha.1 ▸ h) h
  · right
    refine ⟨?_, fun hN j hj => ?_⟩
    · cases h : run U a i with
      | none => rfl
      | some j => exact ha.1 j h
    · obtain ⟨k, hk, hj⟩ := Option.bind_eq_some_iff.mp hj
      exact Nat.lt_of_lt_of_le (ha.2 hN k hk) (run_le hob hj)

theorem same_choice {a b i} (ho : okE (.choice a b) = true) (ha : SAME U T m a i)
    (hb : run U a i = none → SAME U T m b i) : SAME U T m (.choice a b) i := by
  unfold SAME
  rw [run_choice ho, run_choice ho, ha.1]
  cases h : run T a i with
  | none => simpa [SAME] using hb (ha.1 ▸ h)
  | some j => simpa using ha.2 j h

theorem srel_choice {a b i} (ho : okE (.choice a b) = true) (ha : SREL U T m a i)
    (hb : run U a i = none → SREL U T m b i) (hd : ¬ SAME U T m a i → run U b i = none) :
    SREL U T m (.choice a b) i := by
  by_cases hs : SAME U T m a i
  · unfold SREL SAME Far
    rw [run_choice ho, run_choice ho, hs.1]
    cases h : run T a i with
    | none => simpa [SREL, SAME, Far] using hb (hs.1 ▸ h)
    | some j => left; simpa using hs.2 j h
  · have hd := hd hs
    have ha := ha.resolve_left hs
    have hb := hb ha.1
    right
    refine ⟨by rw [run_choice ho, ha.1, hd]; rfl, fun hN j hj => ?_⟩
    rw [run_choice ho] at hj
    cases h : run T a i with
    | some k => rw [h] at hj; cases hj; exact ha.2 hN _ h
    | none =>
      rw [h] at hj
      rcases hb with hb | hb
      · rw [← hb.1, hd] at hj; cases hj
      · exact hb.2 hN _ hj

/-- A repetition of which every step is the same in both texts, or stops at a position from which
    `k` fails (sec-match step 10). -/
theorem star_dead {a k} (ho : okE (.star a) = true) {i0 : Nat}
    (h : ∀ j, i0 ≤ j → j ≤ m → SAME U T m a j ∨
      ((∀ n, run U (.star a) j = some n → run U k n = none) ∧
        (NoCross T m → ∃ n, run T a j = some n ∧ m < n))) :
    ∀ i, i0 ≤ i → i ≤ m → SAME U T m (.star a) i ∨ DEAD U T m k (.star a) i := by
  intro i hi0 hi
  induction hn : m - i using Nat.strongRecOn generalizing i with
  | _ n ih =>
    rcases h i hi0 hi with hs | ⟨h1, h2⟩
    · unfold SAME DEAD Far
      rw [run_star ho, run_star ho, hs.1]
      cases hr : run T a i with
      | none => left; simp [hi]
      | some j =>
        have hlt := run_lt ho hr
        have hj := hs.2 j hr
        exact ih (m - j) (by omega) j (by omega) hj rfl
    · right
      refine ⟨h1, fun hN j hj => ?_⟩
      obtain ⟨n, hn, hmn⟩ := h2 hN
      rw [run_star ho, hn] at hj
      exact Nat.lt_of_lt_of_le hmn (run_le ho hj)

theorem same_star {a i} (ho : okE (.star a) = true) (h : ∀ j, j ≤ m → SAME U T m a j)
    (hi : i ≤ m) : SAME U T m (.star a) i := by
  induction hn : m - i using Nat.strongRecOn generalizing i with
  | _ n ih =>
    have hs := h i hi
    unfold SAME
    rw [run_star ho, run_star ho, hs.1]
    cases hr : run T a i with
    | none => simp [hi]
    | some j =>
      have hlt := run_lt ho hr
      have hj := hs.2 j hr
      exact ih (m - j) (by omega) hj rfl

theorem same_ref {n b i} (hb : grammar.rules[n]? = some b) (hn : cssNT n = true) :
    SAME U T m (.ref n) i ↔ SAME U T m b i := by
  unfold SAME; rw [run_ref hb hn, run_ref hb hn]

theorem srel_ref {n b i} (hb : grammar.rules[n]? = some b) (hn : cssNT n = true) :
    SREL U T m (.ref n) i ↔ SREL U T m b i := by
  unfold SREL SAME Far; rw [run_ref hb hn, run_ref hb hn]

end cut

end SvelteSyntax.Pkg17Styling01
