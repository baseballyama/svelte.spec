/-
  Annex D.4 (SvelteSyntax), work package 17-styling-01: css.syntax.nth.

  `AnB` is the notation An+B of the arguments of `:nth-child()` and related pseudo-classes, in every
  form: `even`, `odd`, an optional sign, digits, `n` or `N`, and an optional signed integer; or an
  optional sign and an integer. `nth_iff` shows that `CssNth` reads exactly these forms, before
  `)`, `,` or `of`; `nth_arg` and `nth_of_arg` that such an expression is an argument of a
  pseudo-class, without and with `of`; `args_iff` and `nth_accepted` that a pseudo-class with any
  list of such arguments is a selector.
-/
import SvelteSyntax.Pkg17Styling01Items

namespace SvelteSyntax.Pkg17Styling01

open SvelteSyntax SvelteCore Generated Pkg00Front01

section
variable {S : Array Nat}

/-- An ASCII digit is at `k` (sec-style-sheet-syntax-selectors). -/
def DigitAt (S : Array Nat) (k : Nat) : Prop := ∃ c, S[k]? = some c ∧ 48 ≤ c ∧ c ≤ 57

/-- `+` or `-` is at `k` (sec-style-sheet-syntax-selectors). -/
def SignAt (S : Array Nat) (k : Nat) : Prop := S[k]? = some 43 ∨ S[k]? = some 45

/-- All the digits from `a` on, which go to `b` (sec-style-sheet-syntax-selectors). -/
def DigitRun (S : Array Nat) (a b : Nat) : Prop :=
  a ≤ b ∧ (∀ k, a ≤ k → k < b → DigitAt S k) ∧ ¬ DigitAt S b

/-- An optional sign at `i`, after which `a` is (sec-style-sheet-syntax-selectors). -/
def OptSign (S : Array Nat) (i a : Nat) : Prop := (SignAt S i ∧ a = i + 1) ∨ (¬ SignAt S i ∧ a = i)

/-- `AnB S i e`: an An+B expression from `i` to `e` (sec-style-sheet-syntax-selectors). -/
inductive AnB (S : Array Nat) (i : Nat) : Nat → Prop
  | even : litAt S false [101, 118, 101, 110] i = true → AnB S i (i + 4)
  | odd : litAt S false [111, 100, 100] i = true → AnB S i (i + 3)
  /-- `[+-]? digits* n`, with `n` in either case. -/
  | coef {a n} : OptSign S i a → DigitRun S a n → (S[n]? = some 110 ∨ S[n]? = some 78) → AnB S i (n + 1)
  /-- `[+-]? digits* n _ [+-] _ digits+`. -/
  | full {a n w w' e} : OptSign S i a → DigitRun S a n → (S[n]? = some 110 ∨ S[n]? = some 78) →
      WsRun S (n + 1) w → SignAt S w → WsRun S (w + 1) w' → w' < e → DigitRun S w' e → AnB S i e
  /-- `[+-]? digits+`. -/
  | integer {a e} : OptSign S i a → a < e → DigitRun S a e → AnB S i e

/-- `NthEnd S e k`: what follows an An+B expression that ends at `e` (`CssNthEnd`,
    sec-style-sheet-syntax-selectors): white space and `)` or `,`, which are not consumed
    (`k = e`); or white space and the keyword `of`, after which the selector begins at `k`. -/
inductive NthEnd (S : Array Nat) (e : Nat) : Nat → Prop
  | close {w} : WsRun S e w → (S[w]? = some 41 ∨ S[w]? = some 44) → NthEnd S e e
  | ofWs {w k} : e < w → WsRun S e w → S[w]? = some 111 → S[w + 1]? = some 102 → w + 2 < k →
      WsRun S (w + 2) k → NthEnd S e k
  | ofSel {w c} : e < w → WsRun S e w → S[w]? = some 111 → S[w + 1]? = some 102 → S[w + 2]? = some c →
      c ∈ [35, 38, 42, 46, 58, 91] → NthEnd S e (w + 2)

/-- The class `[0-9]` (sec-style-sheet-syntax-selectors). -/
abbrev digits : Expr := .cls false [(48, 57)]

theorem digit_step {k j : Nat} : clsStep S false [(48, 57)] k = some j ↔ DigitAt S k ∧ j = k + 1 := by
  rw [cls_some]
  simp only [DigitAt, inRanges, List.any_cons, List.any_nil, Bool.or_false, bne_iff_ne, ne_eq,
    Bool.not_eq_false, Bool.and_eq_true, decide_eq_true_eq]
  constructor
  · rintro ⟨c, h1, h2, h3⟩; exact ⟨⟨c, h1, h2⟩, h3⟩
  · rintro ⟨⟨c, h1, h2⟩, h3⟩; exact ⟨c, h1, h2, h3⟩

theorem digit_none {k : Nat} (h : ¬ DigitAt S k) : clsStep S false [(48, 57)] k = none := by
  cases hr : clsStep S false [(48, 57)] k with
  | none => rfl
  | some j => exact absurd (digit_step.mp hr).1 h

theorem digits_iff (a b : Nat) : run S (.star digits) a = some b ↔ DigitRun S a b := by
  have mk : ∀ n a, b - a = n → DigitRun S a b → run S (.star digits) a = some b := by
    intro n
    induction n with
    | zero =>
      rintro a hn ⟨h1, h2, h3⟩
      obtain rfl : a = b := by omega
      rw [run_star (by decide +kernel), run_cls, digit_none h3]
    | succ n ih =>
      rintro a hn ⟨h1, h2, h3⟩
      rw [run_star (by decide +kernel), run_cls, digit_step.mpr ⟨h2 a (Nat.le_refl _) (by omega), rfl⟩]
      exact ih (a + 1) (by omega) ⟨by omega, fun k hk hk' => h2 k (by omega) hk', h3⟩
  refine ⟨fun h => ?_, mk _ a rfl⟩
  obtain ⟨hs, hn⟩ := (star_iff (by decide +kernel) _ _).mp h
  rw [run_cls] at hn
  have hb : ¬ DigitAt S b := fun hd => by rw [digit_step.mpr ⟨hd, rfl⟩] at hn; cases hn
  clear h mk hn
  induction hs with
  | refl => exact ⟨Nat.le_refl _, fun k h1 h2 => by omega, hb⟩
  | step h1 _ ih =>
    rw [run_cls] at h1
    obtain ⟨hd, rfl⟩ := digit_step.mp h1
    obtain ⟨h1, h2, h3⟩ := ih hb
    refine ⟨by omega, fun k hk hk' => ?_, h3⟩
    rcases Nat.lt_or_eq_of_le hk with h | rfl
    · exact h2 k h hk'
    · exact hd

theorem sign_step {k j : Nat} : clsStep S false [(43, 43), (45, 45)] k = some j ↔ SignAt S k ∧ j = k + 1 := by
  rw [cls_some]
  simp only [SignAt, inRanges, List.any_cons, List.any_nil, Bool.or_false, bne_iff_ne, ne_eq,
    Bool.not_eq_false, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq]
  constructor
  · rintro ⟨c, h1, h2, h3⟩
    refine ⟨?_, h3⟩
    rcases h2 with h2 | h2
    · obtain rfl : c = 43 := by omega
      exact .inl h1
    · obtain rfl : c = 45 := by omega
      exact .inr h1
  · rintro ⟨h1 | h1, h3⟩
    · exact ⟨43, h1, .inl ⟨by omega, by omega⟩, h3⟩
    · exact ⟨45, h1, .inr ⟨by omega, by omega⟩, h3⟩

theorem sign_none {k : Nat} (h : ¬ SignAt S k) : clsStep S false [(43, 43), (45, 45)] k = none := by
  cases hr : clsStep S false [(43, 43), (45, 45)] k with
  | none => rfl
  | some j => exact absurd (sign_step.mp hr).1 h

theorem optSign_iff (i a : Nat) : (clsStep S false [(43, 43), (45, 45)] i).or (some i) = some a ↔ OptSign S i a := by
  by_cases h : SignAt S i
  · rw [sign_step.mpr ⟨h, rfl⟩]; simp [OptSign, h, eq_comm]
  · rw [sign_none h]; simp [OptSign, h, eq_comm]

theorem n_step {k j : Nat} : litStep S [110] true k = some j ↔ (S[k]? = some 110 ∨ S[k]? = some 78) ∧ j = k + 1 := by
  rw [litci_some]
  constructor
  · rintro ⟨d, h1, h2, h3⟩
    refine ⟨?_, h3⟩
    rcases lower_letter (by decide) (by decide) h2 with rfl | h
    · exact .inl h1
    · obtain rfl : d = 78 := by omega
      exact .inr h1
  · rintro ⟨h | h, h3⟩
    · exact ⟨_, h, by decide, h3⟩
    · exact ⟨_, h, by decide, h3⟩

theorem nthEnd_iff (e k : Nat) : run S (.ref 177) e = some k ↔ NthEnd S e k := by
  have close : ∀ w j, clsStep S false [(41, 41), (44, 44)] w = some j ↔ (S[w]? = some 41 ∨ S[w]? = some 44) ∧ j = w + 1 := by
    intro w j
    rw [cls_some]
    simp only [inRanges, List.any_cons, List.any_nil, Bool.or_false, bne_iff_ne, ne_eq,
      Bool.not_eq_false, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq]
    constructor
    · rintro ⟨c, h1, h2, h3⟩
      refine ⟨?_, h3⟩
      rcases h2 with h2 | h2
      · obtain rfl : c = 41 := by omega
        exact .inl h1
      · obtain rfl : c = 44 := by omega
        exact .inr h1
    · rintro ⟨h1 | h1, h3⟩
      · exact ⟨_, h1, .inl ⟨by omega, by omega⟩, h3⟩
      · exact ⟨_, h1, .inr ⟨by omega, by omega⟩, h3⟩
  have sel : ∀ w j, clsStep S false [(35, 35), (38, 38), (42, 42), (46, 46), (58, 58), (91, 91)] w = some j ↔
      (∃ c, S[w]? = some c ∧ c ∈ [35, 38, 42, 46, 58, 91]) ∧ j = w + 1 := by
    intro w j
    rw [cls_some]
    have : ∀ c, (inRanges c [(35, 35), (38, 38), (42, 42), (46, 46), (58, 58), (91, 91)] != false) = true ↔
        c ∈ [35, 38, 42, 46, 58, 91] := by
      intro c
      simp only [inRanges, List.any_cons, List.any_nil, Bool.or_false, bne_iff_ne, ne_eq,
        Bool.not_eq_false, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq, List.mem_cons, List.not_mem_nil, or_false]
      omega
    simp only [this]
    constructor
    · rintro ⟨c, h1, h2, h3⟩; exact ⟨⟨c, h1, h2⟩, h3⟩
    · rintro ⟨⟨c, h1, h2⟩, h3⟩; exact ⟨c, h1, h2, h3⟩
  rw [r177]
  constructor
  · intro h
    rcases Option.or_eq_some_iff.mp h with h | ⟨_, h⟩
    · obtain ⟨p, hp, rfl⟩ := Option.map_eq_some_iff.mp h
      obtain ⟨w, hw, hp⟩ := Option.bind_eq_some_iff.mp hp
      exact .close ((ws_iff _ _).mp hw) ((close _ _).mp hp).1
    · obtain ⟨w, hw, h⟩ := Option.bind_eq_some_iff.mp h
      obtain ⟨hlt, hw⟩ := ws1_some.mp hw
      obtain ⟨p, hp, h⟩ := Option.bind_eq_some_iff.mp h
      obtain ⟨h1, h2, rfl⟩ := lit2_some.mp hp
      rcases Option.or_eq_some_iff.mp h with h | ⟨_, h⟩
      · obtain ⟨h3, h4⟩ := ws1_some.mp h
        exact .ofWs hlt hw h1 h2 h3 h4
      · obtain ⟨p, hp, rfl⟩ := Option.map_eq_some_iff.mp h
        obtain ⟨⟨c, h3, h4⟩, _⟩ := (sel _ _).mp hp
        exact .ofSel hlt hw h1 h2 h3 h4
  · intro h
    have no : ∀ {w}, WsRun S e w → S[w]? = some 111 →
        (((run S (.ref 0) e).bind fun i => clsStep S false [(41, 41), (44, 44)] i).map fun _ => e) = none := by
      intro w hw h1
      rw [(ws_iff _ _).mpr hw]
      cases hr : clsStep S false [(41, 41), (44, 44)] w with
      | none => simp [hr]
      | some j => have := ((close _ _).mp hr).1; simp [h1] at this
    cases h with
    | close hw h => rw [(ws_iff _ _).mpr hw]; simp [(close _ _).mpr ⟨h, rfl⟩]
    | ofWs hlt hw h1 h2 h3 h4 =>
      rw [no hw h1, ws1_some.mpr ⟨hlt, hw⟩]
      simp [lit2_some.mpr ⟨h1, h2, rfl⟩, ws1_some.mpr ⟨h3, h4⟩]
    | ofSel hlt hw h1 h2 h3 h4 =>
      rw [no hw h1, ws1_some.mpr ⟨hlt, hw⟩]
      have hns : run S (.ref 1) (_ + 2) = none := ws1_none.mpr (not_ws h3 (by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at h4
        rcases h4 with rfl | rfl | rfl | rfl | rfl | rfl <;> decide))
      simp [lit2_some.mpr ⟨h1, h2, rfl⟩, hns, (sel _ _).mpr ⟨⟨_, h3, h4⟩, rfl⟩]

theorem wsRun_det {a b c : Nat} (h : WsRun S a b) (h' : WsRun S a c) : b = c := by
  have := (ws_iff _ _).mpr h
  rw [(ws_iff _ _).mpr h'] at this; cases this; rfl

/-- **An+B expressions in every form are read** (css.syntax.nth), for every text: `CssNth` matches
    exactly the expressions of `AnB` that are followed as `NthEnd` says: with a sign before the
    coefficient or the integer or without, with `n` or `N`, before the end of the argument or
    before `of`. -/
theorem nth_iff (i k : Nat) : run S (.ref NT.CssNth) i = some k ↔ ∃ e, AnB S i e ∧ NthEnd S e k := by
  -- the optional `_ [+-] _ digits+`
  have tail : ∀ n, ((run S (.ref 0) n).bind fun i => (clsStep S false [(43, 43), (45, 45)] i).bind fun i =>
      (run S (.ref 0) i).bind fun i => (run S (.cls false [(48, 57)]) i).bind fun i => run S (.star (.cls false [(48, 57)])) i) = none ∨
      ∃ w w' e, WsRun S n w ∧ SignAt S w ∧ WsRun S (w + 1) w' ∧ w' < e ∧ DigitRun S w' e ∧
        ((run S (.ref 0) n).bind fun i => (clsStep S false [(43, 43), (45, 45)] i).bind fun i =>
      (run S (.ref 0) i).bind fun i => (run S (.cls false [(48, 57)]) i).bind fun i => run S (.star (.cls false [(48, 57)])) i) = some e := by
    intro n
    cases h : ((run S (.ref 0) n).bind fun i => (clsStep S false [(43, 43), (45, 45)] i).bind fun i =>
      (run S (.ref 0) i).bind fun i => (run S (.cls false [(48, 57)]) i).bind fun i => run S (.star (.cls false [(48, 57)])) i) with
    | none => exact .inl rfl
    | some e =>
      obtain ⟨w, hw, h⟩ := Option.bind_eq_some_iff.mp h
      obtain ⟨p, hp, h⟩ := Option.bind_eq_some_iff.mp h
      obtain ⟨hs, rfl⟩ := sign_step.mp hp
      obtain ⟨w', hw', h⟩ := Option.bind_eq_some_iff.mp h
      obtain ⟨p, hp, h⟩ := Option.bind_eq_some_iff.mp h
      rw [run_cls] at hp
      obtain ⟨hd, rfl⟩ := digit_step.mp hp
      obtain ⟨h1, h2, h3⟩ := (digits_iff _ _).mp h
      refine .inr ⟨w, w', e, (ws_iff _ _).mp hw, hs, (ws_iff _ _).mp hw', by omega, ⟨by omega, fun k hk hk' => ?_, h3⟩, rfl⟩
      rcases Nat.lt_or_eq_of_le hk with h | rfl
      · exact h2 k h hk'
      · exact hd
  have endHead : ∀ {e k}, NthEnd S e k → WsAt S e ∨ S[e]? = some 41 ∨ S[e]? = some 44 := by
    intro e k h
    have ws : ∀ {w}, e < w → WsRun S e w → WsAt S e := fun h1 h2 => h2.2.1 e (Nat.le_refl _) h1
    cases h with
    | close hw h =>
      rcases Nat.lt_or_eq_of_le hw.1 with h1 | rfl
      · exact .inl (ws h1 hw)
      · exact .inr h
    | ofWs h1 h2 => exact .inl (ws h1 h2)
    | ofSel h1 h2 => exact .inl (ws h1 h2)
  have endNe : ∀ {e k c}, NthEnd S e k → wsB c = false → c ≠ 41 → c ≠ 44 → S[e]? ≠ some c := by
    intro e k c h h1 h2 h3 h4
    rcases endHead h with h | h | h
    · exact not_ws h4 h1 h
    · rw [h] at h4; cases h4; exact h2 rfl
    · rw [h] at h4; cases h4; exact h3 rfl
  rw [show NT.CssNth = 176 from rfl, r176]
  constructor
  · intro h
    rcases Option.or_eq_some_iff.mp h with h | ⟨_, h⟩
    · obtain ⟨p, hp, h⟩ := Option.bind_eq_some_iff.mp h
      unfold litStep at hp; split at hp
      · rename_i hl; cases hp; exact ⟨_, .even hl, (nthEnd_iff _ _).mp h⟩
      · cases hp
    rcases Option.or_eq_some_iff.mp h with h | ⟨_, h⟩
    · obtain ⟨p, hp, h⟩ := Option.bind_eq_some_iff.mp h
      unfold litStep at hp; split at hp
      · rename_i hl; cases hp; exact ⟨_, .odd hl, (nthEnd_iff _ _).mp h⟩
      · cases hp
    rcases Option.or_eq_some_iff.mp h with h | ⟨_, h⟩
    · obtain ⟨a, ha, h⟩ := Option.bind_eq_some_iff.mp h
      obtain ⟨n, hn, h⟩ := Option.bind_eq_some_iff.mp h
      obtain ⟨p, hp, h⟩ := Option.bind_eq_some_iff.mp h
      obtain ⟨hN, rfl⟩ := n_step.mp hp
      have ha := (optSign_iff _ _).mp ha
      have hn := (digits_iff _ _).mp hn
      rcases tail (n + 1) with ht | ⟨w, w', e, h1, h2, h3, h4, h5, ht⟩
      · rw [ht] at h; exact ⟨_, .coef ha hn hN, (nthEnd_iff _ _).mp h⟩
      · rw [ht] at h; exact ⟨_, .full ha hn hN h1 h2 h3 h4 h5, (nthEnd_iff _ _).mp h⟩
    · obtain ⟨a, ha, h⟩ := Option.bind_eq_some_iff.mp h
      obtain ⟨e, he, h⟩ := Option.bind_eq_some_iff.mp h
      obtain ⟨p, hp, he⟩ := Option.bind_eq_some_iff.mp he
      rw [run_cls] at hp
      obtain ⟨hd, rfl⟩ := digit_step.mp hp
      obtain ⟨h1, h2, h3⟩ := (digits_iff _ _).mp he
      refine ⟨e, .integer ((optSign_iff _ _).mp ha) (by omega) ⟨by omega, fun k hk hk' => ?_, h3⟩, (nthEnd_iff _ _).mp h⟩
      rcases Nat.lt_or_eq_of_le hk with h | rfl
      · exact h2 k h hk'
      · exact hd
  · rintro ⟨e, h, hend⟩
    have hend' := (nthEnd_iff _ _).mpr hend
    -- the first code point of the forms with a sign, a digit or `n`
    have head : ∀ {a n}, OptSign S i a → DigitRun S a n → (a < n ∨ S[n]? = some 110 ∨ S[n]? = some 78) →
        S[i]? ≠ some 101 ∧ S[i]? ≠ some 111 := by
      intro a n ha hn h
      rcases ha with ⟨h1 | h1, _⟩ | ⟨_, rfl⟩
      · simp [h1]
      · simp [h1]
      · by_cases hlt : a < n
        · obtain ⟨c, hc, h2, h3⟩ := hn.2.1 a (Nat.le_refl _) hlt
          rw [hc]; simp only [ne_eq, Option.some.injEq]; omega
        · obtain rfl : a = n := by have := hn.1; omega
          rcases h.resolve_left hlt with h | h <;> simp [h]
    have form3 : ∀ {a n}, OptSign S i a → DigitRun S a n → (S[n]? = some 110 ∨ S[n]? = some 78) → ∀ {e},
        ((((run S (.ref 0) (n + 1)).bind fun i => (clsStep S false [(43, 43), (45, 45)] i).bind fun i => (run S (.ref 0) i).bind fun i => (run S (.cls false [(48, 57)]) i).bind fun i => run S (.star (.cls false [(48, 57)])) i).or (some (n + 1))) = some e) →
        run S (.ref 177) e = some k → run S (.ref 176) i = some k := by
      intro a n ha hn hN e h1 h2
      obtain ⟨n1, n2⟩ := head ha hn (.inr hN)
      rw [r176, lit_first n1, lit_first n2, (optSign_iff _ _).mpr ha]
      simp only [Option.bind_none, Option.none_or, Option.bind_some, (digits_iff _ _).mpr hn, n_step.mpr ⟨hN, rfl⟩, h1, h2, Option.some_or]
    rw [← r176]
    cases h with
    | even h => rw [r176]; simp [litStep, h, hend']
    | odd h =>
      have h1 := litAt_first h
      rw [r176, lit_first (by simp [h1])]; simp [litStep, h, hend']
    | coef ha hn hN =>
      refine form3 ha hn hN ?_ hend'
      rcases tail (_ + 1) with ht | ⟨w, w', e, h1, h2, h3, h4, h5, ht⟩
      · rw [ht]; rfl
      · exfalso
        cases hend with
        | close hw h => obtain rfl := wsRun_det h1 hw; rcases h2 with h2 | h2 <;> simp [h2] at h
        | ofWs _ hw h => obtain rfl := wsRun_det h1 hw; rcases h2 with h2 | h2 <;> simp [h2] at h
        | ofSel _ hw h => obtain rfl := wsRun_det h1 hw; rcases h2 with h2 | h2 <;> simp [h2] at h
    | full ha hn hN h1 h2 h3 h4 h5 =>
      refine form3 ha hn hN ?_ hend'
      rw [(ws_iff _ _).mpr h1]
      simp only [Option.bind_some, sign_step.mpr ⟨h2, rfl⟩, (ws_iff _ _).mpr h3, run_cls,
        digit_step.mpr ⟨h5.2.1 _ (Nat.le_refl _) h4, rfl⟩]
      rw [(digits_iff _ _).mpr ⟨h4, fun k hk hk' => h5.2.1 k (by omega) hk', h5.2.2⟩]; rfl
    | @integer a e ha hlt hn =>
      obtain ⟨n1, n2⟩ := head ha hn (.inl hlt)
      have h110 : litStep S [110] true e = none := by
        cases h : litStep S [110] true e with
        | none => rfl
        | some j =>
          rcases (n_step.mp h).1 with h | h
          · exact absurd h (endNe hend (by decide) (by decide) (by decide))
          · exact absurd h (endNe hend (by decide) (by decide) (by decide))
      rw [r176, lit_first n1, lit_first n2, (optSign_iff _ _).mpr ha]
      simp only [Option.bind_none, Option.none_or, Option.bind_some, (digits_iff _ _).mpr hn, h110, run_cls,
        digit_step.mpr ⟨hn.2.1 _ (Nat.le_refl _) hlt, rfl⟩]
      rw [(digits_iff _ _).mpr ⟨hlt, fun k hk hk' => hn.2.1 k (by omega) hk', hn.2.2⟩]
      simp [hend']

/-! ## In the arguments of a pseudo-class -/

/-- **An An+B expression is read at the start of every argument** (css.syntax.nth), for every text:
    where a complex selector of the arguments may begin (after `(` and after `,`, `r172`), an An+B
    expression is read, and the selector goes on after it, or after its `of`. -/
theorem nth_argument {a e k : Nat} (h : AnB S a e) (h' : NthEnd S e k) :
    run S (.ref NT.CssPseudoComplexSelector) a =
      (run S (.star op175) k).bind fun i => run S (.star op173a) i := by
  have hn := (nth_iff a k).mpr ⟨e, h, h'⟩
  rw [show NT.CssNth = 176 from rfl] at hn
  rw [show NT.CssPseudoComplexSelector = 173 from rfl, r173, run_star (by decide +kernel), op173_eq, hn]
  simp only [reduceCtorEq, ite_false, Option.bind_none, Option.bind_some]
  rw [r175, op175_eq, hn]
  simp

/-- An ASCII code point that is white space, `)` or `,` begins neither an An+B expression nor a
    simple selector (sec-style-sheet-syntax-selectors). -/
theorem end_compound {e c : Nat} (h : S[e]? = some c) (hc : c = 41 ∨ c = 44 ∨ (wsB c = true ∧ c < 128)) :
    run S (.star op175) e = some e := by
  have hm : c ∈ [41, 44, 9, 10, 11, 12, 13, 32] := by
    simp only [List.mem_cons, List.not_mem_nil, or_false]
    rcases hc with h | h | ⟨h, h'⟩
    · exact .inl h
    · exact .inr (.inl h)
    · have : ∀ c, c < 128 → wsB c = true → (c = 9 ∨ c = 10 ∨ c = 11 ∨ c = 12 ∨ c = 13 ∨ c = 32) := by decide
      exact .inr (.inr (this c h' h))
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
  have hid : run S (.ref 178) e = none := ident_none h (by
    rcases hm with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide)
  have h159 : run S (.ref 159) e = none := by
    rw [r159, r160, r161, r164, r165, r166, r167, r169, r168, r162, hid, run_cls]
    rcases hm with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp [ch, h, litStep, litAt, clsStep, inRanges]
  have h176 : run S (.ref 176) e = none := by
    cases hr : run S (.ref 176) e with
    | none => rfl
    | some k =>
      exfalso
      obtain ⟨e', hA, _⟩ := (nth_iff e k).mp hr
      have h1 : ¬ SignAt S e := by
        rintro (h' | h') <;> (rw [h] at h'; cases h'; revert hm; decide)
      have h2 : ¬ DigitAt S e := by
        rintro ⟨d, hd, h3, h4⟩; rw [h] at hd; cases hd; omega
      have h3 : ∀ {a n}, OptSign S e a → DigitRun S a n → n = e := by
        intro a n ha hn
        obtain rfl := (ha.resolve_left fun h => h1 h.1).2
        rcases Nat.lt_or_eq_of_le hn.1 with h | h
        · exact absurd (hn.2.1 _ (Nat.le_refl _) h) h2
        · exact h.symm
      have h4 : ∀ {n}, n = e → ¬ (S[n]? = some 110 ∨ S[n]? = some 78) := by
        rintro n rfl (h' | h') <;> (rw [h] at h'; cases h'; revert hm; decide)
      cases hA with
      | even h' => have := litAt_first h'; rw [h] at this; cases this; revert hm; decide
      | odd h' => have := litAt_first h'; rw [h] at this; cases this; revert hm; decide
      | coef a b c => exact h4 (h3 a b) c
      | full a b c => exact h4 (h3 a b) c
      | integer a b c => have := h3 a c; rcases a with ⟨a, _⟩ | ⟨_, rfl⟩
                         · exact h1 a
                         · omega
  rw [run_star (by decide +kernel), op175_eq, h159, h176]; rfl

/-- After a compound selector that ends at `m`, white space and `)` or `,` end the argument
    (`CssPseudoArguments`, sec-style-sheet-syntax-selectors). -/
theorem end_arg {m w : Nat} (hw : WsRun S m w) (h : S[w]? = some 41 ∨ S[w]? = some 44) :
    run S (.star op173a) m = some m ∧ run S (.ref 133) m = some w := by
  have h0 := (ws_iff _ _).mpr hw
  have hsep : run S (.ref 133) m = some w := by
    rw [r133, h0]; simp only [Option.bind_some]
    rw [run_star (by decide +kernel), op133_eq, cmt_none (by rcases h with h | h <;> simp [h])]; rfl
  have h157 : run S (.ref 157) w = none := by
    cases hr : run S (.ref 157) w with
    | none => rfl
    | some j => obtain ⟨c, h1, h2⟩ := r157_some hr; rcases h with h | h <;> (rw [h] at h1; cases h1; omega)
  have h175 : run S (.ref 175) w = none := by
    have hs : run S (.star op175) w = some w := by
      rcases h with h | h
      · exact end_compound h (.inl rfl)
      · exact end_compound h (.inr (.inl rfl))
    rw [r175]
    cases h1 : run S op175 w with
    | none => rfl
    | some k =>
      rw [run_star (by decide +kernel), h1] at hs
      have := run_lt (a := op175) (by decide +kernel) h1
      have := run_le (by decide +kernel) hs
      omega
  refine ⟨?_, hsep⟩
  rw [run_star (by decide +kernel), op173a_eq, r174, h0]
  simp only [Option.bind_some, h157, Option.bind_none, Option.none_or]
  cases h1 : run S (.ref 1) m with
  | none => rfl
  | some k =>
    obtain rfl := wsRun_det (ws1_some.mp h1).2 hw
    simp [h175]

/-- White space at or above U+00A0 is read as an identifier (`CssIdentifier`,
    sec-style-sheet-syntax-identifiers): from `e`, up to white space below U+0080 or the end of the
    white space. -/
theorem wide_ident {w : Nat} : ∀ (n e : Nat), w - e = n → WsRun S e w → (S[w]? = some 41 ∨ S[w]? = some 44) →
    ∃ m, e ≤ m ∧ run S (.star op178) e = some m ∧ WsRun S m w ∧ ∀ c, S[m]? = some c → c < 128 := by
  have wide : ∀ c, wsB c = true → c < 128 ∨ 160 ≤ c ∧ c ≤ 1114111 := by
    intro c h
    simp only [wsB, inRanges, wsRanges, rule0, List.any_cons, List.any_nil, Bool.or_false, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at h
    omega
  have stop : ∀ {e c}, S[e]? = some c → c < 128 → (wsB c = true ∨ c = 41 ∨ c = 44) → run S op178 e = none := by
    intro e c h h1 h2
    have h3 : c ≠ 92 ∧ inRanges c [(45, 45), (48, 57), (65, 90), (95, 95), (97, 122), (160, 1114111)] = false := by
      have : ∀ c, c < 128 → (wsB c = true ∨ c = 41 ∨ c = 44) →
        c ≠ 92 ∧ inRanges c [(45, 45), (48, 57), (65, 90), (95, 95), (97, 122), (160, 1114111)] = false := by decide
      exact this c h1 h2
    rw [op178_eq, r179, ch_ne h h3.1]
    simp [clsStep, h, h3.2]
  intro n
  induction n with
  | zero =>
    intro e hn hw h
    obtain rfl : e = w := by have := hw.1; omega
    refine ⟨e, Nat.le_refl _, ?_, hw, ?_⟩
    · rw [run_star (by decide +kernel)]
      rcases h with h | h
      · rw [stop h (by omega) (.inr (.inl rfl))]
      · rw [stop h (by omega) (.inr (.inr rfl))]
    · intro c hc; rcases h with h | h <;> (rw [h] at hc; cases hc; omega)
  | succ n ih =>
    intro e hn hw h
    obtain ⟨c, hc, h1⟩ := wsAt_iff.mp (hw.2.1 e (Nat.le_refl _) (by omega))
    rcases wide c h1 with h2 | h2
    · refine ⟨e, Nat.le_refl _, ?_, hw, fun d hd => by rw [hc] at hd; cases hd; exact h2⟩
      rw [run_star (by decide +kernel), stop hc h2 (.inl h1)]
    · obtain ⟨m, h3, h4, h5, h6⟩ := ih (e + 1) (by omega)
        ⟨by omega, fun k hk hk' => hw.2.1 k (by omega) hk', hw.2.2⟩ h
      refine ⟨m, by omega, ?_, h5, h6⟩
      have : run S op178 e = some (e + 1) := by
        rw [op178_eq, r179, ch_ne hc (by omega)]
        simp only [Option.bind_none, Option.none_or]
        rw [cls_some]
        refine ⟨c, hc, ?_, rfl⟩
        simp only [inRanges, List.any_cons, List.any_nil, Bool.or_false, bne_iff_ne, ne_eq,
          Bool.not_eq_false, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq]
        omega
      rw [run_star (by decide +kernel), this]; exact h4

/-- **An An+B expression is a whole argument** (css.syntax.nth), for every text: where an argument may
    begin, an expression in any of the forms of `AnB`, white space, and `)` or `,` are read as one
    argument that ends at the `)` or `,`. -/
theorem nth_arg {a e w : Nat} (h : AnB S a e) (hw : WsRun S e w) (hc : S[w]? = some 41 ∨ S[w]? = some 44) :
    ∃ m, run S (.ref NT.CssPseudoComplexSelector) a = some m ∧ run S (.ref NT.CssSeparator) m = some w := by
  rw [nth_argument h (.close hw hc)]
  have fin : ∀ m, WsRun S m w → (∀ c, S[m]? = some c → c < 128) → run S (.star op175) m = some m := by
    intro m hm hasc
    rcases Nat.lt_or_eq_of_le hm.1 with hlt | rfl
    · obtain ⟨c, hc, h1⟩ := wsAt_iff.mp (hm.2.1 m (Nat.le_refl _) hlt)
      exact end_compound hc (.inr (.inr ⟨h1, hasc c hc⟩))
    · rcases hc with h | h
      · exact end_compound h (.inl rfl)
      · exact end_compound h (.inr (.inl rfl))
  obtain ⟨m, h1, h2, h3, h4⟩ := wide_ident _ e rfl hw hc
  refine ⟨m, ?_, (end_arg h3 hc).2⟩
  rcases Nat.lt_or_eq_of_le h1 with hlt | rfl
  · -- wide white space after the expression: a type selector
    have h5 : run S op178 e = some (e + 1) ∧ run S (.star op178) (e + 1) = some m := by
      rw [run_star (by decide +kernel)] at h2
      cases h6 : run S op178 e with
      | none => rw [h6] at h2; simp at h2; omega
      | some j =>
        rw [h6] at h2
        have hj : j = e + 1 := by
          obtain ⟨c, hc', h1⟩ := wsAt_iff.mp (hw.2.1 e (Nat.le_refl _) (by have := h3.1; omega))
          have hne : c ≠ 92 := by rintro rfl; revert h1; decide
          rw [op178_eq, r179, ch_ne hc' hne] at h6
          simp only [Option.bind_none, Option.none_or] at h6
          exact (cls_some.mp h6).choose_spec.2.2
        subst hj; exact ⟨rfl, h2⟩
    obtain ⟨c, hc', hws⟩ := wsAt_iff.mp (hw.2.1 e (Nat.le_refl _) (by have := h3.1; omega))
    have hge : 128 ≤ c := by
      apply Classical.byContradiction; intro hlt'
      have := fin e hw (fun d hd => by rw [hc'] at hd; cases hd; omega)
      have hs : run S op178 e = none := by
        rw [op178_eq, r179, ch_ne hc' (by rintro rfl; revert hws; decide)]
        have : ∀ c, c < 128 → wsB c = true →
          inRanges c [(45, 45), (48, 57), (65, 90), (95, 95), (97, 122), (160, 1114111)] = false := by decide
        simp [clsStep, hc', this c (by omega) hws]
      rw [hs] at h5; cases h5.1
    have hident : run S (.ref 178) e = some m := by
      have hd : clsStep S false [(48, 57)] e = none := digit_none (by
        rintro ⟨d, hd, _, _⟩; rw [hc'] at hd; cases hd; omega)
      rw [r178, ch_ne hc' (by omega)]
      simp [hd, h5.1, h5.2]
    have hbar : S[m]? ≠ some 124 := by
      intro hb
      rcases Nat.lt_or_eq_of_le h3.1 with h6 | rfl
      · exact not_ws hb (by decide) (h3.2.1 m (Nat.le_refl _) h6)
      · rcases hc with h | h <;> simp [h] at hb
    have h162 : run S (.ref 162) e = some m := by
      rw [r162, hident]; simp only [Option.bind_some]
      rw [r163, ch_none.mpr hbar]; simp
    have h176 : run S (.ref 176) e = none := by
      cases hr : run S (.ref 176) e with
      | none => rfl
      | some k =>
        exfalso
        obtain ⟨e', hA, _⟩ := (nth_iff e k).mp hr
        have g1 : ¬ SignAt S e := by rintro (h' | h') <;> (rw [hc'] at h'; cases h'; omega)
        have g2 : ¬ DigitAt S e := by rintro ⟨d, hd, _, _⟩; rw [hc'] at hd; cases hd; omega
        have g3 : ∀ {a n}, OptSign S e a → DigitRun S a n → n = e := by
          intro a n ha hn
          obtain rfl := (ha.resolve_left fun h => g1 h.1).2
          rcases Nat.lt_or_eq_of_le hn.1 with h | h
          · exact absurd (hn.2.1 _ (Nat.le_refl _) h) g2
          · exact h.symm
        have g4 : ∀ {n}, n = e → ¬ (S[n]? = some 110 ∨ S[n]? = some 78) := by
          rintro n rfl (h' | h') <;> (rw [hc'] at h'; cases h'; omega)
        cases hA with
        | even h' => have := litAt_first h'; rw [hc'] at this; cases this; omega
        | odd h' => have := litAt_first h'; rw [hc'] at this; cases this; omega
        | coef a b c => exact g4 (g3 a b) c
        | full a b c => exact g4 (g3 a b) c
        | integer a b c =>
          have := g3 a c
          rcases a with ⟨a, _⟩ | ⟨_, rfl⟩
          · exact g1 a
          · omega
    have h159 : run S (.ref 159) e = some m := by
      rw [r159, r160, r161, r164, r165, r166, r167, r169, r168, h162, run_cls,
        digit_none (by rintro ⟨d, hd, _, _⟩; rw [hc'] at hd; cases hd; omega)]
      have ne : ∀ d, d < 128 → ch S d e = none := fun d hd => ch_ne hc' (by omega)
      have h58 : litStep S [58, 58] false e = none := lit_first (by simp [hc']; omega)
      simp [ne, h58]
    rw [run_star (by decide +kernel), op175_eq, h176, h159]
    simp only [Option.none_or]
    rw [fin m h3 h4]; exact (end_arg h3 hc).1
  · rw [fin e hw h4]; exact (end_arg hw hc).1

/-- **An An+B expression with an `of` clause is as good as the selector after `of`** (css.syntax.nth),
    for every text: if a complex selector that begins with a compound selector is read from `k`, where
    `of` ends, up to `m`, then the argument that begins with the expression is read up to `m`. -/
theorem nth_of_arg {a e k m : Nat} (h : AnB S a e) (h' : NthEnd S e k)
    (hsel : run S (.ref NT.CssPseudoComplexSelector) k = some m) (hcomb : run S (.ref NT.CssCombinatorSymbol) k = none) :
    run S (.ref NT.CssPseudoComplexSelector) a = some m := by
  rw [nth_argument h h']
  rw [show NT.CssCombinatorSymbol = 157 from rfl] at hcomb
  rw [show NT.CssPseudoComplexSelector = 173 from rfl, r173, run_star (by decide +kernel), op173_eq] at hsel
  have hsel' : (run S (.ref 175) k).bind (fun i => run S (.star op173a) i) = some m := by
    by_cases h0 : run S (.ref 176) k = none
    · simpa [h0, hcomb] using hsel
    · simpa [h0] using hsel
  rw [r175] at hsel'
  rw [run_star (by decide +kernel)]
  cases h1 : run S op175 k with
  | none => rw [h1] at hsel'; cases hsel'
  | some p => rw [h1] at hsel'; simpa using hsel'

/-- One argument of a pseudo-class or pseudo-element (sec-style-sheet-syntax-selectors), which begins at
    `a` and ends at the `,` or `)` at `w`: an An+B expression; an An+B expression with `of` and a complex
    selector; or a complex selector. -/
inductive ArgAt (S : Array Nat) (a w : Nat) : Prop
  | nth {e} : AnB S a e → WsRun S e w → ArgAt S a w
  | nthOf {e k m} : AnB S a e → NthEnd S e k → e < k → run S (.ref NT.CssPseudoComplexSelector) k = some m →
      run S (.ref NT.CssCombinatorSymbol) k = none → run S (.ref NT.CssSeparator) m = some w → ArgAt S a w
  | selector {m} : run S (.ref NT.CssPseudoComplexSelector) a = some m →
      run S (.ref NT.CssSeparator) m = some w → ArgAt S a w

/-- `ArgsTo S a b`: arguments, separated by `,` and by white space and comments, from `a` to `b`,
    after their `)` (`CssPseudoArguments`, sec-style-sheet-syntax-selectors). -/
inductive ArgsTo (S : Array Nat) : Nat → Nat → Prop
  | last {a w} : ArgAt S a w → S[w]? = some 41 → ArgsTo S a (w + 1)
  | more {a w a' b} : ArgAt S a w → S[w]? = some 44 → run S (.ref NT.CssSeparator) (w + 1) = some a' →
      ArgsTo S a' b → ArgsTo S a b

theorem ArgAt.read {a w : Nat} (h : ArgAt S a w) (hc : S[w]? = some 41 ∨ S[w]? = some 44) :
    ∃ m, run S (.ref 173) a = some m ∧ run S (.ref 133) m = some w := by
  cases h with
  | nth h hw => exact nth_arg h hw hc
  | nthOf h h' _ hs hcomb hw => exact ⟨_, nth_of_arg h h' hs hcomb, hw⟩
  | selector hs hw => exact ⟨_, hs, hw⟩

theorem args_of_steps {b m n : Nat} (hs : Steps (run S op172) m n) : ∀ {a}, run S (.ref 173) a = some m →
    ((run S (.ref 133) n).bind fun i => ch S 41 i) = some b → ArgsTo S a b := by
  induction hs with
  | refl =>
    intro a hm h
    obtain ⟨w, hw, h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨h41, rfl⟩ := ch_some.mp h
    exact .last (.selector hm hw) h41
  | step h1 _ ih =>
    intro a hm h
    rw [op172_eq] at h1
    obtain ⟨w, hw, h1⟩ := Option.bind_eq_some_iff.mp h1
    obtain ⟨p, hp, h1⟩ := Option.bind_eq_some_iff.mp h1
    obtain ⟨h44, rfl⟩ := ch_some.mp hp
    obtain ⟨a', ha', h1⟩ := Option.bind_eq_some_iff.mp h1
    exact .more (.selector hm hw) h44 ha' (ih h1 h)

/-- **The arguments of a pseudo-class or pseudo-element** (css.syntax.nth), for every text:
    `CssPseudoArguments` matches from `j` to `b` exactly when the range is `(`, white space and comments,
    a list of arguments, any of which may be an An+B expression with or without `of`, and `)`. -/
theorem args_iff (j b : Nat) : run S (.ref NT.CssPseudoArguments) j = some b ↔
    S[j]? = some 40 ∧ ∃ a, run S (.ref NT.CssSeparator) (j + 1) = some a ∧ ArgsTo S a b := by
  rw [show NT.CssPseudoArguments = 172 from rfl, show NT.CssSeparator = 133 from rfl, r172]
  constructor
  · intro h
    obtain ⟨p, hp, h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨h40, rfl⟩ := ch_some.mp hp
    obtain ⟨a, ha, h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨m, hm, h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨n, hn, h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨hs, _⟩ := (star_iff (by decide +kernel) _ _).mp hn
    refine ⟨h40, a, ha, ?_⟩
    exact args_of_steps hs hm h
  · rintro ⟨h40, a, ha, h⟩
    rw [ch_eq h40]
    simp only [Option.bind_some, ha]
    clear ha h40
    induction h with
    | last h h41 =>
      obtain ⟨m, hm, hw⟩ := h.read (.inl h41)
      rw [hm]; simp only [Option.bind_some]
      rw [run_star (by decide +kernel), op172_eq, hw]
      simp [ch_ne h41, hw, ch_eq h41]
    | more h h44 hs _ ih =>
      obtain ⟨m, hm, hw⟩ := h.read (.inr h44)
      rw [hm]; simp only [Option.bind_some]
      rw [show NT.CssSeparator = 133 from rfl] at hs
      rw [run_star (by decide +kernel), op172_eq, hw]
      simp only [Option.bind_some, ch_eq h44, hs]
      revert ih
      cases h2 : run S (.ref 173) _ with
      | none => intro ih; cases ih
      | some k => intro ih; simpa using ih

/-- **A pseudo-class with An+B expressions in its arguments is a selector** (css.syntax.nth), for every
    text: `:`, an identifier, `(`, and any list of arguments of `ArgsTo`. -/
theorem nth_accepted {i j a b : Nat} (h58 : S[i]? = some 58) (hid : run S (.ref NT.CssIdentifier) (i + 1) = some j)
    (h40 : S[j]? = some 40) (hsep : run S (.ref NT.CssSeparator) (j + 1) = some a) (h : ArgsTo S a b) :
    run S (.ref NT.CssPseudoClassSelector) i = some b := by
  have := (args_iff j b).mpr ⟨h40, a, hsep, h⟩
  rw [show NT.CssPseudoArguments = 172 from rfl] at this
  rw [show NT.CssIdentifier = 178 from rfl] at hid
  rw [show NT.CssPseudoClassSelector = 167 from rfl, r167, ch_eq h58]
  simp [hid, this]

end

end SvelteSyntax.Pkg17Styling01
