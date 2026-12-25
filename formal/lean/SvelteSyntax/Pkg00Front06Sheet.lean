/-
  Annex D.4 (SvelteSyntax), work package 00-front-06: **notation.external.style-sheet.first-complete**
  (sec-externalstylesheet). `styleSheet` is ExternalStyleSheet by its steps: the occurrences of `</style` are tried in
  order, and `Css`, matched from `i` by the interpreter of Match, has to end at one of them.
-/
import SvelteSyntax.Pkg00Front06Externals
import SvelteSyntax.Pkg17Styling01Accept

namespace SvelteSyntax.Pkg00Front06

open SvelteCore SvelteSyntax SvelteSyntax.Generated SvelteSyntax.Errors
open SvelteSyntax.Pkg00Front05 (firstFrom lt_of_get)
open SvelteSyntax.Pkg10TemplateTags01 (TextAt hasAt_iff)
open SvelteSyntax.Pkg17Styling01 (only_well_formed run noExt noExt_sound match_iff match_some okE okE_ref WellFormedSheet accept_in_source EndAtTag styleStart styleEnd
  style_parts styleEnd_tag)

variable {S : Array Nat} {X : Ext} {i j k c a b n : Nat}

/-- An occurrence of `</style` at `k` (sec-externalstylesheet). -/
def StyleTagAt (S : Array Nat) (k : Nat) : Prop := TextAt S k "</style"

/-- Where `Css`, matched in `S` from `i`, ends: the result of the interpreter of Match. -/
def cssEnd (S : Array Nat) (i : Nat) : Option Nat :=
  match interp grammar S noExt (fuel S.size) (.ref NT.Css) i [] with
  | some (some (j, _, _)) => some j
  | _ => none

/-- **ExternalStyleSheet(S, i)** (sec-externalstylesheet): the first occurrence `k` of `</style` at `i` or after it at which `Css`,
    matched in `S` from `i`, ends. -/
def styleSheet (S : Array Nat) (i : Nat) : Option Nat :=
  firstFrom (fun k => hasAt S k "</style" && cssEnd S i == some k) (S.size - i) i

theorem cssEnd_eq (hi : i ≤ S.size) : cssEnd S i = run S (.ref 130) i := by
  have ho : okE (.ref 130) = true := okE_ref rfl
  unfold cssEnd
  cases h : interp grammar S noExt (fuel S.size) (.ref NT.Css) i [] with
  | none => exact absurd h (interp_fuel S noExt (noExt_sound _) (by decide +kernel) hi [] (Nat.le_refl _))
  | some r =>
    have hm := (match_iff ho i [] _).mp (interp_sound_match h)
    cases r with
    | none => simp only; cases hr : run S (.ref 130) i with | none => rfl | some _ => rw [hr] at hm; simp [strip] at hm
    | some p =>
      obtain ⟨j, Γ, ts⟩ := p
      simp only
      cases hr : run S (.ref 130) i with
      | none => rw [hr] at hm; simp [strip] at hm
      | some _ => rw [hr] at hm; simp [strip] at hm; rw [hm.1]

/-- **What `@StyleSheet` matches**: the text up to an occurrence of `</style` at which `Css`, matched from `i`, ends. -/
theorem styleSheet_iff (hi : i ≤ S.size) : styleSheet S i = some k ↔
    StyleTagAt S k ∧ Match grammar S X (.ref NT.Css) i [] (some (k, [])) := by
  have ho : okE (.ref 130) = true := okE_ref rfl
  unfold styleSheet
  rw [firstFrom_iff, cssEnd_eq hi, show NT.Css = 130 from rfl, match_some ho]
  simp only [Bool.and_eq_true, hasAt_iff, beq_iff_eq]
  constructor
  · rintro ⟨h1, h2, ⟨h3, h4⟩, h5⟩; exact ⟨h3, h4⟩
  · rintro ⟨h1, h2⟩
    have hle : i ≤ k := Match.le (noExt_sound S) ((match_some (X := noExt) (Γ := []) ho).mpr h2) rfl
    have hlt : k < S.size := lt_of_get (h1 0 (by decide))
    refine ⟨hle, by omega, ⟨h1, h2⟩, fun j h3 h4 => ?_⟩
    cases h5 : hasAt S j "</style" with
    | false => rfl
    | true => rw [h2]; simp only [Bool.true_and, beq_eq_false_iff_ne, ne_eq, Option.some.injEq]; omega

/-- `Contains S X e i Γ k n a b`: in the match of `e` from `i` to `k`, the nonterminal `n` is matched from `a` to `b`. -/
inductive Contains (S : Array Nat) (X : Ext) : Expr → Nat → Env → Nat → Env → Nat → Nat → Nat → Prop
  | here {n i k : Nat} {Γ : Env} : Match grammar S X (.ref n) i Γ (some (k, Γ)) → Contains S X (.ref n) i Γ k Γ n i k
  | ref {m n i k a b : Nat} {e : Expr} {Γ Γ' : Env} : grammar.rules[m]? = some e → Contains S X e i Γ k Γ' n a b →
      Contains S X (.ref m) i Γ k Γ n a b
  | seqL {e₁ e₂ : Expr} {i j k n a b : Nat} {Γ Γ₁ Γ₂ : Env} : Contains S X e₁ i Γ j Γ₁ n a b → Match grammar S X e₂ j Γ₁ (some (k, Γ₂)) →
      Contains S X (.seq e₁ e₂) i Γ k Γ₂ n a b
  | seqR {e₁ e₂ : Expr} {i j k n a b : Nat} {Γ Γ₁ Γ₂ : Env} : Match grammar S X e₁ i Γ (some (j, Γ₁)) → Contains S X e₂ j Γ₁ k Γ₂ n a b →
      Contains S X (.seq e₁ e₂) i Γ k Γ₂ n a b
  | choiceL {e₁ e₂ : Expr} {i k n a b : Nat} {Γ Γ₁ : Env} : Contains S X e₁ i Γ k Γ₁ n a b → Contains S X (.choice e₁ e₂) i Γ k Γ₁ n a b
  | choiceR {e₁ e₂ : Expr} {i k n a b : Nat} {Γ Γ₁ : Env} : Match grammar S X e₁ i Γ none → Contains S X e₂ i Γ k Γ₁ n a b →
      Contains S X (.choice e₁ e₂) i Γ k Γ₁ n a b
  | opt {e : Expr} {i k n a b : Nat} {Γ Γ₁ : Env} : Contains S X e i Γ k Γ₁ n a b → Contains S X (.opt e) i Γ k Γ₁ n a b
  | starIn {e : Expr} {i j k n a b : Nat} {Γ Γ₁ Γ₂ : Env} : Contains S X e i Γ j Γ₁ n a b → Match grammar S X (.star e) j Γ₁ (some (k, Γ₂)) →
      Contains S X (.star e) i Γ k Γ₂ n a b
  | starNext {e : Expr} {i j k n a b : Nat} {Γ Γ₁ Γ₂ : Env} : Match grammar S X e i Γ (some (j, Γ₁)) → Contains S X (.star e) j Γ₁ k Γ₂ n a b →
      Contains S X (.star e) i Γ k Γ₂ n a b

/-- What contains a match is a match around it. -/
theorem Contains.match (hX : ExtSound External.mayBeEmpty S X) {e : Expr} {Γ Γ' : Env} (h : Contains S X e i Γ k Γ' n a b) :
    Match grammar S X e i Γ (some (k, Γ')) ∧ i ≤ a ∧ b ≤ k := by
  induction h with
  | here h => exact ⟨h, Nat.le_refl _, Nat.le_refl _⟩
  | ref h _ ih => exact ⟨.ref (r := some _) h ih.1, ih.2⟩
  | seqL _ h ih => have := Match.le hX h rfl; exact ⟨.seqOk ih.1 h, ih.2.1, by omega⟩
  | seqR h _ ih => have := Match.le hX h rfl; exact ⟨.seqOk h ih.1, by omega, ih.2.2⟩
  | choiceL _ ih => exact ⟨.choiceOk ih.1, ih.2⟩
  | choiceR h _ ih => exact ⟨.choiceNext h ih.1, ih.2⟩
  | opt _ ih => exact ⟨.optOk ih.1, ih.2⟩
  | starIn _ h ih => have := Match.le hX h rfl; exact ⟨.starStep ih.1 h, ih.2.1, by omega⟩
  | starNext h _ ih => have := Match.le hX h rfl; exact ⟨.starStep h ih.1, by omega, ih.2.2⟩

/-- `Css` closed under the environment and the recognizer: its match does not depend on them. -/
theorem css_any {Γ : Env} (h : Match grammar S X (.ref 130) i Γ (some (k, Γ))) : run S (.ref 130) i = some k :=
  (match_some (okE_ref rfl)).mp h

/-- **notation.external.style-sheet.first-complete**, for every source text and every position `i ≤ |S|`:

    1. `@StyleSheet` matches up to `k` exactly when `</style` occurs at `k` and `Css`, matched in the source text from `i`,
       ends there, and no earlier occurrence has the property;
    2. where `</style` occurs at `k` and the content from `i` to `k` is a complete style sheet by itself (`WellFormedSheet`), it ends
       at `k`; so there is only one such occurrence, and it is the first;
    3. an occurrence inside a comment (`CssComment`), a string or URL (`CssValueExcursion`), a block (`CssBlock`), or any other
       construct `n` that `Css` reads from `a` to `b`, does not end it;
    4. a `style` element whose start tag ends at `i` is matched up to that `k` and its end tag, and fails when there is
       no such `k`. -/
theorem style_first_complete (hi : i ≤ S.size) :
    (styleSheet S i = some k ↔ StyleTagAt S k ∧ run S (.ref NT.Css) i = some k ∧
      ∀ j, i ≤ j → j < k → ¬ (StyleTagAt S j ∧ run S (.ref NT.Css) i = some j)) ∧
    (i ≤ k → StyleTagAt S k → WellFormedSheet (slice S i k) → styleSheet S i = some k ∧
      ∀ j, i ≤ j → j ≠ k → StyleTagAt S j → ¬ WellFormedSheet (slice S i j)) ∧
    (∀ {e n a b : Nat} {Γ : Env}, Contains S X (.ref NT.Css) i Γ e Γ n a b → a < k → k < b → ExtSound External.mayBeEmpty S X →
      styleSheet S i ≠ some k) ∧
    (∀ t, run S styleStart t = some i → run S (.ref NT.StyleElement) t = (styleSheet S i).bind fun k => run S styleEnd k) := by
  have hcore := fun k => styleSheet_iff (k := k) (X := noExt) hi
  have hrun : ∀ k, styleSheet S i = some k ↔ StyleTagAt S k ∧ run S (.ref 130) i = some k := by
    intro k; rw [hcore, show NT.Css = 130 from rfl, match_some (okE_ref rfl)]
  have tag : ∀ {k}, StyleTagAt S k → EndAtTag S k := by
    intro k h
    have hc : Pkg10TemplateTags01.cps "</style" = [60, 47, 115, 116, 121, 108, 101] := by decide
    have h0 := h 0 (by rw [hc]; decide)
    have h1 := h 1 (by rw [hc]; decide)
    exact ⟨by simpa [hc] using h0, by simpa [hc] using h1⟩
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [hrun]
    constructor
    · rintro ⟨h1, h2⟩
      refine ⟨h1, h2, fun j _ h4 h5 => ?_⟩
      have := h5.2; rw [show NT.Css = 130 from rfl, h2] at this; cases this; omega
    · rintro ⟨h1, h2, -⟩; exact ⟨h1, h2⟩
  · intro h1 h2 h3
    have h4 := accept_in_source h1 (tag h2) h3
    refine ⟨(hrun k).mpr ⟨h2, h4⟩, fun j h5 h6 h7 h8 => ?_⟩
    have := accept_in_source h5 (tag h7) h8
    rw [h4] at this; cases this; exact h6 rfl
  · intro e n a b Γ hc h1 h2 hX hk
    obtain ⟨h3, h4, h5⟩ := hc.match hX
    have h6 := ((hrun k).mp hk).2
    rw [css_any h3] at h6; cases h6; omega
  · intro t ht
    rw [show NT.StyleElement = 13 from rfl, style_parts, ht]
    simp only [Option.bind_some]
    cases h : run S (.ref 130) i with
    | none =>
      cases h' : styleSheet S i with
      | none => rfl
      | some k => have := ((hrun k).mp h').2; rw [h] at this; cases this
    | some m =>
      simp only [Option.bind_some]
      cases h' : styleSheet S i with
      | some k => have := ((hrun k).mp h').2; rw [h] at this; cases this; rfl
      | none =>
        simp only [Option.bind_none]
        cases h2 : run S styleEnd m with
        | none => rfl
        | some j =>
          exfalso
          have : StyleTagAt S m := by
            unfold styleEnd at h2
            rw [Pkg17Styling01.run_seq (by decide +kernel)] at h2
            obtain ⟨p, hp, _⟩ := Option.bind_eq_some_iff.mp h2
            rw [Pkg17Styling01.run_lit] at hp
            unfold litStep at hp
            split at hp
            · rename_i hl
              exact (hasAt_iff _ _ _).mp (by rw [Pkg09ControlFlow01.hasAt_litAt _ (by decide)]; exact hl)
            · cases hp
          rw [(hrun m).mpr ⟨this, h⟩] at h'; cases h'

/-- **notation.external.style-sheet.first-complete**, "the first occurrence before which the content is a complete style sheet": where no
    value (`CssValue`) that begins in the content reaches over `k`, the style sheet ends at `k` exactly when `k` is the first
    occurrence of `</style` before which the content is a complete style sheet by itself.

    The hypothesis cannot be dropped: a block item is read after a lookahead `&CssValue`, which can go past the end tag, so that
    in `p{a/*b: c;}</style>*/;` the style sheet ends at an occurrence before which the content is not complete
    (the example in `Pkg00Front06Examples`). -/
theorem style_first_well_formed (hi : i ≤ S.size)
    (hN : ∀ a b, i ≤ a → a ≤ k → run S (.ref NT.CssValue) a = some b → b ≤ k) :
    styleSheet S i = some k ↔ i ≤ k ∧ StyleTagAt S k ∧ WellFormedSheet (slice S i k) ∧
      ∀ j, i ≤ j → j < k → StyleTagAt S j → ¬ WellFormedSheet (slice S i j) := by
  constructor
  · intro h
    obtain ⟨h1, h2, -⟩ := (style_first_complete (X := noExt) hi).1.mp h
    have hc : Pkg10TemplateTags01.cps "</style" = [60, 47, 115, 116, 121, 108, 101] := by decide
    have h3 := h1 0 (by rw [hc]; decide)
    have h4 := h1 1 (by rw [hc]; decide)
    have hle : i ≤ k := Pkg17Styling01.run_le (okE_ref rfl) h2
    have hw := only_well_formed hle ⟨by simpa [hc] using h3, by simpa [hc] using h4⟩ hN h2
    exact ⟨hle, h1, hw, fun j h5 h6 h7 =>
      ((style_first_complete (X := noExt) (k := k) hi).2.1 hle h1 hw).2 j h5 (by omega) h7⟩
  · rintro ⟨h1, h2, h3, -⟩
    exact ((style_first_complete (X := noExt) hi).2.1 h1 h2 h3).1

end SvelteSyntax.Pkg00Front06
