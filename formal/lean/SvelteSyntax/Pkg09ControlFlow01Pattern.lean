/-
  Annex D.4 (SvelteSyntax), work package 09-control-flow-01: the codes of identifiers and of
  patterns, from the text (sec-identifier-syntax-errors, sec-externalpattern, each.pattern,
  await.pattern, each.index-identifier).
-/
import SvelteSyntax.Pkg09ControlFlow01Parts

namespace SvelteSyntax.Pkg09ControlFlow01

open SvelteCore SvelteSyntax SvelteSyntax.Generated SvelteSyntax.Errors SvelteSyntax.Full
  SvelteSyntax.RowsFail SvelteSyntax.Pkg00Front01

variable {S : Array Nat} {X : Ext} {i j : Nat} {Γ : Env} {ts : Bool}

/-! ## Productions that do not read the environment -/

/-- No capture and no back reference, and no other nonterminal than those of `Identifier`
    (sec-identifier-syntax). -/
def plainE : Expr → Bool
  | .lit _ _ | .any | .cls _ _ | .ext _ => true
  | .ref k => [2, 3, 4, 5].contains k
  | .capture _ _ | .backref _ => false
  | .seq a b | .choice a b => plainE a && plainE b
  | .opt a | .star a | .plus a | .and a | .not a => plainE a

theorem plain_rules {k : Nat} {b : Expr} (hk : [2, 3, 4, 5].contains k = true)
    (hr : grammar.rules[k]? = some b) : plainE b = true := by
  simp only [List.contains_eq_mem, List.mem_cons, List.not_mem_nil, or_false, decide_eq_true_eq] at hk
  rcases hk with rfl | rfl | rfl | rfl
  · rw [r2] at hr; cases hr; rfl
  · rw [r3] at hr; cases hr; rfl
  · rw [r4] at hr; cases hr; rfl
  · rw [r5] at hr; cases hr; rfl

/-- The match of `Identifier` and its parts does not depend on the environment (sec-match). -/
theorem plain_env {e : Expr} {r : Option (Nat × Env)} (h : Match grammar S X e i Γ r)
    (he : plainE e = true) (Γ' : Env) :
    Match grammar S X e i Γ' (r.map fun p => (p.1, Γ')) ∧ ∀ p, r = some p → p.2 = Γ := by
  have tm : ∀ {o : Option Nat} {Γ : Env}, (∀ p, o.map (·, Γ) = some p → p.2 = Γ) := by
    intro o Γ p h; cases o <;> simp at h; rw [← h]
  have mp : ∀ {o : Option Nat} {Γ : Env}, ((o.map (·, Γ)).map fun p : Nat × Env => (p.1, Γ')) = o.map (·, Γ') := by
    intro o Γ; cases o <;> rfl
  induction h with
  | lit => exact ⟨by rw [mp]; exact .lit, tm⟩
  | cls => exact ⟨by rw [mp]; exact .cls, tm⟩
  | any => exact ⟨by rw [mp]; exact .any, tm⟩
  | ext => exact ⟨by rw [mp]; exact .ext, tm⟩
  | backref => cases he
  | @ref n b i Γ r hr _ ih =>
    obtain ⟨h1, -⟩ := ih (plain_rules he hr)
    refine ⟨?_, ?_⟩
    · have := Match.ref hr h1
      cases r <;> exact this
    · cases r <;> simp
  | capture => cases he
  | seqFail _ ih =>
    simp only [plainE, Bool.and_eq_true] at he
    exact ⟨.seqFail (ih he.1).1, by simp⟩
  | seqOk _ _ ih1 ih2 =>
    simp only [plainE, Bool.and_eq_true] at he
    have h1 := ih1 he.1
    have h2 := ih2 he.2
    refine ⟨.seqOk h1.1 h2.1, fun p hp => (h2.2 p hp).trans (h1.2 _ rfl)⟩
  | choiceOk _ ih =>
    simp only [plainE, Bool.and_eq_true] at he
    exact ⟨.choiceOk (ih he.1).1, (ih he.1).2⟩
  | choiceNext _ _ ih1 ih2 =>
    simp only [plainE, Bool.and_eq_true] at he
    exact ⟨.choiceNext (ih1 he.1).1 (ih2 he.2).1, (ih2 he.2).2⟩
  | optOk _ ih => exact ⟨.optOk (ih he).1, (ih he).2⟩
  | optNone _ ih => exact ⟨.optNone (ih he).1, by rintro p ⟨⟩; rfl⟩
  | starDone _ ih => exact ⟨.starDone (ih he).1, by rintro p ⟨⟩; rfl⟩
  | starStep _ _ ih1 ih2 =>
    have h1 := ih1 he
    have h2 := ih2 he
    exact ⟨.starStep h1.1 h2.1, fun p hp => (h2.2 p hp).trans (h1.2 _ rfl)⟩
  | plus _ ih =>
    have := ih (by simpa [plainE] using he)
    exact ⟨.plus this.1, this.2⟩
  | @and _ _ _ r _ ih =>
    refine ⟨?_, by cases r <;> simp⟩
    have := Match.and (ih he).1
    cases r <;> exact this
  | @not _ _ _ r _ ih =>
    refine ⟨?_, by cases r <;> simp⟩
    have := Match.not (ih he).1
    cases r <;> exact this

/-- `Identifier` and its parts in any environment. -/
theorem plain_none {e : Expr} (he : plainE e = true) (h : Match grammar S X e i Γ none) (Γ' : Env) :
    Match grammar S X e i Γ' none := (plain_env h he Γ').1

theorem plain_some {e : Expr} {Γ₁ : Env} (he : plainE e = true) (h : Match grammar S X e i Γ (some (j, Γ₁))) (Γ' : Env) :
    Match grammar S X e i Γ' (some (j, Γ')) := (plain_env h he Γ').1

/-! ## What is at the position of an identifier or a pattern -/

/-- The text at `i` is a template reserved word (sec-identifier-syntax). -/
def Reserved' (S : Array Nat) (X : Ext) (i : Nat) : Prop := ReservedAt S X i []

/-- The text at `i` does not begin with an identifier (sec-identifier-syntax): it is not a reserved
    word, and no *IdentifierStart* is there. -/
def NoName (S : Array Nat) (X : Ext) (i : Nat) : Prop :=
  Match grammar S X (.ref NT.IdentifierStart) i [] none

/-- The answers of the external nonterminals of sec-external-unicode for ASCII code points:
    `@UnicodeIDStart` matches the ASCII letters, `@UnicodeIDContinue` the letters, the digits and
    `_`, and both match one code point. -/
structure Unicode (S : Array Nat) (X : Ext) : Prop where
  one : ∀ q e, X .unicodeIDStart q = some e ∨ X .unicodeIDContinue q = some e →
    e = q + 1 ∧ ∃ c, S[q]? = some c ∧ c < 0x110000
  start : ∀ q c, S[q]? = some c → c < 128 → (X .unicodeIDStart q = some (q + 1) ↔ isAsciiLetter c = true)
  part : ∀ q c, S[q]? = some c → c < 128 → (X .unicodeIDContinue q = some (q + 1) ↔
    (isAsciiLetter c = true ∨ (48 ≤ c ∧ c ≤ 57) ∨ c = 95))

theorem ext_run {x : External} : Match grammar S X (.ext x) i Γ ((X x i).map (·, Γ)) := .ext

/-- `IdentifierStart` as the classifier reads it (sec-identifier-syntax). -/
theorem start_iff (hU : Unicode S X) : isIdentifierStartAt S X i = true ↔ ¬ NoName S X i := by
  constructor
  · intro h hn
    have hn := ref_none r3 hn
    unfold rule3 at hn
    cases hn with | choiceNext h1 hn =>
    cases hn with | choiceNext h2 h3 =>
    have h2' : S[i]? ≠ some 36 := fun h => by cases h2.det (lit1_run h)
    have h3' : S[i]? ≠ some 95 := fun h => by cases h3.det (lit1_run h)
    have h1' : X .unicodeIDStart i = none := by
      cases hx : X .unicodeIDStart i with
      | none => rfl
      | some e => have := ext_run (S := S) (X := X) (x := .unicodeIDStart) (i := i) (Γ := []); rw [hx] at this; cases h1.det this
    unfold isIdentifierStartAt at h
    cases hs : S[i]? with
    | none => simp [cpAt, hs, h1'] at h
    | some c =>
      rw [cpAt_some hs] at h
      rw [hs] at h2' h3'
      simp only [ne_eq, Option.some.injEq] at h2' h3'
      simp only [h1'] at h
      split at h
      · rename_i hc
        have := (hU.start i c hs hc).mpr (by simpa [h2', h3'] using h)
        rw [h1'] at this; cases this
      · simp at h
  · intro hn
    apply Classical.byContradiction
    intro h
    apply hn
    unfold isIdentifierStartAt at h
    have key : ∀ c, S[i]? = some c → c ≠ 36 ∧ c ≠ 95 ∧ X .unicodeIDStart i = none := by
      intro c hs
      rw [cpAt_some hs] at h
      simp only at h
      split at h
      · rename_i hc
        simp only [Bool.or_eq_true, beq_iff_eq, not_or] at h
        refine ⟨h.1.2, h.2, ?_⟩
        cases hx : X .unicodeIDStart i with
        | none => rfl
        | some e =>
          obtain ⟨rfl, -⟩ := hU.one i e (.inl hx)
          exact absurd ((hU.start i c hs hc).mp hx) h.1.1
      · refine ⟨by omega, by omega, ?_⟩
        cases hx : X .unicodeIDStart i with
        | none => rfl
        | some e =>
          obtain ⟨rfl, d, hd, hlt⟩ := hU.one i e (.inl hx)
          rw [hs] at hd; cases hd
          simp only [hx, Bool.and_eq_true, bne_iff_ne, beq_self_eq_true, and_true, ne_eq, Decidable.not_not] at h
          omega
    have hx : X .unicodeIDStart i = none := by
      cases hx : X .unicodeIDStart i with
      | none => rfl
      | some e => obtain ⟨-, d, hd, -⟩ := hU.one i e (.inl hx); rw [(key d hd).2.2] at hx; cases hx
    have hm := ext_run (S := S) (X := X) (x := .unicodeIDStart) (i := i) (Γ := [])
    rw [hx] at hm
    exact .ref r3 (.choiceNext hm (.choiceNext (lit_norun (litAt_head fun hs => (key _ hs).1 rfl))
      (lit_norun (litAt_head fun hs => (key _ hs).2.1 rfl))))

/-- `IdentifierPart` as the classifier reads it (sec-identifier-syntax). -/
theorem part_no (hU : Unicode S X) (hn : Match grammar S X (.ref 4) i Γ none) :
    isIdentifierPartAt S X i = false := by
  have hn := ref_none r4 hn
  unfold rule4 at hn
  cases hn with | choiceNext h1 hn =>
  cases hn with | choiceNext h2 hn =>
  cases hn with | choiceNext h3 h4 =>
  have h2' : S[i]? ≠ some 36 := fun h => by cases h2.det (lit1_run h)
  have h3' : S[i]? ≠ some 8204 := fun h => by cases h3.det (lit1_run h)
  have h4' : S[i]? ≠ some 8205 := fun h => by cases h4.det (lit1_run h)
  have h1' : X .unicodeIDContinue i = none := by
    cases hx : X .unicodeIDContinue i with
    | none => rfl
    | some e =>
      have := ext_run (S := S) (X := X) (x := .unicodeIDContinue) (i := i) (Γ := Γ)
      rw [hx] at this; cases h1.det this
  unfold isIdentifierPartAt
  cases hs : S[i]? with
  | none => simp [cpAt, hs]
  | some c =>
    rw [cpAt_some hs]
    rw [hs] at h2' h3' h4'
    simp only [ne_eq, Option.some.injEq] at h2' h3' h4'
    simp only [h1']
    split
    · rename_i hc
      cases hb : (isAsciiLetter c || (decide (48 ≤ c) && decide (c ≤ 57)) || c == 36 || c == 95) with
      | false => rfl
      | true =>
        have := (hU.part i c hs hc).mpr (by simpa [h2', or_assoc] using hb)
        rw [h1'] at this; cases this
    · simp [h3', h4']

/-- The template reserved words are words of lower case letters (sec-identifier-syntax). -/
theorem reserved_word {p : Nat × Env} (h : Match grammar S X (.ref 5) i Γ (some p)) :
    ∃ w : List Nat, lower w = true ∧ litAt S false w i = true ∧ p.1 = i + w.length := by
  obtain ⟨p1, p2⟩ := p
  obtain ⟨-, Γ', h⟩ := ref_some r5 h
  unfold rule5 at h
  repeat (cases h with
    | choiceOk h => obtain ⟨h1, h2, -⟩ := lit_some h; exact ⟨_, by decide, h1, h2⟩
    | choiceNext _ h => ?_)
  obtain ⟨h1, h2, -⟩ := lit_some h
  exact ⟨_, by decide, h1, h2⟩

theorem go_end (e : Nat) : ∀ (n q : Nat), q ≤ e → e - q ≤ n → (∀ k, q ≤ k → k < e → isIdentifierPartAt S X k = true) →
    isIdentifierPartAt S X e = false → identifierEnd.go S X n q = e := by
  intro n
  induction n with
  | zero => intro q h1 h2 _ _; unfold identifierEnd.go; omega
  | succ n ih =>
    intro q h1 h2 h3 h4
    unfold identifierEnd.go
    rcases Nat.lt_or_eq_of_le h1 with h | rfl
    · rw [h3 q (Nat.le_refl _) h, ite_eq_left rfl]
      exact ih (q + 1) (by omega) (by omega) (fun k hk => h3 k (by omega)) h4
    · rw [h4]; rfl

/-- **The codes of a pattern that is not read** (sec-externalpattern, sec-bracket-matching), from the
    text at its start: a template reserved word; neither an identifier nor `{` or `[`; a `{` or `[`
    whose brackets fail to match, with the code of bracket matching; one whose brackets match, but
    whose text is not a destructuring pattern. -/
inductive PatternCode (S : Array Nat) (X : Ext) (i : Nat) : String → Prop
  | reserved : Reserved' S X i → PatternCode S X i "unexpected_reserved_word"
  | expected : NoName S X i → S[i]? ≠ some 123 → S[i]? ≠ some 91 → PatternCode S X i "expected_pattern"
  | bracket {c : Nat} {code : String} : S[i]? = some c → c = 123 ∨ c = 91 →
      bracketScan S (S.size + 1) (i + 1) [.bracket c] = .fail code → PatternCode S X i code
  | invalid {c k : Nat} : S[i]? = some c → c = 123 ∨ c = 91 →
      bracketScan S (S.size + 1) (i + 1) [.bracket c] = .close k → PatternCode S X i "js_parse_error"

theorem identifierEnd_none (h : isIdentifierStartAt S X i = false) : identifierEnd S X i = none := by
  unfold identifierEnd
  simp only [h, Bool.false_eq_true, ite_false]

theorem bracket_start {c : Nat} (hs : S[i]? = some c) (hc : c = 123 ∨ c = 91) :
    isIdentifierStartAt S X i = false := by
  unfold isIdentifierStartAt
  rw [cpAt_some hs]
  rcases hc with rfl | rfl <;> rfl

theorem PatternCode.eq {c : String} (hA : Answers S X) (hU : Unicode S X) (x : PatternCode S X i c) :
    extCode S X ts .pattern i = c := by
  cases x with
  | expected h1 h2 h3 =>
    refine extCode_pattern_expected S X ts i (identifierEnd_none ?_)
      (fun h => h2 ((cpAt_iff (by omega)).mp h)) (fun h => h3 ((cpAt_iff (by omega)).mp h))
    cases h : isIdentifierStartAt S X i with
    | false => rfl
    | true => exact absurd h1 ((start_iff hU).mp h)
  | bracket hs hc hb =>
    exact extCode_pattern_bracket S X ts i _ (identifierEnd_none (bracket_start hs hc)) (by rw [cpAt_some hs]; exact hc)
      (by rw [cpAt_some hs]; exact hb)
  | invalid hs hc hb =>
    unfold extCode
    simp only [identifierEnd_none (bracket_start hs hc), cpAt_some hs, hb]
    rcases hc with rfl | rfl <;> rfl
  | reserved h =>
    obtain ⟨⟨q, Γ₁⟩, hp⟩ := h
    obtain ⟨e, Γ₂, h1, h2⟩ := seq_some hp
    obtain ⟨w, hw, hl, he⟩ := reserved_word h1
    simp only at he
    have hlen : 1 ≤ w.length := by
      cases w with
      | nil => cases hw
      | cons _ _ => simp
    have hsz : i + w.length ≤ S.size := by
      have := litAt_get hl (w.length - 1) (by omega)
      have := (Array.getElem?_eq_some_iff.mp this).1
      omega
    have hch : ∀ k, i ≤ k → k < e → ∃ c, S[k]? = some c ∧ 97 ≤ c ∧ c ≤ 122 := by
      intro k h1 h2
      have := litAt_get hl (k - i) (by omega)
      rw [show i + (k - i) = k by omega] at this
      simp only [lower, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at hw
      exact ⟨_, this, hw.2 _ (List.getElem_mem _)⟩
    have hpart : ∀ k, i + 1 ≤ k → k < e → isIdentifierPartAt S X k = true := by
      intro k h1 h2
      obtain ⟨c, hc, h3, h4⟩ := hch k (by omega) h2
      unfold isIdentifierPartAt
      rw [cpAt_some hc]
      simp only [show c < 128 by omega, ite_true]
      simp [isAsciiLetter, h3, h4]
    have hend : isIdentifierPartAt S X e = false := by
      apply part_no hU (Γ := Γ₂)
      generalize hr : some (q, Γ₁) = r at h2
      cases h2 with
      | @not _ _ _ r' h2 =>
        cases r' with
        | none => exact h2
        | some p => simp at hr
    have hstart : isIdentifierStartAt S X i = true := by
      obtain ⟨c, hc, h3, h4⟩ := hch i (Nat.le_refl _) (by omega)
      unfold isIdentifierStartAt
      rw [cpAt_some hc]
      simp only [show c < 128 by omega, ite_true]
      simp [isAsciiLetter, h3, h4]
    have hid : identifierEnd S X i = some e := by
      unfold identifierEnd
      simp only [hstart, ite_true]
      rw [go_end e _ _ (by omega) (by omega) hpart hend]
    have hin : interp grammar S X (fuel S.size) (.ref NT.IdentifierReservedWord) i [] ≠ none :=
      interp_fuel S X hA.sound (n := 5) (Array.getElem?_eq_some_iff.mp r5).1 (by omega) [] (Nat.le_refl _)
    cases hr : interp grammar S X (fuel S.size) (.ref NT.IdentifierReservedWord) i [] with
    | none => exact absurd hr hin
    | some r =>
      have hm := interp_sound_match hr
      have := hm.det h1
      cases r with
      | none => simp [strip] at this
      | some p =>
        obtain ⟨p1, p2, p3⟩ := p
        simp only [strip, Option.map_some, Option.some.injEq, Prod.mk.injEq] at this
        obtain ⟨rfl, -⟩ := this
        exact extCode_pattern_reserved S X ts i _ p2 p3 hid hr

/-- `@Pattern` begins at an identifier that is not reserved, at `{` or at `[`
    (sec-externalpattern steps 1 to 3). -/
def PatternStart (S : Array Nat) (X : Ext) : Prop :=
  ∀ i j, X .pattern i = some j → ¬ Reserved' S X i ∧ (NoName S X i → S[i]? = some 123 ∨ S[i]? = some 91)

/-- Where a reserved word or no pattern begins, `@Pattern` does not match (sec-externalpattern). -/
theorem pattern_none (hP : PatternStart S X)
    (h : Reserved' S X i ∨ (NoName S X i ∧ S[i]? ≠ some 123 ∧ S[i]? ≠ some 91)) : X .pattern i = none := by
  cases hx : X .pattern i with
  | none => rfl
  | some j =>
    obtain ⟨h1, h2⟩ := hP i j hx
    rcases h with h | ⟨h, h3, h4⟩
    · exact absurd h h1
    · rcases h2 h with h2 | h2
      · exact absurd h2 h3
      · exact absurd h2 h4

end SvelteSyntax.Pkg09ControlFlow01
