/-
  Annex D.4 (SvelteSyntax), work package 14-element-directives-02: `{@attach` in a start tag without
  white space after it (attach.whitespace), on every source text and for every element.

  `AttachOpen` says where the tag is: the start tag of an element that begins where an item of the
  content of any open construct is read (`At`), after whole items of that start tag (`Items`) and
  white space. The attach tag fails at `__`, after `@attach`; every other item fails before it
  (`item_attach`); so the start tag ends at the `{` (`tag_open`), where no `>` is.
-/
import SvelteSyntax.Pkg14ElementDirectives02Dead

namespace SvelteSyntax.Pkg14ElementDirectives02

open SvelteCore SvelteSyntax SvelteSyntax.Generated SvelteSyntax.Errors SvelteSyntax.Full
  SvelteSyntax.RowsFail SvelteSyntax.Pkg00Front01 SvelteSyntax.Pkg09ControlFlow01

variable {S : Array Nat} {X : Ext} {D : DeclOracle} {b j j₀ n p₀ q u : Nat} {stk : Stk}
  {Γ Γ₁ : Env} {L : Level} {e : Expr}

local notation "𝒫" => StopAt S X D (u + 7) fun fs ex => SpaceFail q (u + 7) fs ex ∧ Around (u + 7) fs
local notation "𝒯" => fun (fs : Stk) (p : Nat) (ex : Expected) => p = u + 7 ∧ SpaceFail q (u + 7) fs ex ∧ Around (u + 7) fs

/-! ## The place -/

/-- The start tag that begins at `n`, just after the name of an element, is read up to the item at `q`
    (sec-start-tags): whole items, none of which is the place where the source text stops being
    matchable (`Items`), and white space. -/
def UpTo (S : Array Nat) (X : Ext) (D : DeclOracle) (Γ : Env) (n q : Nat) : Prop :=
  ∃ p₀, Items S X D q Γ n p₀ ∧ WsRun S p₀ q

/-- An item of the start tag of the element that begins at `j` begins at `q` (sec-elements-syntax).

    - `named`: an element with any name: a regular element, also a void, `script`, `style` or
      `textarea` element, a component or a special element;
    - `options`: `<svelte:options>`, whose name is not captured by its production. -/
inductive ItemOf (S : Array Nat) (X : Ext) (D : DeclOracle) (Γ : Env) (j q : Nat) : Prop
  | named {n : Nat} : S[j]? = some 60 → litAt S false [60, 33, 45, 45] j = false →
      Match grammar S X (.seq (.lit [60, 115, 118, 101, 108, 116, 101, 58, 111, 112, 116, 105, 111, 110, 115]
        false) (.not (.ref NT.ComponentTagNameChar))) j Γ none →
      Match grammar S X (.ref NT.ElementName) (j + 1) Γ (some (n, Γ)) →
      UpTo S X D ((0, slice S (j + 1) n) :: Γ) n q → ItemOf S X D Γ j q
  | options : litAt S false [60, 115, 118, 101, 108, 116, 101, 58, 111, 112, 116, 105, 111, 110, 115] j = true →
      Match grammar S X (.ref NT.ComponentTagNameChar) (j + 15) Γ none →
      Match grammar S X (.ref NT.RegularElementComponentName) (j + 1) Γ none →
      UpTo S X D Γ (j + 15) q → ItemOf S X D Γ j q

/-! ## The item -/

section item
variable (hU : Unicode S X) (hb : S[q]? = some 123) (hw : WsRun S (q + 1) u) (hl : litAt S false kAttach u = true)
  (hs7 : ¬ WsAt S (u + 7))
include hU hb hw hl hs7

/-- **No item of a start tag is `{@attach` without white space after it** (attach.whitespace,
    sec-attributes): the attach tag fails where `__` is required, and the other items before. -/
theorem item_attach (hn : n < q) (hs : Around (u + 7) ((55, n) :: stk)) :
    J S X 𝒫 𝒯 ((55, n) :: stk) (.ref 56) q Γ none true := by
  have hL : Low S X D (u + 7) 𝒫 := stopAt_low
  have hle := hw.1
  have h0 : S[u]? = some 64 := litAt_get hl 0 (by decide)
  have hd : ∀ {d : Nat}, d ≠ 123 → S[q]? ≠ some d := fun h => by rw [hb]; simpa using fun h' => h h'.symm
  have hu : ∀ {d : Nat}, d ≠ 64 → S[u]? ≠ some d := fun h => by rw [h0]; simpa using fun h' => h h'.symm
  have ws : ∀ {stk}, J S X 𝒫 𝒯 stk (.ref 0) (q + 1) Γ (some (u, Γ)) false := jws hw (hL.cls (by omega)) (by simp)
  have h110 : J S X 𝒫 𝒯 ((56, q) :: (55, n) :: stk) (.ref 110) q Γ none true := by
    have hQ : SpaceFail q (u + 7) ((1, u + 7) :: (110, q) :: (56, q) :: (55, n) :: stk) .cls := ⟨n, stk, hn, rfl, rfl⟩
    have hs' : Around (u + 7) ((1, u + 7) :: (110, q) :: (56, q) :: (55, n) :: stk) :=
      ((hs.push (f := (56, q)) (okFrame_other rfl) rfl).push (f := (110, q)) (okFrame_other rfl) rfl).push
        (f := (1, u + 7)) (okFrame_other rfl) rfl
    have h1 : J S X 𝒫 𝒯 ((110, q) :: (56, q) :: (55, n) :: stk) (.ref 1) (u + 7) Γ none true :=
      jreqNo hs7 ⟨.inr ⟨rfl, hQ, hs'⟩, declOk_of fun _ h => by cases h⟩ fun _ => ⟨rfl, hQ, hs'⟩
    exact .refN r110 ((J.seq (h₂ := true) (jlit1 hb) (.seq (h₁ := false) (h₂ := true) ws
      (.seq (h₁ := false) (h₂ := true) (jlit (cs := kAttach) hl) (.seqNo h1)))).flag (by simp))
  have h61 : J S X 𝒫 𝒯 ((56, q) :: (55, n) :: stk) (.ref 61) q Γ none false :=
    .refN r61 ((J.seq (h₂ := false) (jlit1 hb) (.seq (h₁ := false) (h₂ := false) ws
      (.seqNo (jlitHead hL (hu (by decide)) (by omega))))).flag (by simp))
  have h5 : Match grammar S X (.ref 5) u Γ none := by
    have hm : Match grammar S X rule5 u Γ none := by
      unfold rule5
      repeat (first | exact lit_norun (litAt_head (hu (by decide))) | refine .choiceNext (lit_norun (litAt_head (hu (by decide)))) ?_)
    exact Match.ref r5 hm
  have hstart : X .unicodeIDStart u = none := by
    cases hx : X .unicodeIDStart u with
    | none => rfl
    | some e =>
      obtain ⟨rfl, -⟩ := hU.one _ _ (.inl hx)
      have := (hU.start _ _ h0 (by decide)).mp hx
      cases this
  have h58 : J S X 𝒫 𝒯 ((56, q) :: (55, n) :: stk) (.ref 58) q Γ none false := by
    refine .refN r58 (.choiceR (h₁ := false) (h₂ := false) (.refN r59 ((J.seq (h₂ := false) (jlit1 hb)
      (.seq (h₁ := false) (h₂ := false) ws (.seqNo ?_))).flag (by simp)))
      (.seqNo (.notNo (lit1_run hb) (hL.not (by omega)) (by simp))))
    refine .refN r2 ((J.seq (h₁ := false) (h₂ := false) (.notOk (.seqFail h5)) (.seqNo (.refN r3 (.choiceR (h₁ := false) (h₂ := false)
      (.extNo hstart ?_ (by simp)) (.choiceR (h₁ := false) (h₂ := false) (jlitHead hL (hu (by decide)) (by omega))
        (jlitHead hL (hu (by decide)) (by omega))))))).flag (by simp))
    exact hL.low _ _ _ (by simp [parserExternal]) (declOk_of fun _ h => by cases h)
  exact .refN r56 ((J.choiceR (h₁ := false) (h₂ := true) (comment57 hL (by omega) (hd (by decide)))
    (.choiceR (h₁ := true) (h₂ := false) h110 (.choiceR (h₁ := false) (h₂ := false) h61
      (.choiceR (h₁ := false) (h₂ := false) (directive_low hL (by omega) fun _ _ h => hd h) h58)))).flag (by simp))

/-- The start tag ends at the `{`, and neither `>` nor `/>` is there (sec-start-tags). -/
theorem tag_open (hx : UpTo S X D Γ n q) (hn : n < q) (hs : Around (u + 7) stk) (hb' : AfterTag e) :
    J S X 𝒫 𝒯 stk (.seq (.ref 55) e) n Γ none true := by
  obtain ⟨p₀, hi, hws⟩ := hx
  have hL : Low S X D (u + 7) 𝒫 := stopAt_low
  have hle := hw.1
  have hG : Good S X D q (u + 7) 𝒫 := ⟨hL, by omega, fun h => by omega⟩
  have hs55 : Around (u + 7) ((55, n) :: stk) := hs.push (okFrame_other rfl) rfl
  have wsj : J S X 𝒫 𝒯 ((55, n) :: stk) (.ref 0) p₀ Γ (some (q, Γ)) false := jws hws (hL.cls (by omega)) (by simp)
  have hend : J S X 𝒫 𝒯 ((55, n) :: stk) (.star (.seq (.ref 0) (.ref 56))) p₀ Γ (some (p₀, Γ)) true :=
    .starEnd ((J.seq (h₂ := true) wsj (item_attach hU hb hw hl hs7 hn hs55)).flag (by simp))
  have hstar : ∀ {i}, Items S X D q Γ i p₀ →
      J S X 𝒫 𝒯 ((55, n) :: stk) (.star (.seq (.ref 0) (.ref 56))) i Γ (some (p₀, Γ)) true := by
    intro i hq
    clear hi hws wsj
    induction hq with
    | refl => exact hend
    | step h1 h2 _ ih => exact (J.starNext (h₁ := false) (h₂ := true) (quiet_J hG hs55 h1 h2) (ih hend)).flag (by simp)
  have h55 : J S X 𝒫 𝒯 stk (.ref 55) n Γ (some (q, Γ)) true :=
    .refS r55 ((J.seq (h₁ := true) (h₂ := false) (hstar hi) wsj).flag (by simp))
  have l1 : ∀ {c : Nat} {cs : List Nat}, c ≠ 123 → J S X 𝒫 𝒯 stk (.lit (c :: cs) false) q Γ none false := by
    intro c cs h1
    exact jlitHead hL (by rw [hb]; simpa using fun h => h1 h.symm) (by omega)
  refine (J.seq (h₁ := true) (h₂ := false) h55 ?_).flag (by simp)
  cases hb' with
  | both => exact .choiceR (h₁ := false) (h₂ := false) (l1 (by decide)) (.seqNo (l1 (by decide)))
  | gt => exact .seqNo (l1 (by decide))
  | void => exact (J.seq (h₁ := false) (h₂ := false) (.optNo (l1 (by decide))) (l1 (by decide))).flag (by simp)

end item

/-! ## The element -/

theorem star_stop {a : Expr} {i p : Nat} (h : Match grammar S X (.star a) i Γ (some (p, Γ₁))) :
    Match grammar S X a p Γ₁ none := by
  generalize he : Expr.star a = e at h
  generalize hr : some (p, Γ₁) = r at h
  induction h with
  | starDone hm _ => cases he; cases hr; exact hm
  | starStep _ _ _ ih => exact ih he hr
  | _ => cases he

/-- The name of an element does not end at `{` (sec-elements-syntax). -/
theorem name_stop {i : Nat} (h : Match grammar S X (.ref 22) i Γ (some (n, Γ₁))) : S[n]? ≠ some 123 := by
  obtain ⟨-, Γ', h⟩ := ref_some r22 h
  intro hc
  unfold rule22 at h
  cases h with
  | plus h =>
    obtain ⟨k, Γ2, -, h2⟩ := seq_some h
    have h3 := star_stop h2
    have hm : ∀ rs, inRanges 123 rs = false → Match grammar S X (.cls true rs) n Γ' (some (n + 1, Γ')) := by
      intro rs hrs
      have : Match grammar S X (.cls true rs) n Γ' _ := .cls
      rwa [show clsStep S true rs n = some (n + 1) from clsStep_in hc hrs] at this
    cases (hm _ (by decide)).det h3

theorem UpTo.lt (hA : Answers S X) (hx : UpTo S X D Γ n q) (hb : S[q]? = some 123) (hn : S[n]? ≠ some 123) : n < q := by
  obtain ⟨p₀, hi, hws⟩ := hx
  have h1 := hi.le hA
  have h2 := hws.1
  rcases Nat.lt_or_eq_of_le (Nat.le_trans h1 h2) with h | rfl
  · exact h
  · exact absurd hb hn

/-- The element does not match, and the farthest failures are at `__` (attach.whitespace). -/
theorem ItemOf.dead (hA : Answers S X) (hU : Unicode S X) (hb : S[q]? = some 123) (hw : WsRun S (q + 1) u)
    (hl : litAt S false kAttach u = true) (hs7 : ¬ WsAt S (u + 7)) (x : ItemOf S X D Γ j q) :
    NodeDead S X 𝒫 𝒯 (u + 7) Γ j ∧ NameAt S j (u + 7) := by
  have hL : Low S X D (u + 7) 𝒫 := stopAt_low
  have hle := hw.1
  cases x with
  | @named n hlt hcm ho hn hx =>
    obtain ⟨h4, h5, c, hc, h47, -⟩ := jname (P := 𝒫) (T := 𝒯) hn
    have hnq := hx.lt hA hb (name_stop hn)
    refine ⟨named_open hL hA hlt hcm ho hb (by omega) (by omega) fun hs hb' => ?_,
      hlt, ⟨c, hc, h47⟩, q, by omega, by omega, hb⟩
    exact (J.seq (h₁ := false) (h₂ := true) (h5 _ (hL.cls (by omega))).capture
      (tag_open hU hb hw hl hs7 hx hnq hs hb')).flag (by simp)
  | options hl' h8 hc hx =>
    have h123 : S[j + 15]? ≠ some 123 := by
      intro h
      have : Match grammar S X (.ref 8) (j + 15) Γ (some (j + 15 + 1, Γ)) := by
        have hm : Match grammar S X rule8 (j + 15) Γ _ := .cls
        have hs : ∀ rs, rule8 = .cls true rs → clsStep S true rs (j + 15) = some (j + 15 + 1) := by
          rintro _ ⟨⟩; exact clsStep_in h (by decide)
        rw [hs _ rfl] at hm
        exact .ref r8 hm
      cases this.det h8
    have hnq := hx.lt hA hb h123
    exact ⟨options_open hL hl' h8 hc hb (by omega) (by omega) fun hs hb' =>
        tag_open hU hb hw hl hs7 hx hnq hs hb',
      (litAt_cons.mp hl').1, ⟨115, (litAt_cons.mp (litAt_cons.mp hl').2).1, by simp⟩, q, by omega, by omega, hb⟩

/-- **attach.whitespace** (sec-attach-tag), for all source texts: where an item of the start tag of an
    element is read (`ItemOf`), of an element of any kind in the content of any open construct
    (`At`), `{`, optional white space and `@attach` that no white space follows, also when the source
    text ends there, is the syntax error `expected_whitespace`. The model of chapters 02 and 14
    (`syntax-code`) gives the code in all cases, and the other classifiers before the end of the
    source text. -/
theorem attach_whitespace {XTs : Option Ext} (hA : Answers S X) (hU : Unicode S X) (ha : At S X D q L Γ j₀ b j)
    (he : Enter S X L Γ b) (hx : ItemOf S X D Γ j q) (hb : S[q]? = some 123) (hw : WsRun S (q + 1) u)
    (hl : litAt S false kAttach u = true) (hs7 : ¬ WsAt S (u + 7)) :
    Pkg02Markup01.syntaxCode S X XTs D = some "expected_whitespace" ∧
      (u + 7 < S.size → Coded S X XTs D "expected_whitespace" (u + 7)) := by
  obtain ⟨hd, hop⟩ := hx.dead hA hU hb hw hl hs7
  have hle := hw.1
  have hL : Low S X D (u + 7) 𝒫 := stopAt_low
  have hjq : j < q := by
    cases hx with
    | named _ _ _ hn hx =>
      have := (jname (P := 𝒫) (T := 𝒯) hn).1
      have := hx.lt hA hb (name_stop hn)
      omega
    | options _ _ _ hx =>
      obtain ⟨p₀, hi, hws⟩ := hx
      have := hi.le hA; have := hws.1; omega
  obtain ⟨h1, h2, h3, h4⟩ := dead_of_at (T := 𝒯) hA ⟨hL, by omega, fun h => by omega⟩ ha
  refine space_code hA hb hw hl (h4 (by omega) ?_)
  have ht := h3 (by omega) hd.tail
  rcases h2 with rfl | h
  · exact level_of_open hL hop he ht
  · exact level_of_tail hL (h.mono (by omega)) he ht

end SvelteSyntax.Pkg14ElementDirectives02
