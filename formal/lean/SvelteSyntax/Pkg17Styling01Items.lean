/-
  Annex D.4 (SvelteSyntax), work package 17-styling-01: css.syntax.cdo-cdc, css.syntax.nested-rules,
  css.syntax.lenient-declaration and css.syntax.custom-property-empty.

  The structure of a style sheet and of a block, for every text: which tokens separate the items
  (`SepTok`), which sequences of items a style sheet and a block contain (`css_iff`, `block_iff`),
  and which texts are declarations (`decl_iff`). `run S (.ref n) i` is the result of Match of the
  nonterminal `n` of the generated grammar at `i` (`match_some`).
-/
import SvelteSyntax.Pkg17Styling01Accept

namespace SvelteSyntax.Pkg17Styling01

open SvelteSyntax SvelteCore Generated Pkg00Front01

section
variable {S : Array Nat}

/-! ## Separators -/

/-- One separator token from `i` to `j` (sec-style-sheet-syntax-top): a white space code point, a
    comment, and, at the top level only (`top`), `<!--` or `-->`. -/
inductive SepTok (S : Array Nat) (top : Bool) : Nat → Nat → Prop
  | ws {i} : WsAt S i → SepTok S top i (i + 1)
  | comment {i j} : run S (.ref 134) i = some j → SepTok S top i j
  | cdo {i} : top = true → litAt S false [60, 33, 45, 45] i = true → SepTok S top i (i + 4)
  | cdc {i} : top = true → litAt S false [45, 45, 62] i = true → SepTok S top i (i + 3)

theorem ws_step {i : Nat} (h : WsAt S i) : run S (.ref 0) i = run S (.ref 0) (i + 1) := by
  obtain ⟨j, hj, h1, h2, h3⟩ := ws_some (S := S) (i + 1)
  rw [hj]
  refine (ws_iff _ _).mpr ⟨by omega, fun k hk hk' => ?_, h3⟩
  rcases Nat.lt_or_eq_of_le hk with h' | rfl
  · exact h2 k h' hk'
  · exact h

theorem lit_first {a : Nat} {l : List Nat} {i : Nat} (h : S[i]? ≠ some a) :
    litStep S (a :: l) false i = none := by
  unfold litStep litAt
  cases hc : S[i]? with
  | none => rfl
  | some d =>
    have : d ≠ a := by rintro rfl; exact h hc
    simp [this]

theorem litAt_first {a : Nat} {l : List Nat} {i : Nat} (h : litAt S false (a :: l) i = true) : S[i]? = some a := by
  unfold litAt at h
  cases hc : S[i]? with
  | none => simp [hc] at h
  | some d => simp [hc] at h; rw [h.1]

/-- A separator token at the top level does not change where the separator ends
    (sec-style-sheet-syntax-top). -/
theorem topSep_tok {i j : Nat} (h : SepTok S true i j) : run S (.ref 131) i = run S (.ref 131) j := by
  have skip : ∀ {i j}, (∀ c, S[i]? = some c → wsB c = false) → run S op131 i = (run S (.ref 0) j) →
      run S (.ref 131) i = run S (.ref 131) j := by
    intro i j hns ho
    have : ¬ WsAt S i := by rintro h; obtain ⟨c, hc, hw⟩ := wsAt_iff.mp h; rw [hns c hc] at hw; cases hw
    rw [r131, r131, ws_self this]
    simp only [Option.bind_some]
    rw [run_star (by decide +kernel), ho]
    obtain ⟨k, hk, _⟩ := ws_some (S := S) j
    rw [hk]; rfl
  cases h with
  | ws h => rw [r131, r131, ws_step h]
  | comment h =>
    have h47 := cmt_start h
    refine skip (fun c hc => by rw [h47] at hc; cases hc; decide) ?_
    rw [op131_eq, h]; rfl
  | cdo _ h =>
    have h60 := litAt_first h
    refine skip (fun c hc => by rw [h60] at hc; cases hc; decide) ?_
    rw [op131_eq, cmt_none (by simp [h60])]
    simp [litStep, h]
  | cdc _ h =>
    have h45 := litAt_first h
    refine skip (fun c hc => by rw [h45] at hc; cases hc; decide) ?_
    rw [op131_eq, cmt_none (by simp [h45]), lit_first (by simp [h45])]
    simp [litStep, h]

/-- Without a separator token, the top-level separator is empty (sec-style-sheet-syntax-top). -/
theorem topSep_stop {i : Nat} (h : ∀ j, ¬ SepTok S true i j) : run S (.ref 131) i = some i := by
  have hw : ¬ WsAt S i := fun hw => h _ (.ws hw)
  have hc : run S (.ref 134) i = none := by
    cases hc : run S (.ref 134) i with
    | none => rfl
    | some j => exact absurd (.comment hc) (h j)
  have h1 : litStep S [60, 33, 45, 45] false i = none := by
    unfold litStep; split
    · rename_i h'; exact absurd (.cdo rfl h') (h _)
    · rfl
  have h2 : litStep S [45, 45, 62] false i = none := by
    unfold litStep; split
    · rename_i h'; exact absurd (.cdc rfl h') (h _)
    · rfl
  rw [r131, ws_self hw]
  simp only [Option.bind_some]
  rw [run_star (by decide +kernel), op131_eq, hc, h1, h2]; rfl

/-- A separator token does not change where the separator of a block ends
    (sec-style-sheet-syntax-top). -/
theorem sep_tok {i j : Nat} (h : SepTok S false i j) : run S (.ref 133) i = run S (.ref 133) j := by
  cases h with
  | ws h => rw [r133, r133, ws_step h]
  | comment h =>
    have h47 := cmt_start h
    rw [r133, r133, ws_self (not_ws h47 (by decide))]
    simp only [Option.bind_some]
    rw [run_star (by decide +kernel), op133_eq, h]
    simp only [Option.bind_some]
    obtain ⟨k, hk, _⟩ := ws_some (S := S) j
    rw [hk]; rfl
  | cdo h => cases h
  | cdc h => cases h

/-- Without a separator token, the separator of a block is empty (sec-style-sheet-syntax-top). -/
theorem sep_stop {i : Nat} (h : ∀ j, ¬ SepTok S false i j) : run S (.ref 133) i = some i := by
  have hw : ¬ WsAt S i := fun hw => h _ (.ws hw)
  have hc : run S (.ref 134) i = none := by
    cases hc : run S (.ref 134) i with
    | none => rfl
    | some j => exact absurd (.comment hc) (h j)
  rw [r133, ws_self hw]
  simp only [Option.bind_some]
  rw [run_star (by decide +kernel), op133_eq, hc]; rfl

theorem SepTok.lt {top : Bool} {i j : Nat} (h : SepTok S top i j) : i < j := by
  cases h with
  | ws => omega
  | comment h => exact run_lt (a := .ref 134) (by decide +kernel) h
  | cdo => omega
  | cdc => omega

theorem SepTok.bound {top : Bool} {i j : Nat} (h : SepTok S top i j) : i < S.size := by
  cases h with
  | ws h => obtain ⟨c, hc, _⟩ := wsAt_iff.mp h; exact lt_of_getElem? hc
  | comment h => exact lt_of_getElem? (cmt_start h)
  | cdo _ h => exact lt_of_getElem? (litAt_first h)
  | cdc _ h => exact lt_of_getElem? (litAt_first h)

/-- `Seps top i j`: separator tokens, one after the other, from `i` to `j`
    (sec-style-sheet-syntax-top). -/
inductive Seps (S : Array Nat) (top : Bool) : Nat → Nat → Prop
  | refl {i} : Seps S top i i
  | step {i j k} : SepTok S top i j → Seps S top j k → Seps S top i k

theorem sep_ends (top : Bool) (n : Nat) (hn : n = if top then 131 else 133) (i j : Nat) :
    run S (.ref n) i = some j ↔ Seps S top i j ∧ ∀ k, ¬ SepTok S top j k := by
  have tok : ∀ {i j}, SepTok S top i j → run S (.ref n) i = run S (.ref n) j := by
    subst hn; cases top
    · exact sep_tok
    · exact topSep_tok
  have stop : ∀ {i}, (∀ j, ¬ SepTok S top i j) → run S (.ref n) i = some i := by
    subst hn; cases top
    · exact sep_stop
    · exact topSep_stop
  constructor
  · intro h
    induction hm : S.size - i using Nat.strongRecOn generalizing i with
    | _ m ih =>
      by_cases hs : ∃ k, SepTok S top i k
      · obtain ⟨k, hk⟩ := hs
        have := ih (S.size - k) (by have := hk.lt; have := hk.bound; omega) k (tok hk ▸ h) rfl
        exact ⟨.step hk this.1, this.2⟩
      · have hs : ∀ k, ¬ SepTok S top i k := fun k hk => hs ⟨k, hk⟩
        rw [stop hs] at h; cases h
        exact ⟨.refl, hs⟩
  · rintro ⟨h1, h2⟩
    induction h1 with
    | refl => exact stop h2
    | step h _ ih => rw [tok h]; exact ih h2

/-- **At the top level, `<!--` and `-->` are separators** (css.syntax.cdo-cdc): for every text, the
    separator between two top-level rules is the longest sequence of white space, comments, `<!--`
    and `-->`. -/
theorem topSeparator_iff (i j : Nat) :
    run S (.ref NT.CssTopSeparator) i = some j ↔ Seps S true i j ∧ ∀ k, ¬ SepTok S true j k :=
  sep_ends true 131 rfl i j

/-- **Inside a block, `<!--` and `-->` are not separators** (css.syntax.cdo-cdc): for every text, the
    separator between two items of a block is the longest sequence of white space and comments; it
    ends before any `<!--` or `-->` (`separator_before_cdo`). -/
theorem separator_iff (i j : Nat) :
    run S (.ref NT.CssSeparator) i = some j ↔ Seps S false i j ∧ ∀ k, ¬ SepTok S false j k :=
  sep_ends false 133 rfl i j

/-- The separator of a block does not read any code point of `<!--` or `-->` (css.syntax.cdo-cdc). -/
theorem separator_before_cdo {i : Nat}
    (h : litAt S false [60, 33, 45, 45] i = true ∨ litAt S false [45, 45, 62] i = true) :
    run S (.ref NT.CssSeparator) i = some i := by
  refine sep_stop fun j hj => ?_
  have hc : S[i]? = some 60 ∨ S[i]? = some 45 := h.imp litAt_first litAt_first
  cases hj with
  | ws h =>
    rcases hc with hc | hc
    · exact not_ws hc (by decide) h
    · exact not_ws hc (by decide) h
  | comment h => have := cmt_start h; rcases hc with hc | hc <;> simp [this] at hc
  | cdo h => cases h
  | cdc h => cases h

/-! ## The top level of a style sheet -/

/-- `SheetFrom S i l j`: the text from `i` to `j` consists of separator tokens and of the top-level
    items whose ranges are `l`, in this order (sec-style-sheet-syntax-top). -/
inductive SheetFrom (S : Array Nat) : Nat → List (Nat × Nat) → Nat → Prop
  | nil {i} : SheetFrom S i [] i
  | sep {i j l k} : SepTok S true i j → SheetFrom S j l k → SheetFrom S i l k
  | item {i j l k} : (∀ j, ¬ SepTok S true i j) → run S (.ref 132) i = some j → SheetFrom S j l k →
      SheetFrom S i ((i, j) :: l) k

theorem css_tok {i j : Nat} (h : SepTok S true i j) : run S (.ref 130) i = run S (.ref 130) j := by
  rw [r130, r130, topSep_tok h]

theorem topSep_some (i : Nat) : ∃ j, run S (.ref 131) i = some j := by
  rw [r131]
  obtain ⟨j, hj, _⟩ := ws_some (S := S) i
  rw [hj]
  exact star_some (by decide +kernel) j

theorem css_item {i j : Nat} (hs : ∀ j, ¬ SepTok S true i j) (h : run S (.ref 132) i = some j) :
    run S (.ref 130) i = run S (.ref 130) j := by
  rw [r130, r130, topSep_stop hs]
  simp only [Option.bind_some]
  rw [run_star (by decide +kernel), op130_eq, h]
  simp only [Option.bind_some]
  obtain ⟨k, hk⟩ := topSep_some (S := S) j
  rw [hk]; rfl

theorem css_stop {i : Nat} (hs : ∀ j, ¬ SepTok S true i j) (h : run S (.ref 132) i = none) :
    run S (.ref 130) i = some i := by
  rw [r130, topSep_stop hs]
  simp only [Option.bind_some]
  rw [run_star (by decide +kernel), op130_eq, h]; rfl

/-- What moves forward begins inside the text (sec-match). -/
theorem run_in {a : Expr} (h : okE (.star a) = true) {i j : Nat} (hr : run S a i = some j) :
    i < j ∧ i < S.size := by
  have h1 := run_lt h hr
  refine ⟨h1, ?_⟩
  have ha := okE_star h
  rcases Nat.lt_trichotomy i S.size with h2 | h2 | h2
  · exact h2
  · have := run_bound ha (Nat.le_of_eq h2) hr; omega
  · exfalso
    have hc : closed a = true := by simp only [okE, Bool.and_eq_true] at ha; exact ha.1.1
    have hm := of_run (S := S) ha S.size
    have hb := (beyond hm hc rfl (i := i) (by omega)).2
    have := run_of ha (r := (run S a S.size).map fun _ => i) (by
      simpa [Option.map_map, Function.comp_def] using hb)
    rw [hr] at this
    cases h3 : run S a S.size with
    | none => rw [h3] at this; cases this
    | some k => rw [h3] at this; simp only [Option.map_some, Option.some.injEq] at this; omega

theorem item_bound {i j : Nat} (h : run S (.ref 132) i = some j) : i < j ∧ i < S.size :=
  run_in (a := .ref 132) (by decide +kernel) h

/-- **What a style sheet is** (css.syntax.cdo-cdc, sec-style-sheet-syntax-top): for every text,
    `Css` matches from `i` to `j` exactly when that range consists of top-level items separated, in
    any way, by white space, comments, `<!--` and `-->`, and neither an item nor a separator
    follows. -/
theorem css_iff (i j : Nat) : run S (.ref NT.Css) i = some j ↔
    (∃ l, SheetFrom S i l j) ∧ (∀ k, ¬ SepTok S true j k) ∧ run S (.ref 132) j = none := by
  constructor
  · intro h
    induction hm : S.size - i using Nat.strongRecOn generalizing i with
    | _ m ih =>
      by_cases hs : ∃ k, SepTok S true i k
      · obtain ⟨k, hk⟩ := hs
        obtain ⟨⟨l, hl⟩, h2⟩ := ih (S.size - k) (by have := hk.lt; have := hk.bound; omega) k (css_tok hk ▸ h) rfl
        exact ⟨⟨l, .sep hk hl⟩, h2⟩
      · have hs : ∀ k, ¬ SepTok S true i k := fun k hk => hs ⟨k, hk⟩
        cases hi : run S (.ref 132) i with
        | none =>
          rw [show NT.Css = 130 from rfl, css_stop hs hi] at h; cases h
          exact ⟨⟨[], .nil⟩, hs, hi⟩
        | some k =>
          have hb := item_bound hi
          obtain ⟨⟨l, hl⟩, h2⟩ := ih (S.size - k) (by omega) k (css_item hs hi ▸ h) rfl
          exact ⟨⟨_, .item hs hi hl⟩, h2⟩
  · rintro ⟨⟨l, hl⟩, h2, h3⟩
    induction hl with
    | nil => exact css_stop h2 h3
    | sep h _ ih => rw [show NT.Css = 130 from rfl, css_tok h]; exact ih h2 h3
    | item hs h _ ih => rw [show NT.Css = 130 from rfl, css_item hs h]; exact ih h2 h3

/-! ## Blocks -/

/-- The three kinds of items of a block (sec-style-sheet-syntax-rules). -/
inductive ItemKind where
  | declaration
  | rule
  | atRule
deriving DecidableEq, Repr

/-- `ItemAt S i k j`: an item of kind `k` of a block is read from `i` to `j`
    (sec-style-sheet-syntax-rules): an at-rule; a rule, if the value from its start ends at `{`; a
    declaration, if the value from its start ends at `;` or `}`. Neither a rule nor a declaration
    begins with `@`. -/
inductive ItemAt (S : Array Nat) (i : Nat) : ItemKind → Nat → Prop
  | atRule {j} : run S (.ref NT.CssAtRule) i = some j → ItemAt S i .atRule j
  | rule {v j} : run S (.ref NT.CssValue) i = some v → S[v]? = some 123 →
      run S (.ref NT.CssRule) i = some j → ItemAt S i .rule j
  | declaration {v j} : S[i]? ≠ some 64 → run S (.ref NT.CssValue) i = some v → S[v]? ≠ some 123 →
      run S (.ref NT.CssDeclaration) i = some j → ItemAt S i .declaration j

theorem atRule_at {i j : Nat} (h : run S (.ref 135) i = some j) : S[i]? = some 64 := by
  rw [r135] at h
  obtain ⟨p, hp, _⟩ := Option.bind_eq_some_iff.mp h
  exact (ch_some.mp hp).1

/-- `CssBlockItem` reads one item of one of the three kinds (sec-style-sheet-syntax-rules). -/
theorem blockItem_iff (i j : Nat) : run S (.ref 138) i = some j ↔ ∃ k, ItemAt S i k j := by
  rw [r138]
  constructor
  · intro h
    rcases Option.or_eq_some_iff.mp h with h | ⟨_, h⟩
    · exact ⟨_, .atRule h⟩
    · obtain ⟨p, hp, h⟩ := Option.bind_eq_some_iff.mp h
      split at hp
      case isFalse => cases hp
      rename_i h64
      cases hp
      obtain ⟨p, hp, h⟩ := Option.bind_eq_some_iff.mp h
      obtain ⟨v, hv, rfl⟩ := Option.map_eq_some_iff.mp hp
      rcases Option.or_eq_some_iff.mp h with h | ⟨_, h⟩
      · obtain ⟨p, hp, h⟩ := Option.bind_eq_some_iff.mp h
        obtain ⟨q, hq, rfl⟩ := Option.map_eq_some_iff.mp hp
        rw [hv] at hq
        exact ⟨_, .rule hv (ch_some.mp hq).1 h⟩
      · obtain ⟨p, hp, h⟩ := Option.bind_eq_some_iff.mp h
        split at hp
        case isFalse => cases hp
        rename_i h2
        cases hp
        rw [hv] at h2
        exact ⟨_, .declaration (ch_none.mp h64) hv (ch_none.mp h2) h⟩
  · rintro ⟨k, h⟩
    cases h with
    | atRule h => rw [show (135 : Nat) = NT.CssAtRule from rfl, h]; rfl
    | rule hv h1 h =>
      rename_i v
      have h64 : S[i]? ≠ some 64 := fun h' => by rw [rule_at h'] at h; cases h
      have h135 : run S (.ref 135) i = none := by
        cases h' : run S (.ref 135) i with
        | none => rfl
        | some k => exact absurd (atRule_at h') h64
      rw [show NT.CssValue = 142 from rfl] at hv
      rw [show NT.CssRule = 136 from rfl] at h
      simp [h135, ch_none.mpr h64, hv, ch_eq h1, h]
    | declaration h64 hv h1 h =>
      have h135 : run S (.ref 135) i = none := by
        cases h' : run S (.ref 135) i with
        | none => rfl
        | some k => exact absurd (atRule_at h') h64
      rw [show NT.CssValue = 142 from rfl] at hv
      rw [show NT.CssDeclaration = 139 from rfl] at h
      simp [h135, ch_none.mpr h64, hv, ch_none.mpr h1, h]

/-- An item of a block has one kind and one end (sec-style-sheet-syntax-rules). -/
theorem ItemAt.det {i j j' : Nat} {k k' : ItemKind} (h : ItemAt S i k j) (h' : ItemAt S i k' j') :
    k = k' ∧ j = j' := by
  have hj : j = j' := by
    have h1 := (blockItem_iff i j).mpr ⟨k, h⟩
    rw [(blockItem_iff i j').mpr ⟨k', h'⟩] at h1; cases h1; rfl
  refine ⟨?_, hj⟩
  have r64 : ∀ {j}, run S (.ref NT.CssRule) i = some j → S[i]? ≠ some 64 := fun h h' => by
    rw [show NT.CssRule = 136 from rfl, rule_at h'] at h; cases h
  cases h <;> cases h'
  · rfl
  · rename_i h1 _ _ _ h2; exact absurd (atRule_at h1) (r64 h2)
  · rename_i h1 _ h2 _ _ _; exact absurd (atRule_at h1) h2
  · rename_i h1 h2; exact absurd (atRule_at h2) (r64 h1)
  · rfl
  · rename_i _ h1 h2 _ _ _ h3 h4 _; rw [h1] at h3; cases h3; exact absurd h2 h4
  · rename_i _ h2 _ _ _ h1; exact absurd (atRule_at h1) h2
  · rename_i _ _ h1 h4 _ _ h3 h2 _; rw [h1] at h3; cases h3; exact absurd h2 h4
  · rfl

/-- `BlockFrom S i l j`: the text from `i` to `j` consists of white space, comments and the items
    `l` of a block, given by their kinds and ranges, in this order (sec-style-sheet-syntax-rules).
    An item begins where no separator token does, and not at the `}` of the block or at a `/*`
    that no `*/` follows. -/
inductive BlockFrom (S : Array Nat) : Nat → List (ItemKind × Nat × Nat) → Nat → Prop
  | nil {i} : BlockFrom S i [] i
  | sep {i j l k} : SepTok S false i j → BlockFrom S j l k → BlockFrom S i l k
  | item {i k j l m} : ¬ WsAt S i → S[i]? ≠ some 125 → litStep S [47, 42] false i = none →
      ItemAt S i k j → BlockFrom S j l m → BlockFrom S i ((k, i, j) :: l) m

/-- The items of a block after its `{` (sec-style-sheet-syntax-rules). -/
def blockBody : Expr := .seq (.ref 133) (.star op137)

theorem body_eq (i : Nat) : run S blockBody i = (run S (.ref 133) i).bind fun i => run S (.star op137) i :=
  run_seq (by decide +kernel) i

theorem sep_some (i : Nat) : ∃ j, run S (.ref 133) i = some j := by
  rw [r133]
  obtain ⟨j, hj, _⟩ := ws_some (S := S) i
  rw [hj]
  exact star_some (by decide +kernel) j

theorem no_tok {i : Nat} (hw : ¬ WsAt S i) (hc : litStep S [47, 42] false i = none) :
    ∀ j, ¬ SepTok S false i j := by
  intro j h
  cases h with
  | ws h => exact hw h
  | comment h => rw [r134, hc] at h; cases h
  | cdo h => cases h
  | cdc h => cases h

theorem body_item {i j : Nat} {k : ItemKind} (hw : ¬ WsAt S i) (h125 : S[i]? ≠ some 125)
    (hc : litStep S [47, 42] false i = none) (h : ItemAt S i k j) :
    run S blockBody i = run S blockBody j := by
  have h' := (blockItem_iff i j).mpr ⟨k, h⟩
  rw [body_eq, body_eq, sep_stop (no_tok hw hc)]
  simp only [Option.bind_some]
  rw [run_star (by decide +kernel), op137_eq]
  simp only [ch_none.mpr h125, hc, h', Option.bind_some, ite_true]
  obtain ⟨k, hk⟩ := sep_some (S := S) j
  rw [hk]; rfl

/-- **A block may contain declarations, nested rules and at-rules** (css.syntax.nested-rules): for
    every text, `CssBlock` matches from `i` to `j` exactly when the range is `{`, any sequence of
    white space, comments, declarations, rules and at-rules in any order, and `}`. -/
theorem block_iff (i j : Nat) : run S (.ref NT.CssBlock) i = some j ↔
    S[i]? = some 123 ∧ ∃ l e, BlockFrom S (i + 1) l e ∧ S[e]? = some 125 ∧ j = e + 1 := by
  have hb : run S (.ref NT.CssBlock) i = (ch S 123 i).bind fun i => (run S blockBody i).bind fun i => ch S 125 i := by
    rw [show NT.CssBlock = 137 from rfl, r137]; simp only [body_eq, Option.bind_assoc]
  have stop : ∀ {e}, S[e]? = some 125 → run S blockBody e = some e := by
    intro e he
    rw [body_eq, sep_stop (no_tok (not_ws he (by decide)) (lit_first (by simp [he])))]
    simp only [Option.bind_some]
    rw [run_star (by decide +kernel), op137_eq, ch_eq he]; rfl
  have main : ∀ {i e}, S[e]? = some 125 → (run S blockBody i = some e ↔ ∃ l, BlockFrom S i l e) := by
    intro i e he
    constructor
    · intro h
      induction hm : S.size - i using Nat.strongRecOn generalizing i with
      | _ m ih =>
        by_cases hs : ∃ k, SepTok S false i k
        · obtain ⟨k, hk⟩ := hs
          have h' : run S blockBody k = some e := by rw [body_eq, ← sep_tok hk, ← body_eq]; exact h
          obtain ⟨l, hl⟩ := ih (S.size - k) (by have := hk.lt; have := hk.bound; omega) h' rfl
          exact ⟨l, .sep hk hl⟩
        · have hs : ∀ k, ¬ SepTok S false i k := fun k hk => hs ⟨k, hk⟩
          have hw : ¬ WsAt S i := fun h => hs _ (.ws h)
          have h0 := h
          rw [body_eq, sep_stop hs] at h
          simp only [Option.bind_some] at h
          rw [run_star (by decide +kernel)] at h
          cases h1 : run S op137 i with
          | none => rw [h1] at h; cases h; exact ⟨[], .nil⟩
          | some k =>
            rw [op137_eq] at h1
            obtain ⟨p, hp, h1⟩ := Option.bind_eq_some_iff.mp h1
            split at hp
            case isFalse => cases hp
            rename_i h125; cases hp
            obtain ⟨p, hp, h1⟩ := Option.bind_eq_some_iff.mp h1
            split at hp
            case isFalse => cases hp
            rename_i hc; cases hp
            obtain ⟨p, hp, h1⟩ := Option.bind_eq_some_iff.mp h1
            obtain ⟨kd, hk⟩ := (blockItem_iff _ _).mp hp
            have hb := run_in (a := .ref 138) (by decide +kernel) hp
            rw [body_item hw (ch_none.mp h125) hc hk] at h0
            obtain ⟨l, hl⟩ := ih (S.size - p) (by omega) h0 rfl
            exact ⟨_, .item hw (ch_none.mp h125) hc hk hl⟩
    · rintro ⟨l, hl⟩
      induction hl with
      | nil => exact stop he
      | sep h _ ih => rw [body_eq, sep_tok h, ← body_eq]; exact ih he
      | item hw h1 hc h _ ih => rw [body_item hw h1 hc h]; exact ih he
  rw [hb]
  constructor
  · intro h
    obtain ⟨p, hp, h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨h1, rfl⟩ := ch_some.mp hp
    obtain ⟨e, he, h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨h2, rfl⟩ := ch_some.mp h
    obtain ⟨l, hl⟩ := (main h2).mp he
    exact ⟨h1, l, e, hl, h2, rfl⟩
  · rintro ⟨h1, l, e, hl, h2, rfl⟩
    rw [ch_eq h1]
    simp only [Option.bind_some]
    rw [(main h2).mpr ⟨l, hl⟩]
    exact ch_eq h2

/-- **Every item of a block after the first is reached whatever its kind and the kinds before it**
    (css.syntax.nested-rules): sequences of items can be joined in any order. -/
theorem BlockFrom.append {i j k : Nat} {l l' : List (ItemKind × Nat × Nat)} (h : BlockFrom S i l j)
    (h' : BlockFrom S j l' k) : BlockFrom S i (l ++ l') k := by
  induction h with
  | nil => exact h'
  | sep h _ ih => exact .sep h (ih h')
  | item h1 h2 h3 h4 _ ih => exact .item h1 h2 h3 h4 (ih h')

/-- At `<!--` or `-->` inside a block, an item of the block has to begin (css.syntax.cdo-cdc): the
    tokens are not skipped, so the block is matched only if a declaration or a nested rule can be
    read from the first code point of the token. -/
theorem block_cdo {i e : Nat} {l : List (ItemKind × Nat × Nat)}
    (h : litAt S false [60, 33, 45, 45] i = true ∨ litAt S false [45, 45, 62] i = true)
    (hb : BlockFrom S i l e) (he : S[e]? = some 125) :
    ∃ k j l', k ≠ .atRule ∧ l = (k, i, j) :: l' ∧ ItemAt S i k j ∧ BlockFrom S j l' e := by
  have hc : S[i]? = some 60 ∨ S[i]? = some 45 := h.imp litAt_first litAt_first
  cases hb with
  | nil => rw [he] at hc; simp at hc
  | sep ht _ =>
    have h1 := separator_before_cdo h
    rw [show NT.CssSeparator = 133 from rfl, sep_tok ht] at h1
    have := run_le (by decide +kernel) h1
    have := ht.lt; omega
  | item _ _ _ h4 h5 =>
    refine ⟨_, _, _, ?_, rfl, h4, h5⟩
    rintro rfl
    cases h4 with
    | atRule h => have := atRule_at h; rcases hc with hc | hc <;> simp [this] at hc

/-! ## Declarations -/

/-- The property of a declaration goes from `i` to `p`: it ends at the first white space or `:`, or
    at the end of the text (`CssDeclarationProperty`, sec-style-sheet-syntax-rules). -/
def PropRun (S : Array Nat) (i p : Nat) : Prop :=
  i ≤ p ∧ (∀ k, i ≤ k → k < p → k < S.size ∧ ¬ WsAt S k ∧ S[k]? ≠ some 58) ∧
    (WsAt S p ∨ S[p]? = some 58 ∨ S.size ≤ p)

theorem prop_step {i : Nat} (h : i < S.size) (hw : ¬ WsAt S i) (hc : S[i]? ≠ some 58) :
    run S op140 i = some (i + 1) := by
  rw [op140_eq]
  simp [ws1_none.mpr hw, ch_none.mpr hc, anyStep, h]

theorem prop_stop {i : Nat} (h : WsAt S i ∨ S[i]? = some 58 ∨ S.size ≤ i) : run S op140 i = none := by
  rw [op140_eq]
  rcases h with h | h | h
  · have : run S (.ref 1) i ≠ none := fun h' => ws1_none.mp h' h
    simp [this]
  · split <;> simp [ch_eq h]
  · split <;> simp [any_end (Array.getElem?_eq_none h)]

/-- **The property of a declaration** (sec-style-sheet-syntax-rules) is the text up to the first
    white space or `:`. -/
theorem property_iff (i p : Nat) : run S (.ref NT.CssDeclarationProperty) i = some p ↔ PropRun S i p := by
  have back : ∀ n i p, p - i = n → PropRun S i p → run S (.ref 140) i = some p := by
    intro n
    induction n with
    | zero =>
      rintro i p hn ⟨h1, h2, h3⟩
      obtain rfl : i = p := by omega
      rw [r140, run_star (by decide +kernel), prop_stop h3]
    | succ n ih =>
      rintro i p hn ⟨h1, h2, h3⟩
      obtain ⟨a, b, c⟩ := h2 i (Nat.le_refl _) (by omega)
      rw [r140, run_star (by decide +kernel), prop_step a b c]
      have := ih (i + 1) p (by omega) ⟨by omega, fun k hk hk' => h2 k (by omega) hk', h3⟩
      rw [r140] at this; exact this
  refine ⟨fun h => ?_, back _ _ _ rfl⟩
  -- the property ends somewhere, and only there
  have ex : ∀ n i, S.size - i = n → ∃ p, PropRun S i p := by
    intro n
    induction n with
    | zero => intro i hn; exact ⟨i, Nat.le_refl _, fun k h1 h2 => by omega, .inr (.inr (by omega))⟩
    | succ n ih =>
      intro i hn
      by_cases hw : WsAt S i ∨ S[i]? = some 58
      · exact ⟨i, Nat.le_refl _, fun k h1 h2 => by omega, hw.elim .inl fun h => .inr (.inl h)⟩
      · obtain ⟨p, h1, h2, h3⟩ := ih (i + 1) (by omega)
        refine ⟨p, by omega, fun k hk hk' => ?_, h3⟩
        rcases Nat.lt_or_eq_of_le hk with h | rfl
        · exact h2 k h hk'
        · exact ⟨by omega, fun h => hw (.inl h), fun h => hw (.inr h)⟩
  obtain ⟨q, hq⟩ := ex _ i rfl
  have := back _ _ _ rfl hq
  rw [show NT.CssDeclarationProperty = 140 from rfl, this] at h; cases h; exact hq

/-- The end of a declaration whose value ends at `v` (`CssDeclarationEnd`,
    sec-style-sheet-syntax-rules): after a `;`, or before a `}`. -/
def DeclEnd (S : Array Nat) (v j : Nat) : Prop := (S[v]? = some 59 ∧ j = v + 1) ∨ (S[v]? = some 125 ∧ j = v)

theorem declEnd_iff (v j : Nat) : run S (.ref 141) v = some j ↔ DeclEnd S v j := by
  rw [r141, Option.or_eq_some_iff, ch_some, ch_none]
  simp only [Option.map_eq_some_iff, ch_some, DeclEnd]
  constructor
  · rintro (h | ⟨_, _, ⟨h, rfl⟩, rfl⟩)
    · exact .inl h
    · exact .inr ⟨h, rfl⟩
  · rintro (h | ⟨h, rfl⟩)
    · exact .inl h
    · exact .inr ⟨by simp [h], _, ⟨h, rfl⟩, rfl⟩

/-- The value of a declaration begins at `c`: after the `:` at `w` if there is one, and at `w`
    otherwise (`":"?`, sec-style-sheet-syntax-rules). -/
def OptColon (S : Array Nat) (w c : Nat) : Prop := (S[w]? = some 58 ∧ c = w + 1) ∨ (S[w]? ≠ some 58 ∧ c = w)

/-- **What a declaration is** (css.syntax.lenient-declaration, css.syntax.custom-property-empty,
    sec-style-sheet-syntax-rules), for every text: a property, white space, an optional `:`, and a
    value (`CssValue`) that ends at `;` or `}`. Unless the property begins with `--`, the value has
    something else than white space and comments. The `:` is never required. -/
theorem decl_iff (i j : Nat) : run S (.ref NT.CssDeclaration) i = some j ↔
    ∃ p w c v, PropRun S i p ∧ WsRun S p w ∧ OptColon S w c ∧ run S (.ref NT.CssValue) c = some v ∧
      DeclEnd S v j ∧
      ((S[i]? = some 45 ∧ S[i + 1]? = some 45) ∨ ∃ q, run S (.ref NT.CssSeparator) c = some q ∧ q < v) := by
  have colon : ∀ w c, (ch S 58 w).or (some w) = some c ↔ OptColon S w c := by
    intro w c
    rw [Option.or_eq_some_iff, ch_some, ch_none]
    simp only [Option.some.injEq, OptColon]
    constructor <;> rintro (h | ⟨h, h'⟩) <;> simp_all
  have hprop : ∀ i p, run S (.ref 140) i = some p ↔ PropRun S i p := property_iff
  simp only [show NT.CssDeclaration = 139 from rfl, show NT.CssValue = 142 from rfl, show NT.CssSeparator = 133 from rfl]
  rw [r139]
  constructor
  · intro h
    rcases Option.or_eq_some_iff.mp h with h | ⟨_, h⟩
    · obtain ⟨p0, h0, h⟩ := Option.bind_eq_some_iff.mp h
      obtain ⟨a, b, rfl⟩ := lit2_some.mp h0
      obtain ⟨p, h1, h⟩ := Option.bind_eq_some_iff.mp h
      obtain ⟨w, h2, h⟩ := Option.bind_eq_some_iff.mp h
      obtain ⟨c, h3, h⟩ := Option.bind_eq_some_iff.mp h
      obtain ⟨v, h4, h⟩ := Option.bind_eq_some_iff.mp h
      have h1' : run S (.ref 140) i = some p := by rw [prop_skip a, prop_skip b]; exact h1
      exact ⟨p, w, c, v, (hprop _ _).mp h1', (ws_iff _ _).mp h2, (colon _ _).mp h3, h4, (declEnd_iff _ _).mp h, .inl ⟨a, b⟩⟩
    · obtain ⟨p, h1, h⟩ := Option.bind_eq_some_iff.mp h
      obtain ⟨w, h2, h⟩ := Option.bind_eq_some_iff.mp h
      obtain ⟨c, h3, h⟩ := Option.bind_eq_some_iff.mp h
      obtain ⟨q, h4, h⟩ := Option.bind_eq_some_iff.mp h
      obtain ⟨t, h5, h⟩ := Option.bind_eq_some_iff.mp h
      obtain ⟨v, h6, h⟩ := Option.bind_eq_some_iff.mp h
      have hv : run S (.ref 142) c = some v := by rw [v_steps (sep_items h4), v_step h5]; exact h6
      have h7 : q < t := run_lt (a := .ref 143) (by decide +kernel) h5
      have h8 := run_le (by decide +kernel) h6
      exact ⟨p, w, c, v, (hprop _ _).mp h1, (ws_iff _ _).mp h2, (colon _ _).mp h3, hv, (declEnd_iff _ _).mp h,
        .inr ⟨q, h4, by omega⟩⟩
  · rintro ⟨p, w, c, v, h1, h2, h3, h4, h5, h6⟩
    have h1 := (hprop _ _).mpr h1
    have h2 := (ws_iff _ _).mpr h2
    have h3 := (colon _ _).mpr h3
    have h5 := (declEnd_iff _ _).mpr h5
    have cust : ∀ (_ : S[i]? = some 45) (_ : S[i + 1]? = some 45),
        ((litStep S [45, 45] false i).bind fun i => (run S (.ref 140) i).bind fun i => (run S (.ref 0) i).bind fun i => ((ch S 58 i).or (some i)).bind fun i => (run S (.ref 142) i).bind fun i => run S (.ref 141) i) = some j := by
      intro a b
      have h1' : run S (.ref 140) (i + 2) = some p := by rw [← prop_skip b, ← prop_skip a]; exact h1
      rw [lit2_some.mpr ⟨a, b, rfl⟩]
      simp only [Option.bind_some, h1', h2, h3, h4, h5]
    by_cases hc : S[i]? = some 45 ∧ S[i + 1]? = some 45
    · rw [cust hc.1 hc.2]; rfl
    · have h0 : litStep S [45, 45] false i = none := by
        cases h0 : litStep S [45, 45] false i with
        | none => rfl
        | some p0 => have := lit2_some.mp h0; exact absurd ⟨this.1, this.2.1⟩ hc
      obtain ⟨q, h7, h8⟩ := h6.resolve_left hc
      have h9 : ∃ t, run S (.ref 143) q = some t := by
        cases h9 : run S (.ref 143) q with
        | some t => exact ⟨t, rfl⟩
        | none =>
          exfalso
          rw [v_steps (sep_items h7), v_stop h9] at h4
          obtain ⟨_, _, rfl⟩ := Option.map_eq_some_iff.mp h4
          omega
      obtain ⟨t, h9⟩ := h9
      have h10 : run S (.ref 142) t = some v := by rw [← v_step h9, ← v_steps (sep_items h7)]; exact h4
      rw [h0]
      simp only [Option.bind_none, Option.none_or, h1, Option.bind_some, h2, h3, h7, h9, h10, h5]

/-! ## Declarations as items of a block -/

/-- A code point that an identifier may contain without an escape
    (sec-style-sheet-syntax-identifiers). -/
def identB (c : Nat) : Bool :=
  inRanges c [(45, 45), (48, 57), (65, 90), (95, 95), (97, 122), (160, 1114111)]

/-- The text from `i` to `p` is made of code points of identifiers, and `p` is not at one: an
    ordinary property name (sec-style-sheet-syntax-identifiers). White space above U+00A0 is not
    part of the name. -/
def NameRun (S : Array Nat) (i p : Nat) : Prop :=
  i ≤ p ∧ (∀ k, i ≤ k → k < p → (∃ c, S[k]? = some c ∧ identB c = true) ∧ ¬ WsAt S k) ∧
    (WsAt S p ∨ S[p]? = some 58)

theorem name_prop {i p : Nat} (h : NameRun S i p) : PropRun S i p := by
  refine ⟨h.1, fun k h1 h2 => ?_, h.2.2.elim .inl fun h => .inr (.inl h)⟩
  obtain ⟨⟨c, hc, hi⟩, hw⟩ := h.2.1 k h1 h2
  exact ⟨lt_of_getElem? hc, hw, fun h' => by rw [hc] at h'; cases h'; revert hi; decide⟩

theorem cmts_self {i : Nat} (h : S[i]? ≠ some 47) : run S (.star (.ref 134)) i = some i := by
  rw [run_star (by decide +kernel), cmt_none h]

/-- No URL opens inside an ordinary property name (sec-style-sheet-syntax-values). -/
theorem name_url {i p : Nat} (h : NameRun S i p) {k : Nat} (h1 : i ≤ k) (h2 : k < p) :
    run S (.ref 147) k = none := by
  have at_ : ∀ q, i ≤ q → q ≤ p → ∀ c, S[q]? = some c → c ≠ 40 ∧ c ≠ 47 ∧ c ≠ 92 ∧
      ((c = 114 ∨ c + 32 = 114 ∨ c = 108 ∨ c + 32 = 108 ∨ c = 117 ∨ c + 32 = 117) → q < p) := by
    intro q hq hqp c hc
    rcases Nat.lt_or_eq_of_le hqp with hlt | rfl
    · obtain ⟨⟨d, hd, hi⟩, _⟩ := h.2.1 q hq hlt
      rw [hc] at hd; cases hd
      have e : ∀ d, identB d = false → c ≠ d := by rintro d hd rfl; rw [hi] at hd; cases hd
      exact ⟨e _ (by decide), e _ (by decide), e _ (by decide), fun _ => hlt⟩
    · have hs : c = 58 ∨ wsB c = true := by
        rcases h.2.2 with h | h
        · obtain ⟨d, hd, hw⟩ := wsAt_iff.mp h; rw [hc] at hd; cases hd; exact .inr hw
        · rw [hc] at h; cases h; exact .inl rfl
      have e : ∀ d, wsB d = false → d ≠ 58 → c ≠ d := by
        rintro d hd h58 rfl
        rcases hs with hs | hs
        · exact h58 hs
        · rw [hs] at hd; cases hd
      refine ⟨e _ (by decide) (by decide), e _ (by decide) (by decide), e _ (by decide) (by decide), ?_⟩
      rintro (rfl | h | rfl | h | rfl | h)
      · exact absurd rfl (e _ (by decide) (by decide))
      · exact absurd (show c = 82 by omega) (e _ (by decide) (by decide))
      · exact absurd rfl (e _ (by decide) (by decide))
      · exact absurd (show c = 76 by omega) (e _ (by decide) (by decide))
      · exact absurd rfl (e _ (by decide) (by decide))
      · exact absurd (show c = 85 by omega) (e _ (by decide) (by decide))
  have step : ∀ l q j, 97 ≤ l → l ≤ 122 → (l = 114 ∨ l = 108 ∨ l = 117) → i ≤ q → q ≤ p →
      litStep S [l] true q = some j → j = q + 1 ∧ q < p := by
    intro l q j hl hl' hm hq hqp hs
    obtain ⟨d, hd, hlow, rfl⟩ := litci_some.mp hs
    refine ⟨rfl, (at_ q hq hqp d hd).2.2.2 ?_⟩
    have := lower_letter hl hl' hlow
    omega
  have n47 : ∀ q, i ≤ q → q ≤ p → S[q]? ≠ some 47 := fun q h1 h2 h3 => (at_ q h1 h2 47 h3).2.1 rfl
  cases hr : run S (.ref 147) k with
  | none => rfl
  | some j =>
    exfalso
    rw [r147] at hr
    obtain ⟨a, ha, hr⟩ := Option.bind_eq_some_iff.mp hr
    have ha : a = k + 1 := by
      rcases Option.or_eq_some_iff.mp ha with ha | ⟨_, ha⟩
      · exact (step 117 k a (by decide) (by decide) (by decide) h1 (by omega) ha).1
      · obtain ⟨b, hb, _⟩ := Option.bind_eq_some_iff.mp ha
        exact absurd rfl ((at_ k h1 (by omega) 92 (ch_some.mp hb).1).2.2.1)
    subst ha
    rw [cmts_self (n47 _ (by omega) (by omega))] at hr
    simp only [Option.bind_some] at hr
    obtain ⟨a, ha, hr⟩ := Option.bind_eq_some_iff.mp hr
    obtain ⟨rfl, hlt⟩ := step 114 _ a (by decide) (by decide) (by decide) (by omega) (by omega) ha
    rw [cmts_self (n47 _ (by omega) (by omega))] at hr
    simp only [Option.bind_some] at hr
    obtain ⟨a, ha, hr⟩ := Option.bind_eq_some_iff.mp hr
    obtain ⟨rfl, hlt⟩ := step 108 _ a (by decide) (by decide) (by decide) (by omega) (by omega) ha
    rw [cmts_self (n47 _ (by omega) (by omega))] at hr
    simp only [Option.bind_some] at hr
    exact (at_ _ (by omega) (by omega) 40 (ch_some.mp hr).1).1 rfl

/-- An ordinary property name does not change where the value read from its start ends
    (sec-style-sheet-syntax-values). -/
theorem name_items {i p : Nat} (h : NameRun S i p) : Steps (run S (.ref 143)) i p := by
  have key : ∀ n k, p - k = n → i ≤ k → k ≤ p → Steps (run S (.ref 143)) k p := by
    intro n
    induction n with
    | zero => intro k hn h1 h2; obtain rfl : k = p := by omega
              exact .refl
    | succ n ih =>
      intro k hn h1 h2
      obtain ⟨⟨c, hc, hi⟩, _⟩ := h.2.1 k h1 (by omega)
      have e : ∀ d, identB d = false → c ≠ d := by rintro d hd rfl; rw [hi] at hd; cases hd
      refine .step (item_plain hc ?_ (name_url h h1 (by omega))) (ih (k + 1) (by omega) (by omega) (by omega))
      simp only [List.mem_cons, List.not_mem_nil, or_false, not_or]
      exact ⟨e _ (by decide), e _ (by decide), e _ (by decide), e _ (by decide), e _ (by decide), e _ (by decide),
        e _ (by decide)⟩
  exact key _ i rfl (Nat.le_refl _) h.1

/-- The value read from the start of a declaration with an ordinary property name ends where the
    value of the declaration ends (sec-style-sheet-syntax-rules, sec-style-sheet-syntax-values). -/
theorem name_value {i p w c : Nat} (h : NameRun S i p) (hw : WsRun S p w) (hc : OptColon S w c) :
    run S (.ref 142) i = run S (.ref 142) c := by
  rw [v_steps ((name_items h).trans (ws_items hw))]
  rcases hc with ⟨h1, rfl⟩ | ⟨_, rfl⟩
  · exact v_step (item_plain h1 (by decide) (url_none h1 (by decide) (by decide) (by decide)))
  · rfl

/-- **A declaration without `:` is accepted** (css.syntax.lenient-declaration), for every text: where
    an item of a block may begin, a property name, white space, an optional `:` (`OptColon`: there
    may be none), and a value with something else than white space and comments, which ends at `;`
    or `}`, are read as a declaration. The condition that the text does not begin an at-rule or a
    nested rule holds because the value ends at `;` or `}`. -/
theorem lenient_declaration {i p w c q v j : Nat} (hn : NameRun S i p) (hw : WsRun S p w)
    (hc : OptColon S w c) (hs : run S (.ref NT.CssSeparator) c = some q)
    (hv : run S (.ref NT.CssValue) c = some v) (hq : q < v) (he : DeclEnd S v j) :
    ItemAt S i .declaration j := by
  have h64 : S[i]? ≠ some 64 := by
    rcases Nat.lt_or_eq_of_le hn.1 with h | rfl
    · obtain ⟨⟨d, hd, hi⟩, _⟩ := hn.2.1 i (Nat.le_refl _) h
      rw [hd]; rintro h; cases h; revert hi; decide
    · rcases hn.2.2 with h | h
      · obtain ⟨d, hd, hw⟩ := wsAt_iff.mp h
        rw [hd]; rintro h; cases h; revert hw; decide
      · simp [h]
  refine .declaration h64 ((name_value hn hw hc).trans hv) ?_
    ((decl_iff i j).mpr ⟨p, w, c, v, name_prop hn, hw, hc, hv, he, .inr ⟨q, hs, hq⟩⟩)
  rcases he with ⟨h, _⟩ | ⟨h, _⟩ <;> simp [h]

/-- **What a block reads as a declaration** (css.syntax.lenient-declaration), for every text and every
    property, also one with escapes, quotes or `;`: where an item of a block may begin, a declaration is
    read exactly if the text does not begin with `@`, the value read from its start ends at `;` or `}`
    and not at `{` (else the item is a nested rule), and the text is a property, white space, an
    optional `:` (`OptColon`) and a value as in `decl_iff`. No condition mentions the `:`. -/
theorem declaration_item (i j : Nat) : ItemAt S i .declaration j ↔
    S[i]? ≠ some 64 ∧ (∃ u, run S (.ref NT.CssValue) i = some u ∧ S[u]? ≠ some 123) ∧
    ∃ p w c v, PropRun S i p ∧ WsRun S p w ∧ OptColon S w c ∧ run S (.ref NT.CssValue) c = some v ∧
      DeclEnd S v j ∧
      ((S[i]? = some 45 ∧ S[i + 1]? = some 45) ∨ ∃ q, run S (.ref NT.CssSeparator) c = some q ∧ q < v) := by
  rw [← decl_iff]
  constructor
  · intro h; cases h with
    | declaration h1 h2 h3 h4 => exact ⟨h1, ⟨_, h2, h3⟩, h4⟩
  · rintro ⟨h1, ⟨_, h2, h3⟩, h4⟩; exact .declaration h1 h2 h3 h4

/-- **A rule is a selector list and a block** (sec-style-sheet-syntax-rules): so every block that
    `block_iff` describes is accepted in a rule, at the top level and nested. -/
theorem rule_iff (i j : Nat) : run S (.ref NT.CssRule) i = some j ↔
    ∃ m, run S (.ref NT.CssSelectorList) i = some m ∧ run S (.ref NT.CssBlock) m = some j := by
  rw [show NT.CssRule = 136 from rfl, r136]; exact Option.bind_eq_some_iff

/-- **An at-rule is `@`, a name, a prelude, and a block or `;`** (sec-style-sheet-syntax-rules): its
    block is the one that `block_iff` describes, as that of a rule. -/
theorem atRule_iff (i j : Nat) : run S (.ref NT.CssAtRule) i = some j ↔
    S[i]? = some 64 ∧ ∃ n v, run S (.ref NT.CssIdentifier) (i + 1) = some n ∧ run S (.ref NT.CssValue) n = some v ∧
      (run S (.ref NT.CssBlock) v = some j ∨ (S[v]? = some 59 ∧ j = v + 1)) := by
  rw [show NT.CssAtRule = 135 from rfl, show NT.CssIdentifier = 178 from rfl, show NT.CssValue = 142 from rfl, r135]
  constructor
  · intro h
    obtain ⟨p, hp, h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨h1, rfl⟩ := ch_some.mp hp
    obtain ⟨n, hn, h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨v, hv, h⟩ := Option.bind_eq_some_iff.mp h
    refine ⟨h1, n, v, hn, hv, ?_⟩
    rcases Option.or_eq_some_iff.mp h with h | ⟨_, h⟩
    · exact .inl h
    · exact .inr (ch_some.mp h)
  · rintro ⟨h1, n, v, hn, hv, h⟩
    rw [ch_eq h1]; simp only [Option.bind_some, hn, hv]
    rcases h with h | ⟨h, rfl⟩
    · rw [show (137 : Nat) = NT.CssBlock from rfl, h]; rfl
    · have : run S (.ref 137) v = none := by
        cases hr : run S (.ref 137) v with
        | none => rfl
        | some k => have := ((block_iff v k).mp hr).1; rw [h] at this; cases this
      rw [this, ch_eq h]; rfl

/-- No item of a value begins at `;` or `}` (sec-style-sheet-syntax-values). -/
theorem end_item {v : Nat} (h : S[v]? = some 59 ∨ S[v]? = some 125) : run S (.ref 143) v = none := by
  have : ∀ d, S[v]? = some d → d = 59 ∨ d = 125 → run S (.ref 143) v = none := by
    intro d hd h
    have hu : run S (.ref 147) v = none := by
      refine url_none hd ?_ ?_ ?_ <;> (rcases h with rfl | rfl <;> decide)
    have hc : run S (.ref 134) v = none := cmt_none (by rw [hd]; rcases h with rfl | rfl <;> decide)
    rw [r143, r146, r145, hu]
    rcases h with rfl | rfl <;> simp [r144, hc, ch, hd, clsStep, inRanges, litStep, litAt]
  exact h.elim (fun h => this _ h (.inl rfl)) (fun h => this _ h (.inr rfl))

/-- A value ends at `;` and at `}` (sec-style-sheet-syntax-values). -/
theorem end_value {v : Nat} (h : S[v]? = some 59 ∨ S[v]? = some 125) : run S (.ref 142) v = some v := by
  rw [v_stop (end_item h)]
  rcases h with h | h <;> simp [clsStep, h, inRanges]

theorem DeclEnd.or {v j : Nat} (h : DeclEnd S v j) : S[v]? = some 59 ∨ S[v]? = some 125 :=
  h.imp (·.1) (·.1)

/-- **A custom property may have an empty value** (css.syntax.custom-property-empty), for every text:
    where an item of a block may begin, `--`, the rest of a property name, white space, an optional
    `:`, and white space and comments only, before `;` or `}`, are read as a declaration. For a
    property that does not begin with `--` the same text is no declaration
    (`empty_only_custom`). -/
theorem custom_property_empty {i p w c v j : Nat} (h1 : S[i]? = some 45) (h2 : S[i + 1]? = some 45)
    (hn : NameRun S i p) (hw : WsRun S p w) (hc : OptColon S w c)
    (hs : run S (.ref NT.CssSeparator) c = some v) (he : DeclEnd S v j) : ItemAt S i .declaration j := by
  have hv : run S (.ref NT.CssValue) c = some v := by
    rw [show NT.CssValue = 142 from rfl, v_steps (sep_items hs)]; exact end_value he.or
  refine .declaration (by simp [h1]) ((name_value hn hw hc).trans hv) ?_
    ((decl_iff i j).mpr ⟨p, w, c, v, name_prop hn, hw, hc, hv, he, .inl ⟨h1, h2⟩⟩)
  rcases he with ⟨h, _⟩ | ⟨h, _⟩ <;> simp [h]

theorem PropRun.det {i p p' : Nat} (h : PropRun S i p) (h' : PropRun S i p') : p = p' := by
  have h1 := (property_iff _ _).mpr h
  rw [(property_iff _ _).mpr h'] at h1; cases h1; rfl

/-- Only a custom property may have an empty value (css.syntax.custom-property-empty). -/
theorem empty_only_custom {i p w c v : Nat} (hcp : ¬ (S[i]? = some 45 ∧ S[i + 1]? = some 45))
    (hn : PropRun S i p) (hw : WsRun S p w) (hc : OptColon S w c)
    (hs : run S (.ref NT.CssSeparator) c = some v) (he : S[v]? = some 59 ∨ S[v]? = some 125) :
    run S (.ref NT.CssDeclaration) i = none := by
  cases hr : run S (.ref NT.CssDeclaration) i with
  | none => rfl
  | some j =>
    exfalso
    obtain ⟨p', w', c', v', h1, h2, h3, h4, h5, h6⟩ := (decl_iff i j).mp hr
    obtain rfl := hn.det h1
    have hw1 := (ws_iff _ _).mpr hw
    rw [(ws_iff _ _).mpr h2] at hw1; cases hw1
    obtain rfl : c = c' := by rcases hc with ⟨a, rfl⟩ | ⟨a, rfl⟩ <;> rcases h3 with ⟨b, rfl⟩ | ⟨b, rfl⟩ <;> first | rfl | exact absurd a b | exact absurd b a
    obtain ⟨q, h7, h8⟩ := h6.resolve_left hcp
    rw [hs] at h7; cases h7
    rw [show NT.CssValue = 142 from rfl, v_steps (sep_items hs), end_value he] at h4
    cases h4; omega

end

end SvelteSyntax.Pkg17Styling01
