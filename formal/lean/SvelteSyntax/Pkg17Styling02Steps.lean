/-
  Annex D.4 (SvelteSyntax), work package 17-styling-02: the reader and the grammar.

  `Fails P p` says that the grammar cannot read the construct `P` at `p`: that Match of its nonterminal
  (or of the rest of the production from there on) fails. `next_fails` proves that one step of the reader
  agrees with it: the step says `ok` only if the construct can be read, `stop` only if it cannot, and
  `go` only to a part whose failure is the failure of the construct. `next_lt` proves that the reader
  ends, and `cssStop_none_iff` that it finds a reason exactly when `Css` does not read the content up to
  `</style` or to the end of the text (css.syntax.accept).
-/
import SvelteSyntax.Pkg17Styling02Selectors

namespace SvelteSyntax.Pkg17Styling02

open SvelteSyntax SvelteCore Generated Pkg00Front01 Pkg17Styling01

set_option linter.unusedSimpArgs false

section
variable {S : Array Nat}

/-- `</style` begins at `i` (sec-style-element). -/
def EndTag (S : Array Nat) (i : Nat) : Prop := litAt S false [60, 47, 115, 116, 121, 108, 101] i = true

/-- **The grammar cannot read the construct at `p`** (sec-match, sec-style-sheet-syntax): Match of its
    nonterminal fails, or, for a place inside a production, of the rest of that production from there on.
    The content of the `style` element cannot be read if `Css` ends neither at `</style` nor at the end of
    the text. -/
def Fails (S : Array Nat) : Place → Nat → Prop
  | .sheet, p => ∃ e, run S (.ref NT.Css) p = some e ∧ e < S.size ∧ ¬ EndTag S e
  | .item, p => run S (.ref NT.CssTopLevelItem) p = none
  | .atRule, p => run S (.ref NT.CssAtRule) p = none
  | .rule, p => run S (.ref NT.CssRule) p = none
  | .block, p => run S (.ref NT.CssBlock) p = none
  | .rest, p => (run S (.star op137) p).bind (ch S 125) = none
  | .blockItem, p => run S (.ref NT.CssBlockItem) p = none
  | .declaration, p => run S (.ref NT.CssDeclaration) p = none
  | .value, p => run S (.ref NT.CssValue) p = none
  | .complex a, p | .lead a, p => listFrom S a p = none
  | .simple a, p => (simpleAt (rn S) a p).bind (compRest S a) = none
  | .after a, p => compRest S a p = none
  | .attribute, p => run S (.ref NT.CssAttributeSelector) p = none
  | .flags, p => ((run S (.star (.cls false [(65, 90), (97, 122)])) p).bind fun i =>
      (run S (.ref NT.OptionalWhiteSpace) i).bind fun i => ch S 93 i) = none
  | .arguments, p => run S (.ref NT.CssPseudoArguments) p = none
  | .identifier, p => run S (.ref NT.CssIdentifier) p = none

/-- What the reader knows when it comes to a place (sec-style-sheet-syntax): the code point with which
    the construct begins, or that no white space or comment follows. -/
def Pre (S : Array Nat) : Place → Nat → Prop
  | .atRule, p => S[p]? = some 64
  | .block, p => S[p]? = some 123
  | .rest, p => run S (.ref NT.CssSeparator) p = some p
  | .attribute, p => S[p]? = some 91
  | .arguments, p => S[p]? = some 40
  | _, _ => True

/-- What a step says about the grammar (sec-style-sheet-syntax-errors). -/
def Agrees (S : Array Nat) (F : Prop) : Step → Prop
  | .ok => ¬ F
  | .stop _ _ => F
  | .go P' p' => (F ↔ Fails S P' p') ∧ Pre S P' p'

/-! ## Facts about single productions -/

/-- A nonterminal that moves forward begins inside the text (sec-match). -/
theorem fwd {n i j : Nat} (h : run S (.ref n) i = some j)
    (hn : n ∈ [132, 138, 143, 157, 159, 170, 176, 178]) : i < j ∧ i < S.size := by
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hn
  rcases hn with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> exact run_in (by decide +kernel) h

theorem simpleAt_fwd {a : Bool} {i j : Nat} (h : simpleAt (rn S) a i = some j) : i < j ∧ i < S.size := by
  rw [← simple_eq] at h
  exact run_in (okStar a).1 h

theorem leadAt_fwd {a : Bool} {i j : Nat} (h : leadAt (rn S) a i = some j) : i < j ∧ i < S.size := by
  rw [← lead_eq] at h
  exact run_in (okStar a).2.2.2 h

theorem skip_le {n : Nat} (hn : cssNT n = true) (i : Nat) : i ≤ skip (rn S) n i := by
  unfold skip
  cases h : rn S n i with
  | none => exact Nat.le_refl _
  | some j => exact run_le (okE_ref hn) h

theorem openComment_iff (i : Nat) : openComment S (rn S) i = true ↔
    litAt S false [47, 42] i = true ∧ run S (.ref 134) i = none := by
  simp [openComment]

theorem nth_none' {i c : Nat} (h : S[i]? = some c) (hc : c ∈ [40, 41, 44, 47, 123, 125]) :
    run S (.ref 176) i = none := by
  have hst : run S (.star (.cls false [(48, 57)])) i = some i := by
    rw [run_star (by decide +kernel), run_cls]
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
    rcases hc with rfl | rfl | rfl | rfl | rfl | rfl <;> simp [clsStep, h, inRanges]
  rw [r176]
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
  rcases hc with rfl | rfl | rfl | rfl | rfl | rfl <;>
    simp [run_cls, clsStep, h, inRanges, litStep, litAt, hst, lowerAscii]

/-- No simple selector begins with one of these code points (sec-style-sheet-syntax-selectors). -/
theorem simpleAt_none {a : Bool} {i c : Nat} (h : S[i]? = some c) (hc : c ∈ [40, 41, 44, 47, 123, 125]) :
    simpleAt (rn S) a i = none := by
  have h1 := nth_none' h hc
  have h2 : run S (.ref 159) i = none := sel_none h (by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hc ⊢; omega)
  cases a <;> simp [simpleAt, h1, h2]

theorem simpleAt_end {a : Bool} {i : Nat} (h : S.size ≤ i) : simpleAt (rn S) a i = none := by
  cases hs : simpleAt (rn S) a i with
  | none => rfl
  | some j => have := (simpleAt_fwd hs).2; omega

theorem leadAt_none {a : Bool} {i c : Nat} (h : S[i]? = some c) (hc : c ∈ [40, 41, 44, 47, 123, 125]) :
    leadAt (rn S) a i = none := by
  have h1 : run S (.ref 157) i = none := by
    rw [r157]
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
    rcases hc with rfl | rfl | rfl | rfl | rfl | rfl <;> simp [litStep, litAt, clsStep, h, inRanges]
  simp [leadAt, h1]

/-- The separator does not begin before a code point that is neither white space nor `/`
    (sec-style-sheet-syntax-top). -/
theorem sep_self {i c : Nat} (h : S[i]? = some c) (hw : wsB c = false) (hc : c ≠ 47) :
    run S (.ref 133) i = some i := by
  refine sep_stop fun j hj => ?_
  cases hj with
  | ws h' => exact not_ws h hw h'
  | comment h' => rw [cmt_start h'] at h; cases h; exact hc rfl
  | cdo h' => cases h'
  | cdc h' => cases h'

theorem comb_not {a : Bool} {i c : Nat} (h : S[i]? = some c) (hw : wsB c = false)
    (hc : c ∈ [40, 41, 44, 47, 123, 125]) : rn S (comb a) i = none := by
  cases hr : rn S (comb a) i with
  | none => rfl
  | some k =>
    obtain ⟨q, h1, h2⟩ := comb_start (by cases a <;> simp [comb]) hr
    have hq : q = i := h1.unique (wsRun_self (not_ws h hw))
    subst hq
    rcases h2 with ⟨d, h2, h3⟩ | ⟨rfl, h4⟩
    · rw [h] at h2; cases h2
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hc; omega
    · omega

/-- Nothing continues a selector list at a `(` (sec-style-sheet-syntax-selectors). -/
theorem after_paren {a : Bool} {i : Nat} (h : S[i]? = some 40) : compRest S a i = none := by
  rw [compRest_none (simpleAt_none h (by decide)),
    cplxRest_none (fun q hq => by rw [comb_not h (by decide) (by decide)] at hq; cases hq),
    listRest_other (sep_self h (by decide) (by decide)) (by simp [h])]
  cases a <;> simp [term, ch, h]

theorem value_end {v k : Nat} (h : run S (.ref 142) v = some k) :
    S[k]? = some 59 ∨ S[k]? = some 123 ∨ S[k]? = some 125 := by
  rw [r142] at h
  obtain ⟨j, _, h0⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨_, h3, h4⟩ := Option.map_eq_some_iff.mp h0
  subst h4
  obtain ⟨c, h1, h2, _⟩ := cls_some.mp h3
  have h2 : (c = 59 ∨ c = 123 ∨ c = 125) := by
    simp only [inRanges, List.any_cons, List.any_nil, Bool.or_false, bne_iff_ne, ne_eq, Bool.or_eq_true,
      Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_false] at h2; omega
  rcases h2 with rfl | rfl | rfl <;> simp [h1]

theorem declEnd_none {k : Nat} (h : S[k]? = some 123) : run S (.ref 141) k = none := by
  rw [r141]; simp [ch, h]

theorem declEnd_some {k : Nat} (h : S[k]? = some 59 ∨ S[k]? = some 123 ∨ S[k]? = some 125)
    (h' : S[k]? ≠ some 123) : ∃ j, run S (.ref 141) k = some j := by
  rw [r141]
  rcases h with h | h | h
  · exact ⟨k + 1, by simp [ch, h]⟩
  · exact absurd h h'
  · exact ⟨k, by simp [ch, h]⟩

/-! ## One step, place by place -/

theorem agree_sheet (p : Nat) : Agrees S (Fails S .sheet p) (next S (rn S) .sheet p) := by
  obtain ⟨e, he⟩ : ∃ e, run S (.ref 130) p = some e := by
    rw [r130]
    obtain ⟨q, hq⟩ := topSep_some (S := S) p
    rw [hq]; exact star_some (by decide +kernel) q
  have hitem : run S (.ref 132) e = none := by
    rw [r130] at he
    obtain ⟨q, hq, h⟩ := Option.bind_eq_some_iff.mp he
    have h := ((star_iff (by decide +kernel) _ _).mp h).2
    rw [op130_eq] at h
    cases hi : run S (.ref 132) e with
    | none => rfl
    | some r =>
      obtain ⟨t, ht⟩ := topSep_some (S := S) r
      rw [hi] at h; simp [ht] at h
  have hF : Fails S .sheet p ↔ e < S.size ∧ ¬ EndTag S e := by
    constructor
    · rintro ⟨e', h, h'⟩
      rw [show NT.Css = 130 from rfl, he] at h; cases h; exact h'
    · intro h; exact ⟨e, he, h⟩
  simp only [next, he]
  split
  · rename_i h
    simp only [Agrees, hF, EndTag]
    rintro ⟨h1, h2⟩
    rcases h with h | h
    · omega
    · exact h2 h
  · rename_i h
    simp only [not_or, Nat.not_le] at h
    exact ⟨⟨fun _ => hitem, fun _ => hF.mpr h⟩, trivial⟩

theorem agree_item (p : Nat) : Agrees S (Fails S .item p) (next S (rn S) .item p) := by
  have h : run S (.ref 132) p = (run S (.ref 135) p).or (run S (.ref 136) p) := r132 p
  simp only [next, Fails, show NT.CssTopLevelItem = 132 from rfl]
  split
  · rename_i h'
    simp [Agrees, Fails, Pre, h, h', rule_at h', NT.CssAtRule]
  · rename_i h'
    have h1 : run S (.ref 135) p = none := by rw [r135, ch_none.mpr h']; rfl
    simp [Agrees, Fails, Pre, h, h1, NT.CssRule]

theorem agree_atRule {p : Nat} (hp : S[p]? = some 64) :
    Agrees S (Fails S .atRule p) (next S (rn S) .atRule p) := by
  have h : run S (.ref 135) p = _ := r135 p
  rw [ch_eq hp] at h
  simp only [Option.bind_some] at h
  simp only [next, Fails, show NT.CssAtRule = 135 from rfl, rn]
  cases h1 : run S (.ref 178) (p + 1) with
  | none => rw [h1] at h; simp [Agrees, Fails, Pre, h, h1, NT.CssIdentifier]
  | some j =>
    rw [h1] at h
    simp only [Option.bind_some] at h ⊢
    cases h2 : run S (.ref 142) j with
    | none => rw [h2] at h; simp [Agrees, Fails, Pre, h, h2, NT.CssValue]
    | some k =>
      rw [h2] at h
      simp only [Option.bind_some] at h ⊢
      split
      · rename_i h3
        rw [ch_ne h3 (by decide)] at h
        simp [Agrees, Fails, Pre, h, h3, NT.CssBlock]
      · rename_i h3
        have hb : run S (.ref 137) k = none := by rw [r137, ch_none.mpr h3]; rfl
        rw [hb] at h
        split
        · rename_i h4; simp [Agrees, h, ch, h4]
        · rename_i h4; simp [Agrees, h, ch, h4]

theorem agree_rule (p : Nat) : Agrees S (Fails S .rule p) (next S (rn S) .rule p) := by
  have h : run S (.ref 136) p = _ := r136 p
  simp only [next, Fails, show NT.CssRule = 136 from rfl, rn]
  cases h1 : run S (.ref 154) p with
  | none => rw [h1] at h; simp [Agrees, Fails, Pre, h, (list_none p).mp h1]
  | some j =>
    rw [h1] at h
    have h2 : S[j]? = some 123 := by
      rw [r154] at h1
      obtain ⟨_, _, h3⟩ := Option.bind_eq_some_iff.mp h1
      obtain ⟨_, _, h4⟩ := Option.bind_eq_some_iff.mp h3
      obtain ⟨_, _, h5⟩ := Option.bind_eq_some_iff.mp h4
      obtain ⟨_, h6, h7⟩ := Option.map_eq_some_iff.mp h5
      subst h7
      exact (ch_some.mp h6).1
    simp [Agrees, Fails, Pre, h, h2, NT.CssBlock]

theorem agree_block {p : Nat} (hp : S[p]? = some 123) :
    Agrees S (Fails S .block p) (next S (rn S) .block p) := by
  have h : run S (.ref 137) p = _ := r137 p
  rw [ch_eq hp, Option.bind_some, sep_skip] at h
  refine ⟨?_, sep_idem (sep_skip _)⟩
  show run S (.ref 137) p = none ↔ _
  rw [h]; exact Iff.rfl

theorem agree_rest {p : Nat} (hp : run S (.ref 133) p = some p) :
    Agrees S (Fails S .rest p) (next S (rn S) .rest p) := by
  have hcm : litAt S false [47, 42] p = true → run S (.ref 134) p = none := by
    intro hl
    cases hc : run S (.ref 134) p with
    | none => rfl
    | some q => exact absurd (.comment hc) (((sep_ends false 133 rfl p p).mp hp).2 q)
  have hstar : okE (.star op137) = true := by decide +kernel
  have hs := run_star (S := S) hstar p
  simp only [next, Fails]
  split
  · rename_i h
    rw [op137_eq, ch_eq h] at hs
    simp only [reduceCtorEq, ite_false, Option.bind_none] at hs
    simp [Agrees, hs, ch_eq h]
  · rename_i h
    split
    · rename_i h1
      have h1 := ((openComment_iff p).mp h1).1
      have : litStep S [47, 42] false p = some (p + 2) := by simp [litStep, h1]
      rw [op137_eq, ch_none.mpr h] at hs
      simp only [Option.bind_some, this, reduceCtorEq, ite_false, ite_true, Option.bind_none] at hs
      simp [Agrees, hs, ch_none.mpr h]
    · rename_i h1
      have hl : litStep S [47, 42] false p = none := by
        unfold litStep
        split
        · rename_i hl; exact absurd ((openComment_iff p).mpr ⟨hl, hcm hl⟩) h1
        · rfl
      split
      · rename_i h2
        have : run S op137 p = none := by
          cases ho : run S op137 p with
          | none => rfl
          | some q => have := (run_in hstar ho).2; omega
        rw [this] at hs
        simp only at hs
        simp [Agrees, hs, ch_none.mpr h]
      · rename_i h2
        rw [op137_eq, ch_none.mpr h] at hs
        simp only [Option.bind_some, hl, ite_true] at hs
        simp only [rn]
        cases h3 : run S (.ref 138) p with
        | none =>
          rw [h3] at hs
          simp only [Option.bind_none] at hs
          simp [Agrees, Fails, Pre, hs, h3, ch_none.mpr h, NT.CssBlockItem]
        | some q =>
          rw [h3, Option.bind_some, sep_skip] at hs
          simp only at hs
          rw [hs]
          exact ⟨Iff.rfl, sep_idem (sep_skip _)⟩

theorem agree_blockItem (p : Nat) : Agrees S (Fails S .blockItem p) (next S (rn S) .blockItem p) := by
  have h : run S (.ref 138) p = _ := r138 p
  simp only [next, Fails, show NT.CssBlockItem = 138 from rfl, rn]
  split
  · rename_i h1
    rw [ch_eq h1] at h
    simp only [reduceCtorEq, ite_false, Option.bind_none, Option.or_none] at h
    simp [Agrees, Fails, Pre, h, h1, NT.CssAtRule]
  · rename_i h1
    have hat : run S (.ref 135) p = none := by rw [r135, ch_none.mpr h1]; rfl
    rw [ch_none.mpr h1, hat] at h
    simp only [Option.none_or, ite_true, Option.bind_some] at h
    cases h2 : run S (.ref 142) p with
    | none => rw [h2] at h; simp [Agrees, Fails, Pre, h, h2, NT.CssValue]
    | some k =>
      simp only [h2, Option.map_some, Option.bind_some] at h ⊢
      split
      · rename_i h3
        rw [ch_eq h3] at h
        simp only [Option.map_some, Option.bind_some, reduceCtorEq, ite_false, Option.bind_none, Option.or_none] at h
        simp [Agrees, Fails, Pre, h, NT.CssRule]
      · rename_i h3
        rw [ch_none.mpr h3] at h
        simp only [Option.map_none, Option.bind_none, Option.none_or, ite_true, Option.bind_some] at h
        simp [Agrees, Fails, Pre, h, NT.CssDeclaration]

/-- What follows a value in a declaration (sec-style-sheet-syntax-rules). -/
theorem agree_afterValue (v : Nat) :
    Agrees S ((run S (.ref 142) v).bind (run S (.ref 141)) = none) (afterValue S (rn S) v) := by
  simp only [afterValue, rn]
  cases h : run S (.ref 142) v with
  | none => simp [Agrees, Fails, Pre, h, NT.CssValue]
  | some k =>
    simp only [Option.bind_some]
    split
    · rename_i h1; exact declEnd_none h1
    · rename_i h1
      obtain ⟨j, hj⟩ := declEnd_some (value_end h) h1
      simp [Agrees, hj]

theorem agree_declaration (p : Nat) :
    Agrees S (Fails S .declaration p) (next S (rn S) .declaration p) := by
  have h : run S (.ref 139) p = _ := r139 p
  have hcol : ∀ b, (ch S 58 b).or (some b) = some (if S[b]? = some 58 then b + 1 else b) := by
    intro b; unfold ch; split <;> simp
  simp only [prop_skip140, ws_skip, sep_skip, hcol, Option.bind_some] at h
  simp only [next, Fails, show NT.CssDeclaration = 139 from rfl]
  generalize hb : skip (rn S) 0 (skip (rn S) 140 p) = b at h ⊢
  -- the second alternative: the value from the first item on
  have hval : ∀ m, run S (.ref 133) (if S[b]? = some 58 then b + 1 else b) = some m →
      ((run S (.ref 143) m).bind fun i => (run S (.ref 142) i).bind fun i => run S (.ref 141) i) =
        if S[m]? = some 59 ∨ S[m]? = some 123 ∨ S[m]? = some 125 then none
        else (run S (.ref 142) m).bind (run S (.ref 141)) := by
    intro m _
    cases hi : run S (.ref 143) m with
    | none =>
      simp only [Option.bind_none]
      split
      · rfl
      · rename_i h1
        cases hv : run S (.ref 142) m with
        | none => rfl
        | some k =>
          have := v_stop hi
          rw [hv] at this
          obtain ⟨_, _, rfl⟩ := Option.map_eq_some_iff.mp this.symm
          exact absurd (value_end hv) h1
    | some i =>
      simp only [Option.bind_some, v_step hi]
      split
      · rename_i h1
        exfalso
        have h2 : clsStep S true [(34, 34), (39, 39), (59, 59), (92, 92), (123, 123), (125, 125)] m = none := by
          rcases h1 with h1 | h1 | h1 <;> simp [clsStep, h1, inRanges]
        have hu : run S (.ref 147) m = none := by
          rcases h1 with h1 | h1 | h1 <;> exact url_none h1 (by decide) (by decide) (by decide)
        have hc : run S (.ref 134) m = none := cmt_none (by rcases h1 with h1 | h1 | h1 <;> simp [h1])
        rw [r143, r146, r145, hu] at hi
        rcases h1 with h1 | h1 | h1 <;> simp [r144, hc, ch, h1, clsStep, inRanges, litStep, litAt] at hi
      · rfl
  rw [hval _ (sep_skip _)] at h
  split
  · rename_i hc
    have hl : litStep S [45, 45] false p = some (p + 2) := by simp [litStep, hc]
    obtain ⟨h1, h2, _⟩ := lit2_some.mp hl
    have hpr : skip (rn S) 140 (p + 2) = skip (rn S) 140 p := by
      have h3 := (prop_skip h1).trans (prop_skip h2)
      have h4 := (prop_skip140 (p + 2)).symm.trans (h3.symm.trans (prop_skip140 p))
      exact Option.some.inj h4
    rw [hl, Option.bind_some, hpr, hb] at h
    generalize (if S[b]? = some 58 then b + 1 else b) = d at h ⊢
    have key : run S (.ref 139) p = none ↔ (run S (.ref 142) d).bind (run S (.ref 141)) = none := by
      rw [h, Option.or_eq_none_iff]
      constructor
      · exact fun h => h.1
      · intro h'
        refine ⟨h', ?_⟩
        split
        · rfl
        · rw [← v_steps (sep_items (sep_skip d))]; exact h'
    have := agree_afterValue (S := S) d
    revert this
    unfold Agrees
    cases afterValue S (rn S) d <;> simp only [key] <;> exact id
  · rename_i hc
    generalize (if S[b]? = some 58 then b + 1 else b) = d at h ⊢
    have hl : litStep S [45, 45] false p = none := by simp [litStep, hc]
    rw [hl] at h
    simp only [Option.bind_none, Option.none_or] at h
    rw [h]
    split
    · rfl
    · exact agree_afterValue _

theorem agree_value (p : Nat) : Agrees S (Fails S .value p) (next S (rn S) .value p) := by
  simp only [next, Fails, show NT.CssValue = 142 from rfl, rn]
  cases h : run S (.ref 143) p with
  | some q => simp only [Agrees, Fails, Pre, and_true, v_step h]
  | none =>
    simp only
    have hv := v_stop h
    split
    · rename_i h1
      rcases h1 with h1 | h1 | h1 <;> simp [Agrees, hv, clsStep, h1, inRanges]
    · rename_i h1
      have : run S (.ref 142) p = none := by
        cases hk : run S (.ref 142) p with
        | none => rfl
        | some k =>
          rw [hk] at hv
          obtain ⟨_, _, rfl⟩ := Option.map_eq_some_iff.mp hv.symm
          exact absurd (value_end hk) h1
      split <;> exact this

theorem agree_complex (a : Bool) (p : Nat) :
    Agrees S (Fails S (.complex a) p) (next S (rn S) (.complex a) p) := by
  simp only [next, Fails]
  split
  · rename_i h
    have h1 := litAt_first ((openComment_iff p).mp h).1
    rw [listFrom_simple (leadAt_none h1 (by decide)), simpleAt_none h1 (by decide)]; rfl
  · cases h : leadAt (rn S) a p with
    | some s => simp only [Agrees, Fails, Pre, and_true, listFrom_lead h]
    | none =>
      simp only
      rw [listFrom_simple h]
      split
      · rename_i h1; rw [simpleAt_end h1]; rfl
      · simp only [Agrees, Fails, Pre, and_true]

theorem agree_lead (a : Bool) (p : Nat) :
    Agrees S (Fails S (.lead a) p) (next S (rn S) (.lead a) p) := by
  simp only [next, Fails]
  cases h : leadAt (rn S) a p with
  | some s => simp only [Agrees, Fails, Pre, and_true, listFrom_lead h]
  | none =>
    simp only
    rw [listFrom_simple h]
    split
    · rename_i h1
      have : simpleAt (rn S) a p = none := by
        rcases h1 with h1 | h1
        · exact simpleAt_none h1 (by decide)
        · exact simpleAt_none h1 (by cases a <;> decide)
      rw [this]; rfl
    · split
      · rename_i h1; rw [simpleAt_end h1]; rfl
      · simp only [Agrees, Fails, Pre, and_true]

/-- The flags and the `]` of an attribute selector cannot be read where the text ends or continues with a
    code point that is neither white space, a letter nor `]` (sec-style-sheet-syntax-selectors). -/
theorem flags_stuck {i : Nat} (h : ∀ c, S[i]? = some c → wsB c = false ∧
    inRanges c [(65, 90), (97, 122)] = false ∧ c ≠ 93) :
    ((run S (.star (.cls false [(65, 90), (97, 122)])) (skip (rn S) 0 i)).bind fun i =>
      ch S 93 (skip (rn S) 0 i)) = none := by
  have hw : ¬ WsAt S i := by
    intro hw; obtain ⟨c, h1, h2⟩ := wsAt_iff.mp hw; rw [(h c h1).1] at h2; cases h2
  have h0 : skip (rn S) 0 i = i := by simp only [skip, rn, ws_self hw, Option.getD_some]
  have hs : run S (.star (.cls false [(65, 90), (97, 122)])) i = some i := by
    rw [run_star (by decide +kernel), run_cls]
    cases hc : S[i]? with
    | none => simp [clsStep, hc]
    | some c => simp [clsStep, hc, (h c hc).2.1]
  rw [h0, hs, Option.bind_some, h0, ch_none]
  intro h'; exact (h 93 h').2.2 rfl

theorem matcher_first {k m : Nat} (h : run S (.ref 170) k = some m) :
    ∃ c, S[k]? = some c ∧ c ∈ [36, 42, 94, 124, 126, 61] := by
  rw [r170] at h
  obtain ⟨j, h1, h2⟩ := Option.bind_eq_some_iff.mp h
  rcases Option.or_eq_some_iff.mp h1 with h1 | ⟨_, h1⟩
  · obtain ⟨c, h3, h4, _⟩ := cls_some.mp h1
    refine ⟨c, h3, ?_⟩
    simp only [inRanges, List.any_cons, List.any_nil, Bool.or_false, bne_iff_ne, ne_eq, Bool.or_eq_true,
      Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_false] at h4
    simp only [List.mem_cons, List.not_mem_nil, or_false]; omega
  · cases h1; exact ⟨61, (ch_some.mp h2).1, by decide⟩

theorem agree_attribute {p : Nat} (hp : S[p]? = some 91) :
    Agrees S (Fails S .attribute p) (next S (rn S) .attribute p) := by
  have h : run S (.ref 169) p = _ := r169 p
  simp only [ch_eq hp, ws_skip, Option.bind_some] at h
  simp only [next, Fails, show NT.CssAttributeSelector = 169 from rfl, rn]
  generalize skip (rn S) 0 (p + 1) = i at h ⊢
  cases h1 : run S (.ref 178) i with
  | none => rw [h1] at h; simp [Agrees, Fails, Pre, h, h1, NT.CssIdentifier]
  | some j =>
    rw [h1] at h
    simp only [Option.bind_some] at h ⊢
    have h92 : S[j]? = some 92 → skip (rn S) 0 j = j ∧ run S (.ref 170) j = none := by
      intro hj
      refine ⟨?_, by rw [r170]; simp [clsStep, ch, hj, inRanges]⟩
      simp only [skip, rn, ws_self (not_ws hj (by decide)), Option.getD_some]
    split
    · rename_i h2
      obtain ⟨h3, h4⟩ := h92 h2
      rw [h3, h4] at h
      simp only [Option.bind_none, Option.none_or, Option.bind_some] at h
      rw [h]
      exact flags_stuck (fun c hc => by rw [h2] at hc; cases hc; decide)
    · have hk : skip (rn S) 0 (skip (rn S) 0 j) = skip (rn S) 0 j := by
        have := ((ws_iff _ _).mp (ws_skip (S := S) j)).2.2
        generalize skip (rn S) 0 j = k at this
        simp only [skip, rn, ws_self this, Option.getD_some]
      generalize skip (rn S) 0 j = k at h hk ⊢
      cases h3 : run S (.ref 170) k with
      | none =>
        rw [h3] at h
        simp only [Option.bind_none, Option.none_or, Option.bind_some] at h
        rw [hk] at h
        simp [Agrees, Fails, Pre, h, ws_skip, NT.OptionalWhiteSpace]
      | some m =>
        rw [h3] at h
        simp only [Option.bind_some] at h ⊢
        generalize skip (rn S) 0 m = v at h ⊢
        cases h4 : run S (.ref 171) v with
        | none =>
          rw [h4] at h
          simp only [Option.none_or, Option.bind_some] at h
          rw [h]
          obtain ⟨c, hc, hc'⟩ := matcher_first h3
          refine flags_stuck (fun d hd => ?_)
          rw [hc] at hd; cases hd
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hc'
          rcases hc' with rfl | rfl | rfl | rfl | rfl | rfl <;> decide
        | some w =>
          rw [h4] at h
          simp only [Option.some_or, Option.bind_some] at h
          rw [h]
          simp only
          split
          · rename_i h5
            refine flags_stuck (fun d hd => ?_)
            rcases h5.2 with h6 | h6
            · rw [Array.getElem?_eq_none h6] at hd; cases hd
            · rw [h6] at hd; cases hd; decide
          · simp [Agrees, Fails, Pre, ws_skip, NT.OptionalWhiteSpace]

theorem agree_flags (p : Nat) : Agrees S (Fails S .flags p) (next S (rn S) .flags p) := by
  simp only [next, Fails]
  rw [run_star (by decide +kernel), run_cls]
  cases h : clsStep S false [(65, 90), (97, 122)] p with
  | some j =>
    obtain ⟨_, _, _, rfl⟩ := cls_some.mp h
    simp [Agrees, Fails, Pre]
  | none =>
    simp only [Option.isSome_none, Bool.false_eq_true, ite_false, Option.bind_some,
      show NT.OptionalWhiteSpace = 0 from rfl, ws_skip]
    split
    · rename_i h1; simp [Agrees, ch, h1]
    · rename_i h1; split <;> simp [Agrees, ch, h1]

theorem agree_arguments {p : Nat} (hp : S[p]? = some 40) :
    Agrees S (Fails S .arguments p) (next S (rn S) .arguments p) := by
  simp only [next, Fails, show NT.CssPseudoArguments = 172 from rfl, args_eq hp, Agrees, Pre, and_true]

theorem agree_identifier (p : Nat) : Agrees S (Fails S .identifier p) (next S (rn S) .identifier p) := by
  simp only [next, Fails, show NT.CssIdentifier = 178 from rfl, rn]
  split
  · rename_i h; simp [Agrees, Option.isSome_iff_ne_none.mp h]
  · rename_i h
    have h' : run S (.ref 178) p = none := by simpa using h
    split <;> exact h'

/-- The end of the name of a pseudo-class or pseudo-element selector, and the production that reads it
    (`CssPseudoClassSelector`, `CssPseudoElementSelector`, sec-style-sheet-syntax-selectors). -/
theorem pseudo_simple {a : Bool} {p r : Nat} (h : pseudoName S (rn S) p = some r) :
    simpleAt (rn S) a p = some ((run S (.ref 172) r).getD r) := by
  unfold pseudoName at h
  split at h
  · rename_i h1
    have hn : run S (.ref 176) p = none := by
      have hst : run S (.star (.cls false [(48, 57)])) p = some p := by
        rw [run_star (by decide +kernel), run_cls]; simp [clsStep, h1, inRanges]
      rw [r176]
      simp [run_cls, clsStep, h1, inRanges, litStep, litAt, hst, lowerAscii]
    have h58 : run S (.ref 178) (p + 1) = none ∨ S[p + 1]? ≠ some 58 := by
      by_cases h2 : S[p + 1]? = some 58
      · exact .inl (ident_none h2 (by decide))
      · exact .inr h2
    have hs : run S (.ref 159) p = some ((run S (.ref 172) r).getD r) := by
      rw [r159, r160, r161, r164, r165, r166, r167]
      split at h
      · rename_i h2
        simp only [rn] at h
        simp [ch, h1, h2, litStep, litAt, h, Option.or_some]
      · rename_i h2
        simp only [rn] at h
        have hl : litStep S [58, 58] false p = none := by
          cases hl : litStep S [58, 58] false p with
          | none => rfl
          | some j => exact absurd (lit2_some.mp hl).2.1 h2
        simp [ch, h1, hl, h, Option.or_some]
    cases a <;> simp [simpleAt, hn, hs]
  · cases h

theorem agree_simple (a : Bool) (p : Nat) :
    Agrees S (Fails S (.simple a) p) (next S (rn S) (.simple a) p) := by
  simp only [next, Fails]
  cases h : simpleAt (rn S) a p with
  | some r =>
    simp only [Option.bind_some]
    split
    · rename_i h1
      have h2 := pseudo_simple (a := a) h1.1
      rw [h] at h2
      have h3 : run S (.ref 172) r = none := by
        cases hr : run S (.ref 172) r with
        | none => rfl
        | some j =>
          rw [hr] at h2
          have := (run_in (S := S) (a := .ref 172) (by decide +kernel) hr).1
          have hj : r = j := by simpa using h2
          omega
      exact ⟨⟨fun _ => h3, fun _ => after_paren h1.2⟩, h1.2⟩
    · simp only [Agrees, Fails, Pre, and_true]
  | none =>
    simp only [Option.bind_none]
    have key : ∀ q, run S (.ref 178) q = none →
        Agrees S True (.go .identifier q) := fun q hq => ⟨⟨fun _ => hq, fun _ => trivial⟩, trivial⟩
    have h0 : run S (.ref 159) p = none := by
      cases a <;> simp [simpleAt] at h
      · exact h
      · exact h.2
    rw [r159] at h0
    simp only [Option.or_eq_none_iff] at h0
    obtain ⟨-, h42, h35, h46, h58, h58', h91, -, hid⟩ := h0
    split
    · rename_i h1
      apply key
      rw [r161, ch_eq h1, Option.bind_some, r163] at h42
      cases h2 : ch S 124 (p + 1) with
      | none => simp [h2] at h42
      | some j =>
        have := (ch_some.mp h2).2; subst this
        rw [h2] at h42
        simp only [Option.bind_some, Option.or_eq_none_iff] at h42
        exact h42.1.2
    · split
      · rename_i h1
        apply key
        rcases h1 with h1 | h1
        · rw [r164, ch_eq h1] at h35; exact h35
        · rw [r165, ch_eq h1] at h46; exact h46
      · split
        · rename_i h1
          apply key
          split
          · rename_i h2
            have hl : litStep S [58, 58] false p = some (p + 2) := lit2_some.mpr ⟨h1, h2, rfl⟩
            rw [r166, hl, Option.bind_some] at h58
            cases h3 : run S (.ref 178) (p + 2) with
            | none => rfl
            | some k => rw [h3] at h58; simp at h58
          · rw [r167, ch_eq h1, Option.bind_some] at h58'
            cases h3 : run S (.ref 178) (p + 1) with
            | none => rfl
            | some k => rw [h3] at h58'; simp at h58'
        · split
          · rename_i h1
            exact ⟨⟨fun _ => h91, fun _ => trivial⟩, h1⟩
          · simp only [rn]
            cases h3 : run S (.ref 178) p with
            | none => exact key p h3
            | some k =>
              apply key
              rw [r162, h3, Option.bind_some, r163] at hid
              cases h2 : ch S 124 k with
              | none => simp [h2] at hid
              | some j =>
                have := (ch_some.mp h2).2; subst this
                rw [h2] at hid
                simp only [Option.bind_some, Option.or_eq_none_iff] at hid
                exact hid.1.2

/-- Where no simple selector and no combinator with a simple selector follows, the complex selector is over
    (sec-style-sheet-syntax-selectors). -/
theorem compRest_over {a : Bool} {p : Nat} (h : simpleAt (rn S) a p = none)
    (h' : simpleAt (rn S) a (skip (rn S) (comb a) p) = none) : compRest S a p = listRest S a p := by
  rw [compRest_none h, cplxRest_none]
  intro q hq
  simpa [skip, hq] using h'

theorem agree_after (a : Bool) (p : Nat) :
    Agrees S (Fails S (.after a) p) (next S (rn S) (.after a) p) := by
  simp only [next, Fails]
  split
  · rename_i h
    obtain ⟨r, hr⟩ := Option.isSome_iff_exists.mp h
    simp only [Agrees, Fails, Pre, and_true, hr, Option.bind_some, compRest_some hr]
  · rename_i h
    have h : simpleAt (rn S) a p = none := by simpa using h
    split
    · rename_i h1
      obtain ⟨r, hr⟩ := Option.isSome_iff_exists.mp h1
      have hc : rn S (comb a) p = some (skip (rn S) (comb a) p) := by
        cases hc : rn S (comb a) p with
        | none => simp [skip, hc, h] at h1
        | some q => simp [skip, hc]
      simp only [Agrees, Fails, Pre, and_true, compRest_none h, cplxRest_some hc hr, hr, Option.bind_some]
    · rename_i h1
      have h1 : simpleAt (rn S) a (skip (rn S) (comb a) p) = none := by simpa using h1
      rw [compRest_over h h1]
      have hs := sep_skip (S := S) p
      split
      · rename_i h2
        simp only [Agrees, Fails, Pre, and_true, listRest_comma hs h2]
      · rename_i h2
        rw [listRest_other hs h2]
        split
        · rename_i h3; simp [Agrees, ch_eq h3]
        · rename_i h3
          have hn := ch_none.mpr h3
          split
          · exact hn
          · split
            · exact hn
            · split
              · exact hn
              · simp only [Agrees, Fails, Pre, and_true, hn, h1, Option.bind_none]

/-- **One step of the reader agrees with the grammar** (sec-match, sec-style-sheet-syntax-errors), at every
    place, for every text. -/
theorem next_agrees : ∀ (P : Place) (p : Nat), Pre S P p → Agrees S (Fails S P p) (next S (rn S) P p)
  | .sheet, p, _ => agree_sheet p
  | .item, p, _ => agree_item p
  | .atRule, _, h => agree_atRule h
  | .rule, p, _ => agree_rule p
  | .block, _, h => agree_block h
  | .rest, _, h => agree_rest h
  | .blockItem, p, _ => agree_blockItem p
  | .declaration, p, _ => agree_declaration p
  | .value, p, _ => agree_value p
  | .complex a, p, _ => agree_complex a p
  | .lead a, p, _ => agree_lead a p
  | .simple a, p, _ => agree_simple a p
  | .after a, p, _ => agree_after a p
  | .attribute, _, h => agree_attribute h
  | .flags, p, _ => agree_flags p
  | .arguments, _, h => agree_arguments h
  | .identifier, p, _ => agree_identifier p

end

end SvelteSyntax.Pkg17Styling02
