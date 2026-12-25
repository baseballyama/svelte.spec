/-
  Annex D.4 (SvelteSyntax), work package 17-styling-01: css.syntax.accept.

  `WellFormedSheet s` is the definition of sec-style-sheet-syntax: the text `s`, by itself, is
  matched in its entirety by `Css`. The theorems relate it to the component that contains the text
  as the content of a top-level `style` element (sec-style-element), whose production reads `Css`
  in the source text of the component and then requires `</style`:

  * `accept_in_source`, `component_accept`: a well-formed content before `</style` is the content
    that `StyleElement` reads, whatever follows, and the matching of the component goes on after
    the element;
  * `component_reject`: if no text before a `</style` is a well-formed style sheet, the component
    is not matched to its end.
-/
import SvelteSyntax.Pkg17Styling01CutRules

namespace SvelteSyntax.Pkg17Styling01

open SvelteSyntax SvelteCore Generated Pkg00Front01

/-- **A well-formed style sheet** (sec-style-sheet-syntax): a text that is matched in its entirety
    by the nonterminal `Css`, by itself. -/
def WellFormedSheet (s : List Nat) : Prop :=
  Match grammar s.toArray noExt (.ref NT.Css) 0 [] (some (s.length, []))

theorem wellFormed_iff (s : List Nat) : WellFormedSheet s ↔ run s.toArray (.ref 130) 0 = some s.length :=
  match_some (okE_ref rfl)

/-- Whether a text is a well-formed style sheet, as the executable decides it: the result of the
    interpreter of Match on `Css` (sec-style-sheet-syntax). -/
def wellFormedB (s : List Nat) : Bool :=
  match interp grammar s.toArray noExt (fuel s.length) (.ref NT.Css) 0 [] with
  | some (some (j, _, _)) => j == s.length
  | _ => false

/-- **The executable decides well-formedness** (sec-style-sheet-syntax). -/
theorem wellFormedB_iff (s : List Nat) : wellFormedB s = true ↔ WellFormedSheet s := by
  unfold wellFormedB WellFormedSheet
  cases h : interp grammar s.toArray noExt (fuel s.length) (.ref NT.Css) 0 [] with
  | none =>
    exact absurd h (interp_fuel s.toArray noExt (noExt_sound _) (by decide +kernel) (Nat.zero_le _) [] (by simp))
  | some r =>
    have hm := interp_sound_match h
    cases r with
    | none =>
      simp only [Bool.false_eq_true, false_iff]
      intro h'; cases hm.det h'
    | some p =>
      obtain ⟨j, Γ, ts⟩ := p
      have hΓ : Γ = [] := (transfer (X' := noExt) hm (by decide)).1 (j, Γ) rfl
      subst hΓ
      simp only [beq_iff_eq]
      constructor
      · rintro rfl; exact hm
      · intro h'
        have := hm.det h'
        simp [strip] at this; exact this

/-! ## The text of a range -/

/-- A closed expression reads the same in two texts that agree from two positions on (sec-match). -/
theorem shift_match {s T : Array Nat} {c : Nat} (hT : ∀ k, s[k]? = T[c + k]?) {X : Ext} {e : Expr}
    {i : Nat} {Γ : Env} {r : Option (Nat × Env)} (h : Match grammar s X e i Γ r) (he : closed e = true) :
    Match grammar T X e (c + i) Γ (r.map fun p => (c + p.1, p.2)) := by
  have lit : ∀ (ci : Bool) (l : List Nat) (k : Nat), litAt s ci l k = litAt T ci l (c + k) := by
    intro ci l
    induction l with
    | nil => intro k; rfl
    | cons a l ih => intro k; simp only [litAt, hT, ih]; rfl
  induction h with
  | lit =>
    rename_i l ci i Γ
    have : litStep T l ci (c + i) = (litStep s l ci i).map (c + ·) := by
      unfold litStep; rw [lit]; split <;> simp [Nat.add_assoc]
    simpa [this, Option.map_map, Function.comp_def] using
      (Match.lit (g := grammar) (S := T) (X := X) (cps := l) (ci := ci) (i := c + i) (Γ := Γ))
  | cls =>
    rename_i neg rs i Γ
    have : clsStep T neg rs (c + i) = (clsStep s neg rs i).map (c + ·) := by
      unfold clsStep; rw [hT]; split
      · split <;> simp [Nat.add_assoc]
      · rfl
    simpa [this, Option.map_map, Function.comp_def] using
      (Match.cls (g := grammar) (S := T) (X := X) (neg := neg) (rs := rs) (i := c + i) (Γ := Γ))
  | any =>
    rename_i i Γ
    have : anyStep T (c + i) = (anyStep s i).map (c + ·) := by
      have h := hT i
      cases hc : s[i]? with
      | none => rw [any_end hc, any_end (h ▸ hc)]; rfl
      | some d => rw [any_eq hc, any_eq (h ▸ hc)]; rfl
    simpa [this, Option.map_map, Function.comp_def] using
      (Match.any (g := grammar) (S := T) (X := X) (i := c + i) (Γ := Γ))
  | ext | backref => simp [closed] at he
  | capture => simp [closed] at he
  | ref hb _ ih =>
    have := Match.ref hb (ih (closed_rules _ he _ hb))
    simpa [Option.map_map, Function.comp_def] using this
  | seqFail _ ih =>
    simp only [closed, Bool.and_eq_true] at he
    exact .seqFail (ih he.1)
  | seqOk _ _ ih₁ ih₂ =>
    simp only [closed, Bool.and_eq_true] at he
    exact .seqOk (ih₁ he.1) (ih₂ he.2)
  | choiceOk _ ih =>
    simp only [closed, Bool.and_eq_true] at he
    exact .choiceOk (ih he.1)
  | choiceNext _ _ ih₁ ih₂ =>
    simp only [closed, Bool.and_eq_true] at he
    exact .choiceNext (ih₁ he.1) (ih₂ he.2)
  | optOk _ ih => exact .optOk (ih he)
  | optNone _ ih => exact .optNone (ih he)
  | starDone _ ih => exact .starDone (ih he)
  | starStep _ _ ih₁ ih₂ => exact .starStep (ih₁ he) (ih₂ he)
  | plus _ ih => exact .plus (ih (by simpa [closed] using he))
  | and _ ih =>
    have := Match.and (ih he)
    simpa [Option.map_map, Function.comp_def] using this
  | not _ ih =>
    rename_i r _
    have := Match.not (ih he)
    cases r <;> simpa using this

/-- `run` in a text and in its part from `c` on (sec-match). -/
theorem run_shift {s T : Array Nat} {c : Nat} (hT : ∀ k, s[k]? = T[c + k]?) {e : Expr} (ho : okE e = true)
    (i : Nat) : run T e (c + i) = (run s e i).map (c + ·) := by
  have hc : closed e = true := by simp only [okE, Bool.and_eq_true] at ho; exact ho.1.1
  have := shift_match hT (of_run (S := s) ho i) hc
  apply run_of ho
  cases h : run s e i <;> simpa [h] using this

/-! ## The last code point of a style sheet -/

/-- A style sheet does not end in `\` (sec-style-sheet-syntax-top): it ends in white space, in a
    comment, in `<!--` or `-->`, or in the `}` or `;` of its last item. -/
theorem last_css {S : Array Nat} {i j : Nat} (h : run S (.ref 130) i = some j) :
    ∀ k, i ≤ k → k + 1 = j → S[k]? ≠ some 92 := by
  -- `Ok i j`: nothing was matched, or the last code point is not `\`
  let Ok : Nat → Nat → Prop := fun i j => i = j ∨ (i < j ∧ S[j - 1]? ≠ some 92)
  have trans : ∀ {i j k}, Ok i j → Ok j k → Ok i k := by
    intro i j k h1 h2
    rcases h2 with rfl | h2
    · exact h1
    · right; refine ⟨?_, h2.2⟩
      rcases h1 with rfl | h1
      · exact h2.1
      · omega
  have ofc : ∀ {i j c}, i < j → S[j - 1]? = some c → c ≠ 92 → Ok i j := by
    intro i j c h1 h2 h3
    refine .inr ⟨h1, ?_⟩
    rw [h2]; simpa using h3
  have ws : ∀ {i j}, run S (.ref 0) i = some j → Ok i j := by
    intro i j h
    obtain ⟨h1, h2, _⟩ := (ws_iff _ _).mp h
    rcases Nat.lt_or_eq_of_le h1 with hlt | rfl
    · obtain ⟨c, hc, hw⟩ := wsAt_iff.mp (h2 (j - 1) (by omega) (by omega))
      refine ofc hlt hc ?_
      rintro rfl; revert hw; decide
    · exact .inl rfl
  have steps : ∀ {f : Nat → Option Nat} {i j}, (∀ i j, f i = some j → Ok i j) → Steps f i j → Ok i j := by
    intro f i j hf hs
    induction hs with
    | refl => exact .inl rfl
    | step h1 _ ih => exact trans (hf _ _ h1) ih
  have cmt : ∀ {i j}, run S (.ref 134) i = some j → Ok i j := by
    intro i j h
    have hlt := run_lt (a := .ref 134) (by decide +kernel) h
    rw [r134] at h
    obtain ⟨p, _, h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨q, _, h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨_, h2, rfl⟩ := lit2_some.mp h
    exact ofc hlt h2 (by decide)
  have lit4 : ∀ {i j}, litStep S [60, 33, 45, 45] false i = some j → Ok i j := by
    intro i j h
    unfold litStep at h
    split at h
    · rename_i h1
      cases h
      simp only [litAt] at h1
      refine ofc (c := 45) (by simp) ?_ (by decide)
      have e : i + [60, 33, 45, 45].length - 1 = i + 1 + 1 + 1 := by simp only [List.length_cons, List.length_nil]; omega
      rw [e]
      cases h4 : S[i + 1 + 1 + 1]? with
      | none => simp [h4] at h1; repeat (split at h1 <;> simp at h1)
      | some d => simp [h4] at h1; repeat (split at h1 <;> simp_all)
    · cases h
  have lit3 : ∀ {i j}, litStep S [45, 45, 62] false i = some j → Ok i j := by
    intro i j h
    unfold litStep at h
    split at h
    · rename_i h1
      cases h
      simp only [litAt] at h1
      refine ofc (c := 62) (by simp) ?_ (by decide)
      have e : i + [45, 45, 62].length - 1 = i + 1 + 1 := by simp only [List.length_cons, List.length_nil]; omega
      rw [e]
      cases h4 : S[i + 1 + 1]? with
      | none => simp [h4] at h1; repeat (split at h1 <;> simp at h1)
      | some d => simp [h4] at h1; repeat (split at h1 <;> simp_all)
    · cases h
  have top : ∀ {i j}, run S (.ref 131) i = some j → Ok i j := by
    intro i j h
    rw [r131] at h
    obtain ⟨p, hp, h⟩ := Option.bind_eq_some_iff.mp h
    refine trans (ws hp) (steps (fun i j h => ?_) ((star_iff (by decide +kernel) _ _).mp h).1)
    rw [op131_eq] at h
    obtain ⟨q, hq, h⟩ := Option.bind_eq_some_iff.mp h
    refine trans ?_ (ws h)
    rcases Option.or_eq_some_iff.mp hq with hq | ⟨_, hq⟩
    · exact cmt hq
    · rcases Option.or_eq_some_iff.mp hq with hq | ⟨_, hq⟩
      · exact lit4 hq
      · exact lit3 hq
  have blk : ∀ {i j}, run S (.ref 137) i = some j → i < j ∧ S[j - 1]? = some 125 := by
    intro i j h
    rw [r137] at h
    obtain ⟨p, hp, h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨_, rfl⟩ := ch_some.mp hp
    obtain ⟨q, hq, h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨r, hr, h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨h1, rfl⟩ := ch_some.mp h
    have := run_le (by decide +kernel) hq
    have := run_le (by decide +kernel) hr
    exact ⟨by omega, by simpa using h1⟩
  have item : ∀ {i j}, run S (.ref 132) i = some j → Ok i j := by
    intro i j h
    have hlt : i < j := by
      have ho : okE (.star (.ref 132)) = true := by decide +kernel
      exact run_lt ho h
    rw [r132] at h
    rcases Option.or_eq_some_iff.mp h with h | ⟨_, h⟩
    · rw [r135] at h
      obtain ⟨p, _, h⟩ := Option.bind_eq_some_iff.mp h
      obtain ⟨q, _, h⟩ := Option.bind_eq_some_iff.mp h
      obtain ⟨r, _, h⟩ := Option.bind_eq_some_iff.mp h
      rcases Option.or_eq_some_iff.mp h with h | ⟨_, h⟩
      · exact ofc hlt (blk h).2 (by decide)
      · obtain ⟨h1, rfl⟩ := ch_some.mp h
        exact ofc hlt h1 (by decide)
    · rw [r136] at h
      obtain ⟨p, _, h⟩ := Option.bind_eq_some_iff.mp h
      exact ofc hlt (blk h).2 (by decide)
  have all : Ok i j := by
    rw [r130] at h
    obtain ⟨p, hp, h⟩ := Option.bind_eq_some_iff.mp h
    refine trans (top hp) (steps (fun i j h => ?_) ((star_iff (by decide +kernel) _ _).mp h).1)
    rw [op130_eq] at h
    obtain ⟨q, hq, h⟩ := Option.bind_eq_some_iff.mp h
    exact trans (item hq) (top h)
  intro k hk hkj
  rcases all with rfl | ⟨_, h2⟩
  · omega
  · subst hkj; simpa using h2

/-! ## The content in the source text -/

/-- `</` occurs at `m`, as at the start of an end tag (sec-style-element). -/
def EndAtTag (T : Array Nat) (m : Nat) : Prop := T[m]? = some 60 ∧ T[m + 1]? = some 47

theorem sub_get {T : Array Nat} {c m k : Nat} : (T.extract c m)[k]? = if c + k < m then T[c + k]? else none := by
  rw [Array.getElem?_extract]
  split <;> split <;> first | rfl | (exfalso; omega) | skip
  rename_i h1 h2
  have : T.size ≤ c + k := by omega
  simp [Array.getElem?_eq_none this]

theorem cut_of {T : Array Nat} {c m : Nat} (hcm : c ≤ m) (ht : EndAtTag T m)
    (nb : ∀ k, c ≤ k → k + 1 = m → T[k]? ≠ some 92) :
    Cut (T.extract c m) (T.extract c T.size) (m - c) := by
  have hm := lt_of_getElem? ht.1
  have hm1 := lt_of_getElem? ht.2
  have e : ∀ k, (T.extract c T.size)[k]? = T[c + k]? := by
    intro k; rw [sub_get]; split
    · rfl
    · rename_i h; rw [Array.getElem?_eq_none (by omega)]
  refine ⟨by simp; omega, fun k hk => ?_, ?_, ?_, fun k hk => ?_⟩
  · rw [e, sub_get]; simp; omega
  · rw [e, show c + (m - c) = m by omega]; exact ht.1
  · rw [e, show c + (m - c + 1) = m + 1 by omega]; exact ht.2
  · rw [e]; exact nb _ (by omega) (by omega)

theorem slice_wf {T : Array Nat} {c m : Nat} (hcm : c ≤ m) (hm : m ≤ T.size) :
    WellFormedSheet (slice T c m) ↔ run (T.extract c m) (.ref 130) 0 = some (m - c) := by
  rw [wellFormed_iff]
  unfold slice
  have h1 : (T.extract c m).toList.toArray = T.extract c m := Array.toArray_toList
  have h2 : (T.extract c m).toList.length = m - c := by simp; omega
  rw [h1, h2]

theorem run_tail (T : Array Nat) (c : Nat) :
    run T (.ref 130) c = (run (T.extract c T.size) (.ref 130) 0).map (c + ·) := by
  refine run_shift (c := c) (i := 0) (fun k => ?_) (by decide +kernel)
  rw [sub_get]; split
  · rfl
  · rename_i h; rw [Array.getElem?_eq_none (by omega)]

/-- **A well-formed content is read as such in the source text** (css.syntax.accept): if the text
    of `T` from `c` to `m`, by itself, is a well-formed style sheet, and an end tag begins at `m`,
    then `Css` matched at `c` in `T` ends at `m`, whatever follows `m`. -/
theorem accept_in_source {T : Array Nat} {c m : Nat} (hcm : c ≤ m) (ht : EndAtTag T m)
    (h : WellFormedSheet (slice T c m)) : run T (.ref 130) c = some m := by
  have hm := Nat.le_of_lt (lt_of_getElem? ht.1)
  have h := (slice_wf hcm hm).mp h
  have C := cut_of hcm ht fun k hk hk1 => by
    have := last_css h (k - c) (Nat.zero_le _) (by omega)
    rw [sub_get] at this
    rw [show c + (k - c) = k by omega] at this
    simpa [show k < m by omega] using this
  rw [run_tail, (cut_iff C (Nat.zero_le _)).1 h]
  simp; omega

/-- **Only a well-formed content is read** (css.syntax.accept): if `Css` matched at `c` in the
    source text ends at the end tag at `m`, then the text from `c` to `m` is, by itself, a
    well-formed style sheet, provided that no value of the content reaches over the end tag. -/
theorem only_well_formed {T : Array Nat} {c m : Nat} (hcm : c ≤ m) (ht : EndAtTag T m)
    (hN : ∀ i j, c ≤ i → i ≤ m → run T (.ref 142) i = some j → j ≤ m)
    (h : run T (.ref 130) c = some m) : WellFormedSheet (slice T c m) := by
  have hm := Nat.le_of_lt (lt_of_getElem? ht.1)
  have C := cut_of hcm ht fun k hk hk1 => last_css h k hk hk1
  rw [slice_wf hcm hm]
  refine (cut_iff C (Nat.zero_le _)).2 (fun i j hi hj => ?_) ?_
  · have e := run_shift (s := T.extract c T.size) (T := T) (c := c) (e := .ref 142) (fun k => by
      rw [sub_get]; split
      · rfl
      · rename_i h; rw [Array.getElem?_eq_none (by omega)]) (by decide +kernel) i
    rw [hj] at e
    have := hN (c + i) (c + j) (by omega) (by omega) e
    omega
  · rw [run_tail] at h
    obtain ⟨p, hp, he⟩ := Option.map_eq_some_iff.mp h
    rw [hp]; simp only [Option.some.injEq]; omega

/-! ## The `style` element in a component -/

/-- The start tag of a top-level `style` element, up to and including its `>` (`StyleElement`,
    sec-style-element). -/
def styleStart : Expr :=
  .seq (.lit [60, 115, 116, 121, 108, 101] false) (.seq (.not (.ref 8)) (.seq (.ref 0)
    (.seq (.star op13) (.lit [62] false))))

/-- The end tag of a top-level `style` element (`StyleElement`, sec-style-element). -/
def styleEnd : Expr :=
  .seq (.lit [60, 47, 115, 116, 121, 108, 101] false) (.opt (.seq (.ref 0) (.lit [62] false)))

theorem styleStart_eq {S : Array Nat} (i : Nat) : run S styleStart i =
    (litStep S [60, 115, 116, 121, 108, 101] false i).bind fun i =>
      (if (run S (.ref 8) i) = none then some i else none).bind fun i => (run S (.ref 0) i).bind fun i =>
        (run S (.star op13) i).bind fun i => ch S 62 i := by
  unfold styleStart
  simp (disch := decide +kernel) only [run_seq', run_not, run_lit1, run_lit2]

/-- `StyleElement` is its start tag, `Css` and its end tag (sec-style-element). -/
theorem style_parts {S : Array Nat} (i : Nat) : run S (.ref 13) i =
    (run S styleStart i).bind fun c => (run S (.ref 130) c).bind fun m => run S styleEnd m := by
  rw [r13, styleStart_eq]
  have e : ∀ m, run S styleEnd m = (litStep S [60, 47, 115, 116, 121, 108, 101] false m).bind fun i =>
      ((run S (.ref 0) i).bind fun i => ch S 62 i).or (some i) := by
    intro m; unfold styleEnd
    simp (disch := decide +kernel) only [run_seq', run_opt, run_lit1, run_lit2]
  simp only [e, Option.bind_assoc]

theorem lit_get {S : Array Nat} : ∀ {l : List Nat} {i j : Nat}, litStep S l false i = some j →
    ∀ k, k < l.length → S[i + k]? = l[k]? := by
  intro l
  induction l with
  | nil => intro i j _ k hk; simp at hk
  | cons a l ih =>
    intro i j h k hk
    unfold litStep at h
    split at h
    case isFalse => cases h
    case isTrue h1 =>
      unfold litAt at h1
      split at h1
      · rename_i d hd
        simp only [Bool.false_eq_true, ite_false, Bool.and_eq_true, beq_iff_eq] at h1
        cases k with
        | zero => simpa [h1.1] using hd
        | succ k =>
          have h2 : litStep S l false (i + 1) = some (i + 1 + l.length) := by unfold litStep; simp [h1.2]
          have := ih h2 k (by simpa using hk)
          simpa [Nat.add_assoc, Nat.add_comm 1 k] using this
      · cases h1

theorem styleEnd_tag {S : Array Nat} {m j : Nat} (h : run S styleEnd m = some j) : EndAtTag S m := by
  unfold styleEnd at h
  rw [run_seq (by decide +kernel)] at h
  obtain ⟨p, hp, _⟩ := Option.bind_eq_some_iff.mp h
  rw [run_lit] at hp
  exact ⟨by simpa using lit_get hp 0 (by simp), by simpa using lit_get hp 1 (by simp)⟩

/-- The operand of the repetition of `Component` (sec-component-syntax). -/
def componentItem : Expr := .choice (.ref 9) (.choice (.ref 13) (.seq (.not (.ref 7)) (.ref 16)))

theorem component_rule : grammar.rules[goal]? = some (.star componentItem) := by decide +kernel

/-- `ItemsTo T X i j`: scripts, style elements and nodes, one after the other, from `i` to `j`: the
    part of the component before a top-level element (sec-component-syntax). -/
inductive ItemsTo (T : Array Nat) (X : Ext) : Nat → Nat → Prop
  | refl {i} : ItemsTo T X i i
  | step {i j k} : Match grammar T X componentItem i [] (some (j, [])) → ItemsTo T X j k → ItemsTo T X i k

theorem items_star {T : Array Nat} {X : Ext} {i j : Nat} (h : ItemsTo T X i j) (r : Option (Nat × Env)) :
    Match grammar T X (.star componentItem) i [] r ↔ Match grammar T X (.star componentItem) j [] r := by
  induction h with
  | refl => exact Iff.rfl
  | step h1 _ ih =>
    rw [← ih]
    constructor
    · intro h
      cases h with
      | starDone h2 => cases h1.det h2
      | starStep h2 h3 => cases h1.det h2; exact h3
    · exact .starStep h1

theorem ref_env {T : Array Nat} {X : Ext} {n i : Nat} {Γ : Env} {r : Option (Nat × Env)}
    (h : Match grammar T X (.ref n) i Γ r) :
    ∃ b r', grammar.rules[n]? = some b ∧ Match grammar T X b i Γ r' ∧ r = r'.map fun p => (p.1, Γ) := by
  generalize he : Expr.ref n = e at h
  cases h <;> cases he
  exact ⟨_, _, by assumption, by assumption, rfl⟩

theorem not_env {T : Array Nat} {X : Ext} {e : Expr} {i : Nat} {Γ : Env} {p : Nat × Env}
    (h : Match grammar T X (.not e) i Γ (some p)) : p = (i, Γ) := by
  generalize he : Expr.not e = e' at h
  generalize hr : some p = r at h
  cases h <;> cases he
  split at hr <;> cases hr
  rfl

/-- The component is the repetition of its items (sec-component-syntax). -/
theorem component_star {T : Array Nat} {X : Ext} {k : Nat} :
    Match grammar T X (.ref goal) 0 [] (some (k, [])) ↔
      Match grammar T X (.star componentItem) 0 [] (some (k, [])) := by
  have env1 : ∀ {n i Γ p}, Match grammar T X (.ref n) i Γ (some p) → p.2 = Γ := by
    intro n i Γ p h
    obtain ⟨_, r', _, _, h⟩ := ref_env h
    obtain ⟨q, _, rfl⟩ := Option.map_eq_some_iff.mp h.symm
    rfl
  have envs : ∀ e i Γ r, Match grammar T X e i Γ r → e = .star componentItem → Γ = [] →
      ∀ p, r = some p → p.2 = [] := by
    intro e i Γ r h
    induction h with
    | starDone => intro _ hΓ p hp; cases hp; exact hΓ
    | starStep h1 _ _ ih =>
      intro he hΓ p hp
      cases he; subst hΓ
      refine ih rfl ?_ p hp
      cases h1 with
      | choiceOk h1 => exact env1 h1
      | choiceNext _ h1 =>
        cases h1 with
        | choiceOk h1 => exact env1 h1
        | choiceNext _ h1 =>
          cases h1 with
          | seqOk h1 h2 =>
            have := not_env h1
            cases this
            exact env1 h2
    | _ => intro he; cases he
  constructor
  · intro h
    obtain ⟨b, r, hb, h1, he⟩ := ref_env h
    rw [component_rule] at hb; cases hb
    cases r with
    | none => cases he
    | some p =>
      have := envs _ _ _ _ h1 rfl rfl p rfl
      obtain ⟨a, Γ⟩ := p
      simp only at this; subst this
      simp at he; subst he; exact h1
  · intro h
    exact Match.ref component_rule h

/-- At the end of the source text, the component has no further item (sec-component-syntax). -/
theorem component_end {T : Array Nat} {X : Ext} (hX : ExtSound External.mayBeEmpty T X) (k : Nat) :
    Match grammar T X (.star componentItem) T.size [] (some (k, [])) ↔ k = T.size := by
  have hrep := grammar_wellFormed.noNullableRepetition _ _ component_rule
  have hrefs := grammar_wellFormed.refsDefined _ _ component_rule
  obtain ⟨rank, hrank⟩ := grammar_wellFormed.noLeftRecursion
  obtain ⟨r, hr⟩ := total_aux grammar_wellFormed.refsDefined grammar_wellFormed.noNullableRepetition rank hrank
    hX (T.size - T.size) T.size rfl (Nat.le_refl _) (boundBelow rank grammar.rules.size) componentItem hrefs hrep.2
    (fun m hm => lt_boundBelow rank (hm.lt_size hrefs)) []
  have hnone : r = none := by
    cases r with
    | none => rfl
    | some p =>
      obtain ⟨j, Γ⟩ := p
      have h1 := hr.le hX rfl
      have h2 := hr.bound hX (Nat.le_refl _) rfl
      obtain rfl : j = T.size := Nat.le_antisymm h2 h1
      exact absurd (hr.nullable hX rfl) hrep.1
  subst hnone
  constructor
  · intro h
    have := h.det (.starDone hr); cases this; rfl
  · rintro rfl; exact .starDone hr

/-- At the start tag of a `style` element, the item of the component is that `style` element: it is
    neither a script nor a node (sec-component-syntax, `ComponentRawTextStart`). -/
theorem style_item {T : Array Nat} {X : Ext} {i c : Nat} (hs : run T styleStart i = some c)
    (r : Option Nat) (h : run T (.ref 13) i = r) :
    Match grammar T X componentItem i [] (r.map (·, [])) := by
  rw [styleStart_eq] at hs
  obtain ⟨p, hp, hs⟩ := Option.bind_eq_some_iff.mp hs
  obtain ⟨q, hq, _⟩ := Option.bind_eq_some_iff.mp hs
  have g := lit_get hp
  have g0 : T[i]? = some 60 := by simpa using g 0 (by simp)
  have g1 : T[i + 1]? = some 115 := by simpa using g 1 (by simp)
  have g2 : T[i + 2]? = some 116 := by simpa using g 2 (by simp)
  have g3 : T[i + 3]? = some 121 := by simpa using g 3 (by simp)
  have g4 : T[i + 4]? = some 108 := by simpa using g 4 (by simp)
  have g5 : T[i + 5]? = some 101 := by simpa using g 5 (by simp)
  have h9 : Match grammar T X (.ref 9) i [] none := by
    have hl : litStep T [60, 115, 99, 114, 105, 112, 116] false i = none := by
      simp [litStep, litAt, g0, g1, g2]
    have : Match grammar T X (.lit [60, 115, 99, 114, 105, 112, 116] false) i [] none := by
      have := Match.lit (g := grammar) (S := T) (X := X) (cps := [60, 115, 99, 114, 105, 112, 116]) (ci := false) (i := i) (Γ := [])
      simpa [hl] using this
    exact Match.ref (r := none) (b := rule9) (by decide +kernel) (.seqFail this)
  have hpi : p = i + 6 := by
    unfold litStep at hp; split at hp
    · exact (Option.some.inj hp).symm
    · cases hp
  subst hpi
  have h7 : run T (.ref 7) i ≠ none := by
    have h8 : run T (.ref 8) (i + 6) = none := by
      by_cases h : run T (.ref 8) (i + 6) = none
      · exact h
      · simp [h] at hq
    rw [r7]
    simp [ch, g0, litStep, litAt, g1, g2, g3, g4, g5, h8]
  refine .choiceNext h9 ?_
  have h13 : Match grammar T X (.ref 13) i [] (r.map (·, [])) := by
    rw [match_iff (okE_ref rfl), h]
  cases r with
  | some j => exact .choiceOk h13
  | none =>
    refine .choiceNext h13 (.seqFail ?_)
    have : run T (.not (.ref 7)) i = none := by rw [run_not (by decide +kernel), ite_eq_right h7]
    exact (match_none (by decide +kernel)).mpr this

/-- **A component is matched to its end at a `style` element exactly when `Css`, read from the end
    of its start tag, ends at an end tag, and the rest of the component is matched**
    (css.syntax.accept, sec-style-element, sec-component-syntax): `i` is a position that the
    component reaches, `c` the end of the start tag there. -/
theorem component_at_style {T : Array Nat} {X : Ext} {i c : Nat} (hi : ItemsTo T X 0 i)
    (hs : run T styleStart i = some c) (k : Nat) (hk : i < k) :
    Match grammar T X (.ref goal) 0 [] (some (k, [])) ↔
      ∃ m j, run T (.ref 130) c = some m ∧ run T styleEnd m = some j ∧
        Match grammar T X (.star componentItem) j [] (some (k, [])) := by
  rw [component_star, items_star hi]
  have hp := style_parts (S := T) i
  rw [hs] at hp
  simp only [Option.bind_some] at hp
  constructor
  · intro h
    generalize hr : some (k, ([] : Env)) = r at h
    cases h with
    | starDone h1 => cases hr; omega
    | starStep h1 h2 =>
      subst hr
      have h3 := style_item (X := X) hs _ rfl
      have h4 := h1.det h3
      cases h13 : run T (.ref 13) i with
      | none => rw [h13] at h4; cases h4
      | some j =>
        rw [h13] at h4; cases h4
        rw [h13] at hp
        obtain ⟨m, hm, he⟩ := Option.bind_eq_some_iff.mp hp.symm
        exact ⟨m, _, hm, he, h2⟩
  · rintro ⟨m, j, hm, he, h⟩
    rw [hm] at hp; simp only [Option.bind_some, he] at hp
    exact .starStep (style_item (X := X) hs (some j) hp) h

/-- **A well-formed content is accepted** (css.syntax.accept): for every source text in which a
    top-level `style` element begins at a position that the component reaches, if the text between
    the end of its start tag and an end tag is a well-formed style sheet, the component is matched
    up to `k` exactly when what follows the element is. In particular, the content never makes the
    component fail. -/
theorem component_accept {T : Array Nat} {X : Ext} {i c m j : Nat} (hi : ItemsTo T X 0 i)
    (hs : run T styleStart i = some c) (hcm : c ≤ m) (he : run T styleEnd m = some j)
    (hw : WellFormedSheet (slice T c m)) (k : Nat) (hk : i < k) :
    Match grammar T X (.ref goal) 0 [] (some (k, [])) ↔
      Match grammar T X (.star componentItem) j [] (some (k, [])) := by
  have hm := accept_in_source hcm (styleEnd_tag he) hw
  rw [component_at_style hi hs k hk]
  constructor
  · rintro ⟨m', j', h1, h2, h3⟩
    rw [hm] at h1; cases h1
    rw [he] at h2; cases h2; exact h3
  · exact fun h => ⟨m, j, hm, he, h⟩

/-- **A content that is not well formed is rejected** (css.syntax.accept): for every source text in
    which a top-level `style` element begins at a position that the component reaches, if no text
    between the end of its start tag and an end tag is a well-formed style sheet, the component is
    not matched beyond the start of the element, so a source text with this element is a syntax
    error. The hypothesis `hN` leaves out the source texts in which the text after an end tag
    finishes a comment, a string or a URL that the content before it does not finish
    (`Examples.crossing`): the grammar accepts them, although the content is not a well-formed
    style sheet by itself. -/
theorem component_reject {T : Array Nat} {X : Ext} {i c : Nat} (hi : ItemsTo T X 0 i)
    (hs : run T styleStart i = some c)
    (hN : ∀ m, EndAtTag T m → ∀ a b, c ≤ a → a ≤ m → run T (.ref 142) a = some b → b ≤ m)
    (hw : ∀ m, c ≤ m → (run T styleEnd m).isSome → ¬ WellFormedSheet (slice T c m)) (k : Nat) (hk : i < k) :
    ¬ Match grammar T X (.ref goal) 0 [] (some (k, [])) := by
  rw [component_at_style hi hs k hk]
  rintro ⟨m, j, h1, h2, _⟩
  have hcm := run_le (by decide +kernel) h1
  have ht := styleEnd_tag h2
  exact hw m hcm (by rw [h2]; rfl) (only_well_formed hcm ht (hN m ht) h1)

/-- After a position with none of `;`, `{`, `}` behind it, no value ends: the hypothesis of
    `component_reject` holds for every end tag that no such code point follows
    (sec-style-sheet-syntax-values). -/
theorem noCross_of_inert {T : Array Nat} {m : Nat}
    (h : ∀ k d, m < k → T[k]? = some d → d ∉ [59, 123, 125]) {a b : Nat} (hv : run T (.ref 142) a = some b) :
    b ≤ m := by
  rw [r142] at hv
  obtain ⟨p, _, hv⟩ := Option.bind_eq_some_iff.mp hv
  obtain ⟨q, hq, rfl⟩ := Option.map_eq_some_iff.mp hv
  obtain ⟨d, h1, h2, _⟩ := cls_some.mp hq
  by_cases hp : p ≤ m
  · exact hp
  · exfalso
    refine h p d (by omega) h1 ?_
    simp only [inRanges, List.any_cons, List.any_nil, Bool.or_false, bne_iff_ne, ne_eq,
      Bool.not_eq_false, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at h2
    simp only [List.mem_cons, List.not_mem_nil, or_false]; omega

/-! ## A component with one `style` element -/

/-- The source text `<style>s</style>` (sec-style-element). -/
def styleSource (s : List Nat) : List Nat :=
  [60, 115, 116, 121, 108, 101, 62] ++ s ++ [60, 47, 115, 116, 121, 108, 101, 62]

/-- `</style` occurs in `s` at `k`. -/
def endTagIn (s : List Nat) (k : Nat) : Prop := [60, 47, 115, 116, 121, 108, 101] <+: s.drop k

theorem source_get (s : List Nat) (k : Nat) :
    (styleSource s).toArray[k]? = if k < 7 then [60, 115, 116, 121, 108, 101, 62][k]? else
      if k < 7 + s.length then s[k - 7]? else [60, 47, 115, 116, 121, 108, 101, 62][k - 7 - s.length]? := by
  simp only [styleSource, List.getElem?_toArray]
  split
  · rw [List.append_assoc, List.getElem?_append_left (by simpa using by assumption)]
  · rename_i h
    split
    · rename_i h2
      rw [List.append_assoc, List.getElem?_append_right (by simp; omega), List.getElem?_append_left (by simp; omega)]
      simp
    · rename_i h2
      rw [List.getElem?_append_right (by simp; omega)]
      congr 1; simp; omega

theorem litAt_of {S : Array Nat} : ∀ (l : List Nat) (i : Nat), (∀ k, k < l.length → S[i + k]? = l[k]?) →
    litAt S false l i = true
  | [], _, _ => rfl
  | a :: l, i, h => by
    have h0 := h 0 (by simp)
    simp only [Nat.add_zero, List.getElem?_cons_zero] at h0
    unfold litAt
    rw [h0]
    simp only [Bool.false_eq_true, ite_false, beq_self_eq_true, Bool.true_and]
    refine litAt_of l (i + 1) fun k hk => ?_
    have := h (k + 1) (by simpa using hk)
    simpa [Nat.add_assoc, Nat.add_comm 1 k] using this

/-- **The content of a top-level `style` element is accepted exactly when it is a well-formed style
    sheet** (css.syntax.accept), for every content without an end tag inside it: the component
    `<style>s</style>` is matched to its end if and only if `s`, by itself, is matched in its
    entirety by `Css`. `component_accept` and `component_reject` state both directions for a
    `style` element anywhere in a component and for contents that contain `</style`. -/
theorem style_content_accept (s : List Nat) (hno : ∀ k, ¬ endTagIn s k) (X : Ext)
    (hX : ExtSound External.mayBeEmpty (styleSource s).toArray X) :
    Match grammar (styleSource s).toArray X (.ref goal) 0 [] (some ((styleSource s).length, [])) ↔
      WellFormedSheet s := by
  have hlen : (styleSource s).length = s.length + 15 := by simp [styleSource]
  have hsz : (styleSource s).toArray.size = s.length + 15 := by simp [hlen]
  have get := source_get s
  generalize hT : (styleSource s).toArray = T at *
  -- the start tag
  have hs : run T styleStart 0 = some 7 := by
    have h0 : ∀ k, k < 7 → T[k]? = [60, 115, 116, 121, 108, 101, 62][k]? := fun k hk => by rw [get]; simp [hk]
    have g6 : T[6]? = some 62 := h0 6 (by omega)
    rw [styleStart_eq]
    have e1 : litStep T [60, 115, 116, 121, 108, 101] false 0 = some 6 := by
      unfold litStep
      rw [litAt_of _ 0 fun k hk => by
        simp only [List.length_cons, List.length_nil] at hk
        rw [Nat.zero_add, h0 k (by omega)]
        rcases (show k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5 by omega) with rfl | rfl | rfl | rfl | rfl | rfl <;> rfl]
      rfl
    have e2 : run T (.ref 8) 6 = none := by rw [r8]; simp [clsStep, g6, inRanges]
    have e3 : run T (.ref 0) 6 = some 6 := ws_self (not_ws g6 (by decide))
    have e4 : run T (.star op13) 6 = some 6 := by
      rw [run_star (by decide +kernel), op13_eq, r10, r11, run_cls]; simp [clsStep, g6, inRanges]
    simp only [e1, e2, e3, e4, Option.bind_some, ite_true]
    exact ch_eq g6
  -- the end tag
  have hend : ∀ k, k < 8 → T[7 + s.length + k]? = [60, 47, 115, 116, 121, 108, 101, 62][k]? := by
    intro k hk; rw [get]
    rw [ite_eq_right (by omega), ite_eq_right (by omega)]
    congr 1; omega
  have he : run T styleEnd (7 + s.length) = some (s.length + 15) := by
    unfold styleEnd
    rw [run_seq (by decide +kernel), run_lit]
    have e1 : litStep T [60, 47, 115, 116, 121, 108, 101] false (7 + s.length) = some (7 + s.length + 7) := by
      unfold litStep
      rw [litAt_of _ _ fun k hk => by
        simp only [List.length_cons, List.length_nil] at hk
        rw [hend k (by omega)]
        rcases (show k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5 ∨ k = 6 by omega) with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rfl]
      rfl
    have g7 : T[7 + s.length + 7]? = some 62 := hend 7 (by omega)
    rw [e1]; simp only [Option.bind_some]
    rw [run_opt (by decide +kernel), run_seq (by decide +kernel), ws_self (not_ws g7 (by decide))]
    simp only [Option.bind_some]
    rw [run_lit1, ch_eq g7]
    simp; omega
  have hslice : slice T 7 (7 + s.length) = s := by
    apply List.ext_getElem?
    intro k
    unfold slice
    rw [Array.getElem?_toList, sub_get]
    split
    · rw [get, ite_eq_right (by omega), ite_eq_left (by omega)]; congr 1; omega
    · rw [List.getElem?_eq_none (by omega)]
  have hdone : ∀ k, Match grammar T X (.star componentItem) (s.length + 15) [] (some (k, [])) ↔ k = s.length + 15 := by
    -- nothing follows the element
    intro k
    rw [← hsz]; exact component_end hX k
  rw [hlen]
  constructor
  · intro h
    obtain ⟨m, j, h1, h2, h3⟩ := (component_at_style .refl hs _ (by omega)).mp h
    have h7m := run_le (by decide +kernel) h1
    have ht := styleEnd_tag h2
    -- the end tag that was found is the last one
    have hm : m = 7 + s.length := by
      have hg := h2
      unfold styleEnd at hg
      rw [run_seq (by decide +kernel), run_lit] at hg
      obtain ⟨p, hp, _⟩ := Option.bind_eq_some_iff.mp hg
      have g := lit_get hp
      simp only [List.length_cons, List.length_nil] at g
      rcases Nat.lt_or_ge m (7 + s.length) with hlt | hge
      · exfalso
        have inside : ∀ k, k < 7 → m + k < 7 + s.length := by
          intro k hk
          rcases Nat.lt_or_ge (m + k) (7 + s.length) with h | h
          · exact h
          · exfalso
            have h4 := g (7 + s.length - m) (by omega)
            rw [show m + (7 + s.length - m) = 7 + s.length + 0 by omega, hend 0 (by omega)] at h4
            obtain ⟨d, hd⟩ : ∃ d, 7 + s.length - m = d := ⟨_, rfl⟩
            rw [hd] at h4
            rcases (show d = 1 ∨ d = 2 ∨ d = 3 ∨ d = 4 ∨ d = 5 ∨ d = 6 by omega) with rfl | rfl | rfl | rfl | rfl | rfl <;> simp at h4
        refine hno (m - 7) ?_
        unfold endTagIn
        rw [List.prefix_iff_getElem?]
        intro k hk
        simp only [List.length_cons, List.length_nil] at hk
        have h4 := g k (by omega)
        rw [get, ite_eq_right (by omega), ite_eq_left (inside k (by omega))] at h4
        rw [List.getElem?_drop, show m - 7 + k = m + k - 7 by omega, h4]
        rw [List.getElem?_eq_getElem (by simpa using hk)]
      · rcases Nat.lt_or_eq_of_le hge with hlt | rfl
        · exfalso
          have h4 := g 0 (by omega)
          rw [Nat.add_zero] at h4
          have hms := lt_of_getElem? (h4.trans rfl)
          rw [hsz] at hms
          have h5 := hend (m - 7 - s.length) (by omega)
          rw [show 7 + s.length + (m - 7 - s.length) = m by omega, h4] at h5
          obtain ⟨d, hd⟩ : ∃ d, m - 7 - s.length = d := ⟨_, rfl⟩
          rw [hd] at h5
          rcases (show d = 1 ∨ d = 2 ∨ d = 3 ∨ d = 4 ∨ d = 5 ∨ d = 6 ∨ d = 7 by omega) with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp at h5
        · rfl
    subst hm
    rw [← hslice]
    refine only_well_formed h7m ht (fun a b _ _ hv => noCross_of_inert (fun k d hk hd => ?_) hv) h1
    have hks := lt_of_getElem? hd
    rw [hsz] at hks
    have h5 := hend (k - 7 - s.length) (by omega)
    rw [show 7 + s.length + (k - 7 - s.length) = k by omega, hd] at h5
    obtain ⟨d', hd'⟩ : ∃ d', k - 7 - s.length = d' := ⟨_, rfl⟩
    rw [hd'] at h5
    rcases (show d' = 1 ∨ d' = 2 ∨ d' = 3 ∨ d' = 4 ∨ d' = 5 ∨ d' = 6 ∨ d' = 7 by omega) with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      (simp at h5; subst h5; decide)
  · intro h
    exact (component_accept .refl hs (by omega) he (hslice.symm ▸ h) _ (by omega)).mpr ((hdone _).mpr rfl)

end SvelteSyntax.Pkg17Styling01
