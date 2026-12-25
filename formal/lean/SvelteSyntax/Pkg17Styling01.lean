/-
  Annex D.4 (SvelteSyntax), work package 17-styling-01: Match of the productions of
  sec-style-sheet-syntax as a function.

  The productions of a style sheet (and those of the `style` element around it) use no external
  nonterminal and no capture. For them, Match(e, i, Γ) depends only on the source text, and it
  always has a result; `run S e i` is its end (`none` for failure), and `match_iff` relates it to
  the relation `Match` of sec-match, for every environment and every answer of the external
  nonterminals. `run_seq` to `run_not` are the steps of sec-match as equations. The theorems of
  this package are proved with `run` and stated with `Match` on the generated grammar.
-/
import SvelteSyntax.GrammarFacts

namespace SvelteSyntax.Pkg17Styling01

open SvelteSyntax SvelteCore Generated

/-- The nonterminals of a `style` element and its style sheet (sec-style-element,
    sec-style-sheet-syntax): white space, `ComponentRawTextStart`, `ComponentTagNameChar`, the
    static attributes, `StyleElement`, and `Css` to `CssIdentifierEscape`. -/
def cssNT (n : Nat) : Bool :=
  [0, 1, 7, 8, 10, 11, 12, 13].contains n || (130 ≤ n && n ≤ 179)

/-- An expression that uses only the nonterminals of `cssNT`, and no external nonterminal, capture
    or back-reference (sec-style-sheet-syntax). -/
def closed : Expr → Bool
  | .ref n => cssNT n
  | .ext _ | .backref _ | .capture _ _ => false
  | .opt e | .star e | .plus e | .and e | .not e => closed e
  | .seq a b | .choice a b => closed a && closed b
  | .lit _ _ | .cls _ _ | .any => true

/-- The definitions of the nonterminals of `cssNT` use only nonterminals of `cssNT`
    (sec-style-sheet-syntax), checked on the generated grammar. -/
theorem closed_rules : ∀ n, cssNT n = true → ∀ b, grammar.rules[n]? = some b → closed b = true := by
  have h : ((List.range grammar.rules.size).all fun n =>
      !cssNT n || ((grammar.rules[n]?).map closed).getD true) = true := by decide +kernel
  intro n hn b hb
  have := List.all_eq_true.mp h n (List.mem_range.mpr (lt_of_getElem? hb))
  simpa [hn, hb] using this

/-- **Match of a closed expression depends only on the source text** (sec-match): it returns the
    environment it was given, and the same end for every environment and every answer of the
    external nonterminals. -/
theorem transfer {S : Array Nat} {X X' : Ext} {e : Expr} {i : Nat} {Γ : Env}
    {r : Option (Nat × Env)} (h : Match grammar S X e i Γ r) (he : closed e = true) :
    (∀ p, r = some p → p.2 = Γ) ∧
      ∀ Γ', Match grammar S X' e i Γ' (r.map fun p => (p.1, Γ')) := by
  induction h with
  | lit =>
    refine ⟨fun p hp => ?_, fun Γ' => ?_⟩
    · obtain ⟨_, _, rfl⟩ := Option.map_eq_some_iff.mp hp; rfl
    · simpa [Option.map_map, Function.comp_def] using (Match.lit (g := grammar) (X := X') (Γ := Γ'))
  | cls =>
    refine ⟨fun p hp => ?_, fun Γ' => ?_⟩
    · obtain ⟨_, _, rfl⟩ := Option.map_eq_some_iff.mp hp; rfl
    · simpa [Option.map_map, Function.comp_def] using (Match.cls (g := grammar) (X := X') (Γ := Γ'))
  | any =>
    refine ⟨fun p hp => ?_, fun Γ' => ?_⟩
    · obtain ⟨_, _, rfl⟩ := Option.map_eq_some_iff.mp hp; rfl
    · simpa [Option.map_map, Function.comp_def] using (Match.any (g := grammar) (X := X') (Γ := Γ'))
  | ext | backref => simp [closed] at he
  | capture => simp [closed] at he
  | ref hb _ ih =>
    have := ih (closed_rules _ he _ hb)
    refine ⟨fun p hp => ?_, fun Γ' => ?_⟩
    · obtain ⟨_, _, rfl⟩ := Option.map_eq_some_iff.mp hp; rfl
    · simpa [Option.map_map, Function.comp_def] using Match.ref hb (this.2 Γ')
  | seqFail _ ih =>
    simp only [closed, Bool.and_eq_true] at he
    exact ⟨fun p hp => (by cases hp), fun Γ' => .seqFail ((ih he.1).2 Γ')⟩
  | seqOk _ _ ih₁ ih₂ =>
    simp only [closed, Bool.and_eq_true] at he
    have h1 := ih₁ he.1
    have h2 := ih₂ he.2
    have e1 := h1.1 _ rfl
    simp only at e1; subst e1
    exact ⟨h2.1, fun Γ' => .seqOk (h1.2 Γ') (h2.2 Γ')⟩
  | choiceOk _ ih =>
    simp only [closed, Bool.and_eq_true] at he
    exact ⟨(ih he.1).1, fun Γ' => .choiceOk ((ih he.1).2 Γ')⟩
  | choiceNext _ _ ih₁ ih₂ =>
    simp only [closed, Bool.and_eq_true] at he
    exact ⟨(ih₂ he.2).1, fun Γ' => .choiceNext ((ih₁ he.1).2 Γ') ((ih₂ he.2).2 Γ')⟩
  | optOk _ ih => exact ⟨(ih he).1, fun Γ' => .optOk ((ih he).2 Γ')⟩
  | optNone _ ih =>
    exact ⟨fun p hp => (by cases hp; rfl), fun Γ' => .optNone ((ih he).2 Γ')⟩
  | starDone _ ih =>
    exact ⟨fun p hp => (by cases hp; rfl), fun Γ' => .starDone ((ih he).2 Γ')⟩
  | starStep _ _ ih₁ ih₂ =>
    have h1 := ih₁ he
    have h2 := ih₂ he
    have e1 := h1.1 _ rfl
    simp only at e1; subst e1
    exact ⟨h2.1, fun Γ' => .starStep (h1.2 Γ') (h2.2 Γ')⟩
  | plus _ ih =>
    have := ih (by simpa [closed] using he)
    exact ⟨this.1, fun Γ' => .plus (this.2 Γ')⟩
  | and _ ih =>
    refine ⟨fun p hp => ?_, fun Γ' => ?_⟩
    · obtain ⟨_, _, rfl⟩ := Option.map_eq_some_iff.mp hp; rfl
    · simpa [Option.map_map, Function.comp_def] using Match.and ((ih he).2 Γ')
  | not _ ih =>
    rename_i r _
    refine ⟨fun p hp => ?_, fun Γ' => ?_⟩
    · split at hp
      · cases hp
      · cases hp; rfl
    · have := Match.not ((ih he).2 Γ')
      cases r <;> simpa using this

/-- No external nonterminal answers (the closed expressions use none, `transfer`). -/
def noExt : Ext := fun _ _ => none

theorem noExt_sound (S : Array Nat) : ExtSound External.mayBeEmpty S noExt := by
  intro x i j h; cases h

/-- An empty literal is the only step that succeeds at or after the end of the input
    (sec-match). -/
theorem litStep_beyond {S : Array Nat} {cps ci i k} (hi : S.size ≤ i) (hk : S.size ≤ k) :
    litStep S cps ci i = (litStep S cps ci k).map (fun _ => i) := by
  cases cps with
  | nil => simp [litStep, litAt]
  | cons c cs =>
    have h1 : S[i]? = none := Array.getElem?_eq_none hi
    have h2 : S[k]? = none := Array.getElem?_eq_none hk
    simp [litStep, litAt, h1, h2]

/-- After the end of the input, a closed expression behaves as at the end (sec-match); the
    specification uses no such position, and this only makes `run` total. -/
theorem beyond {S : Array Nat} {X : Ext} {e : Expr} {k : Nat} {Γ : Env}
    {r : Option (Nat × Env)} (h : Match grammar S X e k Γ r) (he : closed e = true)
    (hk : k = S.size) {i : Nat} (hi : S.size ≤ i) :
    (∀ p, r = some p → p.1 = S.size) ∧ Match grammar S X e i Γ (r.map fun p => (i, p.2)) := by
  have hnone : S[i]? = none := Array.getElem?_eq_none hi
  have hnonek : S[S.size]? = none := Array.getElem?_eq_none (Nat.le_refl _)
  induction h with
  | lit =>
    rename_i cps ci k Γ
    subst hk
    cases cps with
    | nil =>
      refine ⟨fun p hp => ?_, ?_⟩
      · simp [litStep, litAt] at hp; subst hp; rfl
      · simpa [litStep, litAt] using (Match.lit (g := grammar) (S := S) (X := X) (cps := []) (ci := ci) (i := i) (Γ := Γ))
    | cons c cs =>
      refine ⟨fun p hp => ?_, ?_⟩
      · simp [litStep, litAt] at hp
      · simpa [litStep, litAt, hnone] using (Match.lit (g := grammar) (S := S) (X := X) (cps := c :: cs) (ci := ci) (i := i) (Γ := Γ))
  | cls =>
    rename_i neg rs k Γ
    subst hk
    refine ⟨fun p hp => ?_, ?_⟩
    · simp [clsStep] at hp
    · simpa [clsStep, hnone] using (Match.cls (g := grammar) (S := S) (X := X) (neg := neg) (rs := rs) (i := i) (Γ := Γ))
  | any =>
    rename_i k Γ
    subst hk
    refine ⟨fun p hp => ?_, ?_⟩
    · simp [anyStep] at hp
    · simpa [anyStep, Nat.not_lt.mpr hi] using (Match.any (g := grammar) (S := S) (X := X) (i := i) (Γ := Γ))
  | ext | backref => simp [closed] at he
  | capture => simp [closed] at he
  | ref hb _ ih =>
    have := ih (closed_rules _ he _ hb) hk
    refine ⟨fun p hp => ?_, ?_⟩
    · obtain ⟨q, hq, rfl⟩ := Option.map_eq_some_iff.mp hp; exact this.1 q hq
    · simpa [Option.map_map, Function.comp_def] using Match.ref hb this.2
  | seqFail _ ih =>
    simp only [closed, Bool.and_eq_true] at he
    exact ⟨fun p hp => (by cases hp), .seqFail (ih he.1 hk).2⟩
  | seqOk _ _ ih₁ ih₂ =>
    simp only [closed, Bool.and_eq_true] at he
    have h1 := ih₁ he.1 hk
    have h2 := ih₂ he.2 (h1.1 _ rfl)
    exact ⟨h2.1, .seqOk h1.2 h2.2⟩
  | choiceOk _ ih =>
    simp only [closed, Bool.and_eq_true] at he
    exact ⟨(ih he.1 hk).1, .choiceOk (ih he.1 hk).2⟩
  | choiceNext _ _ ih₁ ih₂ =>
    simp only [closed, Bool.and_eq_true] at he
    exact ⟨(ih₂ he.2 hk).1, .choiceNext (ih₁ he.1 hk).2 (ih₂ he.2 hk).2⟩
  | optOk _ ih => exact ⟨(ih he hk).1, .optOk (ih he hk).2⟩
  | optNone _ ih => exact ⟨fun p hp => (by cases hp; exact hk), .optNone (ih he hk).2⟩
  | starDone _ ih => exact ⟨fun p hp => (by cases hp; exact hk), .starDone (ih he hk).2⟩
  | starStep _ _ ih₁ ih₂ =>
    have h1 := ih₁ he hk
    have h2 := ih₂ he (h1.1 _ rfl)
    exact ⟨h2.1, .starStep h1.2 h2.2⟩
  | plus _ ih =>
    have := ih (by simpa [closed] using he) hk
    exact ⟨this.1, .plus this.2⟩
  | and _ ih =>
    refine ⟨fun p hp => ?_, ?_⟩
    · obtain ⟨_, _, rfl⟩ := Option.map_eq_some_iff.mp hp; exact hk
    · simpa [Option.map_map, Function.comp_def] using Match.and (ih he hk).2
  | not _ ih =>
    rename_i r _
    refine ⟨fun p hp => ?_, ?_⟩
    · split at hp
      · cases hp
      · cases hp; exact hk
    · have := Match.not (ih he hk).2
      cases r <;> simpa using this

/-- An expression of the productions of a style sheet: closed, and with no repetition of an
    expression that can match the empty sequence (sec-style-sheet-syntax,
    sec-grammar-notation-well-formedness). -/
def okE (e : Expr) : Bool :=
  closed e && refsOkB grammar.rules.size e && repOkB External.mayBeEmpty certificate.nullable e

theorem nullable_closed : ∀ n b, grammar.rules[n]? = some b →
    nullableB External.mayBeEmpty certificate.nullable b = true →
      certificate.nullable.contains n = true := by
  have h : ((List.range grammar.rules.size).all fun n =>
      ((grammar.rules[n]?).map fun b =>
        !nullableB External.mayBeEmpty certificate.nullable b || certificate.nullable.contains n).getD true)
      = true := by decide +kernel
  intro n b hb hnull
  have := List.all_eq_true.mp h n (List.mem_range.mpr (lt_of_getElem? hb))
  simpa [hb, hnull] using this

/-- **Match of an expression of the style sheet productions always has a result** (sec-match). -/
theorem total (S : Array Nat) (X : Ext) {e : Expr} (he : okE e = true) (i : Nat) (Γ : Env) :
    ∃ r, Match grammar S X e i Γ r := by
  simp only [okE, Bool.and_eq_true] at he
  obtain ⟨⟨hc, hr⟩, hn⟩ := he
  have hrefs := refsOkB_sound hr
  have inb : ∀ k, k ≤ S.size → ∃ r, Match grammar S noExt e k Γ r := by
    intro k hk
    obtain ⟨rank, hrank⟩ := grammar_wellFormed.noLeftRecursion
    exact total_aux grammar_wellFormed.refsDefined grammar_wellFormed.noNullableRepetition rank hrank
      (noExt_sound S) (S.size - k) k rfl hk (boundBelow rank grammar.rules.size) e hrefs
      (repOkB_sound nullable_closed hn)
      (fun m hm => lt_boundBelow rank (hm.lt_size hrefs)) Γ
  have : ∃ r, Match grammar S noExt e i Γ r := by
    rcases Nat.le_total i S.size with hi | hi
    · exact inb i hi
    · obtain ⟨r, hr⟩ := inb S.size (Nat.le_refl _)
      exact ⟨_, (beyond hr hc rfl hi).2⟩
  obtain ⟨r, hr⟩ := this
  exact ⟨_, (transfer hr hc).2 Γ⟩

open Classical in
/-- The end of Match(e, i, ∅) on the source text `S`, or `none` if it fails (sec-match). It is
    used for the expressions of the style sheet productions, for which it determines Match for
    every environment and every answer of the external nonterminals (`match_iff`). -/
noncomputable def run (S : Array Nat) (e : Expr) (i : Nat) : Option Nat :=
  if h : ∃ r, Match grammar S noExt e i [] r then h.choose.map (·.1) else none

/-- **`run` is Match** on the productions of a style sheet (sec-match). -/
theorem match_iff {S : Array Nat} {X : Ext} {e : Expr} (he : okE e = true) (i : Nat) (Γ : Env)
    (r : Option (Nat × Env)) :
    Match grammar S X e i Γ r ↔ r = (run S e i).map (·, Γ) := by
  have hc : closed e = true := by simp only [okE, Bool.and_eq_true] at he; exact he.1.1
  have hex := total S noExt he i []
  have hrun : run S e i = hex.choose.map (·.1) := by simp [run, hex]
  have hm := (transfer (X' := X) hex.choose_spec hc).2 Γ
  have hm' : Match grammar S X e i Γ ((run S e i).map (·, Γ)) := by
    rw [hrun]; simpa [Option.map_map, Function.comp_def] using hm
  exact ⟨fun h => h.det hm', fun h => h ▸ hm'⟩

/-- `run` on success (sec-match). -/
theorem match_some {S : Array Nat} {X : Ext} {e : Expr} (he : okE e = true) {i j : Nat} {Γ : Env} :
    Match grammar S X e i Γ (some (j, Γ)) ↔ run S e i = some j := by
  rw [match_iff he]
  cases run S e i <;> simp [eq_comm]

/-- `run` on failure (sec-match). -/
theorem match_none {S : Array Nat} {X : Ext} {e : Expr} (he : okE e = true) {i : Nat} {Γ : Env} :
    Match grammar S X e i Γ none ↔ run S e i = none := by
  rw [match_iff he]
  cases run S e i <;> simp

/-- A result of Match determines `run` (sec-match). -/
theorem run_of {S : Array Nat} {e : Expr} (he : okE e = true) {i : Nat} {r : Option Nat}
    (h : Match grammar S noExt e i [] (r.map (·, []))) : run S e i = r := by
  have := (match_iff he i [] _).mp h
  cases r <;> cases hr : run S e i <;> simp_all

/-- `run` gives a result of Match (sec-match). -/
theorem of_run {S : Array Nat} {e : Expr} (he : okE e = true) (i : Nat) :
    Match grammar S noExt e i [] ((run S e i).map (·, [])) :=
  (match_iff he i [] _).mpr rfl

section
variable {S : Array Nat}

/-- Step 1 of Match as an equation (sec-match). -/
theorem run_lit (cps ci) (i : Nat) : run S (.lit cps ci) i = litStep S cps ci i :=
  run_of rfl .lit

/-- Step 2 of Match as an equation (sec-match). -/
theorem run_cls (neg rs) (i : Nat) : run S (.cls neg rs) i = clsStep S neg rs i :=
  run_of rfl .cls

/-- Step 2 of Match for `.` as an equation (sec-match). -/
theorem run_any (i : Nat) : run S .any i = anyStep S i :=
  run_of rfl .any

theorem okE_rule {n : Nat} {b : Expr} (hb : grammar.rules[n]? = some b) (hn : cssNT n = true) :
    okE b = true := by
  have hw := certificate_checks
  have := forallRules_spec hw hb
  simp only [Bool.and_eq_true] at this
  simp [okE, closed_rules n hn b hb, this.1.1.2, this.1.2]

theorem okE_ref {n : Nat} (hn : cssNT n = true) : okE (.ref n) = true := by
  have : n < grammar.rules.size := by
    have hs : grammar.rules.size = 182 := by decide +kernel
    rw [hs]
    simp only [cssNT, List.contains_cons, List.contains_nil, Bool.or_false, Bool.or_eq_true, beq_iff_eq,
      Bool.and_eq_true, decide_eq_true_eq] at hn
    omega
  simp [okE, closed, refsOkB, repOkB, hn, this]

/-- Step 3 of Match as an equation (sec-match). -/
theorem run_ref {n : Nat} {b : Expr} (hb : grammar.rules[n]? = some b) (hn : cssNT n = true) (i : Nat) :
    run S (.ref n) i = run S b i := by
  apply run_of (okE_ref hn)
  have := Match.ref hb (of_run (S := S) (okE_rule hb hn) i)
  simpa [Option.map_map, Function.comp_def] using this

theorem okE_seq {a b} : okE (.seq a b) = (okE a && okE b) := by
  simp only [okE, closed, refsOkB, repOkB]
  cases closed a <;> cases closed b <;> cases refsOkB grammar.rules.size a <;>
    cases refsOkB grammar.rules.size b <;> simp

theorem okE_choice {a b} : okE (.choice a b) = (okE a && okE b) := okE_seq

/-- Step 7 of Match as an equation (sec-match). -/
theorem run_seq {a b} (h : okE (.seq a b) = true) (i : Nat) :
    run S (.seq a b) i = (run S a i).bind (run S b) := by
  have h' := h
  rw [okE_seq, Bool.and_eq_true] at h'
  apply run_of h
  have ha := of_run (S := S) h'.1 i
  cases hr : run S a i with
  | none => rw [hr] at ha; exact .seqFail ha
  | some j => rw [hr] at ha; exact .seqOk ha (of_run h'.2 j)

/-- Step 8 of Match as an equation (sec-match). -/
theorem run_choice {a b} (h : okE (.choice a b) = true) (i : Nat) :
    run S (.choice a b) i = (run S a i).or (run S b i) := by
  have h' := h
  rw [okE_choice, Bool.and_eq_true] at h'
  apply run_of h
  have ha := of_run (S := S) h'.1 i
  cases hr : run S a i with
  | none => rw [hr] at ha; exact .choiceNext ha (by simpa using of_run h'.2 i)
  | some j => rw [hr] at ha; exact .choiceOk ha

theorem okE_opt {a} : okE (.opt a) = okE a := rfl
theorem okE_and {a} : okE (.and a) = okE a := rfl
theorem okE_not {a} : okE (.not a) = okE a := rfl
theorem okE_star {a} (h : okE (.star a) = true) : okE a = true := by
  simp only [okE, closed, refsOkB, repOkB, Bool.and_eq_true] at h ⊢
  exact ⟨h.1, h.2.2⟩

/-- Step 9 of Match as an equation (sec-match). -/
theorem run_opt {a} (h : okE a = true) (i : Nat) :
    run S (.opt a) i = (run S a i).or (some i) := by
  apply run_of (e := .opt a) h
  have ha := of_run (S := S) h i
  cases hr : run S a i with
  | none => rw [hr] at ha; exact .optNone ha
  | some j => rw [hr] at ha; exact .optOk ha

/-- Step 12 of Match as an equation (sec-match). -/
theorem run_and {a} (h : okE a = true) (i : Nat) :
    run S (.and a) i = (run S a i).map fun _ => i := by
  apply run_of (e := .and a) h
  have := Match.and (of_run (S := S) h i)
  cases hr : run S a i <;> simpa [hr] using this

/-- Step 13 of Match as an equation (sec-match). -/
theorem run_not {a} (h : okE a = true) (i : Nat) :
    run S (.not a) i = if run S a i = none then some i else none := by
  apply run_of (e := .not a) h
  have := Match.not (of_run (S := S) h i)
  cases hr : run S a i <;> simpa [hr] using this

/-- Step 10 of Match as an equation (sec-match). -/
theorem run_star {a} (h : okE (.star a) = true) (i : Nat) :
    run S (.star a) i = match run S a i with
      | none => some i
      | some j => run S (.star a) j := by
  have ha := of_run (S := S) (okE_star h) i
  apply run_of h
  cases hr : run S a i with
  | none => rw [hr] at ha; exact .starDone ha
  | some j => rw [hr] at ha; exact .starStep ha (of_run h j)

/-- Step 11 of Match as an equation (sec-match). -/
theorem run_plus {a} (h : okE (.plus a) = true) (i : Nat) :
    run S (.plus a) i = (run S a i).bind (run S (.star a)) := by
  have hs : okE (.star a) = true := h
  have : okE (.seq a (.star a)) = true := by rw [okE_seq, okE_star hs, hs]; rfl
  rw [← run_seq this]
  exact run_of h (.plus (of_run this i))

/-- A match of a style sheet production does not move backwards and stays in the input
    (sec-match). -/
theorem run_le {e : Expr} (he : okE e = true) {i j : Nat} (h : run S e i = some j) : i ≤ j := by
  have := of_run (S := S) he i
  rw [h] at this
  exact this.le (noExt_sound S) rfl

theorem run_bound {e : Expr} (he : okE e = true) {i j : Nat} (hi : i ≤ S.size)
    (h : run S e i = some j) : j ≤ S.size := by
  have := of_run (S := S) he i
  rw [h] at this
  exact this.bound (noExt_sound S) hi rfl

/-- The operand of a repetition moves forward (sec-grammar-notation-well-formedness condition 3). -/
theorem run_lt {a : Expr} (h : okE (.star a) = true) {i j : Nat} (hr : run S a i = some j) :
    i < j := by
  have ha := okE_star h
  have hle := run_le ha hr
  rcases Nat.lt_or_eq_of_le hle with h' | rfl
  · exact h'
  · have := of_run (S := S) ha i
    rw [hr] at this
    have hn := this.nullable (noExt_sound S) rfl
    simp only [okE, repOkB, Bool.and_eq_true, Bool.not_eq_true'] at h
    exact absurd (nullableB_sound nullable_closed hn) (by simp [h.2.1])

end

/-! ## Repetitions -/

/-- `Steps f i j`: `j` is reached from `i` by successful steps of `f` (sec-match step 10). -/
inductive Steps (f : Nat → Option Nat) : Nat → Nat → Prop
  | refl {i} : Steps f i i
  | step {i j k} : f i = some j → Steps f j k → Steps f i k

theorem Steps.trans {f : Nat → Option Nat} {i j k : Nat} (h : Steps f i j) (h' : Steps f j k) :
    Steps f i k := by
  induction h with
  | refl => exact h'
  | step h1 _ ih => exact .step h1 (ih h')

theorem Steps.one {f : Nat → Option Nat} {i j : Nat} (h : f i = some j) : Steps f i j :=
  .step h .refl

/-- **A repetition matches the longest sequence of steps** (sec-match step 10). -/
theorem star_iff {S : Array Nat} {a : Expr} (h : okE (.star a) = true) (i j : Nat) :
    run S (.star a) i = some j ↔ Steps (run S a) i j ∧ run S a j = none := by
  constructor
  · intro hr
    have hm := of_run (S := S) h i
    rw [hr] at hm
    have key : ∀ e i Γ r, Match grammar S noExt e i Γ r → e = .star a → Γ = [] →
        ∀ j Γ', r = some (j, Γ') → Steps (run S a) i j ∧ run S a j = none := by
      intro e i Γ r hm
      induction hm with
      | starDone hm' ih =>
        intro he hΓ j Γ' hr
        cases he; subst hΓ; cases hr
        exact ⟨.refl, (match_none (okE_star h)).mp hm'⟩
      | starStep hm' _ _ ih =>
        intro he hΓ j Γ' hr
        cases he; subst hΓ
        have hΓ1 := (transfer (X' := noExt) hm' (by
          have := okE_star h
          simp only [okE, Bool.and_eq_true] at this; exact this.1.1)).1 _ rfl
        simp only at hΓ1; subst hΓ1
        have := ih rfl rfl j Γ' hr
        exact ⟨.step ((match_some (okE_star h)).mp hm') this.1, this.2⟩
      | _ => intro he; cases he
    exact key _ _ _ _ hm rfl rfl j [] rfl
  · rintro ⟨hs, hn⟩
    induction hs with
    | refl => rw [run_star h, hn]
    | step h1 _ ih => rw [run_star h, h1]; exact ih hn

/-- A repetition always succeeds (sec-match step 10). -/
theorem star_some {S : Array Nat} {a : Expr} (h : okE (.star a) = true) (i : Nat) :
    ∃ j, run S (.star a) i = some j := by
  cases hr : run S (.star a) i with
  | some j => exact ⟨j, rfl⟩
  | none =>
    exfalso
    have hm := of_run (S := S) h i
    rw [hr] at hm
    have key : ∀ e i Γ r, Match grammar S noExt e i Γ r → e = .star a → r ≠ none := by
      intro e i Γ r hm
      induction hm with
      | starDone => intro _ h; cases h
      | starStep _ _ _ ih => intro he; exact ih he
      | _ => intro he; cases he
    exact key _ _ _ _ hm rfl rfl

/-- The steps of a repetition do not change where it ends (sec-match step 10). -/
theorem star_steps {S : Array Nat} {a : Expr} (h : okE (.star a) = true) {i j : Nat}
    (hs : Steps (run S a) i j) : run S (.star a) i = run S (.star a) j := by
  induction hs with
  | refl => rfl
  | step h1 _ ih => rw [run_star h, h1]; exact ih

end SvelteSyntax.Pkg17Styling01
