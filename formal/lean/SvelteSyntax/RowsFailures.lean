/-
  Annex D.4 (SvelteSyntax), rows 00, 02 and Annex C: the failures that the run of a source text
  records, and the position at which the source text stops being matchable
  (sec-grammar-notation-syntax-errors, sec-match).

  sec-grammar-notation-syntax-errors determines the code of a syntax error by "the construct being
  read where the source text stops being matchable". The classifiers `syntaxErrorFull` and
  `syntaxErrorInt` (sec-annex-d-syntax-errors-full, sec-annex-d-syntax-errors-int) read that
  construct from the failures that the extended interpreter `traceL` records (`runL`): the
  farthest position at which a terminal failed, and for each failure the stack of nonterminal
  invocations around it. The farthest failure and the stack are notions of those Annex D
  classifiers, not of the clause. This file proves what they are, in terms of Match (sec-match)
  alone:

  * `Chain g S X e i Γ s t q Δ` is a path of Match: from the match of `e` at `i` in the capture
    environment `Γ` down to the match of `t` at `q` in `Δ`, through the invocations `s`, where every
    step is one that Match takes: into a nonterminal (step 3), a capture (6), the first or, after
    the first matched, the second operand of a sequence (7), the first alternative or, after it
    failed, the second (8), an optional expression (9), a repetition after the repetitions before
    it matched (10, 11). Lookaheads are not entered (their failures are not recorded,
    sec-grammar-notation-syntax-errors). So the text before `q` along the path was matched.
  * `TermFail` says that the terminal, external nonterminal, back-reference or negative lookahead
    `t` fails at `q` in `Δ` as Match says (steps 1, 2, 4, 5, 13), and gives the position at which
    the run records it: the first code point of a literal that differs (`litFailAt_first`), or
    the start of a literal inside a style element, after the white space for the externals of the
    ECMAScript parser, and otherwise `q`.
  * Soundness (`traceL_inv`, `runL_recorded`): every recorded failure is the end of such a path from
    `(Component, 0)`, at the farthest position, and its stack is the path's invocations.
  * Maximality (`traceL_far`, `runL_farthest`): no path of the match fails after the farthest
    position. With soundness (`runL_pos_max`), the farthest position is the greatest position at
    which a path of the match of the source text fails: where it stops being matchable.

  `syntaxErrorInt_cont_recorded` applies this to the precedence rules of the continuation tags of
  each and await blocks.

  See spec/93-annex-d-formal/04-syntax.md (sec-annex-d-syntax-rows-failures).
-/
import SvelteSyntax.SyntaxIntErrors

namespace SvelteSyntax.RowsFail

open SvelteCore SvelteSyntax SvelteSyntax.Errors SvelteSyntax.Full

/-! ## Paths of the match -/

/-- `Chain g S X e i Γ s t q Δ`: a path of Match (sec-match) from the match of `e` at `i` in the
    environment `Γ` to the match of `t` at `q` in `Δ`, through the nonterminal invocations `s`,
    innermost first, each with the position at which it was invoked (the stack of a failure,
    sec-grammar-notation-syntax-errors). Each constructor is a step of sec-match that Match takes
    from its expression: `call` step 3 (the definition is matched with the caller's Γ),
    `capture` step 6, `seqL` and `seqR` step 7 (the second operand after the first matched),
    `choiceL` and `choiceR` step 8 (the second alternative after the first failed), `opt` step 9,
    `starIn` and `starNext` step 10 (one more repetition after the previous one matched), `plus`
    step 11. The operands of lookaheads (steps 12 and 13) are not entered: their failures are not
    recorded (sec-grammar-notation-syntax-errors). -/
inductive Chain (g : Grammar) (S : Array Nat) (X : Ext) :
    Expr → Nat → Env → List (Nat × Nat) → Expr → Nat → Env → Prop
  | here {e i Γ} : Chain g S X e i Γ [] e i Γ
  | capture {x a i Γ s t q Δ} : Chain g S X a i Γ s t q Δ →
      Chain g S X (.capture x a) i Γ s t q Δ
  | seqL {a b i Γ s t q Δ} : Chain g S X a i Γ s t q Δ → Chain g S X (.seq a b) i Γ s t q Δ
  | seqR {a b i Γ j Γ₁ s t q Δ} : Match g S X a i Γ (some (j, Γ₁)) →
      Chain g S X b j Γ₁ s t q Δ → Chain g S X (.seq a b) i Γ s t q Δ
  | choiceL {a b i Γ s t q Δ} : Chain g S X a i Γ s t q Δ →
      Chain g S X (.choice a b) i Γ s t q Δ
  | choiceR {a b i Γ s t q Δ} : Match g S X a i Γ none → Chain g S X b i Γ s t q Δ →
      Chain g S X (.choice a b) i Γ s t q Δ
  | opt {a i Γ s t q Δ} : Chain g S X a i Γ s t q Δ → Chain g S X (.opt a) i Γ s t q Δ
  | starIn {a i Γ s t q Δ} : Chain g S X a i Γ s t q Δ → Chain g S X (.star a) i Γ s t q Δ
  | starNext {a i Γ j Γ₁ s t q Δ} : Match g S X a i Γ (some (j, Γ₁)) →
      Chain g S X (.star a) j Γ₁ s t q Δ → Chain g S X (.star a) i Γ s t q Δ
  | plus {a i Γ s t q Δ} : Chain g S X (.seq a (.star a)) i Γ s t q Δ →
      Chain g S X (.plus a) i Γ s t q Δ
  | call {k b i Γ s t q Δ} : g.rules[k]? = some b → Chain g S X b i Γ s t q Δ →
      Chain g S X (.ref k) i Γ (s ++ [(k, i)]) t q Δ

variable {g : Grammar} {S : Array Nat} {X : Ext}

/-- **The frames of a path are invocations in order** (sec-match, sec-grammar-notation-syntax-errors):
    for answers of the external nonterminals that respect sec-external-nonterminals-conventions,
    a path from `e` at `i` to `t` at `q` does not go backwards (`i ≤ q`), every frame `(k, j)`
    names a nonterminal with a definition and `i ≤ j ≤ q`, and the start positions of the frames
    never decrease from the outermost frame to the innermost one (`List.Pairwise` on the stack,
    innermost first). -/
theorem Chain.frames {ν : External → Bool} (hX : ExtSound ν S X) {e : Expr} {i : Nat} {Γ : Env}
    {s : List (Nat × Nat)} {t : Expr} {q : Nat} {Δ : Env} (h : Chain g S X e i Γ s t q Δ) :
    i ≤ q ∧ (∀ fr ∈ s, i ≤ fr.2 ∧ fr.2 ≤ q ∧ ∃ d, g.rules[fr.1]? = some d) ∧
      s.Pairwise (fun inner outer => outer.2 ≤ inner.2) := by
  induction h with
  | here => exact ⟨Nat.le_refl _, by simp, .nil⟩
  | capture _ ih => exact ih
  | seqL _ ih => exact ih
  | seqR hm _ ih =>
    have hij := Match.le hX hm rfl
    obtain ⟨h1, h2, h3⟩ := ih
    exact ⟨Nat.le_trans hij h1, fun fr hfr =>
      ⟨Nat.le_trans hij (h2 fr hfr).1, (h2 fr hfr).2⟩, h3⟩
  | choiceL _ ih => exact ih
  | choiceR _ _ ih => exact ih
  | opt _ ih => exact ih
  | starIn _ ih => exact ih
  | starNext hm _ ih =>
    have hij := Match.le hX hm rfl
    obtain ⟨h1, h2, h3⟩ := ih
    exact ⟨Nat.le_trans hij h1, fun fr hfr =>
      ⟨Nat.le_trans hij (h2 fr hfr).1, (h2 fr hfr).2⟩, h3⟩
  | plus _ ih => exact ih
  | @call k b i Γ s t q Δ hk _ ih =>
    obtain ⟨h1, h2, h3⟩ := ih
    refine ⟨h1, fun fr hfr => ?_, ?_⟩
    · rcases List.mem_append.mp hfr with hfr | hfr
      · exact h2 fr hfr
      · simp only [List.mem_singleton] at hfr
        subst hfr
        exact ⟨Nat.le_refl _, h1, b, hk⟩
    · rw [List.pairwise_append]
      refine ⟨h3, List.pairwise_singleton _ _, fun a ha c hc => ?_⟩
      simp only [List.mem_singleton] at hc
      subst hc
      exact (h2 a ha).1

/-! ## What a failure expected -/

/-- The number of code points of a literal that the run counts as matched before it records the
    failure of the literal (sec-match step 1): none inside a top-level `style` element, where a
    literal is a token of the style sheet reader that fails where it begins
    (sec-style-sheet-syntax-errors), and otherwise the number before the first code point that
    differs (`litFailAt_first`). -/
def litK (S : Array Nat) (stk : List (Nat × Nat)) (cps : List Nat) (ci : Bool) (q : Nat) : Nat :=
  if inStyle stk then 0 else litFailAt S cps ci q

/-- **The first code point of a literal that differs** (sec-match step 1): when the literal `cps`
    does not match at `q`, `litFailAt` is the index of a code point of it, the code points
    before that index match, and the one at it does not. -/
theorem litFailAt_first {cps : List Nat} {ci : Bool} {q : Nat} (h : litStep S cps ci q = none) :
    litFailAt S cps ci q < cps.length ∧ litAt S ci (cps.take (litFailAt S cps ci q)) q = true ∧
      litAt S ci (cps.take (litFailAt S cps ci q + 1)) q = false := by
  have hf : litAt S ci cps q = false := by
    unfold litStep at h
    split at h
    · cases h
    · rename_i hn; simpa using hn
  have hne : cps ≠ [] := by rintro rfl; simp [litAt] at hf
  have hlen : 0 < cps.length := List.length_pos_iff.mpr hne
  have hsome : ((List.range cps.length).find?
      (fun k => !(litAt S ci (cps.take (k + 1)) q))).isSome := by
    rw [List.find?_isSome]
    refine ⟨cps.length - 1, List.mem_range.mpr (by omega), ?_⟩
    rw [Nat.sub_add_cancel hlen, List.take_length, hf]; rfl
  obtain ⟨k, hk⟩ := Option.isSome_iff_exists.mp hsome
  have hk' := List.find?_range_eq_some.mp hk
  obtain ⟨hp, hmem, hmin⟩ := hk'
  have hval : litFailAt S cps ci q = k := by unfold litFailAt; rw [hk]; rfl
  rw [hval]
  refine ⟨List.mem_range.mp hmem, ?_, by simpa using hp⟩
  cases k with
  | zero => simp [litAt]
  | succ k =>
    have := hmin k (Nat.lt_succ_self k)
    simpa using this

/-- `TermFail g S X stk Δ t q p ex`: the expression `t`, tried at `q` in the environment `Δ`
    inside the invocations `stk`, fails as Match says (sec-match steps 1, 2, 4, 5 and 13), and its
    failure is recorded at `p` with the expectation `ex` (sec-grammar-notation-syntax-errors): a
    literal that does not match, recorded at its first code point that differs (`litK`); a
    character class or `.` that does not match; an external nonterminal whose answer is a
    failure, recorded after the white space for the externals of the ECMAScript parser
    (`extFailPos`); a back-reference that does not match in `Δ`; and a negative lookahead `!e`
    whose operand matches in `Δ`. -/
inductive TermFail (g : Grammar) (S : Array Nat) (X : Ext) (stk : List (Nat × Nat)) (Δ : Env) :
    Expr → Nat → Nat → Expected → Prop
  | lit {cps ci q} : litStep S cps ci q = none →
      TermFail g S X stk Δ (.lit cps ci) q (q + litK S stk cps ci q) (.lit cps (litK S stk cps ci q))
  | cls {neg rs q} : clsStep S neg rs q = none → TermFail g S X stk Δ (.cls neg rs) q q .cls
  | any {q} : anyStep S q = none → TermFail g S X stk Δ .any q q .cls
  | ext {x q} : X x q = none →
      TermFail g S X stk Δ (.ext x) q (if parserExternal x then extFailPos S q else q) (.ext x q)
  | backref {x q} : backrefStep S Δ x q = none → TermFail g S X stk Δ (.backref x) q q .backref
  | not {e q j Γ'} : Match g S X e q Δ (some (j, Γ')) →
      TermFail g S X stk Δ (.not e) q q .notMatched

/-- The position at which a failure is recorded is not before the position at which the failing
    expression was tried (sec-grammar-notation-syntax-errors). -/
theorem TermFail.le {stk : List (Nat × Nat)} {Δ : Env} {t : Expr} {q p : Nat} {ex : Expected}
    (h : TermFail g S X stk Δ t q p ex) : q ≤ p := by
  cases h with
  | lit _ => omega
  | cls _ => exact Nat.le_refl _
  | any _ => exact Nat.le_refl _
  | ext _ =>
    split
    · unfold extFailPos; omega
    · exact Nat.le_refl _
  | backref _ => exact Nat.le_refl _
  | not _ => exact Nat.le_refl _

/-- `Recorded g S X e i Γ stk p x`: the failure `x` at `p` is the end of a path of the match of
    `e` at `i` in `Γ`, inside the invocations `stk` (sec-grammar-notation-syntax-errors): its stack
    is `s ++ stk` for a path `s` from `e` to an expression `t` reached at `q` in `Δ`, and `t` fails
    there as `TermFail` says, recorded at `p` with the expectation of `x`. -/
def Recorded (g : Grammar) (S : Array Nat) (X : Ext) (e : Expr) (i : Nat) (Γ : Env)
    (stk : List (Nat × Nat)) (p : Nat) (x : FailureL) : Prop :=
  ∃ s t q Δ, x.fail.stack = s ++ stk ∧ Chain g S X e i Γ s t q Δ ∧
    TermFail g S X (s ++ stk) Δ t q p x.fail.expected

/-! ## Facts about the farthest failure -/

/-- A property of every failure kept by a farthest failure, at its position
    (sec-grammar-notation-syntax-errors). -/
def Inv (Q : Nat → FailureL → Prop) (f : FarthestL) : Prop := ∀ y ∈ f.fails, Q f.pos y

theorem inv_add {Q : Nat → FailureL → Prop} {f : FarthestL} {p : Nat} {x : FailureL}
    (hf : Inv Q f) (hx : Q p x) : Inv Q (f.add p x) := by
  unfold Inv FarthestL.add
  split
  · intro y hy
    simp only [List.mem_singleton] at hy
    subst hy; exact hx
  · split
    · rename_i _ hp
      intro y hy
      simp only [List.mem_append, List.mem_singleton] at hy
      rcases hy with hy | rfl
      · exact hf y hy
      · rw [show f.pos = p from (beq_iff_eq.mp hp).symm]; exact hx
    · exact hf

theorem fails_addDecl (f : FarthestL) (i : Nat) :
    (f.addDecl i).fails = f.fails ∧ (f.addDecl i).pos = f.pos := by
  unfold FarthestL.addDecl; split <;> exact ⟨rfl, rfl⟩

theorem fails_addLook (f : FarthestL) (b : Bool) (x : Failure) :
    (f.addLook b x).fails = f.fails ∧ (f.addLook b x).pos = f.pos := by
  unfold FarthestL.addLook; split <;> exact ⟨rfl, rfl⟩

theorem inv_of_eq {Q : Nat → FailureL → Prop} {f f' : FarthestL}
    (h : f'.fails = f.fails ∧ f'.pos = f.pos) (hf : Inv Q f) : Inv Q f' := by
  intro y hy; rw [h.2]; rw [h.1] at hy; exact hf y hy

/-- A farthest failure without failures is at 0 (the initial farthest failure `{}`,
    sec-grammar-notation-syntax-errors). -/
def Wf (f : FarthestL) : Prop := f.fails = [] → f.pos = 0

/-- Recording a failure at `p` does not move the farthest position back, and the farthest
    position is then at least `p` (sec-grammar-notation-syntax-errors). -/
theorem add_far {f : FarthestL} {p : Nat} {x : FailureL} (hf : Wf f) :
    f.pos ≤ (f.add p x).pos ∧ p ≤ (f.add p x).pos ∧ Wf (f.add p x) := by
  unfold FarthestL.add
  split
  · rename_i h
    refine ⟨?_, Nat.le_refl _, fun h' => by simp at h'⟩
    simp only [Bool.or_eq_true, decide_eq_true_eq, List.isEmpty_iff] at h
    rcases h with h | h
    · exact Nat.le_of_lt h
    · rw [hf h]; exact Nat.zero_le _
  · rename_i h
    simp only [Bool.or_eq_true, decide_eq_true_eq, List.isEmpty_iff, not_or] at h
    split
    · rename_i hp
      have := beq_iff_eq.mp hp
      exact ⟨Nat.le_refl _, by simp only; omega, fun h' => by simp at h'⟩
    · rename_i hp
      simp only [beq_iff_eq] at hp
      exact ⟨Nat.le_refl _, by omega, hf⟩

theorem wf_of_eq {f f' : FarthestL} (h : f'.fails = f.fails ∧ f'.pos = f.pos) (hf : Wf f) :
    Wf f' := by
  intro h'; rw [h.2]; exact hf (h.1 ▸ h')

/-! ## Inside a lookahead nothing is recorded -/

theorem traceLStar_look (step : Nat → St → FarthestL → Option ResL × FarthestL)
    (hs : ∀ j τ f, (step j τ f).2.fails = f.fails ∧ (step j τ f).2.pos = f.pos) :
    ∀ b i σ f, (traceLStar step b i σ f).2.fails = f.fails ∧ (traceLStar step b i σ f).2.pos = f.pos := by
  intro b
  induction b with
  | zero => intro i σ f; exact ⟨rfl, rfl⟩
  | succ b ih =>
    intro i σ f
    simp only [traceLStar]
    have h := hs i σ f
    rcases hst : step i σ f with ⟨r, f'⟩
    rw [hst] at h
    cases r with
    | none => exact h
    | some r =>
      cases r with
      | none => exact h
      | some p =>
        obtain ⟨a, b⟩ := ih p.1 p.2 f'
        exact ⟨a.trans h.1, b.trans h.2⟩

/-- **A lookahead records no failure** (sec-grammar-notation-syntax-errors): inside a lookahead
    (`look = true`), `traceL` leaves the recorded failures and their position unchanged; it only
    adds failures at the end of the source text to `eofLook`. -/
theorem traceL_look : ∀ (n : Nat) (e : Expr) (i : Nat) (σ : St) (stk : List (Nat × Nat))
    (f : FarthestL),
    (traceL g S X n e i σ stk true f).2.fails = f.fails ∧
      (traceL g S X n e i σ stk true f).2.pos = f.pos := by
  intro n
  induction n with
  | zero => intro e i σ stk f; exact ⟨rfl, rfl⟩
  | succ n ih =>
    intro e i σ stk f
    cases e with
    | lit cps ci =>
      simp only [traceL]
      cases litStep S cps ci i with
      | some j => exact ⟨rfl, rfl⟩
      | none => simp only [failL, ite_true]; exact fails_addLook _ _ _
    | cls neg rs =>
      simp only [traceL]
      cases clsStep S neg rs i with
      | some j => exact ⟨rfl, rfl⟩
      | none => simp only [failL, ite_true]; exact fails_addLook _ _ _
    | any =>
      simp only [traceL]
      cases anyStep S i with
      | some j => exact ⟨rfl, rfl⟩
      | none => simp only [failL, ite_true]; exact fails_addLook _ _ _
    | ext x =>
      simp only [traceL]
      cases X x i with
      | some j => exact ⟨rfl, rfl⟩
      | none =>
        simp only [failL, ite_true, Bool.not_true, Bool.false_and, Bool.false_eq_true, ite_false]
        exact fails_addLook _ _ _
    | backref x =>
      simp only [traceL]
      cases backrefStep S σ.1 x i with
      | some j => exact ⟨rfl, rfl⟩
      | none => simp only [failL, ite_true]; exact fails_addLook _ _ _
    | ref k =>
      rw [traceL_ref]
      cases g.rules[k]? with
      | none => exact ⟨rfl, rfl⟩
      | some b => exact ih b i σ _ f
    | capture x e => rw [traceL_capture]; exact ih e i σ stk f
    | seq e₁ e₂ =>
      rw [traceL_seq]
      have h1 := ih e₁ i σ stk f
      rcases hL : traceL g S X n e₁ i σ stk true f with ⟨r, f'⟩
      rw [hL] at h1
      cases r with
      | none => exact h1
      | some r =>
        cases r with
        | none => exact h1
        | some p =>
          obtain ⟨a, b⟩ := ih e₂ p.1 p.2 stk f'
          exact ⟨a.trans h1.1, b.trans h1.2⟩
    | choice e₁ e₂ =>
      rw [traceL_choice]
      have h1 := ih e₁ i σ stk f
      rcases hL : traceL g S X n e₁ i σ stk true f with ⟨r, f'⟩
      rw [hL] at h1
      cases r with
      | none => exact h1
      | some r =>
        cases r with
        | none =>
          obtain ⟨a, b⟩ := ih e₂ i σ stk f'
          exact ⟨a.trans h1.1, b.trans h1.2⟩
        | some p => exact h1
    | opt e =>
      rw [traceL_opt]
      have h1 := ih e i σ stk f
      rcases hL : traceL g S X n e i σ stk true f with ⟨r, f'⟩
      rw [hL] at h1
      cases r with
      | none => exact h1
      | some r => cases r <;> exact h1
    | star e =>
      rw [traceL_star]
      exact traceLStar_look _ (fun j τ f => ih e j τ stk f) n i σ f
    | plus e => rw [traceL_plus]; exact ih _ i σ stk f
    | and e => rw [traceL_and]; exact ih e i σ stk f
    | not e =>
      rw [traceL_not]
      simp only [Bool.not_true, Bool.false_and, Bool.false_eq_true, ite_false]
      exact ih e i σ stk f

/-! ## The result of the run is the result of Match -/

/-- When `traceL` has a result, it is the result of Match (sec-match; `traceL_agrees` and
    `interp_sound_match`). -/
theorem traceL_match {n : Nat} {e : Expr} {i : Nat} {σ : St} {stk : List (Nat × Nat)}
    {look : Bool} {f : FarthestL} {r : ResL} (h : (traceL g S X n e i σ stk look f).1 = some r) :
    Match g S X e i σ.1 (r.map fun p => (p.1, p.2.1)) := by
  have hag := traceL_agrees (g := g) (S := S) (X := X) n e i σ stk look f
  rw [h] at hag
  cases hI : interp g S X n e i σ.1 with
  | none => rw [hI] at hag; simp [projL, projI] at hag
  | some r' =>
    rw [hI] at hag
    simp only [projL, projI, Option.map_some, Option.some.injEq] at hag
    rw [hag]
    exact interp_sound_match hI

/-! ## Soundness: every recorded failure ends a path of the match -/

theorem traceLStar_inv {Q : Nat → FailureL → Prop}
    (step : Nat → St → FarthestL → Option ResL × FarthestL) (P : Nat → St → Prop)
    (hs : ∀ j τ f, P j τ → Inv Q f → Inv Q (step j τ f).2)
    (hP : ∀ j τ f j' τ', P j τ → (step j τ f).1 = some (some (j', τ')) → P j' τ') :
    ∀ b i σ f, P i σ → Inv Q f → Inv Q (traceLStar step b i σ f).2 := by
  intro b
  induction b with
  | zero => intro i σ f _ hf; exact hf
  | succ b ih =>
    intro i σ f hi hf
    simp only [traceLStar]
    have h := hs i σ f hi hf
    rcases hst : step i σ f with ⟨r, f'⟩
    rw [hst] at h
    cases r with
    | none => exact h
    | some r =>
      cases r with
      | none => exact h
      | some p =>
        exact ih p.1 p.2 f' (hP i σ f p.1 p.2 hi (by rw [hst])) h

/-- **Every failure that `traceL` records ends a path of the match** (sec-match,
    sec-grammar-notation-syntax-errors). For any property `Q` of a failure at a position that holds
    for every failure `Recorded` from `e` at `i` in the environment of the state `σ`, inside the
    invocations `stk`: if every failure of the farthest failure `f` has it, so does every failure
    of the farthest failure after the run, for every fuel. This is the invariant of the states of
    the run: the failures it keeps are the old ones and failures of terminals, external
    nonterminals, back-references and negative lookaheads at the ends of paths of Match from `e`
    (`Chain`, which records that every expression before them in a sequence or a repetition
    matched and every alternative before them failed), in the environment of the path, that
    fail there as Match says. -/
theorem traceL_inv (Q : Nat → FailureL → Prop) :
    ∀ (n : Nat) (e : Expr) (i : Nat) (σ : St) (stk : List (Nat × Nat)) (look : Bool)
      (f : FarthestL),
      (∀ p x, Recorded g S X e i σ.1 stk p x → Q p x) → Inv Q f →
        Inv Q (traceL g S X n e i σ stk look f).2 := by
  intro n
  induction n with
  | zero => intro e i σ stk look f _ hf; exact hf
  | succ n ih =>
    intro e i σ stk look f hR hf
    -- recording the failure of the expression itself
    have rec1 : ∀ (p : Nat) (ex : Expected) (L : Option AutoClosed) (f' : FarthestL),
        TermFail g S X stk σ.1 e i p ex → Inv Q f' →
        Inv Q (failL S look f' p { expected := ex, stack := stk } L) := by
      intro p ex L f' ht hf'
      unfold failL
      split
      · exact inv_of_eq (fails_addLook _ _ _) hf'
      · exact inv_add hf' (hR p _ ⟨[], e, i, σ.1, (List.nil_append _).symm, .here, ht⟩)
    cases e with
    | lit cps ci =>
      simp only [traceL]
      cases hl : litStep S cps ci i with
      | some j => exact hf
      | none => exact rec1 _ _ _ _ (.lit hl) hf
    | cls neg rs =>
      simp only [traceL]
      cases hl : clsStep S neg rs i with
      | some j => exact hf
      | none => exact rec1 _ _ _ _ (.cls hl) hf
    | any =>
      simp only [traceL]
      cases hl : anyStep S i with
      | some j => exact hf
      | none => exact rec1 _ _ _ _ (.any hl) hf
    | ext x =>
      simp only [traceL]
      cases hl : X x i with
      | some j => exact hf
      | none =>
        refine rec1 _ _ _ _ (.ext hl) ?_
        split
        · exact inv_of_eq (fails_addDecl _ _) hf
        · exact hf
    | backref x =>
      simp only [traceL]
      cases hl : backrefStep S σ.1 x i with
      | some j => exact hf
      | none => exact rec1 _ _ _ _ (.backref hl) hf
    | ref k =>
      rw [traceL_ref]
      cases hb : g.rules[k]? with
      | none => exact hf
      | some b =>
        refine ih b i σ _ look f ?_ hf
        rintro p x ⟨s, t, q, Δ, hst, hc, ht⟩
        have hs : s ++ (k, i) :: stk = s ++ [(k, i)] ++ stk := by simp
        refine hR p x ⟨s ++ [(k, i)], t, q, Δ, ?_, .call hb hc, ?_⟩
        · rw [hst, hs]
        · rw [← hs]; exact ht
    | capture x e =>
      rw [traceL_capture]
      exact ih e i σ stk look f (fun p y ⟨s, t, q, Δ, hst, hc, ht⟩ =>
        hR p y ⟨s, t, q, Δ, hst, .capture hc, ht⟩) hf
    | seq e₁ e₂ =>
      rw [traceL_seq]
      have h1 := ih e₁ i σ stk look f (fun p y ⟨s, t, q, Δ, hst, hc, ht⟩ =>
        hR p y ⟨s, t, q, Δ, hst, .seqL hc, ht⟩) hf
      rcases hL : traceL g S X n e₁ i σ stk look f with ⟨r, f'⟩
      rw [hL] at h1
      cases r with
      | none => exact h1
      | some r =>
        cases r with
        | none => exact h1
        | some p =>
          have hm : Match g S X e₁ i σ.1 (some (p.1, p.2.1)) :=
            traceL_match (r := some p) (by rw [hL])
          exact ih e₂ p.1 p.2 stk look f' (fun p' y ⟨s, t, q, Δ, hst, hc, ht⟩ =>
            hR p' y ⟨s, t, q, Δ, hst, .seqR hm hc, ht⟩) h1
    | choice e₁ e₂ =>
      rw [traceL_choice]
      have h1 := ih e₁ i σ stk look f (fun p y ⟨s, t, q, Δ, hst, hc, ht⟩ =>
        hR p y ⟨s, t, q, Δ, hst, .choiceL hc, ht⟩) hf
      rcases hL : traceL g S X n e₁ i σ stk look f with ⟨r, f'⟩
      rw [hL] at h1
      cases r with
      | none => exact h1
      | some r =>
        cases r with
        | none =>
          have hm : Match g S X e₁ i σ.1 none := traceL_match (r := none) (by rw [hL])
          exact ih e₂ i σ stk look f' (fun p y ⟨s, t, q, Δ, hst, hc, ht⟩ =>
            hR p y ⟨s, t, q, Δ, hst, .choiceR hm hc, ht⟩) h1
        | some p => exact h1
    | opt e =>
      rw [traceL_opt]
      have h1 := ih e i σ stk look f (fun p y ⟨s, t, q, Δ, hst, hc, ht⟩ =>
        hR p y ⟨s, t, q, Δ, hst, .opt hc, ht⟩) hf
      rcases hL : traceL g S X n e i σ stk look f with ⟨r, f'⟩
      rw [hL] at h1
      cases r with
      | none => exact h1
      | some r => cases r <;> exact h1
    | star e =>
      rw [traceL_star]
      refine traceLStar_inv _
        (fun j τ => ∀ s t q Δ, Chain g S X (.star e) j τ.1 s t q Δ →
          Chain g S X (.star e) i σ.1 s t q Δ)
        (fun j τ f' hP hf' => ih e j τ stk look f' (fun p y ⟨s, t, q, Δ, hst, hc, ht⟩ =>
          hR p y ⟨s, t, q, Δ, hst, hP _ _ _ _ (.starIn hc), ht⟩) hf') ?_ n i σ f
        (fun _ _ _ _ h => h) hf
      intro j τ f' j' τ' hP h s t q Δ hc
      have hm : Match g S X e j τ.1 (some (j', τ'.1)) := traceL_match (r := some (j', τ')) h
      exact hP _ _ _ _ (.starNext hm hc)
    | plus e =>
      rw [traceL_plus]
      exact ih _ i σ stk look f (fun p y ⟨s, t, q, Δ, hst, hc, ht⟩ =>
        hR p y ⟨s, t, q, Δ, hst, .plus hc, ht⟩) hf
    | and e =>
      rw [traceL_and]
      exact inv_of_eq (traceL_look n e i σ stk f) hf
    | not e =>
      rw [traceL_not]
      have h0 := inv_of_eq (traceL_look (g := g) (S := S) (X := X) n e i σ stk f) hf
      split
      · rename_i hc
        refine inv_add h0 (hR i _ ⟨[], .not e, i, σ.1, (List.nil_append _).symm, .here, ?_⟩)
        simp only [Bool.and_eq_true, Bool.not_eq_eq_eq_not, Bool.not_true, beq_iff_eq] at hc
        obtain ⟨-, hm⟩ := hc
        cases hL : (traceL g S X n e i σ stk true f).1 with
        | none => rw [hL] at hm; simp at hm
        | some r =>
          rw [hL] at hm
          cases r with
          | none => simp at hm
          | some q =>
            have hmt := traceL_match hL
            rw [Option.map_some] at hmt
            exact .not hmt
      · exact h0

/-! ## Maximality: no path of the match fails after the farthest position -/

theorem traceLStar_far (step : Nat → St → FarthestL → Option ResL × FarthestL) (e : Expr)
    (stk : List (Nat × Nat))
    (hstep : ∀ j τ f r f', step j τ f = (some r, f') → Wf f →
      Match g S X e j τ.1 (r.map fun p => (p.1, p.2.1)) ∧ f.pos ≤ f'.pos ∧ Wf f' ∧
        ∀ s t q Δ p ex, Chain g S X e j τ.1 s t q Δ → TermFail g S X (s ++ stk) Δ t q p ex →
          p ≤ f'.pos) :
    ∀ b i σ f r f', traceLStar step b i σ f = (some r, f') → Wf f →
      f.pos ≤ f'.pos ∧ Wf f' ∧
        ∀ s t q Δ p ex, Chain g S X (.star e) i σ.1 s t q Δ → TermFail g S X (s ++ stk) Δ t q p ex →
          p ≤ f'.pos := by
  intro b
  induction b with
  | zero => intro i σ f r f' h; simp [traceLStar] at h
  | succ b ih =>
    intro i σ f r f' h hw
    simp only [traceLStar] at h
    rcases hs : step i σ f with ⟨r1, f1⟩
    rw [hs] at h
    cases r1 with
    | none => simp at h
    | some r1 =>
      obtain ⟨hm1, hp1, hw1, hc1⟩ := hstep i σ f r1 f1 hs hw
      cases r1 with
      | none =>
        simp only [Prod.mk.injEq] at h
        obtain ⟨-, rfl⟩ := h
        refine ⟨hp1, hw1, ?_⟩
        intro s t q Δ p ex hc ht
        cases hc with
        | here => cases ht
        | starIn hc => exact hc1 _ _ _ _ _ _ hc ht
        | starNext hm _ => have := hm.det hm1; simp at this
      | some p =>
        obtain ⟨hp2, hw2, hc2⟩ := ih p.1 p.2 f1 r f' h hw1
        refine ⟨Nat.le_trans hp1 hp2, hw2, ?_⟩
        intro s t q Δ p' ex hc ht
        cases hc with
        | here => cases ht
        | starIn hc => exact Nat.le_trans (hc1 _ _ _ _ _ _ hc ht) hp2
        | starNext hm hc =>
          have := hm.det hm1
          simp only [Option.map_some, Option.some.injEq, Prod.mk.injEq] at this
          obtain ⟨rfl, rfl⟩ := this
          exact hc2 _ _ _ _ _ _ hc ht

/-- **No path of the match fails after the farthest position** (sec-match,
    sec-grammar-notation-syntax-errors). When the run of `e` at `i` outside lookaheads has a
    result (its fuel suffices), the farthest position does not move back, and every failure at
    the end of a path of Match from `e` (`Chain`, `TermFail`) is at or before the farthest
    position after the run. -/
theorem traceL_far : ∀ (n : Nat) (e : Expr) (i : Nat) (σ : St) (stk : List (Nat × Nat))
    (f : FarthestL) (r : ResL) (f' : FarthestL),
    traceL g S X n e i σ stk false f = (some r, f') → Wf f →
      f.pos ≤ f'.pos ∧ Wf f' ∧
        ∀ s t q Δ p ex, Chain g S X e i σ.1 s t q Δ → TermFail g S X (s ++ stk) Δ t q p ex →
          p ≤ f'.pos := by
  intro n
  induction n with
  | zero => intro e i σ stk f r f' h; simp [traceL] at h
  | succ n ih =>
    intro e i σ stk f r f' h hw
    cases e with
    | lit cps ci =>
      simp only [traceL] at h
      cases hl : litStep S cps ci i with
      | some j =>
        rw [hl] at h
        simp only [Prod.mk.injEq] at h
        obtain ⟨-, rfl⟩ := h
        refine ⟨Nat.le_refl _, hw, ?_⟩
        intro s t q Δ p ex hc ht
        cases hc with
        | here => cases ht with | lit hl' => rw [hl'] at hl; cases hl
      | none =>
        rw [hl] at h
        simp only [failL, Bool.false_eq_true, ite_false, Prod.mk.injEq] at h
        obtain ⟨-, rfl⟩ := h
        obtain ⟨a, b, c⟩ := add_far (p := i + litK S stk cps ci i)
          (x := { fail := { expected := .lit cps (litK S stk cps ci i), stack := stk },
                  last := σ.2 }) hw
        refine ⟨a, c, ?_⟩
        intro s t q Δ p ex hc ht
        cases hc with
        | here => cases ht with | lit _ => exact b
    | cls neg rs =>
      simp only [traceL] at h
      cases hl : clsStep S neg rs i with
      | some j =>
        rw [hl] at h
        simp only [Prod.mk.injEq] at h
        obtain ⟨-, rfl⟩ := h
        refine ⟨Nat.le_refl _, hw, ?_⟩
        intro s t q Δ p ex hc ht
        cases hc with
        | here => cases ht with | cls hl' => rw [hl'] at hl; cases hl
      | none =>
        rw [hl] at h
        simp only [failL, Bool.false_eq_true, ite_false, Prod.mk.injEq] at h
        obtain ⟨-, rfl⟩ := h
        obtain ⟨a, b, c⟩ := add_far (p := i)
          (x := { fail := { expected := .cls, stack := stk }, last := σ.2 }) hw
        refine ⟨a, c, ?_⟩
        intro s t q Δ p ex hc ht
        cases hc with
        | here => cases ht with | cls _ => exact b
    | any =>
      simp only [traceL] at h
      cases hl : anyStep S i with
      | some j =>
        rw [hl] at h
        simp only [Prod.mk.injEq] at h
        obtain ⟨-, rfl⟩ := h
        refine ⟨Nat.le_refl _, hw, ?_⟩
        intro s t q Δ p ex hc ht
        cases hc with
        | here => cases ht with | any hl' => rw [hl'] at hl; cases hl
      | none =>
        rw [hl] at h
        simp only [failL, Bool.false_eq_true, ite_false, Prod.mk.injEq] at h
        obtain ⟨-, rfl⟩ := h
        obtain ⟨a, b, c⟩ := add_far (p := i)
          (x := { fail := { expected := .cls, stack := stk }, last := σ.2 }) hw
        refine ⟨a, c, ?_⟩
        intro s t q Δ p ex hc ht
        cases hc with
        | here => cases ht with | any _ => exact b
    | ext x =>
      simp only [traceL] at h
      cases hl : X x i with
      | some j =>
        rw [hl] at h
        simp only [Prod.mk.injEq] at h
        obtain ⟨-, rfl⟩ := h
        refine ⟨Nat.le_refl _, hw, ?_⟩
        intro s t q Δ p ex hc ht
        cases hc with
        | here => cases ht with | ext hl' => rw [hl'] at hl; cases hl
      | none =>
        rw [hl] at h
        simp only [failL, Bool.false_eq_true, ite_false, Prod.mk.injEq] at h
        obtain ⟨-, rfl⟩ := h
        generalize hf0 : (if (!false && x == External.lexicalDeclaration) = true then f.addDecl i
          else f) = f0
        have he0 : f0.fails = f.fails ∧ f0.pos = f.pos := by
          rw [← hf0]; split
          · exact fails_addDecl _ _
          · exact ⟨rfl, rfl⟩
        obtain ⟨a, b, c⟩ := add_far (f := f0)
          (p := if parserExternal x then extFailPos S i else i)
          (x := { fail := { expected := .ext x i, stack := stk }, last := σ.2 })
          (wf_of_eq he0 hw)
        refine ⟨he0.2 ▸ a, c, ?_⟩
        intro s t q Δ p ex hc ht
        cases hc with
        | here => cases ht with | ext _ => exact b
    | backref x =>
      simp only [traceL] at h
      cases hl : backrefStep S σ.1 x i with
      | some j =>
        rw [hl] at h
        simp only [Prod.mk.injEq] at h
        obtain ⟨-, rfl⟩ := h
        refine ⟨Nat.le_refl _, hw, ?_⟩
        intro s t q Δ p ex hc ht
        cases hc with
        | here => cases ht with | backref hl' => rw [hl'] at hl; cases hl
      | none =>
        rw [hl] at h
        simp only [failL, Bool.false_eq_true, ite_false, Prod.mk.injEq] at h
        obtain ⟨-, rfl⟩ := h
        obtain ⟨a, b, c⟩ := add_far (p := i)
          (x := { fail := { expected := .backref, stack := stk }, last := σ.2 }) hw
        refine ⟨a, c, ?_⟩
        intro s t q Δ p ex hc ht
        cases hc with
        | here => cases ht with | backref _ => exact b
    | ref k =>
      rw [traceL_ref] at h
      cases hb : g.rules[k]? with
      | none => rw [hb] at h; simp at h
      | some b =>
        rw [hb] at h
        simp only at h
        rcases hI : traceL g S X n b i σ ((k, i) :: stk) false f with ⟨r0, f0⟩
        rw [hI] at h
        simp only [Prod.mk.injEq] at h
        obtain ⟨hr, rfl⟩ := h
        cases r0 with
        | none => simp at hr
        | some r0 =>
          obtain ⟨a, c, hc0⟩ := ih b i σ _ f r0 f0 hI hw
          refine ⟨a, c, ?_⟩
          intro s t q Δ p ex hc ht
          cases hc with
          | here => cases ht
          | @call _ b' _ _ s' _ _ _ hk hc =>
            rw [hb] at hk
            cases hk
            have hs : s' ++ [(k, i)] ++ stk = s' ++ (k, i) :: stk := by simp
            rw [hs] at ht
            exact hc0 _ _ _ _ _ _ hc ht
    | capture x e =>
      rw [traceL_capture] at h
      rcases hI : traceL g S X n e i σ stk false f with ⟨r0, f0⟩
      rw [hI] at h
      simp only [Prod.mk.injEq] at h
      obtain ⟨hr, rfl⟩ := h
      cases r0 with
      | none => simp at hr
      | some r0 =>
        obtain ⟨a, c, hc0⟩ := ih e i σ stk f r0 f0 hI hw
        refine ⟨a, c, ?_⟩
        intro s t q Δ p ex hc ht
        cases hc with
        | here => cases ht
        | capture hc => exact hc0 _ _ _ _ _ _ hc ht
    | seq e₁ e₂ =>
      rw [traceL_seq] at h
      rcases hL : traceL g S X n e₁ i σ stk false f with ⟨r1, f1⟩
      rw [hL] at h
      cases r1 with
      | none => simp at h
      | some r1 =>
        obtain ⟨a1, c1, hc1⟩ := ih e₁ i σ stk f r1 f1 hL hw
        have hm1 := traceL_match (r := r1) (by rw [hL])
        cases r1 with
        | none =>
          simp only [Prod.mk.injEq] at h
          obtain ⟨-, rfl⟩ := h
          refine ⟨a1, c1, ?_⟩
          intro s t q Δ p ex hc ht
          cases hc with
          | here => cases ht
          | seqL hc => exact hc1 _ _ _ _ _ _ hc ht
          | seqR hm _ => have := hm.det hm1; simp at this
        | some p1 =>
          obtain ⟨a2, c2, hc2⟩ := ih e₂ p1.1 p1.2 stk f1 r f' h c1
          refine ⟨Nat.le_trans a1 a2, c2, ?_⟩
          intro s t q Δ p ex hc ht
          cases hc with
          | here => cases ht
          | seqL hc => exact Nat.le_trans (hc1 _ _ _ _ _ _ hc ht) a2
          | seqR hm hc =>
            have := hm.det hm1
            simp only [Option.map_some, Option.some.injEq, Prod.mk.injEq] at this
            obtain ⟨rfl, rfl⟩ := this
            exact hc2 _ _ _ _ _ _ hc ht
    | choice e₁ e₂ =>
      rw [traceL_choice] at h
      rcases hL : traceL g S X n e₁ i σ stk false f with ⟨r1, f1⟩
      rw [hL] at h
      cases r1 with
      | none => simp at h
      | some r1 =>
        obtain ⟨a1, c1, hc1⟩ := ih e₁ i σ stk f r1 f1 hL hw
        have hm1 := traceL_match (r := r1) (by rw [hL])
        cases r1 with
        | none =>
          obtain ⟨a2, c2, hc2⟩ := ih e₂ i σ stk f1 r f' h c1
          refine ⟨Nat.le_trans a1 a2, c2, ?_⟩
          intro s t q Δ p ex hc ht
          cases hc with
          | here => cases ht
          | choiceL hc => exact Nat.le_trans (hc1 _ _ _ _ _ _ hc ht) a2
          | choiceR _ hc => exact hc2 _ _ _ _ _ _ hc ht
        | some p1 =>
          simp only [Prod.mk.injEq] at h
          obtain ⟨-, rfl⟩ := h
          refine ⟨a1, c1, ?_⟩
          intro s t q Δ p ex hc ht
          cases hc with
          | here => cases ht
          | choiceL hc => exact hc1 _ _ _ _ _ _ hc ht
          | choiceR hm _ => have := hm.det hm1; simp at this
    | opt e =>
      rw [traceL_opt] at h
      rcases hL : traceL g S X n e i σ stk false f with ⟨r1, f1⟩
      rw [hL] at h
      cases r1 with
      | none => simp at h
      | some r1 =>
        obtain ⟨a1, c1, hc1⟩ := ih e i σ stk f r1 f1 hL hw
        have hf1 : f' = f1 := by cases r1 <;> simp_all
        subst hf1
        refine ⟨a1, c1, ?_⟩
        intro s t q Δ p ex hc ht
        cases hc with
        | here => cases ht
        | opt hc => exact hc1 _ _ _ _ _ _ hc ht
    | star e =>
      rw [traceL_star] at h
      refine traceLStar_far _ e stk ?_ n i σ f r f' h hw
      intro j τ f0 r0 f0' h0 hw0
      exact ⟨traceL_match (r := r0) (by rw [h0]), ih e j τ stk f0 r0 f0' h0 hw0⟩
    | plus e =>
      rw [traceL_plus] at h
      obtain ⟨a, c, hc0⟩ := ih _ i σ stk f r f' h hw
      refine ⟨a, c, ?_⟩
      intro s t q Δ p ex hc ht
      cases hc with
      | here => cases ht
      | plus hc => exact hc0 _ _ _ _ _ _ hc ht
    | and e =>
      rw [traceL_and] at h
      simp only [Prod.mk.injEq] at h
      obtain ⟨-, rfl⟩ := h
      have he := traceL_look (g := g) (S := S) (X := X) n e i σ stk f
      refine ⟨Nat.le_of_eq he.2.symm, wf_of_eq he hw, ?_⟩
      intro s t q Δ p ex hc ht
      cases hc with
      | here => cases ht
    | not e =>
      rw [traceL_not] at h
      have he := traceL_look (g := g) (S := S) (X := X) n e i σ stk f
      rcases hL : traceL g S X n e i σ stk true f with ⟨r0, f0⟩
      rw [hL] at h he
      simp only [Prod.mk.injEq] at h
      obtain ⟨hr, rfl⟩ := h
      cases r0 with
      | none => simp at hr
      | some r0 =>
        have hm0 := traceL_match (r := r0) (by rw [hL])
        cases r0 with
        | none =>
          simp only [Option.map_some, Option.isSome_none, beq_iff_eq, Bool.not_false,
            Bool.true_and, Option.some.injEq, Bool.false_eq_true, ite_false]
          refine ⟨Nat.le_of_eq he.2.symm, wf_of_eq he hw, ?_⟩
          intro s t q Δ p ex hc ht
          cases hc with
          | here => cases ht with | not hm => have := hm.det hm0; simp at this
        | some q0 =>
          simp only [Option.map_some, Option.isSome_some, beq_self_eq_true, Bool.not_false,
            Bool.and_self, ite_true]
          obtain ⟨a, b, c⟩ := add_far (f := f0) (p := i)
            (x := { fail := { expected := .notMatched, stack := stk }, last := σ.2 })
            (wf_of_eq he hw)
          refine ⟨he.2 ▸ a, c, ?_⟩
          intro s t q Δ p ex hc ht
          cases hc with
          | here => cases ht with | not _ => exact b

/-! ## The failures of the run of a source text -/

/-- **Every failure of the run of a source text ends a path of its match**
    (sec-grammar-notation-syntax-errors, sec-grammar-notation-goal): with any fuel, every failure
    that `runL` (the run of the goal `Component` at 0, whose failures `syntaxErrorFull` and
    `syntaxErrorInt` classify) records is `Recorded` from `Component` at 0 in the empty
    environment, at the farthest position. -/
theorem runL_recorded (S : Array Nat) (X : Ext) (n : Nat) :
    ∀ x ∈ (runL S X n).2.fails,
      Recorded Generated.grammar S X (.ref Generated.goal) 0 [] [] (runL S X n).2.pos x :=
  fun x hx => traceL_inv (Recorded Generated.grammar S X (.ref Generated.goal) 0 [] [])
    n (.ref Generated.goal) 0 ([], none) [] false {} (fun _ _ h => h)
    (by intro y hy; simp at hy) x hx

/-- **The stack of a recorded failure** (sec-grammar-notation-syntax-errors): every failure of
    the run of a source text has a stack whose outermost frame is the invocation of the goal
    `Component` at 0; every frame names a nonterminal with a definition, invoked at a position
    not after the farthest position; and the start positions of the frames never decrease from
    the outermost frame to the innermost one. -/
theorem runL_stack (S : Array Nat) (X : Ext) (hX : ExtSound External.mayBeEmpty S X) (n : Nat)
    (x : FailureL) (hx : x ∈ (runL S X n).2.fails) :
    (∃ s, x.fail.stack = s ++ [(Generated.goal, 0)]) ∧
      (∀ fr ∈ x.fail.stack, fr.2 ≤ (runL S X n).2.pos ∧
        ∃ d, Generated.grammar.rules[fr.1]? = some d) ∧
      x.fail.stack.Pairwise (fun inner outer => outer.2 ≤ inner.2) := by
  obtain ⟨s, t, q, Δ, hst, hc, ht⟩ := runL_recorded S X n x hx
  have hqp := ht.le
  obtain ⟨-, hfr, hpw⟩ := hc.frames hX
  rw [List.append_nil] at hst
  refine ⟨?_, fun fr hf => ?_, ?_⟩
  · cases hc with
    | here => cases ht
    | call _ _ => exact ⟨_, hst⟩
  · rw [hst] at hf
    exact ⟨Nat.le_trans (hfr fr hf).2.1 hqp, (hfr fr hf).2.2⟩
  · rw [hst]; exact hpw

/-- **No path of the match of a source text fails after the farthest position**
    (sec-grammar-notation-syntax-errors: "where the source text stops being matchable"): for
    answers of the external nonterminals that respect sec-external-nonterminals-conventions,
    every failure at the end of a path of Match from `Component` at 0 is at or before the
    farthest position of `runL` with the fuel `Generated.fuel |S|`. -/
theorem runL_farthest (S : Array Nat) (X : Ext) (hX : ExtSound External.mayBeEmpty S X) :
    ∀ s t q Δ p ex, Chain Generated.grammar S X (.ref Generated.goal) 0 [] s t q Δ →
      TermFail Generated.grammar S X s Δ t q p ex →
        p ≤ (runL S X (Generated.fuel S.size)).2.pos := by
  intro s t q Δ p ex hc ht
  obtain ⟨r, hr, -⟩ := runL_result S X hX
  generalize hR : runL S X (Generated.fuel S.size) = R at hr ⊢
  obtain ⟨r1, f1⟩ := R
  simp only at hr
  subst hr
  unfold runL at hR
  obtain ⟨-, -, h⟩ := traceL_far _ _ _ _ _ _ _ _ hR (fun _ => rfl)
  exact h s t q Δ p ex hc (by rw [List.append_nil]; exact ht)

/-- **The farthest position is where the source text stops being matchable**
    (sec-grammar-notation-syntax-errors, sec-match): for answers of the external nonterminals that
    respect sec-external-nonterminals-conventions, if the run of a source text records a failure
    `x`, then the farthest position is the greatest position at which a path of Match from
    `Component` at 0 fails: `x` is the failure at the end of such a path, at the farthest
    position, with the path's invocations as its stack, and no such path fails after it. -/
theorem runL_pos_max (S : Array Nat) (X : Ext) (hX : ExtSound External.mayBeEmpty S X)
    (x : FailureL) (hx : x ∈ (runL S X (Generated.fuel S.size)).2.fails) :
    (∃ t q Δ, Chain Generated.grammar S X (.ref Generated.goal) 0 [] x.fail.stack t q Δ ∧
      TermFail Generated.grammar S X x.fail.stack Δ t q (runL S X (Generated.fuel S.size)).2.pos
        x.fail.expected) ∧
    ∀ s t q Δ p ex, Chain Generated.grammar S X (.ref Generated.goal) 0 [] s t q Δ →
      TermFail Generated.grammar S X s Δ t q p ex → p ≤ (runL S X (Generated.fuel S.size)).2.pos := by
  refine ⟨?_, runL_farthest S X hX⟩
  obtain ⟨s, t, q, Δ, hst, hc, ht⟩ := runL_recorded S X _ x hx
  rw [List.append_nil] at hst ht
  exact ⟨t, q, Δ, hst ▸ hc, hst ▸ ht⟩

/-! ## The precedence rules of continuation tags on the failures of the run -/

/-- **The failure that gives the code of a continuation tag ends a path of the match at the
    farthest position** (each.continuation-precedence, each.continuation-invalid,
    await.continuation-precedence, await.continuation-invalid, sec-grammar-notation-syntax-errors):
    under the hypotheses of `Int.syntaxErrorInt_cont` (in particular without the second match of
    notation.syntax-error.ts-retry, `XTs = none`), the code of `syntaxErrorInt` is `c`, it comes
    from a failure `x` of the run to which a precedence rule applies, with the context that
    `contPrecedence_sound` states, and `x` is `Recorded`: its stack, which `contContext` and the
    rules read (the frames of `EachBlockElse` and `AwaitBlockRest`), is the stack of invocations of
    a path of Match from `Component` at 0, along which every expression before the failure in a
    sequence or a repetition matched and every alternative before it failed; the frame of
    `AwaitBlockRest` (or `EachBlockElse`) is an invocation on that path. -/
theorem syntaxErrorInt_cont_recorded (S : Array Nat) (X : Ext)
    (hX : ExtSound External.mayBeEmpty S X) (D : DeclOracle) (c : String)
    (hr : acceptedL S.size (runL S X (Generated.fuel S.size)).1 = false)
    (hd : Int.declCodeInt S X D (runL S X (Generated.fuel S.size)).2.decls = none)
    (hcss : cssEof S (runL S X (Generated.fuel S.size)).2.toFarthest = none)
    (hc : (runL S X (Generated.fuel S.size)).2.fails.findSome?
      (fun x => Int.contPrecedence S X (runL S X (Generated.fuel S.size)).2.pos x.fail) = some c) :
    (Int.syntaxErrorInt S X none D).map (·.code) = some c ∧
      ∃ x ∈ (runL S X (Generated.fuel S.size)).2.fails,
        Int.contPrecedence S X (runL S X (Generated.fuel S.size)).2.pos x.fail = some c ∧
        (∃ u k fr t t', contContext S (runL S X (Generated.fuel S.size)).2.pos x.fail =
            some (u, k, fr) ∧ tagAt S (runL S X (Generated.fuel S.size)).2.pos = some (t, t') ∧
          ((k = Generated.NT.EachBlock ∧ fr.any (·.1 == Generated.NT.EachBlockElse) = true ∧
              eachContinuationCode S u true = some c) ∨
           (k = Generated.NT.AwaitBlock ∧ ∃ s, (Generated.NT.AwaitBlockRest, s) ∈ x.fail.stack ∧ s < t ∧
             ∃ ht hc : Bool, Int.awaitContinuationCode S u ht hc = some c ∧
               (ht = true → ∃ e ∈ Int.awaitThenPrefixes, ∃ Γ,
                 Match Generated.grammar S X e s [] (some (t, Γ))) ∧
               (hc = true → ∃ e ∈ Int.awaitCatchPrefixes, ∃ Γ,
                 Match Generated.grammar S X e s [] (some (t, Γ)))))) ∧
        Recorded Generated.grammar S X (.ref Generated.goal) 0 [] []
          (runL S X (Generated.fuel S.size)).2.pos x ∧
        ∀ fr ∈ x.fail.stack, fr.2 ≤ (runL S X (Generated.fuel S.size)).2.pos ∧
          ∃ d, Generated.grammar.rules[fr.1]? = some d := by
  obtain ⟨h1, -⟩ := Int.syntaxErrorInt_cont S X D c hr hd hcss hc
  obtain ⟨x, hx, hxc⟩ := List.exists_of_findSome?_eq_some hc
  exact ⟨h1, x, hx, hxc, Int.contPrecedence_sound S X _ x.fail c hxc, runL_recorded S X _ x hx,
    (runL_stack S X hX _ x hx).2.1⟩

end SvelteSyntax.RowsFail
