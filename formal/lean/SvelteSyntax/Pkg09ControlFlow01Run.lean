/-
  Annex D.4 (SvelteSyntax), work package 09-control-flow-01: a calculus for the result of Match
  (sec-match) together with every failure on the way.

  `Fails S X e i Γ stk fs p ex`: a path of Match from the expression `e` at `i` in `Γ`, inside the
  invocations `stk`, ends in a terminal that fails at the position `p` with the stack `fs`
  (`RowsFail.Recorded`, for any failure). `J P T stk e i Γ r h` says that Match(e, i, Γ) returns
  `r`, that every such failure satisfies `P`, and, when the flag `h` is true, that one of them
  satisfies `T`. There is one rule for each step of sec-match, so the failures of an expression
  are computed from those of its parts. The rules are used in `Pkg09ControlFlow01Open.lean` with
  `P` "no failure is after the block tag, and those at the farthest position have no other code",
  and `T` "the failure is at that position and has the code".
-/
import SvelteSyntax.RowsFailures

namespace SvelteSyntax.Pkg09ControlFlow01

open SvelteCore SvelteSyntax SvelteSyntax.Generated SvelteSyntax.Errors SvelteSyntax.Full
  SvelteSyntax.RowsFail

/-- A stack of nonterminal invocations, innermost first (sec-grammar-notation-syntax-errors). -/
abbrev Stk := List (Nat × Nat)

/-- A property of a failure: its stack, its position and what was expected
    (sec-grammar-notation-syntax-errors). -/
abbrev FailProp := Stk → Nat → Expected → Prop

variable (S : Array Nat) (X : Ext)

/-- A path of Match from `e` at `i` in `Γ`, inside the invocations `stk`, ends in a terminal that
    fails: its stack `fs`, the position `p` at which it fails and what was expected (sec-match,
    `RowsFail.Chain`, `RowsFail.TermFail`). -/
def Fails (e : Expr) (i : Nat) (Γ : Env) (stk fs : Stk) (p : Nat) (ex : Expected) : Prop :=
  ∃ s t q Δ, fs = s ++ stk ∧ Chain grammar S X e i Γ s t q Δ ∧ TermFail grammar S X fs Δ t q p ex

/-- Match(e, i, Γ) returns `r`; every failure on the way satisfies `P`; and with the flag `h`, one
    of them satisfies `T` (sec-match, sec-grammar-notation-syntax-errors). -/
structure J (P T : FailProp) (stk : Stk) (e : Expr) (i : Nat) (Γ : Env) (r : Option (Nat × Env))
    (h : Bool) : Prop where
  run : Match grammar S X e i Γ r
  all : ∀ fs p ex, Fails S X e i Γ stk fs p ex → P fs p ex
  hit : h = true → ∃ fs p ex, Fails S X e i Γ stk fs p ex ∧ T fs p ex

variable {S : Array Nat} {X : Ext} {P T : FailProp} {stk : Stk} {i j : Nat} {Γ Γ₁ : Env}
  {r : Option (Nat × Env)} {h h₁ h₂ : Bool} {a b : Expr}

/-- The flag may be dropped (sec-match). -/
theorem J.flag (x : J S X P T stk a i Γ r h) (e : h₁ = true → h = true) :
    J S X P T stk a i Γ r h₁ := ⟨x.run, x.all, fun k => x.hit (e k)⟩

/-- Step 7.b of Match (sec-match). -/
theorem J.seq (x : J S X P T stk a i Γ (some (j, Γ₁)) h₁) (y : J S X P T stk b j Γ₁ r h₂) :
    J S X P T stk (.seq a b) i Γ r (h₁ || h₂) := by
  refine ⟨.seqOk x.run y.run, ?_, ?_⟩
  · rintro fs p ex ⟨s, t, q, Δ, hs, hc, ht⟩
    cases hc with
    | here => cases ht
    | seqL hc => exact x.all _ _ _ ⟨s, t, q, Δ, hs, hc, ht⟩
    | seqR hm hc =>
      have := hm.det x.run
      simp only [Option.some.injEq, Prod.mk.injEq] at this
      obtain ⟨rfl, rfl⟩ := this
      exact y.all _ _ _ ⟨s, t, q, Δ, hs, hc, ht⟩
  · intro hh
    simp only [Bool.or_eq_true] at hh
    rcases hh with hh | hh
    · obtain ⟨fs, p, ex, ⟨s, t, q, Δ, hs, hc, ht⟩, k⟩ := x.hit hh
      exact ⟨fs, p, ex, ⟨s, t, q, Δ, hs, .seqL hc, ht⟩, k⟩
    · obtain ⟨fs, p, ex, ⟨s, t, q, Δ, hs, hc, ht⟩, k⟩ := y.hit hh
      exact ⟨fs, p, ex, ⟨s, t, q, Δ, hs, .seqR x.run hc, ht⟩, k⟩

/-- Step 7.a of Match (sec-match). -/
theorem J.seqNo (x : J S X P T stk a i Γ none h) : J S X P T stk (.seq a b) i Γ none h := by
  refine ⟨.seqFail x.run, ?_, ?_⟩
  · rintro fs p ex ⟨s, t, q, Δ, hs, hc, ht⟩
    cases hc with
    | here => cases ht
    | seqL hc => exact x.all _ _ _ ⟨s, t, q, Δ, hs, hc, ht⟩
    | seqR hm hc => have := hm.det x.run; simp at this
  · intro hh
    obtain ⟨fs, p, ex, ⟨s, t, q, Δ, hs, hc, ht⟩, k⟩ := x.hit hh
    exact ⟨fs, p, ex, ⟨s, t, q, Δ, hs, .seqL hc, ht⟩, k⟩

/-- Step 8.a of Match (sec-match). -/
theorem J.choiceL {p : Nat × Env} (x : J S X P T stk a i Γ (some p) h) :
    J S X P T stk (.choice a b) i Γ (some p) h := by
  refine ⟨.choiceOk x.run, ?_, ?_⟩
  · rintro fs p ex ⟨s, t, q, Δ, hs, hc, ht⟩
    cases hc with
    | here => cases ht
    | choiceL hc => exact x.all _ _ _ ⟨s, t, q, Δ, hs, hc, ht⟩
    | choiceR hm hc => have := hm.det x.run; simp at this
  · intro hh
    obtain ⟨fs, p, ex, ⟨s, t, q, Δ, hs, hc, ht⟩, k⟩ := x.hit hh
    exact ⟨fs, p, ex, ⟨s, t, q, Δ, hs, .choiceL hc, ht⟩, k⟩

/-- Step 8.b of Match (sec-match). -/
theorem J.choiceR (x : J S X P T stk a i Γ none h₁) (y : J S X P T stk b i Γ r h₂) :
    J S X P T stk (.choice a b) i Γ r (h₁ || h₂) := by
  refine ⟨.choiceNext x.run y.run, ?_, ?_⟩
  · rintro fs p ex ⟨s, t, q, Δ, hs, hc, ht⟩
    cases hc with
    | here => cases ht
    | choiceL hc => exact x.all _ _ _ ⟨s, t, q, Δ, hs, hc, ht⟩
    | choiceR hm hc => exact y.all _ _ _ ⟨s, t, q, Δ, hs, hc, ht⟩
  · intro hh
    simp only [Bool.or_eq_true] at hh
    rcases hh with hh | hh
    · obtain ⟨fs, p, ex, ⟨s, t, q, Δ, hs, hc, ht⟩, k⟩ := x.hit hh
      exact ⟨fs, p, ex, ⟨s, t, q, Δ, hs, .choiceL hc, ht⟩, k⟩
    · obtain ⟨fs, p, ex, ⟨s, t, q, Δ, hs, hc, ht⟩, k⟩ := y.hit hh
      exact ⟨fs, p, ex, ⟨s, t, q, Δ, hs, .choiceR x.run hc, ht⟩, k⟩

/-- The failures of `e?` are those of `e` (sec-match step 9). -/
theorem J.optAux {r' : Option (Nat × Env)} (x : J S X P T stk a i Γ r' h)
    (hr : Match grammar S X (.opt a) i Γ r) : J S X P T stk (.opt a) i Γ r h := by
  refine ⟨hr, ?_, ?_⟩
  · rintro fs p ex ⟨s, t, q, Δ, hs, hc, ht⟩
    cases hc with
    | here => cases ht
    | opt hc => exact x.all _ _ _ ⟨s, t, q, Δ, hs, hc, ht⟩
  · intro hh
    obtain ⟨fs, p, ex, ⟨s, t, q, Δ, hs, hc, ht⟩, k⟩ := x.hit hh
    exact ⟨fs, p, ex, ⟨s, t, q, Δ, hs, .opt hc, ht⟩, k⟩

/-- Step 9.a of Match (sec-match). -/
theorem J.optYes {p : Nat × Env} (x : J S X P T stk a i Γ (some p) h) :
    J S X P T stk (.opt a) i Γ (some p) h := x.optAux (.optOk x.run)

/-- Step 9.b of Match (sec-match). -/
theorem J.optNo (x : J S X P T stk a i Γ none h) : J S X P T stk (.opt a) i Γ (some (i, Γ)) h :=
  x.optAux (.optNone x.run)

/-- The end of a repetition (sec-match step 10). -/
theorem J.starEnd (x : J S X P T stk a i Γ none h) :
    J S X P T stk (.star a) i Γ (some (i, Γ)) h := by
  refine ⟨.starDone x.run, ?_, ?_⟩
  · rintro fs p ex ⟨s, t, q, Δ, hs, hc, ht⟩
    cases hc with
    | here => cases ht
    | starIn hc => exact x.all _ _ _ ⟨s, t, q, Δ, hs, hc, ht⟩
    | starNext hm hc => have := hm.det x.run; simp at this
  · intro hh
    obtain ⟨fs, p, ex, ⟨s, t, q, Δ, hs, hc, ht⟩, k⟩ := x.hit hh
    exact ⟨fs, p, ex, ⟨s, t, q, Δ, hs, .starIn hc, ht⟩, k⟩

/-- One more repetition (sec-match step 10). -/
theorem J.starNext (x : J S X P T stk a i Γ (some (j, Γ₁)) h₁)
    (y : J S X P T stk (.star a) j Γ₁ r h₂) : J S X P T stk (.star a) i Γ r (h₁ || h₂) := by
  refine ⟨.starStep x.run y.run, ?_, ?_⟩
  · rintro fs p ex ⟨s, t, q, Δ, hs, hc, ht⟩
    cases hc with
    | here => cases ht
    | starIn hc => exact x.all _ _ _ ⟨s, t, q, Δ, hs, hc, ht⟩
    | starNext hm hc =>
      have := hm.det x.run
      simp only [Option.some.injEq, Prod.mk.injEq] at this
      obtain ⟨rfl, rfl⟩ := this
      exact y.all _ _ _ ⟨s, t, q, Δ, hs, hc, ht⟩
  · intro hh
    simp only [Bool.or_eq_true] at hh
    rcases hh with hh | hh
    · obtain ⟨fs, p, ex, ⟨s, t, q, Δ, hs, hc, ht⟩, k⟩ := x.hit hh
      exact ⟨fs, p, ex, ⟨s, t, q, Δ, hs, .starIn hc, ht⟩, k⟩
    · obtain ⟨fs, p, ex, ⟨s, t, q, Δ, hs, hc, ht⟩, k⟩ := y.hit hh
      exact ⟨fs, p, ex, ⟨s, t, q, Δ, hs, .starNext x.run hc, ht⟩, k⟩

/-- Step 11 of Match (sec-match). -/
theorem J.plus (x : J S X P T stk (.seq a (.star a)) i Γ r h) :
    J S X P T stk (.plus a) i Γ r h := by
  refine ⟨.plus x.run, ?_, ?_⟩
  · rintro fs p ex ⟨s, t, q, Δ, hs, hc, ht⟩
    cases hc with
    | here => cases ht
    | plus hc => exact x.all _ _ _ ⟨s, t, q, Δ, hs, hc, ht⟩
  · intro hh
    obtain ⟨fs, p, ex, ⟨s, t, q, Δ, hs, hc, ht⟩, k⟩ := x.hit hh
    exact ⟨fs, p, ex, ⟨s, t, q, Δ, hs, .plus hc, ht⟩, k⟩

/-- Step 3 of Match (sec-match): the invocation is pushed on the stack of the failures inside. -/
theorem J.ref {k : Nat} (hk : grammar.rules[k]? = some b)
    (x : J S X P T ((k, i) :: stk) b i Γ r h) :
    J S X P T stk (.ref k) i Γ (r.map fun p => (p.1, Γ)) h := by
  refine ⟨.ref hk x.run, ?_, ?_⟩
  · rintro fs p ex ⟨s, t, q, Δ, hs, hc, ht⟩
    cases hc with
    | here => cases ht
    | @call _ _ _ _ s _ _ _ hk' hc =>
      rw [hk] at hk'
      cases hk'
      exact x.all _ _ _ ⟨s, t, q, Δ, by simpa using hs, hc, ht⟩
  · intro hh
    obtain ⟨fs, p, ex, ⟨s, t, q, Δ, hs, hc, ht⟩, k⟩ := x.hit hh
    exact ⟨fs, p, ex, ⟨_, t, q, Δ, by simpa using hs, .call hk hc, ht⟩, k⟩

/-- `J.ref` for a match. -/
theorem J.refS {k : Nat} (hk : grammar.rules[k]? = some b)
    (x : J S X P T ((k, i) :: stk) b i Γ (some (j, Γ₁)) h) :
    J S X P T stk (.ref k) i Γ (some (j, Γ)) h := J.ref hk x

/-- `J.ref` for a failure. -/
theorem J.refN {k : Nat} (hk : grammar.rules[k]? = some b)
    (x : J S X P T ((k, i) :: stk) b i Γ none h) :
    J S X P T stk (.ref k) i Γ none h := J.ref hk x

/-- Step 6 of Match (sec-match). -/
theorem J.capture {c : Nat} (x : J S X P T stk a i Γ r h) :
    J S X P T stk (.capture c a) i Γ (r.map fun p => (p.1, (c, slice S i p.1) :: p.2)) h := by
  refine ⟨.capture x.run, ?_, ?_⟩
  · rintro fs p ex ⟨s, t, q, Δ, hs, hc, ht⟩
    cases hc with
    | here => cases ht
    | capture hc => exact x.all _ _ _ ⟨s, t, q, Δ, hs, hc, ht⟩
  · intro hh
    obtain ⟨fs, p, ex, ⟨s, t, q, Δ, hs, hc, ht⟩, k⟩ := x.hit hh
    exact ⟨fs, p, ex, ⟨s, t, q, Δ, hs, .capture hc, ht⟩, k⟩

/-- Step 12 of Match (sec-match): a lookahead records no failure. -/
theorem J.and (x : Match grammar S X (.and a) i Γ r) : J S X P T stk (.and a) i Γ r false := by
  refine ⟨x, ?_, by simp⟩
  rintro fs p ex ⟨s, t, q, Δ, hs, hc, ht⟩
  cases hc with | here => cases ht

/-- Step 12 of Match (sec-match), when the operand does not match. -/
theorem J.andNo (x : Match grammar S X a i Γ none) : J S X P T stk (.and a) i Γ none false :=
  .and (Match.and x)

/-- Step 12 of Match (sec-match), when the operand matches. -/
theorem J.andYes {p : Nat × Env} (x : Match grammar S X a i Γ (some p)) :
    J S X P T stk (.and a) i Γ (some (i, Γ)) false := .and (Match.and x)

/-- Step 13 of Match (sec-match), when the operand does not match. -/
theorem J.notOk (x : Match grammar S X a i Γ none) :
    J S X P T stk (.not a) i Γ (some (i, Γ)) false := by
  refine ⟨.not x, ?_, by simp⟩
  rintro fs p ex ⟨s, t, q, Δ, hs, hc, ht⟩
  cases hc with
  | here => cases ht with | not hm => have := hm.det x; simp at this

/-- Step 13 of Match (sec-match), when the operand matches: a failure at `i`. -/
theorem J.notNo {p : Nat × Env} (x : Match grammar S X a i Γ (some p)) (hP : P stk i .notMatched)
    (hT : h = true → T stk i .notMatched) : J S X P T stk (.not a) i Γ none h := by
  refine ⟨.not x, ?_, fun hh => ⟨stk, i, _, ⟨[], _, i, Γ, rfl, .here, .not x⟩, hT hh⟩⟩
  rintro fs p ex ⟨s, t, q, Δ, hs, hc, ht⟩
  cases hc with
  | here => cases ht with | not hm => simp only [List.nil_append] at hs; subst hs; exact hP

/-- Step 1 of Match (sec-match). -/
theorem J.lit {cps : List Nat} {ci : Bool} (x : litStep S cps ci i = some j) :
    J S X P T stk (.lit cps ci) i Γ (some (j, Γ)) false := by
  have hm : Match grammar S X (.lit cps ci) i Γ _ := .lit
  rw [x] at hm
  refine ⟨hm, ?_, by simp⟩
  rintro fs p ex ⟨s, t, q, Δ, hs, hc, ht⟩
  cases hc with | here => cases ht with | lit hl => rw [x] at hl; cases hl

/-- Step 1 of Match (sec-match): a literal fails at its first code point that differs. -/
theorem J.litNo {cps : List Nat} {ci : Bool} (x : litStep S cps ci i = none)
    (hP : P stk (i + litK S stk cps ci i) (.lit cps (litK S stk cps ci i)))
    (hT : h = true → T stk (i + litK S stk cps ci i) (.lit cps (litK S stk cps ci i))) :
    J S X P T stk (.lit cps ci) i Γ none h := by
  have hm : Match grammar S X (.lit cps ci) i Γ _ := .lit
  rw [x] at hm
  refine ⟨hm, ?_, fun hh => ⟨stk, _, _, ⟨[], _, i, Γ, rfl, .here, .lit x⟩, hT hh⟩⟩
  rintro fs p ex ⟨s, t, q, Δ, hs, hc, ht⟩
  cases hc with
  | here => cases ht with | lit hl => simp only [List.nil_append] at hs; subst hs; exact hP

/-- Step 2 of Match (sec-match). -/
theorem J.cls {neg : Bool} {rs : List (Nat × Nat)} (x : clsStep S neg rs i = some j) :
    J S X P T stk (.cls neg rs) i Γ (some (j, Γ)) false := by
  have hm : Match grammar S X (.cls neg rs) i Γ _ := .cls
  rw [x] at hm
  refine ⟨hm, ?_, by simp⟩
  rintro fs p ex ⟨s, t, q, Δ, hs, hc, ht⟩
  cases hc with | here => cases ht with | cls hl => rw [x] at hl; cases hl

/-- Step 2 of Match (sec-match). -/
theorem J.clsNo {neg : Bool} {rs : List (Nat × Nat)} (x : clsStep S neg rs i = none)
    (hP : P stk i .cls) (hT : h = true → T stk i .cls) :
    J S X P T stk (.cls neg rs) i Γ none h := by
  have hm : Match grammar S X (.cls neg rs) i Γ _ := .cls
  rw [x] at hm
  refine ⟨hm, ?_, fun hh => ⟨stk, _, _, ⟨[], _, i, Γ, rfl, .here, .cls x⟩, hT hh⟩⟩
  rintro fs p ex ⟨s, t, q, Δ, hs, hc, ht⟩
  cases hc with
  | here => cases ht with | cls hl => simp only [List.nil_append] at hs; subst hs; exact hP

/-- Step 4 of Match (sec-match). -/
theorem J.ext {x : External} (hx : X x i = some j) :
    J S X P T stk (.ext x) i Γ (some (j, Γ)) false := by
  have hm : Match grammar S X (.ext x) i Γ _ := .ext
  rw [hx] at hm
  refine ⟨hm, ?_, by simp⟩
  rintro fs p ex ⟨s, t, q, Δ, hs, hc, ht⟩
  cases hc with | here => cases ht with | ext hl => rw [hx] at hl; cases hl

/-- Step 4 of Match (sec-match). -/
theorem J.extNo {x : External} (hx : X x i = none)
    (hP : P stk (if parserExternal x then extFailPos S i else i) (.ext x i))
    (hT : h = true → T stk (if parserExternal x then extFailPos S i else i) (.ext x i)) :
    J S X P T stk (.ext x) i Γ none h := by
  have hm : Match grammar S X (.ext x) i Γ _ := .ext
  rw [hx] at hm
  refine ⟨hm, ?_, fun hh => ⟨stk, _, _, ⟨[], _, i, Γ, rfl, .here, .ext hx⟩, hT hh⟩⟩
  rintro fs p ex ⟨s, t, q, Δ, hs, hc, ht⟩
  cases hc with
  | here => cases ht with | ext hl => simp only [List.nil_append] at hs; subst hs; exact hP

/-- Step 5 of Match (sec-match). -/
theorem J.backref {x : Nat} (hx : backrefStep S Γ x i = some j) :
    J S X P T stk (.backref x) i Γ (some (j, Γ)) false := by
  have hm : Match grammar S X (.backref x) i Γ _ := .backref
  rw [hx] at hm
  refine ⟨hm, ?_, by simp⟩
  rintro fs p ex ⟨s, t, q, Δ, hs, hc, ht⟩
  cases hc with | here => cases ht with | backref hl => rw [hx] at hl; cases hl

/-- Step 5 of Match (sec-match). -/
theorem J.backrefNo {x : Nat} (hx : backrefStep S Γ x i = none) (hP : P stk i .backref)
    (hT : h = true → T stk i .backref) : J S X P T stk (.backref x) i Γ none h := by
  have hm : Match grammar S X (.backref x) i Γ _ := .backref
  rw [hx] at hm
  refine ⟨hm, ?_, fun hh => ⟨stk, _, _, ⟨[], _, i, Γ, rfl, .here, .backref hx⟩, hT hh⟩⟩
  rintro fs p ex ⟨s, t, q, Δ, hs, hc, ht⟩
  cases hc with
  | here => cases ht with | backref hl => simp only [List.nil_append] at hs; subst hs; exact hP

/-! ## Sequences and choices as lists -/

/-- A sequence `e₁ e₂ ... e` of expressions, right-nested, ending in `e` (sec-match). -/
def seqTo : List Expr → Expr → Expr
  | [], e => e
  | a :: as, e => .seq a (seqTo as e)

/-- An ordered choice of the alternatives of a list and `e` (sec-match). -/
def choiceTo : List Expr → Expr → Expr
  | [], e => e
  | a :: as, e => .choice a (choiceTo as e)

/-- When every alternative before the last does not match, the choice is the last one
    (sec-match step 8). -/
theorem J.choices {as : List Expr} {e : Expr} (hs : ∀ a ∈ as, J S X P T stk a i Γ none false)
    (x : J S X P T stk e i Γ r h) : J S X P T stk (choiceTo as e) i Γ r h := by
  induction as with
  | nil => exact x
  | cons a as ih =>
    exact (J.choiceR (hs a List.mem_cons_self)
      (ih fun a ha => hs a (List.mem_cons_of_mem _ ha))).flag (by simp)

/-- When no alternative matches, one with the flag gives the flag (sec-match step 8). -/
theorem J.choicesAt {as : List Expr} {e : Expr} (hs : ∀ a ∈ as, J S X P T stk a i Γ none false)
    (he : J S X P T stk e i Γ none false)
    (hx : ∃ a ∈ as ++ [e], J S X P T stk a i Γ none true) :
    J S X P T stk (choiceTo as e) i Γ none true := by
  induction as with
  | nil => obtain ⟨a, ha, x⟩ := hx; simp only [List.nil_append, List.mem_singleton] at ha; subst ha; exact x
  | cons a as ih =>
    have hs' := fun a ha => hs a (List.mem_cons_of_mem _ ha)
    obtain ⟨a', ha', x⟩ := hx
    simp only [List.cons_append, List.mem_cons] at ha'
    rcases ha' with rfl | ha'
    · exact (J.choiceR x (J.choices hs' he)).flag (by simp)
    · exact (J.choiceR (hs a List.mem_cons_self) (ih hs' ⟨a', ha', x⟩)).flag (by simp)

/-! ## Every failure at the farthest position is recorded -/

/-- The failure of the stack `fs` with the expectation `ex` at `p` is before the farthest position
    of `f`, or it is one of the recorded failures (sec-grammar-notation-syntax-errors). -/
def Kept (f : FarthestL) (fs : Stk) (p : Nat) (ex : Expected) : Prop :=
  p < f.pos ∨ p = f.pos ∧ ∃ y ∈ f.fails, y.fail = { expected := ex, stack := fs }

/-- What a run from `f` to `f'` over the failures `F` keeps: the failures kept before stay kept,
    the failures `F` are kept, and the positions of failed declarations are old or from `F`
    (sec-grammar-notation-syntax-errors, sec-externallexicaldeclaration). -/
def Step (f f' : FarthestL) (F : FailProp) : Prop :=
  Wf f' ∧ (∀ fs p ex, Kept f fs p ex → Kept f' fs p ex) ∧ (∀ fs p ex, F fs p ex → Kept f' fs p ex) ∧
    ∀ d ∈ f'.decls, d ∈ f.decls ∨ ∃ fs p, F fs p (.ext .lexicalDeclaration d)

theorem Step.same {f : FarthestL} {F : FailProp} (hw : Wf f) (hF : ∀ fs p ex, ¬ F fs p ex) :
    Step f f F := ⟨hw, fun _ _ _ h => h, fun _ _ _ h => absurd h (hF _ _ _), fun _ h => .inl h⟩

theorem Step.trans {f f₁ f₂ : FarthestL} {F G : FailProp} (x : Step f f₁ F) (y : Step f₁ f₂ G) :
    Step f f₂ (fun fs p ex => F fs p ex ∨ G fs p ex) := by
  refine ⟨y.1, fun _ _ _ h => y.2.1 _ _ _ (x.2.1 _ _ _ h), ?_, ?_⟩
  · rintro fs p ex (h | h)
    · exact y.2.1 _ _ _ (x.2.2.1 _ _ _ h)
    · exact y.2.2.1 _ _ _ h
  · intro d hd
    rcases y.2.2.2 d hd with h | ⟨fs, p, h⟩
    · rcases x.2.2.2 d h with h | ⟨fs, p, h⟩
      · exact .inl h
      · exact .inr ⟨fs, p, .inl h⟩
    · exact .inr ⟨fs, p, .inr h⟩

theorem Step.of_iff {f f' : FarthestL} {F G : FailProp} (x : Step f f' F)
    (h : ∀ fs p ex, G fs p ex ↔ F fs p ex) : Step f f' G := by
  refine ⟨x.1, x.2.1, fun _ _ _ k => x.2.2.1 _ _ _ ((h _ _ _).mp k), fun d hd => ?_⟩
  rcases x.2.2.2 d hd with k | ⟨fs, p, k⟩
  · exact .inl k
  · exact .inr ⟨fs, p, (h _ _ _).mpr k⟩

/-- Recording one failure (sec-grammar-notation-syntax-errors). -/
theorem Step.add {f : FarthestL} (hw : Wf f) (p : Nat) (x : FailureL) :
    Step f (f.add p x) (fun fs q ex => fs = x.fail.stack ∧ q = p ∧ ex = x.fail.expected) := by
  have hx : x.fail = { expected := x.fail.expected, stack := x.fail.stack } := rfl
  refine ⟨(add_far hw).2.2, ?_, ?_, ?_⟩
  · rintro fs q ex h
    unfold FarthestL.add
    split
    · rename_i hc
      simp only [Bool.or_eq_true, decide_eq_true_eq, List.isEmpty_iff] at hc
      rcases h with h | ⟨rfl, y, hy, h⟩
      · rcases hc with hc | hc
        · exact .inl (Nat.lt_trans h hc)
        · rw [hw hc] at h; exact absurd h (Nat.not_lt_zero _)
      · rcases hc with hc | hc
        · exact .inl hc
        · rw [hc] at hy; cases hy
    · split
      · rcases h with h | ⟨rfl, y, hy, h⟩
        · exact .inl h
        · exact .inr ⟨rfl, y, List.mem_append_left _ hy, h⟩
      · exact h
  · rintro fs q ex ⟨rfl, rfl, rfl⟩
    unfold FarthestL.add
    split
    · exact .inr ⟨rfl, x, List.mem_singleton.mpr rfl, hx⟩
    · rename_i hc
      simp only [Bool.or_eq_true, decide_eq_true_eq, List.isEmpty_iff, not_or] at hc
      split
      · rename_i hp
        exact .inr ⟨beq_iff_eq.mp hp, x, List.mem_append_right _ (List.mem_singleton.mpr rfl), hx⟩
      · rename_i hp
        simp only [beq_iff_eq] at hp
        exact .inl (by omega)
  · intro d hd
    left
    unfold FarthestL.add at hd
    split at hd
    · exact hd
    · split at hd <;> exact hd

/-- The failures inside a lookahead leave the recorded failures and declarations
    (sec-grammar-notation-syntax-errors). -/
theorem traceL_look_decls : ∀ (n : Nat) (e : Expr) (i : Nat) (σ : St) (stk : Stk) (f : FarthestL),
    (traceL grammar S X n e i σ stk true f).2.decls = f.decls := by
  have look : ∀ (f : FarthestL) (b : Bool) (x : Failure), (f.addLook b x).decls = f.decls := by
    intro f b x; unfold FarthestL.addLook; split <;> rfl
  intro n
  induction n with
  | zero => intro e i σ stk f; rfl
  | succ n ih =>
    intro e i σ stk f
    cases e with
    | lit cps ci =>
      simp only [traceL]
      cases litStep S cps ci i with
      | some j => rfl
      | none => simp only [failL, ite_true]; exact look _ _ _
    | cls neg rs =>
      simp only [traceL]
      cases clsStep S neg rs i with
      | some j => rfl
      | none => simp only [failL, ite_true]; exact look _ _ _
    | any =>
      simp only [traceL]
      cases anyStep S i with
      | some j => rfl
      | none => simp only [failL, ite_true]; exact look _ _ _
    | ext x =>
      simp only [traceL]
      cases X x i with
      | some j => rfl
      | none =>
        simp only [failL, ite_true, Bool.not_true, Bool.false_and, Bool.false_eq_true, ite_false]
        exact look _ _ _
    | backref x =>
      simp only [traceL]
      cases backrefStep S σ.1 x i with
      | some j => rfl
      | none => simp only [failL, ite_true]; exact look _ _ _
    | ref k =>
      rw [traceL_ref]
      cases grammar.rules[k]? with
      | none => rfl
      | some b => exact ih b i σ _ f
    | capture x e => rw [traceL_capture]; exact ih e i σ stk f
    | seq e₁ e₂ =>
      rw [traceL_seq]
      have h1 := ih e₁ i σ stk f
      rcases hL : traceL grammar S X n e₁ i σ stk true f with ⟨r, f'⟩
      rw [hL] at h1
      rcases r with _ | _ | p
      · exact h1
      · exact h1
      · exact (ih e₂ p.1 p.2 stk f').trans h1
    | choice e₁ e₂ =>
      rw [traceL_choice]
      have h1 := ih e₁ i σ stk f
      rcases hL : traceL grammar S X n e₁ i σ stk true f with ⟨r, f'⟩
      rw [hL] at h1
      rcases r with _ | _ | p
      · exact h1
      · exact (ih e₂ i σ stk f').trans h1
      · exact h1
    | opt e =>
      rw [traceL_opt]
      have h1 := ih e i σ stk f
      rcases hL : traceL grammar S X n e i σ stk true f with ⟨r, f'⟩
      rw [hL] at h1
      rcases r with _ | _ | p <;> exact h1
    | star e =>
      rw [traceL_star]
      have : ∀ b i σ f, (traceLStar (fun j τ f => traceL grammar S X n e j τ stk true f) b i σ f).2.decls =
          f.decls := by
        intro b
        induction b with
        | zero => intro i σ f; rfl
        | succ b ihb =>
          intro i σ f
          simp only [traceLStar]
          have h1 := ih e i σ stk f
          rcases hL : traceL grammar S X n e i σ stk true f with ⟨r, f'⟩
          rw [hL] at h1
          rcases r with _ | _ | p
          · exact h1
          · exact h1
          · exact (ihb p.1 p.2 f').trans h1
      exact this n i σ f
    | plus e => rw [traceL_plus]; exact ih _ i σ stk f
    | and e => rw [traceL_and]; exact ih e i σ stk f
    | not e =>
      rw [traceL_not]
      simp only [Bool.not_true, Bool.false_and, Bool.false_eq_true, ite_false]
      exact ih e i σ stk f

/-- The failures of an expression that Match takes apart, from those of its parts: the direction
    from the parts (sec-match). -/
theorem Fails.up {e e' : Expr} {i i' : Nat} {Γ Γ' : Env} {fs : Stk} {p : Nat} {ex : Expected}
    (x : Fails S X e' i' Γ' stk fs p ex)
    (h : ∀ s t q Δ, Chain grammar S X e' i' Γ' s t q Δ → Chain grammar S X e i Γ s t q Δ) :
    Fails S X e i Γ stk fs p ex := by
  obtain ⟨s, t, q, Δ, hs, hc, ht⟩ := x
  exact ⟨s, t, q, Δ, hs, h _ _ _ _ hc, ht⟩

theorem fails_seq_ok (hm : Match grammar S X a i Γ (some (j, Γ₁))) (fs : Stk) (p : Nat)
    (ex : Expected) : Fails S X (.seq a b) i Γ stk fs p ex ↔
      Fails S X a i Γ stk fs p ex ∨ Fails S X b j Γ₁ stk fs p ex := by
  constructor
  · rintro ⟨s, t, q, Δ, hs, hc, ht⟩
    cases hc with
    | here => cases ht
    | seqL hc => exact .inl ⟨s, t, q, Δ, hs, hc, ht⟩
    | seqR hm' hc =>
      have := hm'.det hm
      simp only [Option.some.injEq, Prod.mk.injEq] at this
      obtain ⟨rfl, rfl⟩ := this
      exact .inr ⟨s, t, q, Δ, hs, hc, ht⟩
  · rintro (h | h)
    · exact h.up fun _ _ _ _ => .seqL
    · exact h.up fun _ _ _ _ => .seqR hm

theorem fails_seq_no (hm : Match grammar S X a i Γ none) (fs : Stk) (p : Nat)
    (ex : Expected) : Fails S X (.seq a b) i Γ stk fs p ex ↔ Fails S X a i Γ stk fs p ex := by
  constructor
  · rintro ⟨s, t, q, Δ, hs, hc, ht⟩
    cases hc with
    | here => cases ht
    | seqL hc => exact ⟨s, t, q, Δ, hs, hc, ht⟩
    | seqR hm' hc => have := hm'.det hm; simp at this
  · exact fun h => h.up fun _ _ _ _ => .seqL

theorem fails_choice_no (hm : Match grammar S X a i Γ none) (fs : Stk) (p : Nat)
    (ex : Expected) : Fails S X (.choice a b) i Γ stk fs p ex ↔
      Fails S X a i Γ stk fs p ex ∨ Fails S X b i Γ stk fs p ex := by
  constructor
  · rintro ⟨s, t, q, Δ, hs, hc, ht⟩
    cases hc with
    | here => cases ht
    | choiceL hc => exact .inl ⟨s, t, q, Δ, hs, hc, ht⟩
    | choiceR hm' hc => exact .inr ⟨s, t, q, Δ, hs, hc, ht⟩
  · rintro (h | h)
    · exact h.up fun _ _ _ _ => .choiceL
    · exact h.up fun _ _ _ _ => .choiceR hm

theorem fails_choice_ok {q : Nat × Env} (hm : Match grammar S X a i Γ (some q)) (fs : Stk) (p : Nat)
    (ex : Expected) : Fails S X (.choice a b) i Γ stk fs p ex ↔ Fails S X a i Γ stk fs p ex := by
  constructor
  · rintro ⟨s, t, q, Δ, hs, hc, ht⟩
    cases hc with
    | here => cases ht
    | choiceL hc => exact ⟨s, t, q, Δ, hs, hc, ht⟩
    | choiceR hm' hc => have := hm'.det hm; simp at this
  · exact fun h => h.up fun _ _ _ _ => .choiceL

theorem fails_ref {k : Nat} (hk : grammar.rules[k]? = some b) (fs : Stk) (p : Nat)
    (ex : Expected) :
    Fails S X (.ref k) i Γ stk fs p ex ↔ Fails S X b i Γ ((k, i) :: stk) fs p ex := by
  constructor
  · rintro ⟨s, t, q, Δ, hs, hc, ht⟩
    cases hc with
    | here => cases ht
    | @call _ _ _ _ s _ _ _ hk' hc =>
      rw [hk] at hk'; cases hk'
      exact ⟨s, t, q, Δ, by simpa using hs, hc, ht⟩
  · rintro ⟨s, t, q, Δ, hs, hc, ht⟩
    exact ⟨_, t, q, Δ, by simpa using hs, .call hk hc, ht⟩

theorem fails_capture {c : Nat} (fs : Stk) (p : Nat) (ex : Expected) :
    Fails S X (.capture c a) i Γ stk fs p ex ↔ Fails S X a i Γ stk fs p ex := by
  constructor
  · rintro ⟨s, t, q, Δ, hs, hc, ht⟩
    cases hc with
    | here => cases ht
    | capture hc => exact ⟨s, t, q, Δ, hs, hc, ht⟩
  · exact fun h => h.up fun _ _ _ _ => .capture

theorem fails_opt (fs : Stk) (p : Nat) (ex : Expected) :
    Fails S X (.opt a) i Γ stk fs p ex ↔ Fails S X a i Γ stk fs p ex := by
  constructor
  · rintro ⟨s, t, q, Δ, hs, hc, ht⟩
    cases hc with
    | here => cases ht
    | opt hc => exact ⟨s, t, q, Δ, hs, hc, ht⟩
  · exact fun h => h.up fun _ _ _ _ => .opt

theorem fails_plus (fs : Stk) (p : Nat) (ex : Expected) :
    Fails S X (.plus a) i Γ stk fs p ex ↔ Fails S X (.seq a (.star a)) i Γ stk fs p ex := by
  constructor
  · rintro ⟨s, t, q, Δ, hs, hc, ht⟩
    cases hc with
    | here => cases ht
    | plus hc => exact ⟨s, t, q, Δ, hs, hc, ht⟩
  · exact fun h => h.up fun _ _ _ _ => .plus

theorem fails_star_end (hm : Match grammar S X a i Γ none) (fs : Stk) (p : Nat)
    (ex : Expected) : Fails S X (.star a) i Γ stk fs p ex ↔ Fails S X a i Γ stk fs p ex := by
  constructor
  · rintro ⟨s, t, q, Δ, hs, hc, ht⟩
    cases hc with
    | here => cases ht
    | starIn hc => exact ⟨s, t, q, Δ, hs, hc, ht⟩
    | starNext hm' hc => have := hm'.det hm; simp at this
  · exact fun h => h.up fun _ _ _ _ => .starIn

theorem fails_star_next (hm : Match grammar S X a i Γ (some (j, Γ₁))) (fs : Stk) (p : Nat)
    (ex : Expected) : Fails S X (.star a) i Γ stk fs p ex ↔
      Fails S X a i Γ stk fs p ex ∨ Fails S X (.star a) j Γ₁ stk fs p ex := by
  constructor
  · rintro ⟨s, t, q, Δ, hs, hc, ht⟩
    cases hc with
    | here => cases ht
    | starIn hc => exact .inl ⟨s, t, q, Δ, hs, hc, ht⟩
    | starNext hm' hc =>
      have := hm'.det hm
      simp only [Option.some.injEq, Prod.mk.injEq] at this
      obtain ⟨rfl, rfl⟩ := this
      exact .inr ⟨s, t, q, Δ, hs, hc, ht⟩
  · rintro (h | h)
    · exact h.up fun _ _ _ _ => .starIn
    · exact h.up fun _ _ _ _ => .starNext hm

/-- The failures of a terminal, an external nonterminal, a back-reference or a lookahead are
    those of the expression itself (sec-match). -/
theorem fails_term {t : Expr} (hc : ∀ s t' q Δ, Chain grammar S X t i Γ s t' q Δ →
      s = [] ∧ t' = t ∧ q = i ∧ Δ = Γ) (fs : Stk) (p : Nat) (ex : Expected) :
    Fails S X t i Γ stk fs p ex ↔ fs = stk ∧ TermFail grammar S X stk Γ t i p ex := by
  constructor
  · rintro ⟨s, t', q, Δ, hs, hc', ht⟩
    obtain ⟨rfl, rfl, rfl, rfl⟩ := hc _ _ _ _ hc'
    simp only [List.nil_append] at hs
    subst hs
    exact ⟨rfl, ht⟩
  · rintro ⟨rfl, ht⟩
    exact ⟨[], t, i, Γ, rfl, .here, ht⟩

/-- **Every failure of the match is kept by the run** (sec-match,
    sec-grammar-notation-syntax-errors): when the run of `e` at `i` outside lookaheads has a
    result, each failure at the end of a path of Match from `e` is before the farthest position
    after the run or is one of the recorded failures there, and each position of `decls` is one
    at which a path of Match tried `@LexicalDeclaration` and failed. With `runL_recorded`, the
    recorded failures are exactly the failures of the match at the farthest position. -/
theorem traceL_step : ∀ (n : Nat) (e : Expr) (i : Nat) (σ : St) (stk : Stk) (f : FarthestL)
    (r : ResL) (f' : FarthestL), traceL grammar S X n e i σ stk false f = (some r, f') → Wf f →
      Step f f' (Fails S X e i σ.1 stk) := by
  intro n
  induction n with
  | zero => intro e i σ stk f r f' h; simp [traceL] at h
  | succ n ih =>
    intro e i σ stk f r f' h hw
    cases e with
    | lit cps ci =>
      have hF := fails_term (S := S) (X := X) (stk := stk) (Γ := σ.1) (i := i) (t := .lit cps ci)
        (fun s t' q Δ hc => by cases hc; exact ⟨rfl, rfl, rfl, rfl⟩)
      simp only [traceL] at h
      cases hl : litStep S cps ci i with
      | some j =>
        rw [hl] at h
        simp only [Prod.mk.injEq] at h
        obtain ⟨-, rfl⟩ := h
        refine .same hw fun fs p ex k => ?_
        obtain ⟨-, k⟩ := (hF _ _ _).mp k
        cases k with | lit k2 => rw [hl] at k2; cases k2
      | none =>
        rw [hl] at h
        simp only [failL, Bool.false_eq_true, ite_false, Prod.mk.injEq] at h
        obtain ⟨-, rfl⟩ := h
        refine (Step.add hw _ _).of_iff fun fs p ex => (hF _ _ _).trans ⟨?_, ?_⟩
        · rintro ⟨rfl, k⟩; cases k; exact ⟨rfl, rfl, rfl⟩
        · rintro ⟨rfl, rfl, rfl⟩; exact ⟨rfl, .lit hl⟩
    | cls neg rs =>
      have hF := fails_term (S := S) (X := X) (stk := stk) (Γ := σ.1) (i := i) (t := .cls neg rs)
        (fun s t' q Δ hc => by cases hc; exact ⟨rfl, rfl, rfl, rfl⟩)
      simp only [traceL] at h
      cases hl : clsStep S neg rs i with
      | some j =>
        rw [hl] at h
        simp only [Prod.mk.injEq] at h
        obtain ⟨-, rfl⟩ := h
        refine .same hw fun fs p ex k => ?_
        obtain ⟨-, k⟩ := (hF _ _ _).mp k
        cases k with | cls k2 => rw [hl] at k2; cases k2
      | none =>
        rw [hl] at h
        simp only [failL, Bool.false_eq_true, ite_false, Prod.mk.injEq] at h
        obtain ⟨-, rfl⟩ := h
        refine (Step.add hw _ _).of_iff fun fs p ex => (hF _ _ _).trans ⟨?_, ?_⟩
        · rintro ⟨rfl, k⟩; cases k; exact ⟨rfl, rfl, rfl⟩
        · rintro ⟨rfl, rfl, rfl⟩; exact ⟨rfl, .cls hl⟩
    | any =>
      have hF := fails_term (S := S) (X := X) (stk := stk) (Γ := σ.1) (i := i) (t := .any)
        (fun s t' q Δ hc => by cases hc; exact ⟨rfl, rfl, rfl, rfl⟩)
      simp only [traceL] at h
      cases hl : anyStep S i with
      | some j =>
        rw [hl] at h
        simp only [Prod.mk.injEq] at h
        obtain ⟨-, rfl⟩ := h
        refine .same hw fun fs p ex k => ?_
        obtain ⟨-, k⟩ := (hF _ _ _).mp k
        cases k with | any k2 => rw [hl] at k2; cases k2
      | none =>
        rw [hl] at h
        simp only [failL, Bool.false_eq_true, ite_false, Prod.mk.injEq] at h
        obtain ⟨-, rfl⟩ := h
        refine (Step.add hw _ _).of_iff fun fs p ex => (hF _ _ _).trans ⟨?_, ?_⟩
        · rintro ⟨rfl, k⟩; cases k; exact ⟨rfl, rfl, rfl⟩
        · rintro ⟨rfl, rfl, rfl⟩; exact ⟨rfl, .any hl⟩
    | ext x =>
      have hF := fails_term (S := S) (X := X) (stk := stk) (Γ := σ.1) (i := i) (t := .ext x)
        (fun s t' q Δ hc => by cases hc; exact ⟨rfl, rfl, rfl, rfl⟩)
      simp only [traceL] at h
      cases hl : X x i with
      | some j =>
        rw [hl] at h
        simp only [Prod.mk.injEq] at h
        obtain ⟨-, rfl⟩ := h
        refine .same hw fun fs p ex k => ?_
        obtain ⟨-, k⟩ := (hF _ _ _).mp k
        cases k with | ext k2 => rw [hl] at k2; cases k2
      | none =>
        rw [hl] at h
        simp only [failL, Bool.false_eq_true, ite_false, Prod.mk.injEq] at h
        obtain ⟨-, rfl⟩ := h
        have hF' : ∀ fs p ex, Fails S X (.ext x) i σ.1 stk fs p ex ↔
            fs = stk ∧ p = (if parserExternal x then extFailPos S i else i) ∧ ex = .ext x i := by
          intro fs p ex
          refine (hF _ _ _).trans ⟨?_, ?_⟩
          · rintro ⟨rfl, k⟩; cases k; exact ⟨rfl, rfl, rfl⟩
          · rintro ⟨rfl, rfl, rfl⟩; exact ⟨rfl, .ext hl⟩
        split
        · rename_i hd
          have hd : x = .lexicalDeclaration := by
            cases x <;> first | rfl | exact absurd hd (by decide)
          subst hd
          have he := fails_addDecl f i
          have hs := (Step.add (wf_of_eq he hw)
            (if parserExternal .lexicalDeclaration then extFailPos S i else i)
            { fail := { expected := .ext .lexicalDeclaration i, stack := stk }, last := σ.2 })
          refine ⟨hs.1, fun fs p ex k => hs.2.1 _ _ _ ?_, fun fs p ex k =>
            hs.2.2.1 _ _ _ ((hF' _ _ _).mp k), fun d hd => ?_⟩
          · unfold Kept at k ⊢; rw [he.1, he.2]; exact k
          · rcases hs.2.2.2 d hd with k | ⟨fs, p, k⟩
            · unfold FarthestL.addDecl at k
              split at k
              · exact .inl k
              · simp only [List.mem_append, List.mem_singleton] at k
                rcases k with k | rfl
                · exact .inl k
                · exact .inr ⟨_, _, (hF' _ _ _).mpr ⟨rfl, rfl, rfl⟩⟩
            · exact .inr ⟨fs, p, (hF' _ _ _).mpr k⟩
        · exact (Step.add hw _ _).of_iff hF'
    | backref x =>
      have hF := fails_term (S := S) (X := X) (stk := stk) (Γ := σ.1) (i := i) (t := .backref x)
        (fun s t' q Δ hc => by cases hc; exact ⟨rfl, rfl, rfl, rfl⟩)
      simp only [traceL] at h
      cases hl : backrefStep S σ.1 x i with
      | some j =>
        rw [hl] at h
        simp only [Prod.mk.injEq] at h
        obtain ⟨-, rfl⟩ := h
        refine .same hw fun fs p ex k => ?_
        obtain ⟨-, k⟩ := (hF _ _ _).mp k
        cases k with | backref k2 => rw [hl] at k2; cases k2
      | none =>
        rw [hl] at h
        simp only [failL, Bool.false_eq_true, ite_false, Prod.mk.injEq] at h
        obtain ⟨-, rfl⟩ := h
        refine (Step.add hw _ _).of_iff fun fs p ex => (hF _ _ _).trans ⟨?_, ?_⟩
        · rintro ⟨rfl, k⟩; cases k; exact ⟨rfl, rfl, rfl⟩
        · rintro ⟨rfl, rfl, rfl⟩; exact ⟨rfl, .backref hl⟩
    | ref k =>
      rw [traceL_ref] at h
      cases hb : grammar.rules[k]? with
      | none => rw [hb] at h; simp at h
      | some b =>
        rw [hb] at h
        simp only at h
        rcases hI : traceL grammar S X n b i σ ((k, i) :: stk) false f with ⟨r0, f0⟩
        rw [hI] at h
        simp only [Prod.mk.injEq] at h
        obtain ⟨hr, rfl⟩ := h
        cases r0 with
        | none => simp at hr
        | some r0 => exact (ih b i σ _ f r0 f0 hI hw).of_iff (fails_ref hb)
    | capture x e =>
      rw [traceL_capture] at h
      rcases hI : traceL grammar S X n e i σ stk false f with ⟨r0, f0⟩
      rw [hI] at h
      simp only [Prod.mk.injEq] at h
      obtain ⟨hr, rfl⟩ := h
      cases r0 with
      | none => simp at hr
      | some r0 => exact (ih e i σ stk f r0 f0 hI hw).of_iff fails_capture
    | seq e₁ e₂ =>
      rw [traceL_seq] at h
      rcases hL : traceL grammar S X n e₁ i σ stk false f with ⟨r1, f1⟩
      rw [hL] at h
      cases r1 with
      | none => simp at h
      | some r1 =>
        have s1 := ih e₁ i σ stk f r1 f1 hL hw
        have hm1 := traceL_match (r := r1) (by rw [hL])
        cases r1 with
        | none =>
          simp only [Prod.mk.injEq] at h
          obtain ⟨-, rfl⟩ := h
          exact s1.of_iff (fails_seq_no hm1)
        | some p1 =>
          exact (s1.trans (ih e₂ p1.1 p1.2 stk f1 r f' h s1.1)).of_iff (fails_seq_ok hm1)
    | choice e₁ e₂ =>
      rw [traceL_choice] at h
      rcases hL : traceL grammar S X n e₁ i σ stk false f with ⟨r1, f1⟩
      rw [hL] at h
      cases r1 with
      | none => simp at h
      | some r1 =>
        have s1 := ih e₁ i σ stk f r1 f1 hL hw
        have hm1 := traceL_match (r := r1) (by rw [hL])
        cases r1 with
        | none => exact (s1.trans (ih e₂ i σ stk f1 r f' h s1.1)).of_iff (fails_choice_no hm1)
        | some p1 =>
          simp only [Prod.mk.injEq] at h
          obtain ⟨-, rfl⟩ := h
          exact s1.of_iff (fails_choice_ok hm1)
    | opt e =>
      rw [traceL_opt] at h
      rcases hL : traceL grammar S X n e i σ stk false f with ⟨r1, f1⟩
      rw [hL] at h
      cases r1 with
      | none => simp at h
      | some r1 =>
        have hf1 : f' = f1 := by cases r1 <;> simp_all
        subst hf1
        exact (ih e i σ stk f r1 f' hL hw).of_iff fails_opt
    | star e =>
      rw [traceL_star] at h
      have key : ∀ b i σ f r f',
          traceLStar (fun j τ f => traceL grammar S X n e j τ stk false f) b i σ f = (some r, f') →
          Wf f → Step f f' (Fails S X (.star e) i σ.1 stk) := by
        intro b
        induction b with
        | zero => intro i σ f r f' h; simp [traceLStar] at h
        | succ b ihb =>
          intro i σ f r f' h hw
          simp only [traceLStar] at h
          rcases hL : traceL grammar S X n e i σ stk false f with ⟨r1, f1⟩
          rw [hL] at h
          cases r1 with
          | none => simp at h
          | some r1 =>
            have s1 := ih e i σ stk f r1 f1 hL hw
            have hm1 := traceL_match (r := r1) (by rw [hL])
            cases r1 with
            | none =>
              simp only [Prod.mk.injEq] at h
              obtain ⟨-, rfl⟩ := h
              exact s1.of_iff (fails_star_end hm1)
            | some p1 =>
              exact (s1.trans (ihb p1.1 p1.2 f1 r f' h s1.1)).of_iff (fails_star_next hm1)
      exact key n i σ f r f' h hw
    | plus e =>
      rw [traceL_plus] at h
      exact (ih _ i σ stk f r f' h hw).of_iff fails_plus
    | and e =>
      rw [traceL_and] at h
      simp only [Prod.mk.injEq] at h
      obtain ⟨-, rfl⟩ := h
      have he := traceL_look (g := grammar) (S := S) (X := X) n e i σ stk f
      have hd := traceL_look_decls (S := S) (X := X) n e i σ stk f
      refine ⟨wf_of_eq he hw, fun fs p ex k => ?_, fun fs p ex k => ?_, fun d k => .inl (hd ▸ k)⟩
      · unfold Kept at k ⊢; rw [he.1, he.2]; exact k
      · obtain ⟨s, t, q, Δ, hs, hc, ht⟩ := k
        cases hc with | here => cases ht
    | not e =>
      rw [traceL_not] at h
      have he := traceL_look (g := grammar) (S := S) (X := X) n e i σ stk f
      have hd := traceL_look_decls (S := S) (X := X) n e i σ stk f
      rcases hL : traceL grammar S X n e i σ stk true f with ⟨r0, f0⟩
      rw [hL] at h he hd
      simp only [Prod.mk.injEq] at h he hd
      obtain ⟨hr, rfl⟩ := h
      have hF := fails_term (S := S) (X := X) (stk := stk) (Γ := σ.1) (i := i) (t := .not e)
        (fun s t' q Δ hc => by cases hc; exact ⟨rfl, rfl, rfl, rfl⟩)
      have hk0 : ∀ fs p ex, Kept f fs p ex → Kept f0 fs p ex := by
        intro fs p ex k; unfold Kept at k ⊢; rw [he.1, he.2]; exact k
      cases r0 with
      | none => simp at hr
      | some r0 =>
        have hm0 := traceL_match (r := r0) (by rw [hL])
        cases r0 with
        | none =>
          simp only [Option.map_some, Option.isSome_none, beq_iff_eq, Bool.not_false,
            Bool.true_and, Option.some.injEq, Bool.false_eq_true, ite_false]
          refine ⟨wf_of_eq he hw, hk0, fun fs p ex k => ?_, fun d k => .inl (hd ▸ k)⟩
          obtain ⟨-, k⟩ := (hF _ _ _).mp k
          cases k with | not hm => have := hm.det hm0; simp at this
        | some q0 =>
          simp only [Option.map_some, Option.isSome_some, beq_self_eq_true, Bool.not_false,
            Bool.and_self, ite_true]
          have hs := Step.add (wf_of_eq he hw) i
            { fail := { expected := .notMatched, stack := stk }, last := σ.2 }
          refine ⟨hs.1, fun fs p ex k => hs.2.1 _ _ _ (hk0 _ _ _ k), fun fs p ex k => ?_,
            fun d k => ?_⟩
          · obtain ⟨rfl, k⟩ := (hF _ _ _).mp k
            cases k
            exact hs.2.2.1 _ _ _ ⟨rfl, rfl, rfl⟩
          · rcases hs.2.2.2 d k with k | ⟨fs, p, -, -, k⟩
            · exact .inl (hd ▸ k)
            · cases k

/-! ## The run of a source text -/

/-- **The farthest failures of the run of a source text** (sec-grammar-notation-syntax-errors,
    `runL`): when Match of `Component` at 0 has the result `r`, every failure on the way is at
    `pm` or before it, those at `pm` satisfy `Q`, and one of them satisfies `T`, then the run ends
    with that result at the farthest position `pm`, every failure it records satisfies `Q`, one of
    them satisfies `T`, and every position in `decls` is one at which `@LexicalDeclaration`
    failed on the way. -/
theorem run_of_J (hX : ExtSound External.mayBeEmpty S X) {pm : Nat} {Q R : FailProp}
    (x : J S X (fun fs p ex => (p < pm ∨ p = pm ∧ Q fs p ex) ∧ R fs p ex)
      (fun fs p ex => p = pm ∧ T fs p ex) [] (.ref goal) 0 [] r true) :
    ∃ r' fl, runL S X (fuel S.size) = (some r', fl) ∧ r'.map (fun p => (p.1, p.2.1)) = r ∧
      fl.pos = pm ∧ (∀ y ∈ fl.fails, Q y.fail.stack pm y.fail.expected) ∧
      (∃ y ∈ fl.fails, T y.fail.stack pm y.fail.expected) ∧
      ∀ d ∈ fl.decls, ∃ fs p, R fs p (.ext .lexicalDeclaration d) := by
  obtain ⟨r', hr', hm⟩ := runL_result S X hX
  have hrec := runL_recorded S X (fuel S.size)
  rcases hrun : runL S X (fuel S.size) with ⟨o, fl⟩
  rw [hrun] at hr' hrec
  simp only at hr' hrec
  subst hr'
  have hst := traceL_step (S := S) (X := X) _ _ _ _ _ _ _ _ hrun (fun _ => rfl)
  obtain ⟨fs, p, ex, hf, rfl, hT⟩ := x.hit rfl
  have hall : ∀ y ∈ fl.fails, (fl.pos < p ∨ fl.pos = p ∧ Q y.fail.stack fl.pos y.fail.expected) := by
    intro y hy
    obtain ⟨s, t, q, Δ, hs, hc, ht⟩ := hrec y hy
    exact (x.all _ _ _ ⟨s, t, q, Δ, hs, hc, hs ▸ ht⟩).1
  have hpos : fl.pos = p := by
    rcases hst.2.2.1 _ _ _ hf with k | ⟨k, -⟩
    · cases hfl : fl.fails with
      | nil => rw [hst.1 hfl] at k; exact absurd k (Nat.not_lt_zero _)
      | cons y ys =>
        rcases hall y (by rw [hfl]; exact List.mem_cons_self) with h | h
        · omega
        · exact h.1
    · exact k.symm
  refine ⟨r', fl, rfl, hm.det x.run, hpos, fun y hy => ?_, ?_, fun d hd => ?_⟩
  · rcases hall y hy with h | h
    · omega
    · rw [← hpos]; exact h.2
  · rcases hst.2.2.1 _ _ _ hf with k | ⟨-, y, hy, k⟩
    · omega
    · exact ⟨y, hy, by rw [k]; exact hT⟩
  · rcases hst.2.2.2 d hd with k | ⟨fs, q, k⟩
    · cases k
    · exact ⟨fs, q, (x.all _ _ _ k).2⟩

end SvelteSyntax.Pkg09ControlFlow01
