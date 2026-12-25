/-
  Annex D.4 (SvelteSyntax), work package 10-template-tags-01: the farthest failure of the run
  (sec-grammar-notation-syntax-errors) in terms of the paths of Match.

  `RowsFailures` proves that every failure that the run keeps ends a path of the match, and that no
  path fails after the farthest position. This module adds the converse for the farthest position
  (`traceL_covers`): every failure at the end of a path is kept or lies before it; and that every
  recorded failure of `@LexicalDeclaration` is one on a path. With `StopsAt`, "the farthest position
  that the match reaches" is a statement about Match only, and `stops_pos`, `stops_mem` and
  `stops_decls` say what the classifier `Int.syntaxErrorInt` then receives.

  See spec/93-annex-d-formal/04-syntax.md.
-/
import SvelteSyntax.RowsFailures
import SvelteSyntax.Pkg10TemplateTags01Decl

namespace SvelteSyntax.Pkg10TemplateTags01

open SvelteCore SvelteSyntax SvelteSyntax.Errors SvelteSyntax.Full SvelteSyntax.RowsFail

section
variable {g : Grammar} {S : Array Nat} {X : Ext}

/-- The failure `y` at `p` is kept in `f`, or `f` is already farther than `p`
    (sec-grammar-notation-syntax-errors). -/
def Covered (f : FarthestL) (p : Nat) (y : Failure) : Prop :=
  p < f.pos ∨ (p = f.pos ∧ ∃ x ∈ f.fails, x.fail = y)

/-- From `f` to `f'` the run covers the failures `P`, loses none, and records only the declarations
    `Q` (sec-grammar-notation-syntax-errors). -/
structure Step (f f' : FarthestL) (P : Nat → Failure → Prop) (Q : Nat → Prop) : Prop where
  wf : Wf f'
  mono : ∀ p y, Covered f p y → Covered f' p y
  all : ∀ p y, P p y → Covered f' p y
  decls : ∀ q ∈ f'.decls, q ∈ f.decls ∨ Q q

theorem Step.trans {f f₁ f₂ P₁ P₂ P Q₁ Q₂ Q} (h₁ : Step f f₁ P₁ Q₁) (h₂ : Step f₁ f₂ P₂ Q₂)
    (hP : ∀ p y, P p y → P₁ p y ∨ P₂ p y) (hQ : ∀ q, Q₁ q ∨ Q₂ q → Q q) : Step f f₂ P Q where
  wf := h₂.wf
  mono p y h := h₂.mono p y (h₁.mono p y h)
  all p y h := (hP p y h).elim (fun h => h₂.mono p y (h₁.all p y h)) (h₂.all p y)
  decls q hq := by
    rcases h₂.decls q hq with h | h
    · exact (h₁.decls q h).imp id fun h => hQ q (.inl h)
    · exact .inr (hQ q (.inr h))

theorem Step.congr {f f' P P' Q Q'} (h : Step f f' P Q) (hP : ∀ p y, P' p y → P p y)
    (hQ : ∀ q, Q q → Q' q) : Step f f' P' Q' where
  wf := h.wf
  mono := h.mono
  all p y hp := h.all p y (hP p y hp)
  decls q hq := (h.decls q hq).imp id (hQ q)

theorem Step.same {f f' : FarthestL} {P Q} (hw : Wf f) (h : f'.fails = f.fails ∧ f'.pos = f.pos)
    (hd : ∀ q ∈ f'.decls, q ∈ f.decls ∨ Q q) (hP : ∀ p y, ¬ P p y) : Step f f' P Q where
  wf := wf_of_eq h hw
  mono p y hc := by unfold Covered at *; rw [h.1, h.2]; exact hc
  all p y h := (hP p y h).elim
  decls := hd

theorem Step.add {f : FarthestL} {P Q} (hw : Wf f) (p : Nat) (x : FailureL)
    (hP : ∀ p' y, P p' y → p' = p ∧ y = x.fail) : Step f (f.add p x) P Q := by
  obtain ⟨h1, h2, h3⟩ := add_far (p := p) (x := x) hw
  have hdecls : (f.add p x).decls = f.decls := by
    unfold FarthestL.add; split
    · rfl
    · split <;> rfl
  refine ⟨h3, ?_, ?_, fun q hq => .inl (hdecls ▸ hq)⟩
  · intro p' y hc
    unfold Covered at *
    rcases hc with hc | ⟨rfl, z, hz, hc⟩
    · exact .inl (Nat.lt_of_lt_of_le hc h1)
    · unfold FarthestL.add
      split
      · rename_i h
        simp only [Bool.or_eq_true, decide_eq_true_eq, List.isEmpty_iff] at h
        rcases h with h | h
        · exact .inl h
        · rw [h] at hz; cases hz
      · split
        · exact .inr ⟨rfl, z, List.mem_append_left _ hz, hc⟩
        · exact .inr ⟨rfl, z, hz, hc⟩
  · intro p' y hy
    obtain ⟨rfl, rfl⟩ := hP p' y hy
    unfold Covered FarthestL.add
    split
    · exact .inr ⟨rfl, x, List.mem_singleton.mpr rfl, rfl⟩
    · rename_i h
      simp only [Bool.or_eq_true, decide_eq_true_eq, List.isEmpty_iff, not_or] at h
      split
      · rename_i hp
        exact .inr ⟨beq_iff_eq.mp hp, x, List.mem_append_right _ (List.mem_singleton.mpr rfl), rfl⟩
      · rename_i hp
        simp only [beq_iff_eq] at hp
        exact .inl (by omega)

/-- A path of Match from `e` at `i` fails at `p` with the failure `y`
    (sec-grammar-notation-syntax-errors): what was expected (`TermFail`), and the invocations around
    it, innermost first. -/
def PathFails (g : Grammar) (S : Array Nat) (X : Ext) (stk : List (Nat × Nat)) (e : Expr) (i : Nat)
    (Γ : Env) (p : Nat) (y : Failure) : Prop :=
  ∃ s t q Δ, y.stack = s ++ stk ∧ Chain g S X e i Γ s t q Δ ∧
    TermFail g S X (s ++ stk) Δ t q p y.expected

/-- A path of Match from `e` at `i` reaches `@LexicalDeclaration` at `q`, where it fails
    (sec-externallexicaldeclaration). -/
def DeclFails (g : Grammar) (S : Array Nat) (X : Ext) (e : Expr) (i : Nat) (Γ : Env) (q : Nat) :
    Prop :=
  ∃ s Δ, Chain g S X e i Γ s (.ext .lexicalDeclaration) q Δ ∧ X .lexicalDeclaration q = none

theorem traceLStar_covers (step : Nat → St → FarthestL → Option ResL × FarthestL) (e : Expr)
    (stk : List (Nat × Nat))
    (hstep : ∀ i σ f r f', step i σ f = (some r, f') → Wf f →
      Step f f' (PathFails g S X stk e i σ.1) (DeclFails g S X e i σ.1))
    (hmatch : ∀ i σ f r f', step i σ f = (some r, f') →
      Match g S X e i σ.1 (r.map fun p => (p.1, p.2.1))) :
    ∀ b i σ f r f', traceLStar step b i σ f = (some r, f') → Wf f →
      Step f f' (PathFails g S X stk (.star e) i σ.1) (DeclFails g S X (.star e) i σ.1) := by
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
      have h1 := hstep _ _ _ _ _ hs hw
      have hm := hmatch _ _ _ _ _ hs
      cases r1 with
      | none =>
        simp only [Prod.mk.injEq] at h
        obtain ⟨-, rfl⟩ := h
        refine h1.congr (fun p y => ?_) ?_
        · rintro ⟨s, t, q, Δ, hst, a, b⟩
          cases a with
          | here => cases b
          | starIn a => exact ⟨s, t, q, Δ, hst, a, b⟩
          | starNext hm' _ => have := hm'.det hm; simp at this
        · rintro q ⟨s, Δ, a, b⟩; exact ⟨s, Δ, .starIn a, b⟩
      | some p1 =>
        obtain ⟨j, τ⟩ := p1
        have h2 := ih _ _ _ _ _ h h1.wf
        refine h1.trans h2 (fun p y => ?_) ?_
        · rintro ⟨s, t, q, Δ, hst, a, b⟩
          cases a with
          | here => cases b
          | starIn a => exact .inl ⟨s, t, q, Δ, hst, a, b⟩
          | starNext hm' a =>
            have := hm'.det hm
            simp only [Option.map_some, Option.some.injEq, Prod.mk.injEq] at this
            obtain ⟨rfl, rfl⟩ := this
            exact .inr ⟨s, t, q, Δ, hst, a, b⟩
        · rintro q (⟨s, Δ, a, b⟩ | ⟨s, Δ, a, b⟩)
          · exact ⟨s, Δ, .starIn a, b⟩
          · exact ⟨s, Δ, .starNext hm a, b⟩

/-- The declarations recorded are not changed inside a lookahead
    (sec-grammar-notation-syntax-errors). -/
theorem traceLStar_look_decls (step : Nat → St → FarthestL → Option ResL × FarthestL)
    (hs : ∀ j τ f, (step j τ f).2.decls = f.decls) :
    ∀ b i σ f, (traceLStar step b i σ f).2.decls = f.decls := by
  intro b
  induction b with
  | zero => intro i σ f; rfl
  | succ b ih =>
    intro i σ f
    simp only [traceLStar]
    have h := hs i σ f
    rcases hst : step i σ f with ⟨r1, f1⟩
    rw [hst] at h
    simp only at h
    split
    · rename_i heq; cases heq; exact h
    · rename_i heq; cases heq; rw [ih]; exact h
    · rename_i heq; cases heq; exact h

theorem failL_look_decls (f : FarthestL) (p : Nat) (x : Failure) (L : Option AutoClosed) :
    (failL S true f p x L).decls = f.decls := by
  simp only [failL, ite_true]; unfold FarthestL.addLook; split <;> rfl

theorem traceL_look_decls : ∀ (n : Nat) (e : Expr) (i : Nat) (σ : St) (stk : List (Nat × Nat))
    (f : FarthestL), (traceL g S X n e i σ stk true f).2.decls = f.decls := by
  intro n
  induction n with
  | zero => intro e i σ stk f; rfl
  | succ n ih =>
    intro e i σ stk f
    cases e with
    | lit cps ci => simp only [traceL]; split <;> first | rfl | exact failL_look_decls _ _ _ σ.2
    | cls neg rs => simp only [traceL]; split <;> first | rfl | exact failL_look_decls _ _ _ σ.2
    | any => simp only [traceL]; split <;> first | rfl | exact failL_look_decls _ _ _ σ.2
    | ext x => simp only [traceL]; split <;> first | rfl | exact failL_look_decls _ _ _ σ.2
    | backref x => simp only [traceL]; split <;> first | rfl | exact failL_look_decls _ _ _ σ.2
    | ref k =>
      rw [traceL_ref]
      cases g.rules[k]? with
      | none => rfl
      | some b => exact ih ..
    | capture x e => rw [traceL_capture]; exact ih ..
    | seq a b =>
      rw [traceL_seq]
      have h := ih a i σ stk f
      rcases hI : traceL g S X n a i σ stk true f with ⟨r0, f0⟩
      rw [hI] at h
      simp only at h
      cases r0 with
      | none => exact h
      | some r0 => cases r0 with
        | none => exact h
        | some r0 => simp only; rw [ih]; exact h
    | choice a b =>
      rw [traceL_choice]
      have h := ih a i σ stk f
      rcases hI : traceL g S X n a i σ stk true f with ⟨r0, f0⟩
      rw [hI] at h
      simp only at h
      cases r0 with
      | none => exact h
      | some r0 => cases r0 with
        | some r0 => exact h
        | none => simp only; rw [ih]; exact h
    | opt a =>
      rw [traceL_opt]
      have h := ih a i σ stk f
      rcases hI : traceL g S X n a i σ stk true f with ⟨r0, f0⟩
      rw [hI] at h
      simp only at h
      cases r0 with
      | none => exact h
      | some r0 => cases r0 <;> exact h
    | star a => rw [traceL_star]; exact traceLStar_look_decls _ (fun _ _ _ => ih ..) ..
    | plus a => rw [traceL_plus]; exact ih ..
    | and a => rw [traceL_and]; exact ih ..
    | not a =>
      rw [traceL_not]
      simp only [Bool.not_true, Bool.false_and, Bool.false_eq_true, ite_false]
      exact ih ..

/-- **The run covers the failures of the paths of Match** (sec-match,
    sec-grammar-notation-syntax-errors). When the run of `e` outside lookaheads has a result, every
    failure of a path is kept or lies before the farthest position, and every declaration
    recorded is one that fails on a path. -/
theorem traceL_covers : ∀ (n : Nat) (e : Expr) (i : Nat) (σ : St) (stk : List (Nat × Nat))
    (f : FarthestL) (r : ResL) (f' : FarthestL),
    traceL g S X n e i σ stk false f = (some r, f') → Wf f →
      Step f f' (PathFails g S X stk e i σ.1) (DeclFails g S X e i σ.1) := by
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
        simp only [hl, Prod.mk.injEq] at h
        obtain ⟨-, rfl⟩ := h
        refine Step.same hw ⟨rfl, rfl⟩ (fun _ h => .inl h) ?_
        rintro p ⟨ex, st⟩ ⟨s, t, q, Δ, hst, a, b⟩
        cases a; cases b with | lit hl' => rw [hl] at hl'; cases hl'
      | none =>
        simp only [hl, failL, Bool.false_eq_true, ite_false, Prod.mk.injEq] at h
        obtain ⟨-, rfl⟩ := h
        refine Step.add hw _ _ ?_
        rintro p ⟨ex, st⟩ ⟨s, t, q, Δ, hst, a, b⟩
        cases a; cases b
        simp only [List.nil_append] at hst
        exact ⟨rfl, by rw [hst]; rfl⟩
    | cls neg rs =>
      simp only [traceL] at h
      cases hl : clsStep S neg rs i with
      | some j =>
        simp only [hl, Prod.mk.injEq] at h
        obtain ⟨-, rfl⟩ := h
        refine Step.same hw ⟨rfl, rfl⟩ (fun _ h => .inl h) ?_
        rintro p ⟨ex, st⟩ ⟨s, t, q, Δ, hst, a, b⟩
        cases a; cases b with | cls hl' => rw [hl] at hl'; cases hl'
      | none =>
        simp only [hl, failL, Bool.false_eq_true, ite_false, Prod.mk.injEq] at h
        obtain ⟨-, rfl⟩ := h
        refine Step.add hw _ _ ?_
        rintro p ⟨ex, st⟩ ⟨s, t, q, Δ, hst, a, b⟩
        cases a; cases b
        simp only [List.nil_append] at hst
        exact ⟨rfl, by rw [hst]⟩
    | any =>
      simp only [traceL] at h
      cases hl : anyStep S i with
      | some j =>
        simp only [hl, Prod.mk.injEq] at h
        obtain ⟨-, rfl⟩ := h
        refine Step.same hw ⟨rfl, rfl⟩ (fun _ h => .inl h) ?_
        rintro p ⟨ex, st⟩ ⟨s, t, q, Δ, hst, a, b⟩
        cases a; cases b with | any hl' => rw [hl] at hl'; cases hl'
      | none =>
        simp only [hl, failL, Bool.false_eq_true, ite_false, Prod.mk.injEq] at h
        obtain ⟨-, rfl⟩ := h
        refine Step.add hw _ _ ?_
        rintro p ⟨ex, st⟩ ⟨s, t, q, Δ, hst, a, b⟩
        cases a; cases b
        simp only [List.nil_append] at hst
        exact ⟨rfl, by rw [hst]⟩
    | backref x =>
      simp only [traceL] at h
      cases hl : backrefStep S σ.1 x i with
      | some j =>
        simp only [hl, Prod.mk.injEq] at h
        obtain ⟨-, rfl⟩ := h
        refine Step.same hw ⟨rfl, rfl⟩ (fun _ h => .inl h) ?_
        rintro p ⟨ex, st⟩ ⟨s, t, q, Δ, hst, a, b⟩
        cases a; cases b with | backref hl' => rw [hl] at hl'; cases hl'
      | none =>
        simp only [hl, failL, Bool.false_eq_true, ite_false, Prod.mk.injEq] at h
        obtain ⟨-, rfl⟩ := h
        refine Step.add hw _ _ ?_
        rintro p ⟨ex, st⟩ ⟨s, t, q, Δ, hst, a, b⟩
        cases a; cases b
        simp only [List.nil_append] at hst
        exact ⟨rfl, by rw [hst]⟩
    | ext x =>
      simp only [traceL] at h
      cases hl : X x i with
      | some j =>
        simp only [hl, Prod.mk.injEq] at h
        obtain ⟨-, rfl⟩ := h
        refine Step.same hw ⟨rfl, rfl⟩ (fun _ h => .inl h) ?_
        rintro p ⟨ex, st⟩ ⟨s, t, q, Δ, hst, a, b⟩
        cases a; cases b with | ext hl' => rw [hl] at hl'; cases hl'
      | none =>
        simp only [hl, failL, Bool.false_eq_true, ite_false, Prod.mk.injEq] at h
        obtain ⟨-, rfl⟩ := h
        have h0 : Step f (if (!false && x == External.lexicalDeclaration) = true then f.addDecl i
            else f) (fun _ _ => False) (DeclFails g S X (.ext x) i σ.1) := by
          split
          · rename_i hx
            simp only [Bool.not_false, Bool.true_and] at hx
            have hx : x = .lexicalDeclaration := by revert hx; cases x <;> decide
            subst hx
            refine Step.same hw (fails_addDecl _ _) (fun q hq => ?_) (fun _ _ h => h)
            unfold FarthestL.addDecl at hq
            split at hq
            · exact .inl hq
            · rcases List.mem_append.mp hq with hq | hq
              · exact .inl hq
              · have := List.mem_singleton.mp hq
                subst this
                exact .inr ⟨[], σ.1, .here, hl⟩
          · exact Step.same hw ⟨rfl, rfl⟩ (fun _ h => .inl h) (fun _ _ h => h)
        refine h0.trans (Step.add (Q := fun _ => False) h0.wf _ _
          (P := PathFails g S X stk (.ext x) i σ.1) ?_) (fun _ _ h => .inr h) (fun q h => h.elim id False.elim)
        rintro p ⟨ex, st⟩ ⟨s, t, q, Δ, hst, a, b⟩
        cases a; cases b
        simp only [List.nil_append] at hst
        exact ⟨rfl, by rw [hst]⟩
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
          refine (ih _ _ _ _ _ _ _ hI hw).congr (fun p y => ?_) ?_
          · rintro ⟨s, t, q, Δ, hst, a, b'⟩
            cases a with
            | here => cases b'
            | @call _ _ _ _ s' _ _ _ hk a =>
              rw [hb] at hk; cases hk
              have hs : s' ++ [(k, i)] ++ stk = s' ++ (k, i) :: stk := by simp
              rw [hs] at hst b'
              exact ⟨s', t, q, Δ, hst, a, b'⟩
          · rintro q ⟨s, Δ, a, b⟩; exact ⟨_, Δ, .call hb a, b⟩
    | capture x a =>
      rw [traceL_capture] at h
      rcases hI : traceL g S X n a i σ stk false f with ⟨r0, f0⟩
      rw [hI] at h
      simp only [Prod.mk.injEq] at h
      obtain ⟨hr, rfl⟩ := h
      cases r0 with
      | none => simp at hr
      | some r0 =>
        refine (ih _ _ _ _ _ _ _ hI hw).congr (fun p y => ?_) ?_
        · rintro ⟨s, t, q, Δ, hst, a, b⟩
          cases a with
          | here => cases b
          | capture a => exact ⟨s, t, q, Δ, hst, a, b⟩
        · rintro q ⟨s, Δ, a, b⟩; exact ⟨s, Δ, .capture a, b⟩
    | seq e₁ e₂ =>
      rw [traceL_seq] at h
      rcases hL : traceL g S X n e₁ i σ stk false f with ⟨r1, f1⟩
      rw [hL] at h
      cases r1 with
      | none => simp at h
      | some r1 =>
        have h1 := ih _ _ _ _ _ _ _ hL hw
        have hm := traceL_match (r := r1) (by rw [hL])
        cases r1 with
        | none =>
          simp only [Prod.mk.injEq] at h
          obtain ⟨-, rfl⟩ := h
          refine h1.congr (fun p y => ?_) ?_
          · rintro ⟨s, t, q, Δ, hst, a, b⟩
            cases a with
            | here => cases b
            | seqL a => exact ⟨s, t, q, Δ, hst, a, b⟩
            | seqR hm' _ => have := hm'.det hm; simp at this
          · rintro q ⟨s, Δ, a, b⟩; exact ⟨s, Δ, .seqL a, b⟩
        | some p1 =>
          obtain ⟨j, τ⟩ := p1
          have h2 := ih _ _ _ _ _ _ _ h h1.wf
          refine h1.trans h2 (fun p y => ?_) ?_
          · rintro ⟨s, t, q, Δ, hst, a, b⟩
            cases a with
            | here => cases b
            | seqL a => exact .inl ⟨s, t, q, Δ, hst, a, b⟩
            | seqR hm' a =>
              have := hm'.det hm
              simp only [Option.map_some, Option.some.injEq, Prod.mk.injEq] at this
              obtain ⟨rfl, rfl⟩ := this
              exact .inr ⟨s, t, q, Δ, hst, a, b⟩
          · rintro q (⟨s, Δ, a, b⟩ | ⟨s, Δ, a, b⟩)
            · exact ⟨s, Δ, .seqL a, b⟩
            · exact ⟨s, Δ, .seqR hm a, b⟩
    | choice e₁ e₂ =>
      rw [traceL_choice] at h
      rcases hL : traceL g S X n e₁ i σ stk false f with ⟨r1, f1⟩
      rw [hL] at h
      cases r1 with
      | none => simp at h
      | some r1 =>
        have h1 := ih _ _ _ _ _ _ _ hL hw
        have hm := traceL_match (r := r1) (by rw [hL])
        cases r1 with
        | some p1 =>
          simp only [Prod.mk.injEq] at h
          obtain ⟨-, rfl⟩ := h
          refine h1.congr (fun p y => ?_) ?_
          · rintro ⟨s, t, q, Δ, hst, a, b⟩
            cases a with
            | here => cases b
            | choiceL a => exact ⟨s, t, q, Δ, hst, a, b⟩
            | choiceR hm' _ => have := hm'.det hm; simp at this
          · rintro q ⟨s, Δ, a, b⟩; exact ⟨s, Δ, .choiceL a, b⟩
        | none =>
          have h2 := ih _ _ _ _ _ _ _ h h1.wf
          refine h1.trans h2 (fun p y => ?_) ?_
          · rintro ⟨s, t, q, Δ, hst, a, b⟩
            cases a with
            | here => cases b
            | choiceL a => exact .inl ⟨s, t, q, Δ, hst, a, b⟩
            | choiceR _ a => exact .inr ⟨s, t, q, Δ, hst, a, b⟩
          · rintro q (⟨s, Δ, a, b⟩ | ⟨s, Δ, a, b⟩)
            · exact ⟨s, Δ, .choiceL a, b⟩
            · exact ⟨s, Δ, .choiceR hm a, b⟩
    | opt a =>
      rw [traceL_opt] at h
      rcases hL : traceL g S X n a i σ stk false f with ⟨r1, f1⟩
      rw [hL] at h
      cases r1 with
      | none => simp at h
      | some r1 =>
        have hf1 : f' = f1 := by cases r1 <;> simp_all
        subst hf1
        refine (ih _ _ _ _ _ _ _ hL hw).congr (fun p y => ?_) ?_
        · rintro ⟨s, t, q, Δ, hst, a, b⟩
          cases a with
          | here => cases b
          | opt a => exact ⟨s, t, q, Δ, hst, a, b⟩
        · rintro q ⟨s, Δ, a, b⟩; exact ⟨s, Δ, .opt a, b⟩
    | star a =>
      rw [traceL_star] at h
      exact traceLStar_covers _ a stk (fun i σ f r f' h hw => ih a i σ stk f r f' h hw)
        (fun i σ f r f' h => traceL_match (r := r) (by rw [h])) n i σ f r f' h hw
    | plus a =>
      rw [traceL_plus] at h
      refine (ih _ _ _ _ _ _ _ h hw).congr (fun p y => ?_) ?_
      · rintro ⟨s, t, q, Δ, hst, a, b⟩
        cases a with
        | here => cases b
        | plus a => exact ⟨s, t, q, Δ, hst, a, b⟩
      · rintro q ⟨s, Δ, a, b⟩; exact ⟨s, Δ, .plus a, b⟩
    | and a =>
      rw [traceL_and] at h
      simp only [Prod.mk.injEq] at h
      obtain ⟨-, rfl⟩ := h
      refine Step.same hw (traceL_look (g := g) (S := S) (X := X) n a i σ stk f)
        (fun q hq => .inl (by rwa [traceL_look_decls] at hq)) ?_
      rintro p y ⟨s, t, q, Δ, hst, a, b⟩
      cases a; cases b
    | not a =>
      rw [traceL_not] at h
      have he := traceL_look (g := g) (S := S) (X := X) n a i σ stk f
      have hd := traceL_look_decls (g := g) (S := S) (X := X) n a i σ stk f
      rcases hL : traceL g S X n a i σ stk true f with ⟨r0, f0⟩
      rw [hL] at h he hd
      simp only [Prod.mk.injEq] at h
      obtain ⟨hr, rfl⟩ := h
      cases r0 with
      | none => simp at hr
      | some r0 =>
        have hm := traceL_match (r := r0) (by rw [hL])
        cases r0 with
        | none =>
          simp only [Option.map_some, Option.isSome_none, beq_iff_eq, Bool.not_false,
            Bool.true_and, Option.some.injEq, Bool.false_eq_true, ite_false]
          refine Step.same hw he (fun q hq => .inl (hd ▸ hq)) ?_
          rintro p ⟨ex, st⟩ ⟨s, t, q, Δ, hst, a, b⟩
          cases a; cases b with | not hm' => have := hm'.det hm; simp at this
        | some q0 =>
          simp only [Option.map_some, Option.isSome_some, beq_self_eq_true, Bool.not_false,
            Bool.and_self, ite_true]
          have hs : Step f f0 (fun _ _ => False) (fun _ => False) :=
            Step.same hw he (fun q hq => .inl (hd ▸ hq)) (fun _ _ h => h)
          refine hs.trans (Step.add (Q := fun _ => False) hs.wf _ _
            (P := PathFails g S X stk (.not a) i σ.1) ?_) (fun _ _ h => .inr h)
            (fun q h => (h.elim id id).elim)
          rintro p ⟨ex, st⟩ ⟨s, t, q, Δ, hst, a, b⟩
          cases a; cases b
          simp only [List.nil_append] at hst
          exact ⟨rfl, by rw [hst]⟩

end

/-! ## Where the source text stops being matchable -/

open Generated

/-- A path of the match of the source text (Match(`Component`, 0, ∅), sec-grammar-notation-goal)
    fails at `p` with the failure `y` (sec-grammar-notation-syntax-errors). -/
def Fails (S : Array Nat) (X : Ext) (p : Nat) (y : Failure) : Prop :=
  ∃ t q Δ, Chain grammar S X (.ref goal) 0 [] y.stack t q Δ ∧
    TermFail grammar S X y.stack Δ t q p y.expected

/-- **The source text stops being matchable at `p`** (sec-grammar-notation-syntax-errors: "the
    farthest position that the match reaches"): a path of its match fails at `p`, and none fails
    after `p`. -/
def StopsAt (S : Array Nat) (X : Ext) (p : Nat) : Prop :=
  (∃ y, Fails S X p y) ∧ ∀ q y, Fails S X q y → q ≤ p

variable {S : Array Nat} {X : Ext}

theorem fails_path {p : Nat} {y : Failure} :
    PathFails grammar S X [] (.ref goal) 0 [] p y ↔ Fails S X p y := by
  constructor
  · rintro ⟨s, t, q, Δ, hst, a, b⟩
    rw [List.append_nil] at hst b
    exact ⟨t, q, Δ, hst ▸ a, hst ▸ b⟩
  · rintro ⟨t, q, Δ, a, b⟩
    exact ⟨y.stack, t, q, Δ, (List.append_nil _).symm, a, by rwa [List.append_nil]⟩

theorem runL_step (hX : ExtSound External.mayBeEmpty S X) :
    Step {} (runL S X (fuel S.size)).2 (Fails S X) (DeclFails grammar S X (.ref goal) 0 []) := by
  obtain ⟨r, hr, -⟩ := runL_result S X hX
  generalize hR : runL S X (fuel S.size) = R at hr ⊢
  obtain ⟨r1, f1⟩ := R
  simp only at hr
  subst hr
  exact (traceL_covers _ _ _ _ _ _ _ _ hR (fun _ => rfl)).congr (fun _ _ h => fails_path.mpr h)
    (fun _ h => h)

/-- A failure that the run keeps is one of a path of Match at the farthest position
    (sec-grammar-notation-syntax-errors, `RowsFail.runL_recorded`). -/
theorem kept_fails {n : Nat} {x : FailureL} (hx : x ∈ (runL S X n).2.fails) :
    Fails S X (runL S X n).2.pos x.fail := by
  obtain ⟨s, t, q, Δ, hst, a, b⟩ := runL_recorded S X n x hx
  exact fails_path.mp ⟨s, t, q, Δ, hst, a, b⟩

/-- **The farthest position of the run is where the source text stops being matchable**
    (sec-grammar-notation-syntax-errors). -/
theorem stops_pos (hX : ExtSound External.mayBeEmpty S X) {p : Nat} (h : StopsAt S X p) :
    (runL S X (fuel S.size)).2.pos = p := by
  have hs := runL_step hX
  obtain ⟨⟨y, hy⟩, hmax⟩ := h
  have hne : (runL S X (fuel S.size)).2.fails ≠ [] := by
    intro he
    have h0 := hs.wf he
    rcases hs.all p y hy with h | ⟨-, z, h, -⟩
    · omega
    · rw [he] at h; cases h
  obtain ⟨z, hz⟩ := List.exists_mem_of_ne_nil _ hne
  have h1 := hmax _ _ (kept_fails hz)
  rcases hs.all p y hy with h | ⟨h, -⟩ <;> omega

/-- **The failures at the farthest position are kept by the run**
    (sec-grammar-notation-syntax-errors). -/
theorem stops_mem (hX : ExtSound External.mayBeEmpty S X) {p : Nat} (h : StopsAt S X p)
    {y : Failure} (hy : Fails S X p y) : ∃ x ∈ (runL S X (fuel S.size)).2.fails, x.fail = y := by
  have hp := stops_pos hX h
  rcases (runL_step hX).all p y hy with h | ⟨-, h⟩
  · omega
  · exact h

/-- **The recorded declarations are failures of `@LexicalDeclaration` on a path**
    (sec-externallexicaldeclaration). -/
theorem stops_decls (hX : ExtSound External.mayBeEmpty S X) {q : Nat}
    (hq : q ∈ (runL S X (fuel S.size)).2.decls) : DeclFails grammar S X (.ref goal) 0 [] q := by
  rcases (runL_step hX).decls q hq with h | h
  · cases h
  · exact h

end SvelteSyntax.Pkg10TemplateTags01
