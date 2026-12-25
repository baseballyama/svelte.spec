/-
  Annex D.4 (SvelteSyntax), work package 15-components-01: where lastAutoClosed comes from
  (sec-closed-by-end-tag, html.autoclose.end-tag-error-autoclosed). The record that a failure carries
  names an element whose start tag is in the source text before a start tag that closes it. So
  the code `element_invalid_closing_tag_autoclosed` is excluded, and the code of
  component.syntax.end-tag and component.syntax.no-implicit-close is exactly
  `element_invalid_closing_tag`, where no such pair of start tags is in the source text
  (`component_end_tag_open`).
-/
import SvelteSyntax.Pkg09ControlFlow01Level

namespace SvelteSyntax.Pkg15Components01

open SvelteCore SvelteSyntax SvelteSyntax.Generated SvelteSyntax.Errors SvelteSyntax.Full
  SvelteSyntax.RowsFail SvelteSyntax.Pkg00Front01 SvelteSyntax.Pkg09ControlFlow01

variable {S : Array Nat} {X : Ext}

/-- **An element with the name `w` may have been closed by a start tag** (sec-closed-by-start-tag):
    there is a start tag with the name `w` at `t`, and after it, at `q`, a start tag that one of
    the nonterminals `RegularElementClosedBy...` matches. -/
def ClosedByStart (S : Array Nat) (X : Ext) (w : String) : Prop :=
  ∃ t q k Γ r, S[t]? = some 60 ∧ t < q ∧ startTagName S t = w ∧ closedByNTs.contains k = true ∧
    Match grammar S X (.ref k) q Γ (some r)

/-- What lastAutoClosed is: empty, or the name of an element that a start tag may have closed. -/
def LastOk (S : Array Nat) (X : Ext) (l : Option AutoClosed) : Prop :=
  ∀ a, l = some a → ClosedByStart S X a.tag

/-- The productions of `SpecialElement` (sec-special-elements-syntax-grammar). -/
def specialNTs : List Nat := [119, 120, 121, 122, 123, 124, 125, 126, 127, 128, 129]

/-- Whether the match of an expression where an element begins ends no element by a start tag before
    it has read the `<` of the element. -/
def fresh : Expr → Bool
  | .seq a b => fresh a && (match a with
      | .lit (60 :: _) false => true
      | .and _ | .not _ => fresh b
      | _ => false)
  | .choice a b => fresh a && fresh b
  | .and e => fresh e && (match e with
      | .ref k => !closedByNTs.contains k
      | _ => true)
  | .not e | .capture _ e => fresh e
  | .ref k => Full.elementNTs.contains k || specialNTs.contains k
  | .opt _ | .star _ | .plus _ => false
  | _ => true

theorem fresh_rules : (Full.elementNTs ++ specialNTs).all (fun k => (grammar.rules[k]?).all fresh) = true := by
  decide +kernel

/-- The innermost element on the stack begins with `<` before `i`, or it begins at `i` and nothing of
    it is read. -/
def Inner (S : Array Nat) (stk : Stk) (e : Expr) (i : Nat) : Prop :=
  ∀ k t outer, innerElement stk = some ((k, t), outer) → (S[t]? = some 60 ∧ t < i) ∨ (t = i ∧ fresh e = true)

theorem Inner.mono {stk : Stk} {e e' : Expr} {i j : Nat} (x : Inner S stk e i) (hj : i ≤ j)
    (h : fresh e = true → (j = i ∧ fresh e' = true) ∨ (S[i]? = some 60 ∧ i < j)) : Inner S stk e' j := by
  intro k t outer hi
  rcases x k t outer hi with ⟨h1, h2⟩ | ⟨rfl, h2⟩
  · exact .inl ⟨h1, by omega⟩
  · rcases h h2 with ⟨rfl, h3⟩ | h3
    · exact .inr ⟨rfl, h3⟩
    · exact .inl h3

theorem Inner.sub {stk : Stk} {e e' : Expr} {i : Nat} (x : Inner S stk e i) (h : fresh e = true → fresh e' = true) :
    Inner S stk e' i := x.mono (Nat.le_refl _) fun hf => .inl ⟨rfl, h hf⟩

/-- Inside a nonterminal. -/
theorem Inner.call {stk : Stk} {k i : Nat} {b : Expr} (x : Inner S stk (.ref k) i) (hb : grammar.rules[k]? = some b) :
    Inner S ((k, i) :: stk) b i := by
  have hr : ∀ k, (Full.elementNTs.contains k || specialNTs.contains k) = true → ∀ b, grammar.rules[k]? = some b → fresh b = true := by
    intro k hk b hb
    have h := List.all_eq_true.mp fresh_rules k (by
      simpa only [List.mem_append, Bool.or_eq_true, List.contains_iff_mem] using hk)
    rw [hb] at h; exact h
  intro k' t outer hi
  unfold innerElement at hi
  split at hi
  · rename_i hk
    simp only [Option.some.injEq, Prod.mk.injEq] at hi
    obtain ⟨⟨rfl, rfl⟩, -⟩ := hi
    exact .inr ⟨rfl, hr k (by simp only [hk, Bool.true_or]) b hb⟩
  · rcases x k' t outer hi with h | ⟨h1, h2⟩
    · exact .inl h
    · exact .inr ⟨h1, hr k h2 b hb⟩

/-- The state after a piece. -/
def ResOk (S : Array Nat) (X : Ext) (r : Option ResL) : Prop := ∀ p, r = some (some p) → LastOk S X p.2.2

theorem star_closed {e : Expr} {stk : Stk}
    (step : Nat → St → FarthestL → Option ResL × FarthestL) (hs : ∀ j τ f, Inner S stk (.star e) j → LastOk S X τ.2 →
      Inv (fun _ x => LastOk S X x.last) f →
      Inv (fun _ x => LastOk S X x.last) (step j τ f).2 ∧ ResOk S X (step j τ f).1 ∧
        ∀ p, (step j τ f).1 = some (some p) → j ≤ p.1) :
    ∀ b i σ f, Inner S stk (.star e) i → LastOk S X σ.2 → Inv (fun _ x => LastOk S X x.last) f →
      Inv (fun _ x => LastOk S X x.last) (traceLStar step b i σ f).2 ∧ ResOk S X (traceLStar step b i σ f).1 := by
  intro b
  induction b with
  | zero => intro i σ f _ _ hf; exact ⟨hf, fun _ h => by cases h⟩
  | succ b ih =>
    intro i σ f hi hσ hf
    simp only [traceLStar]
    obtain ⟨h1, h2, h3⟩ := hs i σ f hi hσ hf
    rcases hst : step i σ f with ⟨r, f'⟩
    rw [hst] at h1 h2 h3
    cases r with
    | none => exact ⟨h1, fun _ h => by cases h⟩
    | some r =>
      cases r with
      | none => exact ⟨h1, fun _ h => by cases h; exact hσ⟩
      | some p => exact ih p.1 p.2 f' (hi.mono (h3 p rfl) fun h => by cases h) (h2 p rfl) h1

/-- **The invariant of lastAutoClosed** (HandleStartTag step 2.c, HandleEndTag step 5): along a run,
    in every state and in every recorded failure it is empty or names an element that a start tag
    may have closed. -/
theorem traceL_closed (hX : ExtSound External.mayBeEmpty S X) :
    ∀ (n : Nat) (e : Expr) (i : Nat) (σ : St) (stk : Stk) (look : Bool) (f : FarthestL),
      Inner S stk e i → LastOk S X σ.2 → Inv (fun _ x => LastOk S X x.last) f →
        Inv (fun _ x => LastOk S X x.last) (traceL grammar S X n e i σ stk look f).2 ∧
          ResOk S X (traceL grammar S X n e i σ stk look f).1 := by
  intro n
  induction n with
  | zero => intro e i σ stk look f _ _ hf; exact ⟨hf, fun _ h => by cases h⟩
  | succ n ih =>
    intro e i σ stk look f hi hσ hf
    have hfail : ∀ (f' : FarthestL) p x, Inv (fun _ x => LastOk S X x.last) f' →
        Inv (fun _ x => LastOk S X x.last) (failL S look f' p x σ.2) := by
      intro f' p x hf'
      unfold failL
      split
      · exact inv_of_eq (fails_addLook _ _ _) hf'
      · exact inv_add hf' hσ
    have hno : ResOk S X (some none) := fun _ h => by cases h
    have hyes : ∀ j, ResOk S X (some (some (j, σ))) := fun j p h => by cases h; exact hσ
    cases e with
    | lit cps ci =>
      simp only [traceL]
      cases litStep S cps ci i with
      | some j => exact ⟨hf, hyes j⟩
      | none => exact ⟨hfail _ _ _ hf, hno⟩
    | cls neg rs =>
      simp only [traceL]
      cases clsStep S neg rs i with
      | some j => exact ⟨hf, hyes j⟩
      | none => exact ⟨hfail _ _ _ hf, hno⟩
    | any =>
      simp only [traceL]
      cases anyStep S i with
      | some j => exact ⟨hf, hyes j⟩
      | none => exact ⟨hfail _ _ _ hf, hno⟩
    | ext x =>
      simp only [traceL]
      cases X x i with
      | some j => exact ⟨hf, hyes j⟩
      | none =>
        refine ⟨hfail _ _ _ ?_, hno⟩
        split
        · exact inv_of_eq (fails_addDecl _ _) hf
        · exact hf
    | backref x =>
      simp only [traceL]
      cases backrefStep S σ.1 x i with
      | some j => exact ⟨hf, hyes j⟩
      | none => exact ⟨hfail _ _ _ hf, hno⟩
    | ref k =>
      simp only [traceL]
      cases hb : grammar.rules[k]? with
      | none => exact ⟨hf, fun _ h => by cases h⟩
      | some b =>
        obtain ⟨h1, h2⟩ := ih b i σ ((k, i) :: stk) look f (hi.call hb) hσ hf
        refine ⟨h1, ?_⟩
        intro p hp
        simp only at hp
        rcases hr : (traceL grammar S X n b i σ ((k, i) :: stk) look f).1 with _ | _ | q
        · rw [hr] at hp; cases hp
        · rw [hr] at hp; cases hp
        · rw [hr] at hp; cases hp
          have h3 := h2 q hr
          intro a ha
          simp only [afterRef] at ha
          split at ha
          · split at ha
            · rename_i hl _
              split at ha
              · cases ha
              · cases ha; exact h3 a hl
            · exact h3 a ha
          · exact h3 a ha
    | capture x e =>
      simp only [traceL]
      obtain ⟨h1, h2⟩ := ih e i σ stk look f (hi.sub fun h => by simpa [fresh] using h) hσ hf
      refine ⟨h1, ?_⟩
      intro p hp
      rcases hr : (traceL grammar S X n e i σ stk look f).1 with _ | _ | q
      · rw [hr] at hp; cases hp
      · rw [hr] at hp; cases hp
      · rw [hr] at hp; cases hp; exact h2 q hr
    | seq e₁ e₂ =>
      rw [traceL_seq]
      have hh : ∀ {q : Prop}, fresh (.seq e₁ e₂) = true → (fresh e₁ = true → q) → q := by
        intro q h hq
        simp only [fresh, Bool.and_eq_true] at h
        exact hq h.1
      obtain ⟨h1, h2⟩ := ih e₁ i σ stk look f (hi.sub fun h => hh h id) hσ hf
      rcases hL : traceL grammar S X n e₁ i σ stk look f with ⟨r, f'⟩
      rw [hL] at h1 h2
      cases r with
      | none => exact ⟨h1, fun _ h => by cases h⟩
      | some r =>
        cases r with
        | none => exact ⟨h1, hno⟩
        | some p =>
          have hm : Match grammar S X e₁ i σ.1 (some (p.1, p.2.1)) :=
            traceL_match (r := some p) (by rw [hL])
          refine ih e₂ p.1 p.2 stk look f' (hi.mono (Match.le hX hm rfl) ?_) (h2 p rfl) h1
          intro hfr
          simp only [fresh, Bool.and_eq_true] at hfr
          obtain ⟨-, hfr⟩ := hfr
          split at hfr
          · obtain ⟨hl, hp, -⟩ := lit_some hm
            exact .inr ⟨(litAt_cons.mp hl).1, by rw [hp]; simp⟩
          · have : p.1 = i := by
              generalize hr : some (p.1, p.2.1) = r at hm
              cases hm with
              | @and _ _ _ r' _ => cases r' <;> simp at hr; exact hr.1
            exact .inl ⟨this, hfr⟩
          · have : p.1 = i := by
              generalize hr : some (p.1, p.2.1) = r at hm
              cases hm with
              | @not _ _ _ r' _ => cases r' <;> simp at hr; exact hr.1
            exact .inl ⟨this, hfr⟩
          · cases hfr
    | choice e₁ e₂ =>
      rw [traceL_choice]
      have hc : fresh (.choice e₁ e₂) = true → fresh e₁ = true ∧ fresh e₂ = true := fun h => by simpa [fresh] using h
      obtain ⟨h1, h2⟩ := ih e₁ i σ stk look f (hi.sub fun h => (hc h).1) hσ hf
      rcases hL : traceL grammar S X n e₁ i σ stk look f with ⟨r, f'⟩
      rw [hL] at h1 h2
      cases r with
      | none => exact ⟨h1, fun _ h => by cases h⟩
      | some r =>
        cases r with
        | none => exact ih e₂ i σ stk look f' (hi.sub fun h => (hc h).2) hσ h1
        | some p => exact ⟨h1, h2⟩
    | opt e =>
      rw [traceL_opt]
      obtain ⟨h1, h2⟩ := ih e i σ stk look f (hi.sub fun h => by cases h) hσ hf
      rcases hL : traceL grammar S X n e i σ stk look f with ⟨r, f'⟩
      rw [hL] at h1 h2
      cases r with
      | none => exact ⟨h1, fun _ h => by cases h⟩
      | some r =>
        cases r with
        | none => exact ⟨h1, hyes i⟩
        | some p => exact ⟨h1, h2⟩
    | star e =>
      rw [traceL_star]
      refine star_closed (e := e) _ ?_ n i σ f hi hσ hf
      intro j τ f' hj hτ hf'
      obtain ⟨h1, h2⟩ := ih e j τ stk look f' (hj.sub fun h => by cases h) hτ hf'
      exact ⟨h1, h2, fun p hp => Match.le hX (traceL_match hp) rfl⟩
    | plus e =>
      rw [traceL_plus]
      exact ih _ i σ stk look f (hi.sub fun h => by cases h) hσ hf
    | and e =>
      simp only [traceL]
      have hc : fresh (.and e) = true → fresh e = true := fun h => by
        simp only [fresh, Bool.and_eq_true] at h; exact h.1
      obtain ⟨h1, -⟩ := ih e i σ stk true f (hi.sub hc) hσ hf
      refine ⟨h1, ?_⟩
      intro p hp
      rcases hr : (traceL grammar S X n e i σ stk true f).1 with _ | _ | q
      · rw [hr] at hp; cases hp
      · rw [hr] at hp; cases hp
      · rw [hr] at hp; cases hp
        intro a ha
        have hm := traceL_match hr
        simp only [afterAnd] at ha
        split at ha
        · rename_i k
          split at ha
          · rename_i hk
            split at ha
            · rename_i k' t outer hin
              cases ha
              rcases hi k' t outer hin with ⟨h3, h4⟩ | ⟨-, h3⟩
              · exact ⟨t, i, k, _, _, h3, h4, rfl, hk, hm⟩
              · simp only [fresh, hk, Bool.not_true, Bool.and_false, Bool.false_eq_true] at h3
            · exact hσ a ha
          · exact hσ a ha
        · exact hσ a ha
    | not e =>
      simp only [traceL]
      obtain ⟨h1, -⟩ := ih e i σ stk true f (hi.sub fun h => by simpa [fresh] using h) hσ hf
      refine ⟨?_, ?_⟩
      · split
        · exact inv_add h1 hσ
        · exact h1
      · intro p hp
        rcases hr : (traceL grammar S X n e i σ stk true f).1 with _ | _ | q
        · rw [hr] at hp; cases hp
        · rw [hr] at hp; cases hp; exact hσ
        · rw [hr] at hp; cases hp

/-- The record lastAutoClosed of every failure of the run of a source text names an element that a
    start tag may have closed (html.autoclose.end-tag-error-autoclosed). -/
theorem runL_closed (hX : ExtSound External.mayBeEmpty S X) (n : Nat) :
    ∀ x ∈ (runL S X n).2.fails, LastOk S X x.last :=
  (traceL_closed hX n (.ref goal) 0 ([], none) [] false {} (fun _ _ _ h => by cases h) (fun _ h => by cases h)
    (by intro y hy; simp at hy)).1

end SvelteSyntax.Pkg15Components01
