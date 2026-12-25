/-
  Annex D.4 (SvelteSyntax), work package 09-control-flow-01: the failures at the block tag at `t`
  are the failures of the source text (sec-grammar-notation-syntax-errors).

  When what follows the open construct at `t` does not match (`LevelDead`), the construct does not
  match, and so the item of the content around it does not match, and so on up to the component
  root (`dead_of_at`). At each step the productions that Match tries besides the construct fail
  before the tag at `t`. So Match of `Component` ends before the end of the source text, and its
  farthest failures are those at the tag.
-/
import SvelteSyntax.Pkg09ControlFlow01Near

namespace SvelteSyntax.Pkg09ControlFlow01

open SvelteCore SvelteSyntax SvelteSyntax.Generated SvelteSyntax.Errors SvelteSyntax.Full
  SvelteSyntax.RowsFail SvelteSyntax.Pkg00Front01

variable {S : Array Nat} {X : Ext} {D : DeclOracle} {P T : FailProp} {stk : Stk} {i j pm t : Nat}
  {Γ Γ₁ : Env} {r : Option (Nat × Env)} {h h₁ h₂ : Bool} {a b : Expr}

/-! ## Inversion of Match -/

theorem seq_some {p : Nat × Env} (x : Match grammar S X (.seq a b) i Γ (some p)) :
    ∃ j Γ₁, Match grammar S X a i Γ (some (j, Γ₁)) ∧ Match grammar S X b j Γ₁ (some p) := by
  cases x with | seqOk h1 h2 => exact ⟨_, _, h1, h2⟩

theorem lit_some {cs : List Nat} (x : Match grammar S X (.lit cs false) i Γ (some (j, Γ₁))) :
    litAt S false cs i = true ∧ j = i + cs.length ∧ Γ₁ = Γ := by
  generalize hr : some (j, Γ₁) = r at x
  cases x with
  | lit =>
    cases hl : litStep S cs false i with
    | none => rw [hl] at hr; simp at hr
    | some k =>
      rw [hl] at hr
      simp only [Option.map_some, Option.some.injEq, Prod.mk.injEq] at hr
      obtain ⟨h1, h2⟩ := litStep_iff.mp hl
      exact ⟨h1, hr.1.trans h2, hr.2⟩

theorem lit1_some {c : Nat} (x : Match grammar S X (.lit [c] false) i Γ (some (j, Γ₁))) :
    S[i]? = some c ∧ j = i + 1 ∧ Γ₁ = Γ := by
  obtain ⟨h1, h2, h3⟩ := lit_some x
  exact ⟨(litAt_cons.mp h1).1, h2, h3⟩

theorem ext_some {x : External} (hx : Match grammar S X (.ext x) i Γ (some (j, Γ₁))) :
    X x i = some j ∧ Γ₁ = Γ := by
  generalize hr : some (j, Γ₁) = r at hx
  cases hx with
  | ext =>
    cases hl : X x i with
    | none => rw [hl] at hr; simp at hr
    | some k =>
      rw [hl] at hr
      simp only [Option.map_some, Option.some.injEq, Prod.mk.injEq] at hr
      exact ⟨by rw [hr.1], hr.2⟩

theorem ws_some (x : Match grammar S X (.ref 0) i Γ (some (j, Γ₁))) : WsRun S i j ∧ Γ₁ = Γ := by
  obtain ⟨k, hk, hw⟩ := (optional_iff i Γ _).mp x
  simp only [Option.some.injEq, Prod.mk.injEq] at hk
  obtain ⟨rfl, rfl⟩ := hk
  exact ⟨hw, rfl⟩

theorem req_some (x : Match grammar S X (.ref 1) i Γ (some (j, Γ₁))) :
    i < j ∧ WsRun S i j ∧ Γ₁ = Γ := by
  rcases (required_iff i Γ _).mp x with ⟨k, hk, hlt, hw⟩ | ⟨h, -⟩
  · simp only [Option.some.injEq, Prod.mk.injEq] at hk
    obtain ⟨rfl, rfl⟩ := hk
    exact ⟨hlt, hw, rfl⟩
  · cases h

theorem ref_some {k : Nat} (hk : grammar.rules[k]? = some b)
    (x : Match grammar S X (.ref k) i Γ (some (j, Γ₁))) :
    Γ₁ = Γ ∧ ∃ Γ', Match grammar S X b i Γ (some (j, Γ')) := by
  generalize hr : some (j, Γ₁) = r at x
  cases x with
  | @ref _ b' _ _ r' hk' hm =>
    rw [hk] at hk'; cases hk'
    cases r' with
    | none => simp at hr
    | some p =>
      simp only [Option.map_some, Option.some.injEq, Prod.mk.injEq] at hr
      obtain ⟨rfl, rfl⟩ := hr
      exact ⟨rfl, p.2, hm⟩

theorem ref_none {k : Nat} (hk : grammar.rules[k]? = some b)
    (x : Match grammar S X (.ref k) i Γ none) : Match grammar S X b i Γ none := by
  generalize hr : none = r at x
  cases x with
  | @ref _ b' _ _ r' hk' hm =>
    rw [hk] at hk'; cases hk'
    cases r' with
    | none => exact hm
    | some p => simp at hr

/-- The beginning of a block tag that matches (sec-blocks-syntax): `{`, white space up to `u` and
    the literal. -/
theorem tagExpr_some {cs : List Nat} {es : List Expr} {e : Expr} {p : Nat × Env}
    (x : Match grammar S X (tagExpr cs es e) j Γ (some p)) :
    ∃ u, S[j]? = some 123 ∧ WsRun S (j + 1) u ∧ litAt S false cs u = true ∧
      Match grammar S X (seqTo es e) (u + cs.length) Γ (some p) := by
  obtain ⟨j1, Γ1, h1, x1⟩ := seq_some x
  obtain ⟨hb, rfl, rfl⟩ := lit1_some h1
  obtain ⟨u, Γ2, h2, x2⟩ := seq_some x1
  obtain ⟨hw, rfl⟩ := ws_some h2
  obtain ⟨j3, Γ3, h3, x3⟩ := seq_some x2
  obtain ⟨hl, rfl, rfl⟩ := lit_some h3
  exact ⟨u, hb, hw, hl, x3⟩

/-- The expression of an opening tag (`exprPart`): it begins at `i₁` and the white space after it
    ends at `i₃`. -/
theorem exprPart_some {x : External} {es : List Expr} {e : Expr} {p : Nat × Env}
    (hm : Match grammar S X (seqTo (exprPart x ++ es) e) i Γ (some p)) :
    ∃ i₁ i₂ i₃, i < i₁ ∧ WsRun S i i₁ ∧ X x i₁ = some i₂ ∧ WsRun S i₂ i₃ ∧
      Match grammar S X (seqTo es e) i₃ Γ (some p) := by
  obtain ⟨i1, Γ1, h1, x1⟩ := seq_some hm
  obtain ⟨hlt, hw, rfl⟩ := req_some h1
  obtain ⟨i2, Γ2, h2, x2⟩ := seq_some x1
  obtain ⟨hx, rfl⟩ := ext_some h2
  obtain ⟨i3, Γ3, h3, x3⟩ := seq_some x2
  obtain ⟨hw', rfl⟩ := ws_some h3
  exact ⟨i1, i2, i3, hlt, hw, hx, hw', x3⟩

/-! ## Stacks -/

/-- A frame that may be around the failures at a block tag (sec-blocks-syntax-errors): not an
    expression in an attribute value or textarea, not a style element and not a part of an
    identifier, and an element, block or node only if it begins before `pm`. -/
def okFrame (pm : Nat) (f : Nat × Nat) : Bool :=
  f.1 != 64 && f.1 != 13 && (f.1 != 3 && f.1 != 18) && (!isConstruct f.1 || f.2 < pm) && (f.1 != 16 || f.2 < pm)

/-- A stack of frames that may be around the failures at a block tag (`okFrame`). -/
def Base (pm : Nat) (stk : Stk) : Prop := ∀ f ∈ stk, okFrame pm f = true

theorem Base.push {f : Nat × Nat} (x : Base pm stk) (hf : okFrame pm f = true) :
    Base pm (f :: stk) := by
  intro g hg
  rcases List.mem_cons.mp hg with rfl | hg
  · exact hf
  · exact x g hg

/-- The kind of a construct (sec-blocks-syntax-errors). -/
def kindOfNT (k : Nat) : Kind :=
  if k == NT.IfBlock then .ifBlock else if k == NT.EachBlock then .eachBlock
  else if k == NT.AwaitBlock then .awaitBlock else if k == NT.KeyBlock then .keyBlock
  else if k == NT.SnippetBlock then .snippetBlock
  else if k == NT.RegularElement || k == NT.RegularElementOmittedEnd then .regular else .element

/-- The kind of the innermost construct on a stack (sec-blocks-syntax-errors). -/
def kindOf (stk : Stk) : Kind := ((innermost stk).map fun f => kindOfNT f.1).getD .root

theorem kindOf_push {f : Nat × Nat} (hf : isConstruct f.1 = false) : kindOf (f :: stk) = kindOf stk := by
  simp [kindOf, innermost, hf]

theorem kindOf_construct {f : Nat × Nat} (hf : isConstruct f.1 = true) :
    kindOf (f :: stk) = kindOfNT f.1 := by
  simp [kindOf, innermost, hf]

/-- The innermost tag or content on the stack is a content, or there is none: a failure with this
    stack is outside every block tag (block.eof-in-tag). -/
def Outside (stk : Stk) : Prop := ∀ f, readTag stk = some f → contents.contains f.1 = true

theorem Outside.push {f : Nat × Nat} (x : Outside stk)
    (hf : (blockTags.contains f.1 && !contents.contains f.1) = false) : Outside (f :: stk) := by
  intro g hg
  unfold readTag at hg
  rw [List.find?_cons] at hg
  split at hg
  · cases hg
    rename_i hc
    simp only [Bool.or_eq_true, Bool.and_eq_false_imp, Bool.not_eq_false'] at hc hf
    rcases hc with hc | hc
    · exact hf hc
    · exact hc
  · exact x g hg

/-- The stack around what follows the content of an open construct of the kind `κ`
    (sec-blocks-syntax-errors). -/
structure Ctx (pm : Nat) (κ : Kind) (stk : Stk) : Prop where
  base : Base pm stk
  kind : kindOf stk = κ
  outside : κ.isBlock = false → Outside stk

/-- A frame that is not a construct may be pushed (sec-blocks-syntax-errors). -/
theorem Ctx.push {κ : Kind} {f : Nat × Nat} (x : Ctx pm κ stk) (h1 : okFrame pm f = true)
    (h2 : isConstruct f.1 = false) (h3 : κ.isBlock = true ∨
      (blockTags.contains f.1 && !contents.contains f.1) = false) : Ctx pm κ (f :: stk) := by
  refine ⟨x.base.push h1, (kindOf_push h2).trans x.kind, fun hk => ?_⟩
  rcases h3 with h3 | h3
  · rw [h3] at hk; cases hk
  · exact (x.outside hk).push h3

/-- The stack around a node: the frame of a content is pushed on the stack of a construct
    (sec-fragments). -/
structure Around (pm : Nat) (stk : Stk) : Prop where
  base : Base pm stk
  outside : Outside stk

theorem Around.push {f : Nat × Nat} (x : Around pm stk) (h1 : okFrame pm f = true)
    (h2 : (blockTags.contains f.1 && !contents.contains f.1) = false) : Around pm (f :: stk) :=
  ⟨x.base.push h1, x.outside.push h2⟩

theorem okFrame_other {k p : Nat} (h : (k != 64 && k != 13 && (k != 3 && k != 18) && !isConstruct k && k != 16) = true) :
    okFrame pm (k, p) = true := by
  simp only [Bool.and_eq_true, bne_iff_ne, Bool.not_eq_eq_eq_not, Bool.not_true] at h
  simp [okFrame, h]

theorem okFrame_lt {k p : Nat} (h : (k != 64 && k != 13 && (k != 3 && k != 18)) = true) (hp : p < pm) :
    okFrame pm (k, p) = true := by
  simp only [Bool.and_eq_true, bne_iff_ne] at h
  simp [okFrame, h, hp]

theorem content_fam (n : Fin 10) : (Level.fam n).content = 45 + n := rfl

theorem Level.content_mem (L : Level) : L.content = 6 ∨ contents.contains L.content = true := by
  cases L <;> first | exact .inl rfl | exact .inr rfl | skip
  rename_i n; right; revert n; decide

theorem Level.content_ok (L : Level) :
    (L.content != 64 && L.content != 13 && (L.content != 3 && L.content != 18) && !isConstruct L.content && L.content != 16) = true := by
  cases L <;> first | rfl | skip
  rename_i n; revert n; decide

/-- The content of a construct is outside every block tag (sec-blocks-syntax-errors). -/
theorem Ctx.around {L : Level} (x : Ctx pm L.kind stk) (j₀ : Nat) : Around pm ((L.content, j₀) :: stk) := by
  refine ⟨x.base.push (okFrame_other L.content_ok), ?_⟩
  rcases L.content_mem with hc | hc
  · have hL : L = .root := by
      cases L <;> first | rfl | (exact absurd hc (by decide)) | skip
      rename_i n; exact absurd hc (by rw [content_fam]; omega)
    subst hL
    exact (x.outside rfl).push rfl
  · intro f hf
    unfold readTag at hf
    rw [List.find?_cons_of_pos (by simp only [hc, Bool.or_true])] at hf
    cases hf
    exact hc

theorem Base.style (x : Base pm stk) : inStyle stk = false := by
  unfold inStyle
  rw [List.any_eq_false]
  intro f hf hc
  have := x f hf
  rw [beq_iff_eq] at hc
  simp [okFrame, hc] at this

/-! ## Pieces that match -/

/-- The failures inside the invocations `stk` are those at the top level with `stk` below, where
    no top-level style element is being read (sec-grammar-notation-syntax-errors). -/
theorem fails_base {fs : Stk} {p : Nat} {ex : Expected} (hs : inStyle stk = false)
    (x : Fails S X a i Γ stk fs p ex) : ∃ s, fs = s ++ stk ∧ Fails S X a i Γ [] s p ex := by
  obtain ⟨s, t, q, Δ, rfl, hc, ht⟩ := x
  refine ⟨s, rfl, s, t, q, Δ, (List.append_nil s).symm, hc, ?_⟩
  have hk : ∀ cps ci q, litK S (s ++ stk) cps ci q = litK S s cps ci q := by
    intro cps ci q
    have hi : inStyle (s ++ stk) = inStyle s := by
      unfold inStyle at hs ⊢; rw [List.any_append, hs, Bool.or_false]
    simp [litK, hi]
  cases ht with
  | lit hl => rw [hk]; exact .lit hl
  | cls hl => exact .cls hl
  | any hl => exact .any hl
  | ext hl => exact .ext hl
  | backref hl => exact .backref hl
  | not hm => exact .not hm

/-- What the lifting assumes of the property of the failures (sec-grammar-notation-syntax-errors):
    it holds for every failure before `pm` (`Low`); `pm` is after the tag at `t`, or both are the
    end of the source text, where a text node may end. -/
structure Good (S : Array Nat) (X : Ext) (D : DeclOracle) (t pm : Nat) (P : FailProp) : Prop where
  low : Low S X D pm P
  le : t ≤ pm
  text : t = pm → pm = S.size ∧ ∀ b ex stk, b < pm → DeclOk S X D ex → Around pm stk → P ((17, b) :: (16, b) :: stk) pm ex

/-- A piece that is `Quiet` has no failure that `P` does not allow. -/
theorem quiet_J (hG : Good S X D t pm P) (hs : Around pm stk) (hm : Match grammar S X a i Γ r)
    (hq : Quiet S X D t a i Γ) : J S X P T stk a i Γ r false := by
  refine ⟨hm, fun fs p ex x => ?_, by simp⟩
  obtain ⟨s, rfl, x'⟩ := fails_base hs.base.style x
  obtain ⟨h1, h2, h3⟩ := hq _ _ _ x'
  have hle := hG.le
  by_cases hp : p < pm
  · exact hG.low.low _ _ _ hp h3
  · have ht : t = pm := by omega
    have hpm : p = pm := by omega
    obtain ⟨h4, h5⟩ := hG.text ht
    subst hpm
    rcases h2 with h2 | ⟨b, hb, rfl⟩
    · omega
    · exact h5 b ex stk hb h3 hs

/-- A repetition of a character class fails only where it ends (sec-match steps 2 and 10). -/
theorem jstarCls {neg : Bool} {rs : List (Nat × Nat)}
    (hm : Match grammar S X (.star (.cls neg rs)) i Γ (some (j, Γ₁))) :
    Γ₁ = Γ ∧ i ≤ j ∧ ∀ stk, P stk j .cls →
      J S X P T stk (.star (.cls neg rs)) i Γ (some (j, Γ)) false := by
  generalize he : Expr.star (.cls neg rs) = e at hm
  generalize hr : some (j, Γ₁) = r at hm
  induction hm with
  | @starDone e' i Γ hm _ =>
    cases he
    simp only [Option.some.injEq, Prod.mk.injEq] at hr
    obtain ⟨rfl, rfl⟩ := hr
    refine ⟨rfl, Nat.le_refl _, fun stk hP => .starEnd (.clsNo ?_ hP (by simp))⟩
    generalize hr : none = r at hm
    cases hm with
    | cls => cases hc : clsStep S neg rs j with
      | none => rfl
      | some k => rw [hc] at hr; simp at hr
  | @starStep e' i Γ k Γ' r hm hm2 _ ih =>
    cases he
    obtain ⟨h1, h2, h3⟩ := ih rfl hr
    generalize hr' : some (k, Γ') = r' at hm
    cases hm with
    | cls => cases hc : clsStep S neg rs i with
      | none => rw [hc] at hr'; simp at hr'
      | some k' =>
        rw [hc] at hr'
        simp only [Option.map_some, Option.some.injEq, Prod.mk.injEq] at hr'
        obtain ⟨rfl, rfl⟩ := hr'
        obtain ⟨rfl, -⟩ := clsStep_eq hc
        exact ⟨h1, by omega, fun stk hP => (J.starNext (.cls hc) (h3 stk hP)).flag (by simp)⟩
  | _ => cases he

/-- The name of an element fails only where it ends (sec-elements-syntax). -/
theorem jname {n : Nat} (hm : Match grammar S X (.ref 22) i Γ (some (n, Γ₁))) :
    i < n ∧ (∀ stk, P ((22, i) :: stk) n .cls → J S X P T stk (.ref 22) i Γ (some (n, Γ)) false) ∧
      ∃ c, S[i]? = some c ∧ c ≠ 47 ∧ c ≠ 62 := by
  obtain ⟨-, Γ', hm⟩ := ref_some r22 hm
  generalize hr : some (n, Γ') = r at hm
  cases hm with
  | plus hm =>
    subst hr
    obtain ⟨k, Γ2, h1, h2⟩ := seq_some hm
    generalize hr' : some (k, Γ2) = r' at h1
    cases h1 with
    | cls =>
      cases hc : clsStep S true _ i with
      | none => rw [hc] at hr'; simp at hr'
      | some k' =>
        rw [hc] at hr'
        simp only [Option.map_some, Option.some.injEq, Prod.mk.injEq] at hr'
        obtain ⟨rfl, rfl⟩ := hr'
        obtain ⟨rfl, hi⟩ := clsStep_eq hc
        obtain ⟨-, hle, h3⟩ := jstarCls (P := P) (T := T) h2
        refine ⟨by omega, fun stk hP => .refS r22 (.plus
          ((J.seq (.cls hc) (h3 _ hP)).flag (by simp))), S[i], by simp [hi], ?_, ?_⟩ <;>
        · intro h
          simp [clsStep, hi, h, inRanges] at hc

/-! ## What is dead -/

variable (S X P T pm) in
/-- The optional clauses and the end of a level at `e` (`Level.clauses`, `Level.close`): the end
    does not match. The three stacks are those around the content, the clauses and the end: a
    clause of a block is read inside a frame of its own. -/
def EndDead (L : Level) (s₂ s₃ : Stk) (e : Nat) (Γ : Env) (h : Bool) : Prop :=
  ∃ e₂ h₂ h₃, (match L.clauses with
      | some c => J S X P T s₂ c e Γ (some (e₂, Γ)) h₂
      | none => e₂ = e ∧ h₂ = false) ∧
    (match L.close with
      | some c => J S X P T s₃ c e₂ Γ none h₃
      | none => e₂ ≠ S.size ∧ h₃ = false) ∧ h = (h₂ || h₃)

variable (S X P T pm) in
/-- The open construct of the level `L` cannot be matched to its end from the item at `b` on
    (sec-blocks-syntax-errors), and the farthest failures are on the way. -/
def LevelDead (L : Level) (Γ : Env) (j₀ b : Nat) : Prop :=
  ∀ s₁ s₂ s₃, Ctx pm L.kind s₁ → Ctx pm L.kind s₂ → Ctx pm L.kind s₃ →
    ∃ e h₁ h₂, J S X P T ((L.content, j₀) :: s₁) (.star L.iter) b Γ (some (e, Γ)) h₁ ∧
      EndDead S X P T L s₂ s₃ e Γ h₂ ∧ (h₁ || h₂) = true

variable (S X P T pm) in
/-- No node and no element with an omitted end tag matches at `j`, and the farthest failures are
    on the way (sec-fragments). -/
def NodeDead (Γ : Env) (j : Nat) : Prop :=
  ∀ stk, Around pm stk → J S X P T stk (.ref 16) j Γ none true ∧
    J S X P T stk (.ref 44) j Γ none false

variable (S X P T pm) in
/-- The rest of an item of the content of `L` from `j` on does not match (sec-closed-by-start-tag). -/
def TailDead (L : Level) (Γ : Env) (j : Nat) : Prop :=
  ∀ stk, Around pm stk →
    match L with
    | .fam _ => ∃ e h₁ h₂, J S X P T stk (.star (.ref 44)) j Γ (some (e, Γ)) h₁ ∧
        J S X P T stk (.ref 16) e Γ none h₂ ∧ (h₁ || h₂) = true
    | _ => J S X P T stk (.ref 16) j Γ none true

theorem NodeDead.tail {L : Level} (x : NodeDead S X P T pm Γ j) : TailDead S X P T pm L Γ j := by
  intro stk hs
  obtain ⟨h1, h2⟩ := x stk hs
  cases L <;> first | exact h1 | exact ⟨j, false, true, .starEnd h2, h1, rfl⟩

variable (S X P T pm) in
/-- The source text does not match, and the farthest failures are on the way
    (sec-grammar-notation-goal). -/
def RootDead : Prop := ∃ e, e ≠ S.size ∧ J S X P T [] (.ref 6) 0 [] (some (e, [])) true

/-- A text that begins a construct (sec-blocks-syntax, sec-elements-syntax): `{`, white space and
    `#`, or `<` and a name, with a `>` or a `=` after it before `g`. -/
def Opener (S : Array Nat) (b g : Nat) : Prop :=
  (S[b]? = some 123 ∧ ∃ u, WsRun S (b + 1) u ∧ u < g ∧ S[u]? = some 35) ∨
    (S[b]? = some 60 ∧ (∃ c, S[b + 1]? = some c ∧ c ≠ 47) ∧
      ∃ q, b < q ∧ q < g ∧ (S[q]? = some 62 ∨ S[q]? = some 61))

theorem Opener.lt {b g : Nat} (x : Opener S b g) : b + 1 ≤ g ∧ b < S.size := by
  rcases x with ⟨h, u, hw, hu, -⟩ | ⟨h, -, q, h1, h2, -⟩
  · exact ⟨by have := hw.1; omega, (Array.getElem?_eq_some_iff.mp h).1⟩
  · exact ⟨by omega, (Array.getElem?_eq_some_iff.mp h).1⟩

theorem Opener.mono {b g g' : Nat} (x : Opener S b g) (hg : g ≤ g') : Opener S b g' := by
  rcases x with ⟨h, u, hw, hu, h2⟩ | ⟨h, h2, q, h1, h3, h4⟩
  · exact .inl ⟨h, u, hw, by omega, h2⟩
  · exact .inr ⟨h, h2, q, h1, by omega, h4⟩

/-- At a text that begins a construct, no closing or continuation tag of a block is read
    (sec-blocks-syntax). -/
theorem opener_tag (hL : Low S X D pm P) {b' : Nat} (x : Opener S b' pm) {k c : Nat} {cs : List Nat}
    {e : Expr} (hk : grammar.rules[k]? = some (.seq (.lit [123] false) (.seq (.ref 0)
      (.seq (.lit (c :: cs) false) e)))) (hc : c ≠ 35) :
    J S X P T stk (.ref k) b' Γ none false := by
  rcases x with ⟨h, u, hw, hu, h2⟩ | ⟨h, -, q, h1, h3, -⟩
  · exact .refN hk (tag_marker hL h hw (by rw [h2]; simpa using fun h => hc h.symm) hu)
  · exact brace_no hk (hL.here (by omega)) (by rw [h]; simp)

/-- At a text that begins a construct, no end tag is read (sec-elements-syntax). -/
theorem opener_slash (hL : Low S X D pm P) {b' : Nat} (x : Opener S b' pm) {cs : List Nat} :
    litAt S false (60 :: 47 :: cs) b' = false ∧
      J S X P T stk (.lit (60 :: 47 :: cs) false) b' Γ none false := by
  rcases x with ⟨h, u, hw, hu, h2⟩ | ⟨h, ⟨c, hc, h47⟩, q, h1, h3, -⟩
  · have hne : S[b']? ≠ some 60 := by rw [h]; simp
    exact ⟨litAt_head hne, jlitHead hL hne (by have := hw.1; omega)⟩
  · have hf : litAt S false (60 :: 47 :: cs) b' = false := by
      cases hl : litAt S false (60 :: 47 :: cs) b' with
      | false => rfl
      | true =>
        have := (litAt_cons.mp (litAt_cons.mp hl).2).1
        rw [hc] at this; cases this; exact absurd rfl h47
    refine ⟨hf, .litNo (litStep_none hf) (hL.lit ?_) (by simp)⟩
    have hk : litK S stk (60 :: 47 :: cs) false b' ≤ 1 := by
      unfold litK
      split
      · omega
      · obtain ⟨-, h2, -⟩ := litFailAt_first (litStep_none hf)
        apply Classical.byContradiction
        intro hn
        obtain ⟨m, hm⟩ : ∃ m, litFailAt S (60 :: 47 :: cs) false b' = m + 2 :=
          ⟨litFailAt S (60 :: 47 :: cs) false b' - 2, by omega⟩
        rw [hm, List.take_succ_cons, List.take_succ_cons, litAt_cons, litAt_cons] at h2
        have := h2.2.1
        rw [hc] at this; cases this; exact h47 rfl
    omega

theorem endTag_no (hL : Low S X D pm P) {b' : Nat} (x : Opener S b' pm) :
    J S X P T stk (.ref 24) b' Γ none false := .refN r24 (.seqNo (opener_slash hL x).2)

theorem mismatched_no {b' : Nat} (hl : litAt S false [60, 47] b' = false) :
    J S X P T stk (.ref 31) b' Γ none false := .refN r31 (.andNo (.seqFail (lit_norun hl)))

/-- At a text that begins a construct, nothing that follows the content of the level is read
    (`Level.clauses`, `Level.close`). -/
theorem opener_end (hL : Low S X D pm P) {L : Level} {b' : Nat} (x : Opener S b' pm)
    (he : Enter S X L Γ b') (s₂ s₃ : Stk) : EndDead S X P T L s₂ s₃ b' Γ false := by
  have hs : ∀ cs, J S X P T s₃ (.lit (60 :: 47 :: cs) false) b' Γ none false :=
    fun cs => (opener_slash hL x).2
  have hm := mismatched_no (P := P) (T := T) (X := X) (stk := s₃) (Γ := Γ)
    (opener_slash (X := X) (T := T) (stk := s₃) (Γ := Γ) hL x (cs := [])).1
  have hend := endTag_no (stk := s₃) (Γ := Γ) (T := T) hL x
  have w : ∀ {c : Expr}, L.clauses = none → L.close = some c →
      J S X P T s₃ c b' Γ none false → EndDead S X P T L s₂ s₃ b' Γ false := by
    intro c h1 h2 h3
    exact ⟨b', false, false, by rw [h1]; exact ⟨rfl, rfl⟩, by rw [h2]; exact h3, rfl⟩
  have w2 : ∀ {c c' : Expr}, L.clauses = some (.opt c') → L.close = some c →
      J S X P T s₂ c' b' Γ none false → J S X P T s₃ c b' Γ none false →
      EndDead S X P T L s₂ s₃ b' Γ false := by
    intro c c' h1 h2 h3 h4
    exact ⟨b', false, false, by rw [h1]; exact .optNo h3, by rw [h2]; exact h4, rfl⟩
  cases L with
  | root => exact ⟨b', false, false, ⟨rfl, rfl⟩, ⟨by have := x.lt; omega, rfl⟩, rfl⟩
  | options => exact w rfl rfl (.seqNo (hs _))
  | tagged => exact w rfl rfl hend
  | plain => exact w rfl rfl (.choiceR (h₁ := false) (h₂ := false) hend hm)
  | fam n => exact w rfl rfl (.choiceR (h₁ := false) (h₂ := false) hend
      (.choiceR (h₁ := false) (h₂ := false) (.andNo he) hm))
  | ifMain =>
    exact w2 rfl rfl (.refN r67 (.choiceR (h₁ := false) (h₂ := false)
      (opener_tag hL x r68 (by omega)) (opener_tag hL x r69 (by omega)))) (opener_tag hL x r70 (by omega))
  | ifElse => exact w rfl rfl (opener_tag hL x r70 (by omega))
  | eachMain => exact w2 rfl rfl (opener_tag hL x r75 (by omega)) (opener_tag hL x r76 (by omega))
  | eachElse => exact w rfl rfl (opener_tag hL x r76 (by omega))
  | key => exact w rfl rfl (opener_tag hL x r78 (by omega))
  | snippet => exact w rfl rfl (opener_tag hL x r88 (by omega))
  | awaitBoth =>
    exact w2 rfl rfl (.choiceR (h₁ := false) (h₂ := false) (.seqNo (opener_tag hL x r82 (by omega)))
      (.seqNo (opener_tag hL x r83 (by omega)))) (opener_tag hL x r85 (by omega))
  | awaitThen => exact w2 rfl rfl (opener_tag hL x r82 (by omega)) (opener_tag hL x r85 (by omega))
  | awaitCatch => exact w2 rfl rfl (opener_tag hL x r83 (by omega)) (opener_tag hL x r85 (by omega))
  | awaitDone => exact w rfl rfl (opener_tag hL x r85 (by omega))

end SvelteSyntax.Pkg09ControlFlow01
