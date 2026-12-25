/-
  Annex D.4 (SvelteSyntax), work package 14-element-directives-02: the invocations around a node
  and around an item of a start tag, and the code of a source text whose farthest failures are at
  the text `@attach` (attach.fragment, attach.whitespace).

  - `Around'` facts: the frames around an invocation are ancestors of its nonterminal
    (`frames_around`), so nothing of an attribute value, of a `textarea` or of a style sheet is
    around a node (`nodeNTs`) or around an attach tag (`tagNTs`).
  - `FragStop`: the failures of `{@attach` where a node is read; their code is `expected_tag`
    (`frag_code`).
  - `SpaceStop`: the failures of `{@attach` in a start tag without white space after it; their code
    is `expected_whitespace` (`space_code`).
-/
import SvelteSyntax.Pkg09ControlFlow01Theorems
import SvelteSyntax.Pkg09ControlFlow01Invalid
import SvelteSyntax.Pkg02Markup01Base

namespace SvelteSyntax.Pkg14ElementDirectives02

open SvelteCore SvelteSyntax SvelteSyntax.Generated SvelteSyntax.Errors SvelteSyntax.Full
  SvelteSyntax.RowsFail SvelteSyntax.Pkg00Front01
open SvelteSyntax.Pkg09ControlFlow01 (Stk FailProp Fails J DeclOk declOk_of Low Answers RootDead run_of_J)
open SvelteSyntax.Pkg02Markup01 (refsOf)

variable {S : Array Nat} {X : Ext} {D : DeclOracle} {e a : Expr} {i j k p pm q t u : Nat}
  {Γ Δ : Env} {fs s stk : Stk} {ex : Expected}

/-! ## The invocations around an invocation -/

/-- The nonterminals that can invoke `Node`, directly or not, itself included (sec-fragments). -/
def nodeNTs : List Nat :=
  [6, 14, 15, 16, 21, 25, 44, 45, 46, 47, 48, 49, 50, 51, 52, 53, 54, 65, 66, 67, 68, 69, 71, 75, 77, 79,
    80, 82, 83, 87, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127, 128, 129]

/-- The nonterminals that can invoke `StartTag`, itself included (sec-start-tags). -/
def tagNTs : List Nat := 55 :: nodeNTs

/-- Whether a list contains every nonterminal that invokes one of its members
    (sec-grammar-notation-productions). -/
def upClosed (A : List Nat) : Bool :=
  (List.range grammar.rules.size).all fun k =>
    A.contains k || !(((grammar.rules[k]?.map refsOf).getD []).any A.contains)

theorem node_up : upClosed nodeNTs = true := by decide +kernel
theorem tag_up : upClosed tagNTs = true := by decide +kernel
theorem item_up : upClosed (110 :: 56 :: tagNTs) = true := by decide +kernel

theorem upClosed.rule {A : List Nat} (hA : upClosed A = true) {b : Expr} (hk : grammar.rules[k]? = some b)
    {m : Nat} (hm : m ∈ refsOf b) (hmA : m ∈ A) : k ∈ A := by
  have h := List.all_eq_true.mp hA k (List.mem_range.mpr (Array.getElem?_eq_some_iff.mp hk).1)
  rw [hk, Bool.or_eq_true] at h
  rcases h with h | h
  · exact List.contains_iff_mem.mp h
  · have : (((some b).map refsOf).getD []).any A.contains = true :=
      List.any_eq_true.mpr ⟨m, hm, List.contains_iff_mem.mpr hmA⟩
    rw [this] at h; cases h

/-- **The invocations around an invocation can invoke it** (sec-match): in the stack of a path, the
    frames after a frame of `A` are of `A`, when `A` contains all that can invoke its members. -/
theorem frames_around {A : List Nat} (hA : upClosed A = true) (h : Chain grammar S X e i Γ s a q Δ) :
    ((∃ f ∈ s, f.1 ∈ A) → ∃ m ∈ refsOf e, m ∈ A) ∧
      ∀ s₁ f s₂, s = s₁ ++ f :: s₂ → f.1 ∈ A → ∀ g ∈ s₂, g.1 ∈ A := by
  induction h with
  | here => exact ⟨by simp, fun s₁ f s₂ h => by simp at h⟩
  | capture _ ih | opt _ ih | starIn _ ih | starNext _ _ ih => exact ih
  | plus _ ih => exact ⟨fun h => by simpa [refsOf] using ih.1 h, ih.2⟩
  | seqL _ ih | choiceL _ ih =>
    exact ⟨fun h => let ⟨m, h1, h2⟩ := ih.1 h; ⟨m, List.mem_append_left _ h1, h2⟩, ih.2⟩
  | seqR _ _ ih | choiceR _ _ ih =>
    exact ⟨fun h => let ⟨m, h1, h2⟩ := ih.1 h; ⟨m, List.mem_append_right _ h1, h2⟩, ih.2⟩
  | @call k b i Γ s t q Δ hk _ ih =>
    have key : (∃ f ∈ s, f.1 ∈ A) → k ∈ A := fun h => by
      obtain ⟨m, h1, h2⟩ := ih.1 h
      exact upClosed.rule hA hk h1 h2
    constructor
    · rintro ⟨f, hf, hfA⟩
      refine ⟨k, by simp [refsOf], ?_⟩
      rcases List.mem_append.mp hf with hf | hf
      · exact key ⟨f, hf, hfA⟩
      · rw [List.mem_singleton.mp hf] at hfA; exact hfA
    · intro s₁ f s₂ hs hfA g hg
      rcases List.append_eq_append_iff.mp hs with ⟨r, h1, h2⟩ | ⟨r, h1, h2⟩
      · -- the frame is that of the call
        cases r with
        | nil =>
          simp only [List.nil_append, List.cons.injEq] at h2
          rw [← h2.2] at hg; cases hg
        | cons x r => simp at h2
      · cases r with
        | nil =>
          simp only [List.nil_append, List.cons.injEq] at h2
          rw [h2.2] at hg; cases hg
        | cons x r =>
          simp only [List.cons_append, List.cons.injEq] at h2
          obtain ⟨rfl, rfl⟩ := h2
          rcases List.mem_append.mp hg with hg | hg
          · exact ih.2 s₁ f r h1 hfA g hg
          · rw [List.mem_singleton.mp hg]
            exact key ⟨f, by rw [h1]; simp, hfA⟩

/-! ## The farthest failures of a source text -/

/-- The property of the failures of a source text that stops being matchable at `pm` with failures
    of the shape `Q` (sec-grammar-notation-syntax-errors). -/
def StopAt (S : Array Nat) (X : Ext) (D : DeclOracle) (pm : Nat) (Q : Stk → Expected → Prop) : FailProp :=
  fun fs p ex => (p < pm ∨ p = pm ∧ Q fs ex) ∧ DeclOk S X D ex

theorem stopAt_low {Q : Stk → Expected → Prop} : Low S X D pm (StopAt S X D pm Q) :=
  ⟨fun _ _ _ h hd => ⟨.inl h, hd⟩⟩

/-- **The farthest failures of the run** (sec-grammar-notation-syntax-errors, `runL`): the source
    text is not matched, the farthest position is `pm`, there is a failure there, each is of the
    shape `Q` with the invocations around a node, and no failure is one of a declaration that has a
    code. -/
theorem run_stop (hA : Answers S X) {Q : Stk → Expected → Prop}
    (x : RootDead S X (StopAt S X D pm Q) (fun fs p ex => p = pm ∧ Q fs ex)) :
    ∃ r fl, runL S X (fuel S.size) = (some r, fl) ∧ acceptedL S.size (some r) = false ∧ fl.pos = pm ∧
      fl.fails ≠ [] ∧ (∀ y ∈ fl.fails, Q y.fail.stack y.fail.expected ∧
        ∀ A, upClosed A = true → ∀ s₁ f s₂, y.fail.stack = s₁ ++ f :: s₂ → f.1 ∈ A → ∀ g ∈ s₂, g.1 ∈ A) ∧
      Int.declCodeInt S X D fl.decls = none := by
  obtain ⟨e, he, x⟩ := x
  let G : Stk → Prop := fun fs => ∀ A, upClosed A = true → ∀ s₁ f s₂, fs = s₁ ++ f :: s₂ → f.1 ∈ A →
    ∀ g ∈ s₂, g.1 ∈ A
  have hG : ∀ fs p ex, Fails S X (.ref goal) 0 [] [] fs p ex → G fs := by
    rintro fs p ex ⟨s, t, q, Δ, rfl, hc, -⟩ A hA s₁ f s₂ hs
    rw [List.append_nil] at hs
    exact (frames_around hA hc).2 s₁ f s₂ hs
  have x' : J S X (fun fs p ex => (p < pm ∨ p = pm ∧ (Q fs ex ∧ G fs)) ∧ DeclOk S X D ex)
      (fun fs p ex => p = pm ∧ True) [] (.ref goal) 0 [] (some (e, [])) true := by
    refine ⟨x.run, fun fs p ex h => ?_, fun h => ?_⟩
    · obtain ⟨h1, h2⟩ := x.all fs p ex h
      exact ⟨h1.imp id fun h1 => ⟨h1.1, h1.2, hG _ _ _ h⟩, h2⟩
    · obtain ⟨fs, p, ex, h1, h2, -⟩ := x.hit h
      exact ⟨fs, p, ex, h1, h2, trivial⟩
  obtain ⟨r, fl, h1, h2, h3, h4, ⟨y, hy, -⟩, h6⟩ := run_of_J (T := fun _ _ _ => True) hA.sound x'
  refine ⟨r, fl, h1, ?_, h3, fun h => by rw [h] at hy; simp at hy, h4, ?_⟩
  · cases r with
    | none => rfl
    | some p =>
      simp only [Option.map_some, Option.some.injEq, Prod.mk.injEq] at h2
      simp only [acceptedL, beq_eq_false_iff_ne]
      rw [h2.1]; exact he
  · unfold Int.declCodeInt
    rw [List.findSome?_eq_none_iff]
    intro d hd
    obtain ⟨fs, p, h⟩ := h6 d hd
    exact h d rfl

end SvelteSyntax.Pkg14ElementDirectives02
