/-
  Annex D.4 (SvelteSyntax): the shape of parse trees.

  The construction of the abstract syntax (`SvelteSyntax/Build.lean`) reads, at each node of the
  parse tree (sec-grammar-notation-goal), the children that the prose after the grammar block of
  the construct names: "the `@Expression`", "the `Fragment`", "the `Identifier`"
  (sec-grammar-notation-abstract-syntax). This file proves, once for every grammar, that a child
  that the production of the node always produces is present: `mustHave g ls e` is a sufficient
  condition, computed on the parsing expression `e`, for every successful match of `e` to have a
  child whose label is in `ls` (`MatchT.mustHave`). A parse tree is **complete** for a table of
  requirements `reqs` when each of its nodes has the children that `reqs` lists for its
  nonterminal; `MatchT.complete` proves that every parse tree is complete when the requirements
  are implied by `mustHave`, which for the grammar of the specification is checked by the kernel
  (`SvelteSyntax/BuildFacts.lean`). See spec/93-annex-d-formal/04-syntax.md
  (sec-annex-d-syntax-abstract-syntax).
-/
import SvelteSyntax.Determinism

namespace SvelteSyntax

open SvelteCore

/-- The label of a child of a parse tree node: a nonterminal or an external nonterminal
    (sec-grammar-notation-goal, sec-match steps 3 and 4). -/
inductive Label where
  | nt (n : Nat)
  | ext (x : External)
deriving Repr, DecidableEq, Inhabited

/-- The label of a node or leaf of a parse tree (sec-grammar-notation-goal). -/
def PNode.label : PNode → Label
  | .node r _ _ _ => .nt r
  | .ext x _ _ => .ext x

/-- The start of a node or leaf (sec-grammar-notation-goal: "the range S[i, j) it matched"). -/
def PNode.start : PNode → Nat
  | .node _ i _ _ => i
  | .ext _ i _ => i

/-- The end of a node or leaf (sec-grammar-notation-goal). -/
def PNode.stop : PNode → Nat
  | .node _ _ j _ => j
  | .ext _ _ j => j

/-- The children of a node (none for a leaf) (sec-grammar-notation-goal). -/
def PNode.children : PNode → List PNode
  | .node _ _ _ cs => cs
  | .ext _ _ _ => []

/-- Whether the forest has an item (at the top level) whose label is in `ls` (sec-grammar-notation-goal). -/
def hasLabel (ls : List Label) (ts : Forest) : Bool :=
  ts.any fun t => ls.contains t.label

/-- A sufficient condition, computed on the expression, for every successful match of `e` to
    produce, at the top level of its forest, a node or leaf whose label is in `ls`: an invocation
    of a visible nonterminal in `ls` or a match of an external nonterminal in `ls`, in an operand
    of a sequence, in both alternatives of a choice, or in the operand of a capture or of `e+`
    (sec-match steps 3, 4, 6, 7, 8, 11). Everything else, in particular `e?`, `e*` and the
    lookaheads, may produce no item. -/
def mustHave (g : Grammar) (ls : List Label) : Expr → Bool
  | .ref n => !g.hidden n && ls.contains (.nt n)
  | .ext x => ls.contains (.ext x)
  | .capture _ e => mustHave g ls e
  | .seq a b => mustHave g ls a || mustHave g ls b
  | .choice a b => mustHave g ls a && mustHave g ls b
  | .plus e => mustHave g ls e
  | _ => false

section
variable {g : Grammar} {S : Array Nat} {X : Ext}

/-- **The items that a production always produces are present**: if `mustHave g ls e`, every
    successful match of `e` has an item labelled in `ls` at the top level of its forest
    (sec-match, sec-grammar-notation-goal). -/
theorem MatchT.mustHave {ls : List Label} {e : Expr} {i : Nat} {Γ : Env}
    {r : Option (Nat × Env × Forest)} (h : MatchT g S X e i Γ r) :
    ∀ {j Γ' ts}, r = some (j, Γ', ts) → SvelteSyntax.mustHave g ls e = true →
      hasLabel ls ts = true := by
  induction h with
  | lit | cls | any | backref | starDone | optNone | and | not | optOk | starStep =>
    intro j Γ' ts _ hm; simp [SvelteSyntax.mustHave] at hm
  | seqFail => intro j Γ' ts hr; cases hr
  | @ext x i' Γ'' =>
    intro j Γ' ts hr hm
    cases hX : X x i' with
    | none => simp [hX] at hr
    | some k =>
      simp [hX] at hr
      obtain ⟨-, -, rfl⟩ := hr
      simpa [hasLabel, SvelteSyntax.mustHave, PNode.label] using hm
  | @ref n b i' Γ'' r' hb hmt ih =>
    intro j Γ' ts hr hm
    cases r' with
    | none => simp at hr
    | some p =>
      simp at hr
      obtain ⟨-, -, rfl⟩ := hr
      simp only [SvelteSyntax.mustHave, Bool.and_eq_true, Bool.not_eq_true'] at hm
      simpa [Grammar.node, hm.1, hasLabel, PNode.label] using hm.2
  | @capture x e' i' Γ'' r' hmt ih =>
    intro j Γ' ts hr hm
    cases r' with
    | none => simp at hr
    | some p =>
      simp at hr
      obtain ⟨-, -, rfl⟩ := hr
      exact ih rfl hm
  | @seqOk e₁ e₂ i' Γ'' j₁ Γ₁ ts₁ r' h₁ h₂ ih₁ ih₂ =>
    intro j Γ' ts hr hm
    cases r' with
    | none => simp at hr
    | some p =>
      simp at hr
      obtain ⟨-, -, rfl⟩ := hr
      simp only [SvelteSyntax.mustHave, Bool.or_eq_true] at hm
      rcases hm with hm | hm
      · have := ih₁ rfl hm
        simp only [hasLabel, List.any_append, Bool.or_eq_true] at this ⊢
        exact Or.inl this
      · have := ih₂ rfl hm
        simp only [hasLabel, List.any_append, Bool.or_eq_true] at this ⊢
        exact Or.inr this
  | choiceOk _ ih =>
    intro j Γ' ts hr hm
    simp only [SvelteSyntax.mustHave, Bool.and_eq_true] at hm
    exact ih hr hm.1
  | choiceNext _ _ _ ih₂ =>
    intro j Γ' ts hr hm
    simp only [SvelteSyntax.mustHave, Bool.and_eq_true] at hm
    exact ih₂ hr hm.2
  | plus _ ih =>
    intro j Γ' ts hr hm
    exact ih hr (by simp [SvelteSyntax.mustHave] at hm ⊢; exact hm)

/-- The requirements of a nonterminal: lists of labels, each of which must label a child of
    every node of that nonterminal (sec-grammar-notation-abstract-syntax). -/
abbrev Reqs := Nat → List (List Label)

/-- Whether the children `cs` of a node of the nonterminal `n` satisfy its requirements (sec-grammar-notation-abstract-syntax). -/
def reqsOk (reqs : Reqs) (n : Nat) (cs : Forest) : Bool :=
  (reqs n).all fun ls => hasLabel ls cs

mutual
/-- Whether every node of the tree satisfies the requirements of its nonterminal (sec-grammar-notation-abstract-syntax). -/
def complete (reqs : Reqs) : PNode → Bool
  | .node n _ _ cs => reqsOk reqs n cs && completeL reqs cs
  | .ext _ _ _ => true

/-- Whether every tree of the forest is complete (sec-grammar-notation-abstract-syntax). -/
def completeL (reqs : Reqs) : Forest → Bool
  | [] => true
  | t :: ts => complete reqs t && completeL reqs ts
end

/-- A forest is complete when its parts are (sec-grammar-notation-goal). -/
theorem completeL_append (reqs : Reqs) (a b : Forest) :
    completeL reqs (a ++ b) = (completeL reqs a && completeL reqs b) := by
  induction a with
  | nil => simp [completeL]
  | cons t ts ih => simp [completeL, ih, Bool.and_assoc]

/-- A tree of a complete forest is complete (sec-grammar-notation-goal). -/
theorem completeL_mem {reqs : Reqs} {ts : Forest} (h : completeL reqs ts = true) :
    ∀ t ∈ ts, complete reqs t = true := by
  induction ts with
  | nil => simp
  | cons t ts ih =>
    simp only [completeL, Bool.and_eq_true] at h
    intro u hu
    rcases List.mem_cons.mp hu with rfl | hu
    · exact h.1
    · exact ih h.2 u hu

/-- The requirements are **sound** for the grammar when each of them is implied by `mustHave`
    on the definition of its nonterminal (sec-grammar-notation-abstract-syntax). -/
def ReqsSound (g : Grammar) (reqs : Reqs) : Prop :=
  ∀ n b, g.rules[n]? = some b → ∀ ls ∈ reqs n, mustHave g ls b = true

/-- **Every parse tree is complete** (sec-grammar-notation-goal): if the requirements are sound,
    every forest produced by a successful match satisfies them at every node. -/
theorem MatchT.complete {reqs : Reqs} (hs : ReqsSound g reqs) {e : Expr} {i : Nat} {Γ : Env}
    {r : Option (Nat × Env × Forest)} (h : MatchT g S X e i Γ r) :
    ∀ {j Γ' ts}, r = some (j, Γ', ts) → completeL reqs ts = true := by
  induction h with
  | lit | cls | any | backref =>
    intro j Γ' ts hr
    simp only [Option.map_eq_some_iff] at hr
    obtain ⟨_, _, h⟩ := hr
    cases h; rfl
  | ext =>
    intro j Γ' ts hr
    simp only [Option.map_eq_some_iff] at hr
    obtain ⟨_, _, h⟩ := hr
    cases h; rfl
  | starDone | optNone | seqFail =>
    intro j Γ' ts hr; cases hr <;> rfl
  | and _ _ =>
    intro j Γ' ts hr
    simp only [Option.map_eq_some_iff] at hr
    obtain ⟨_, _, h⟩ := hr
    cases h; rfl
  | not _ _ =>
    intro j Γ' ts hr
    split at hr
    · cases hr
    · cases hr; rfl
  | @ref n b i' Γ'' r' hb hm ih =>
    intro j Γ' ts hr
    cases r' with
    | none => simp at hr
    | some p =>
      obtain ⟨k, Γk, cs⟩ := p
      simp at hr
      obtain ⟨-, -, rfl⟩ := hr
      have hc := ih rfl
      unfold Grammar.node
      split
      · exact hc
      · simp only [completeL, SvelteSyntax.complete, hc, Bool.and_true]
        simp only [reqsOk, List.all_eq_true]
        intro ls hls
        exact MatchT.mustHave hm rfl (hs n b hb ls hls)
  | @capture x e' i' Γ'' r' _ ih =>
    intro j Γ' ts hr
    cases r' with
    | none => simp at hr
    | some p =>
      simp at hr
      obtain ⟨-, -, rfl⟩ := hr
      exact ih rfl
  | @seqOk e₁ e₂ i' Γ'' j₁ Γ₁ ts₁ r' _ _ ih₁ ih₂ =>
    intro j Γ' ts hr
    cases r' with
    | none => simp at hr
    | some p =>
      simp at hr
      obtain ⟨-, -, rfl⟩ := hr
      rw [completeL_append, ih₁ rfl, ih₂ rfl]; rfl
  | @starStep e' i' Γ'' j₁ Γ₁ ts₁ r' _ _ ih₁ ih₂ =>
    intro j Γ' ts hr
    cases r' with
    | none => simp at hr
    | some p =>
      simp at hr
      obtain ⟨-, -, rfl⟩ := hr
      rw [completeL_append, ih₁ rfl, ih₂ rfl]; rfl
  | choiceOk _ ih => intro j Γ' ts hr; exact ih hr
  | choiceNext _ _ _ ih₂ => intro j Γ' ts hr; exact ih₂ hr
  | optOk _ ih => intro j Γ' ts hr; exact ih hr
  | plus _ ih => intro j Γ' ts hr; exact ih hr

mutual
/-- Whether every leaf `@x` on `S[a, b)` of the tree is an answer of `X`: `X x a = some b` (sec-external-nonterminals-conventions). -/
def extOk (X : Ext) : PNode → Bool
  | .node _ _ _ cs => extOkL X cs
  | .ext x a b => X x a == some b

/-- `extOk` for every tree of the forest (sec-external-nonterminals-conventions). -/
def extOkL (X : Ext) : Forest → Bool
  | [] => true
  | t :: ts => extOk X t && extOkL X ts
end

/-- The leaves of a forest are answers of `X` when those of its parts are (sec-external-nonterminals-conventions). -/
theorem extOkL_append (X : Ext) (a b : Forest) :
    extOkL X (a ++ b) = (extOkL X a && extOkL X b) := by
  induction a with
  | nil => simp [extOkL]
  | cons t ts ih => simp [extOkL, ih, Bool.and_assoc]

/-- **The leaves of the external nonterminals are answers of the oracle**
    (sec-match step 4, sec-external-nonterminals-conventions): every leaf `@x` on `S[i, j)` of
    a forest produced by a successful match, at any depth, satisfies `X x i = some j`. The
    abstract syntax takes its JavaScript fragments from these leaves. -/
theorem MatchT.extLeaves {e : Expr} {i : Nat} {Γ : Env}
    {r : Option (Nat × Env × Forest)} (h : MatchT g S X e i Γ r) :
    ∀ {j Γ' ts}, r = some (j, Γ', ts) → extOkL X ts = true := by
  induction h with
  | lit | cls | any | backref =>
    intro j Γ' ts hr
    simp only [Option.map_eq_some_iff] at hr
    obtain ⟨_, _, h⟩ := hr
    cases h; rfl
  | ext =>
    intro j Γ' ts hr
    simp only [Option.map_eq_some_iff] at hr
    obtain ⟨k, hk, h⟩ := hr
    cases h
    simp [extOkL, extOk, hk]
  | starDone | optNone | seqFail =>
    intro j Γ' ts hr; cases hr <;> rfl
  | and _ _ =>
    intro j Γ' ts hr
    simp only [Option.map_eq_some_iff] at hr
    obtain ⟨_, _, h⟩ := hr
    cases h; rfl
  | not _ _ =>
    intro j Γ' ts hr
    split at hr
    · cases hr
    · cases hr; rfl
  | @ref n b i' Γ'' r' hb hm ih =>
    intro j Γ' ts hr
    cases r' with
    | none => simp at hr
    | some p =>
      simp at hr
      obtain ⟨-, -, rfl⟩ := hr
      have hc := ih rfl
      unfold Grammar.node
      split
      · exact hc
      · simp [extOkL, extOk, hc]
  | @capture x e' i' Γ'' r' _ ih =>
    intro j Γ' ts hr
    cases r' with
    | none => simp at hr
    | some p =>
      simp at hr
      obtain ⟨-, -, rfl⟩ := hr
      exact ih rfl
  | @seqOk e₁ e₂ i' Γ'' j₁ Γ₁ ts₁ r' _ _ ih₁ ih₂ =>
    intro j Γ' ts hr
    cases r' with
    | none => simp at hr
    | some p =>
      simp at hr
      obtain ⟨-, -, rfl⟩ := hr
      rw [extOkL_append, ih₁ rfl, ih₂ rfl]; rfl
  | @starStep e' i' Γ'' j₁ Γ₁ ts₁ r' _ _ ih₁ ih₂ =>
    intro j Γ' ts hr
    cases r' with
    | none => simp at hr
    | some p =>
      simp at hr
      obtain ⟨-, -, rfl⟩ := hr
      rw [extOkL_append, ih₁ rfl, ih₂ rfl]; rfl
  | choiceOk _ ih => intro j Γ' ts hr; exact ih hr
  | choiceNext _ _ _ ih₂ => intro j Γ' ts hr; exact ih₂ hr
  | optOk _ ih => intro j Γ' ts hr; exact ih hr
  | plus _ ih => intro j Γ' ts hr; exact ih hr

end

end SvelteSyntax
