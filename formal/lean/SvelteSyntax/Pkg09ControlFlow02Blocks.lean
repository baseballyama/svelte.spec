/-
  Annex D.4 (SvelteSyntax), work package 09-control-flow-02: the clauses that an open block already has
  before a continuation tag, defined from Match (sec-match) and the text alone.

  `Read S X D t L Γ b ws`: the innermost open construct at `b` is a block (the state `L`,
  `Pkg09ControlFlow01.Level`), and `ws` lists the clauses that have been read in it since its
  opening tag, in order: `then` and `catch` of the opening tag of an await block, and each
  continuation tag. It is a derivation of `Pkg09ControlFlow01.At` that keeps this list.
  `BlockAt S X D t κ ws` is the statement of the requirements: "the innermost open construct at `t`
  is a block of the kind `κ`, and the clauses `ws` precede `t` in it".
-/
import SvelteSyntax.Pkg09ControlFlow01Theorems

namespace SvelteSyntax.Pkg09ControlFlow02

open SvelteCore SvelteSyntax SvelteSyntax.Generated SvelteSyntax.Errors SvelteSyntax.Full
  SvelteSyntax.Pkg09ControlFlow01

variable {S : Array Nat} {X : Ext} {D : DeclOracle} {t j₀ b : Nat} {Γ : Env} {L L' : Level} {e : Expr}
  {κ : Kind}

/-- The clauses of blocks after their first content (sec-if-block-syntax, sec-each-block-syntax,
    sec-await-block-syntax). -/
inductive Clause where
  | elseIf | else_ | then_ | catch_
deriving DecidableEq, Repr

variable {ws : List Clause}

/-- The opening tag of a block (`BlockTag`), with the clauses that it begins: `then` and `catch` of
    `{#await p then v}` and `{#await p catch e}` (await.clause-duplicate, "including one given in
    the opening tag"). -/
inductive Opens : Expr → Level → List Clause → Prop
  | ifTag : Opens (tagExpr kIf (exprPart .expression) (.lit [125] false)) .ifMain []
  | each : Opens (tagExpr kEach (exprPart .eachBlockExpression ++ [.opt (.ref NT.EachBlockContext),
      .opt (.ref NT.EachBlockIndex), .opt (.ref NT.EachBlockKey), .ref NT.OptionalWhiteSpace])
      (.lit [125] false)) .eachMain []
  | key : Opens (tagExpr kKey (exprPart .expression) (.lit [125] false)) .key []
  | snippet : Opens (tagExpr kSnippet [.ref NT.RequiredWhiteSpace, .ref NT.Identifier,
      .ref NT.OptionalWhiteSpace, .ext .snippetParameters, .ref NT.OptionalWhiteSpace]
      (.lit [125] false)) .snippet []
  | await : Opens (tagExpr kAwait (exprPart .expression) (.lit [125] false)) .awaitBoth []
  | awaitThen : Opens (tagExpr kAwait (exprPart .expression ++ [.lit [116, 104, 101, 110] false,
      .ref NT.AwaitBlockInlineValue]) (.lit [125] false)) .awaitCatch [.then_]
  | awaitCatch : Opens (tagExpr kAwait (exprPart .expression ++ [.lit [99, 97, 116, 99, 104] false,
      .ref NT.AwaitBlockInlineValue]) (.lit [125] false)) .awaitThen [.catch_]

/-- A continuation tag that a block reads (`ClauseTag`), with the clause that it begins: `{:else if x}`,
    `{:else}`, `{:then v}`, `{:catch e}` (sec-if-block-syntax, sec-each-block-syntax,
    sec-await-block-syntax). -/
inductive Adds : Expr → Level → Level → Clause → Prop
  | elseIf : Adds (tagExpr kElse ([.ref NT.RequiredWhiteSpace, .lit [105, 102] false] ++
      exprPart .expression) (.lit [125] false)) .ifMain .ifMain .elseIf
  | ifElse : Adds (tagExpr kElse [.ref NT.OptionalWhiteSpace] (.lit [125] false)) .ifMain .ifElse .else_
  | eachElse : Adds (tagExpr kElse [.ref NT.OptionalWhiteSpace] (.lit [125] false)) .eachMain .eachElse .else_
  | thenFirst : Adds (tagExpr kThen [] (.ref NT.AwaitBlockClauseValue)) .awaitBoth .awaitCatch .then_
  | thenSecond : Adds (tagExpr kThen [] (.ref NT.AwaitBlockClauseValue)) .awaitThen .awaitDone .then_
  | catchFirst : Adds (tagExpr kCatch [] (.ref NT.AwaitBlockClauseValue)) .awaitBoth .awaitThen .catch_
  | catchSecond : Adds (tagExpr kCatch [] (.ref NT.AwaitBlockClauseValue)) .awaitCatch .awaitDone .catch_

theorem Opens.tag (h : Opens e L ws) : BlockTag e L := by cases h <;> constructor
theorem Opens.of_tag (h : BlockTag e L) : ∃ ws, Opens e L ws := by cases h <;> exact ⟨_, by constructor⟩
theorem Adds.tag {w : Clause} (h : Adds e L L' w) : ClauseTag e L L' := by cases h <;> constructor
theorem Adds.of_tag (h : ClauseTag e L L') : ∃ w, Adds e L L' w := by cases h <;> exact ⟨_, by constructor⟩

section
variable (S : Array Nat) (X : Ext) (D : DeclOracle) (t : Nat)

/-- The innermost open construct at `b` is a block with the state `L`, in which the clauses `ws` have
    been read (sec-blocks-syntax-errors "innermost open construct"): the opening tag of the block at a place
    where the content of any construct is read, then whole items of the content (nodes, closed
    blocks and elements, `At.item`) and continuation tags of this block. -/
inductive Read : Level → Env → Nat → List Clause → Prop
  | opened {L Γ j₀ b j j' e L' ws} : At S X D t L Γ j₀ b j → Enter S X L Γ b → Opens e L' ws →
      Match grammar S X e j Γ (some (j', Γ)) → Before S X D e j Γ j' → Read L' Γ j' ws
  | item {L Γ b b' ws} : Read L Γ b ws → Match grammar S X L.iter b Γ (some (b', Γ)) →
      Quiet S X D t L.iter b Γ → Read L Γ b' ws
  | clause {L Γ b j' e L' ws w} : Read L Γ b ws → Adds e L L' w →
      Match grammar S X e b Γ (some (j', Γ)) → Before S X D e b Γ j' → Read L' Γ j' (ws ++ [w])

/-- **A block of the kind `κ` is the innermost open construct at `t`, and `ws` are the clauses that
    it already has there** (sec-blocks-syntax-errors, if.else-duplicate, each.else-duplicate,
    await.clause-duplicate). -/
def BlockAt (κ : Kind) (ws : List Clause) : Prop := ∃ L Γ, Read S X D t L Γ t ws ∧ L.kind = κ

end

theorem Read.at (h : Read S X D t L Γ b ws) : ∃ j₀, At S X D t L Γ j₀ b b := by
  induction h with
  | opened h1 h2 h3 h4 h5 => exact ⟨_, .block h1 h2 h3.tag h4 h5⟩
  | item _ h2 h3 ih => obtain ⟨j₀, ih⟩ := ih; exact ⟨j₀, .item ih h2 h3⟩
  | clause _ h2 h3 h4 ih => obtain ⟨j₀, ih⟩ := ih; exact ⟨_, .clause ih h2.tag h3 h4⟩

/-- Every open block has a list of clauses: the list is not an additional assumption. -/
theorem Read.of_at {j : Nat} (h : At S X D t L Γ j₀ b j) (hk : L.kind.isBlock = true) :
    b = j ∧ ∃ ws, Read S X D t L Γ b ws := by
  induction h with
  | root => cases hk
  | item _ h2 h3 ih => obtain ⟨-, ws, ih⟩ := ih hk; exact ⟨rfl, ws, .item ih h2 h3⟩
  | omitted => cases hk
  | block h1 h2 h3 h4 h5 => obtain ⟨ws, h3⟩ := Opens.of_tag h3; exact ⟨rfl, ws, .opened h1 h2 h3 h4 h5⟩
  | clause _ h2 h3 h4 ih =>
    obtain ⟨-, ws, ih⟩ := ih (by cases h2 <;> rfl)
    obtain ⟨w, h2⟩ := Adds.of_tag h2
    exact ⟨rfl, _, .clause ih h2 h3 h4⟩
  | element _ _ _ _ h => cases h <;> cases hk
  | options => cases hk

/-- **`BlockAt` is the innermost open construct of package 01** (sec-blocks-syntax-errors). -/
theorem blockAt_iff_open (hk : κ.isBlock = true) : (∃ ws, BlockAt S X D t κ ws) ↔ Open S X D t κ := by
  constructor
  · rintro ⟨ws, L, Γ, h, rfl⟩
    obtain ⟨j₀, h⟩ := h.at
    exact ⟨L, Γ, j₀, h, rfl⟩
  · rintro ⟨L, Γ, j₀, h, rfl⟩
    obtain ⟨-, ws, h⟩ := Read.of_at h hk
    exact ⟨ws, L, Γ, h, rfl⟩

/-- What the state of the block says about the clauses that have been read: it has its else clause, its then
    clause, its catch clause (sec-if-block-syntax, sec-each-block-syntax, sec-await-block-syntax). -/
theorem Read.clauses (h : Read S X D t L Γ b ws) :
    (.else_ ∈ ws ↔ L = .ifElse ∨ L = .eachElse) ∧ (.then_ ∈ ws ↔ L = .awaitCatch ∨ L = .awaitDone) ∧
      (.catch_ ∈ ws ↔ L = .awaitThen ∨ L = .awaitDone) := by
  induction h with
  | opened _ _ h _ _ => cases h <;> simp
  | item _ _ _ ih => exact ih
  | clause _ h _ _ ih => cases h <;> simp_all

/-- A state of an open block, with its clauses (sec-blocks-syntax-errors). -/
theorem blockAt_of_open (h : OpenAt S X D t L) (hk : L.kind.isBlock = true) : ∃ ws, BlockAt S X D t L.kind ws ∧
    (.else_ ∈ ws ↔ L = .ifElse ∨ L = .eachElse) ∧ (.then_ ∈ ws ↔ L = .awaitCatch ∨ L = .awaitDone) ∧
      (.catch_ ∈ ws ↔ L = .awaitThen ∨ L = .awaitDone) := by
  obtain ⟨Γ, j₀, h⟩ := h
  obtain ⟨-, ws, h⟩ := Read.of_at h hk
  exact ⟨ws, ⟨L, Γ, h, rfl⟩, h.clauses⟩

/-- An if block without an else clause may still have one. -/
theorem BlockAt.ifMain (h : BlockAt S X D t .ifBlock ws) (hn : .else_ ∉ ws) : OpenAt S X D t .ifMain := by
  obtain ⟨L, Γ, h, hk⟩ := h
  obtain ⟨j₀, ha⟩ := h.at
  have := h.clauses.1
  cases L <;> first | exact ⟨Γ, j₀, ha⟩ | (cases hk; done) | exact absurd (this.mpr (by simp)) hn
theorem BlockAt.ifElse (h : BlockAt S X D t .ifBlock ws) (hn : .else_ ∈ ws) : OpenAt S X D t .ifElse := by
  obtain ⟨L, Γ, h, hk⟩ := h
  obtain ⟨j₀, ha⟩ := h.at
  have := h.clauses.1
  cases L <;> first | exact ⟨Γ, j₀, ha⟩ | (cases hk; done) | (have := this.mp hn; simp at this)
theorem BlockAt.eachMain (h : BlockAt S X D t .eachBlock ws) (hn : .else_ ∉ ws) : OpenAt S X D t .eachMain := by
  obtain ⟨L, Γ, h, hk⟩ := h
  obtain ⟨j₀, ha⟩ := h.at
  have := h.clauses.1
  cases L <;> first | exact ⟨Γ, j₀, ha⟩ | (cases hk; done) | exact absurd (this.mpr (by simp)) hn
theorem BlockAt.eachElse (h : BlockAt S X D t .eachBlock ws) (hn : .else_ ∈ ws) : OpenAt S X D t .eachElse := by
  obtain ⟨L, Γ, h, hk⟩ := h
  obtain ⟨j₀, ha⟩ := h.at
  have := h.clauses.1
  cases L <;> first | exact ⟨Γ, j₀, ha⟩ | (cases hk; done) | (have := this.mp hn; simp at this)

/-- The four states of an await block, by the clauses that it has (await.clause-duplicate). -/
theorem BlockAt.await (h : BlockAt S X D t .awaitBlock ws) : ∃ L, OpenAt S X D t L ∧
    (L = .awaitBoth ∧ .then_ ∉ ws ∧ .catch_ ∉ ws ∨ L = .awaitThen ∧ .then_ ∉ ws ∧ .catch_ ∈ ws ∨
      L = .awaitCatch ∧ .then_ ∈ ws ∧ .catch_ ∉ ws ∨ L = .awaitDone ∧ .then_ ∈ ws ∧ .catch_ ∈ ws) := by
  obtain ⟨L, Γ, h, hk⟩ := h
  obtain ⟨j₀, ha⟩ := h.at
  have h1 := h.clauses
  refine ⟨L, ⟨Γ, j₀, ha⟩, ?_⟩
  cases L <;> first | (cases hk; done) | (simp at h1; simp [h1])

end SvelteSyntax.Pkg09ControlFlow02
