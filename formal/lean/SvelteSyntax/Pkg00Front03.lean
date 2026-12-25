/-
  Annex D.4 (SvelteSyntax), work package 00-front-03: source texts that differ only in white
  space matched by `_` or `__` (notation.ws.in-tags, notation.ws.optional,
  notation.ws.line-terminators-in-tags, notation.tests.whitespace-insignificant).

  The parse tree of sec-grammar-notation-goal hides `_` and `__`. This file adds them again: with
  the grammar `visible`, which has the same productions, the forest of a match has a node for
  each match of `_` and `__`. The **skeleton** of a match is that forest without positions: the
  code points that literals, classes and `.` consumed, the texts of the external nonterminals,
  one mark for each match of `_` or `__` whatever it matched, and the nonterminals. Two source
  texts with the same skeleton differ only in the amount or kind of the white space that `_` and
  `__` match (`SameUpToWs`).
-/
import SvelteSyntax.Pkg00Front01
import SvelteSyntax.BuildFacts

namespace SvelteSyntax.Pkg00Front03

open SvelteSyntax SvelteCore Generated Pkg00Front01

/-- The grammar of the specification with no hidden nonterminal: the same productions, so the same
    Match (`match_iff_visible`), but `_` and `__` (sec-white-space-syntax) are nodes of the parse
    tree (sec-grammar-notation-goal). -/
def visible : Grammar := { grammar with names := #[] }

/-- Every nonterminal of `visible` is a node of the parse tree (sec-grammar-notation-goal). -/
theorem visible_hidden (n : Nat) : visible.hidden n = false := by
  simp [visible, Grammar.hidden]

mutual
/-- The parse tree of sec-grammar-notation-goal from the tree of `visible`: a hidden nonterminal
    is replaced by its children (sec-grammar-notation-productions). -/
def hideT : PNode → Forest
  | .node n i j cs => if grammar.hidden n then hideL cs else [.node n i j (hideL cs)]
  | .ext x i j => [.ext x i j]
/-- `hideT` on a forest (sec-grammar-notation-goal). -/
def hideL : Forest → Forest
  | [] => []
  | t :: ts => hideT t ++ hideL ts
end

/-- Hiding goes through a sequence of trees (sec-grammar-notation-goal). -/
theorem hideL_append (a b : Forest) : hideL (a ++ b) = hideL a ++ hideL b := by
  induction a with
  | nil => simp [hideL]
  | cons t ts ih => simp [hideL, ih]

/-- **The tree with `_` and `__` is the parse tree with more nodes** (sec-grammar-notation-goal):
    a match with `visible` is a match of the grammar of the specification, whose parse tree is the
    tree without the hidden nonterminals. -/
theorem hide_match {S : Array Nat} {X : Ext} {e : Expr} {i : Nat} {Γ : Env}
    {r : Option (Nat × Env × Forest)} (h : MatchT visible S X e i Γ r) :
    MatchT grammar S X e i Γ (r.map fun p => (p.1, p.2.1, hideL p.2.2)) := by
  have simple : ∀ (o : Option Nat) (Γ : Env),
      (o.map (·, Γ, ([] : Forest))).map (fun p => (p.1, p.2.1, hideL p.2.2)) =
        o.map (·, Γ, ([] : Forest)) := by
    intro o Γ; cases o <;> simp [hideL]
  induction h with
  | lit => rw [simple]; exact .lit
  | cls => rw [simple]; exact .cls
  | any => rw [simple]; exact .any
  | backref => rw [simple]; exact .backref
  | @ext x i Γ =>
    have : ((X x i).map fun j => (j, Γ, [PNode.ext x i j])).map
        (fun p => (p.1, p.2.1, hideL p.2.2)) = (X x i).map fun j => (j, Γ, [PNode.ext x i j]) := by
      cases X x i <;> simp [hideL, hideT]
    rw [this]; exact .ext
  | @ref n b i Γ r hb _ ih =>
    have := MatchT.ref (g := grammar) (n := n) (show grammar.rules[n]? = some b from hb) ih
    cases r with
    | none => simpa using this
    | some p =>
      simp only [Option.map_some, Grammar.node, visible_hidden] at this ⊢
      by_cases hh : grammar.hidden n = true
      · simpa [hideL, hideT, hh] using this
      · simpa [hideL, hideT, hh] using this
  | @capture x e i Γ r _ ih =>
    have := MatchT.capture (x := x) ih
    cases r with
    | none => simpa using this
    | some p => simpa using this
  | seqFail _ ih => exact .seqFail ih
  | @seqOk e₁ e₂ i Γ j Γ₁ ts r _ _ ih₁ ih₂ =>
    have := MatchT.seqOk ih₁ ih₂
    cases r with
    | none => simpa using this
    | some p => simpa [hideL_append] using this
  | choiceOk _ ih => exact .choiceOk ih
  | choiceNext _ _ ih₁ ih₂ => exact .choiceNext ih₁ ih₂
  | optOk _ ih => exact .optOk ih
  | optNone _ ih => simpa [hideL] using MatchT.optNone ih
  | starDone _ ih => simpa [hideL] using MatchT.starDone ih
  | @starStep e i Γ j Γ₁ ts r _ _ ih₁ ih₂ =>
    have := MatchT.starStep ih₁ ih₂
    cases r with
    | none => simpa using this
    | some p => simpa [hideL_append] using this
  | plus _ ih => exact .plus ih
  | @and e i Γ r _ ih =>
    have := MatchT.and ih
    cases r with
    | none => simpa using this
    | some p => simpa [hideL] using this
  | @not e i Γ r _ ih =>
    have := MatchT.not ih
    cases r with
    | none => simpa [hideL] using this
    | some p => simpa using this

/-- Match depends on the productions only (sec-match), so it is the same with `visible`. -/
theorem match_visible {S : Array Nat} {X : Ext} {e : Expr} {i : Nat} {Γ : Env}
    {r : Option (Nat × Env)} (h : Match grammar S X e i Γ r) : Match visible S X e i Γ r := by
  induction h with
  | lit => exact .lit
  | cls => exact .cls
  | any => exact .any
  | ext => exact .ext
  | backref => exact .backref
  | ref hb _ ih => exact .ref (g := visible) hb ih
  | capture _ ih => exact .capture ih
  | seqFail _ ih => exact .seqFail ih
  | seqOk _ _ ih₁ ih₂ => exact .seqOk ih₁ ih₂
  | choiceOk _ ih => exact .choiceOk ih
  | choiceNext _ _ ih₁ ih₂ => exact .choiceNext ih₁ ih₂
  | optOk _ ih => exact .optOk ih
  | optNone _ ih => exact .optNone ih
  | starDone _ ih => exact .starDone ih
  | starStep _ _ ih₁ ih₂ => exact .starStep ih₁ ih₂
  | plus _ ih => exact .plus ih
  | and _ ih => exact .and ih
  | not _ ih => exact .not ih

/-- An item of the skeleton of a match (sec-grammar-notation-goal, sec-white-space): a code point
    consumed by a literal, a class, `.` or a back-reference; a match of `_` or `__`, without the
    white space it matched; the text that an external nonterminal matched; or a nonterminal with
    the items of its definition. -/
inductive Item where
  | char (c : Nat)
  | ws
  | ext (x : External) (text : List Nat)
  | node (n : Nat) (items : List Item)
deriving Repr, Inhabited

mutual
/-- The item of a tree (sec-grammar-notation-goal). -/
def itemT (S : Array Nat) : PNode → Item
  | .node n a b cs => if n = NT.OptionalWhiteSpace ∨ n = NT.RequiredWhiteSpace then .ws
      else .node n (items S a b cs)
  | .ext x a b => .ext x (slice S a b)
/-- The items of the match of `S[i, j)` with the forest `ts` (sec-grammar-notation-goal): the trees
    of `ts`, and between them the code points that no tree covers. -/
def items (S : Array Nat) (i j : Nat) : Forest → List Item
  | [] => (slice S i j).map .char
  | t :: ts => (slice S i t.start).map .char ++ itemT S t :: items S t.stop j ts
end

/-- `its` is the **skeleton** of the source text `S` with the answers `X` of the external
    nonterminals: `S` is matched by the grammar as a whole (sec-grammar-notation-goal), and `its`
    are the items of its parse tree. -/
def Skeleton (S : Array Nat) (X : Ext) (its : List Item) : Prop :=
  ∃ Γ ts, MatchT visible S X (.ref goal) 0 [] (some (S.size, Γ, ts)) ∧ items S 0 S.size ts = its

/-- **Two components that differ only in the amount or kind of white space matched by `_` or `__`**
    (notation.tests.whitespace-insignificant): both are matched by the grammar, with the same
    skeleton. -/
def SameUpToWs (S₁ : Array Nat) (X₁ : Ext) (S₂ : Array Nat) (X₂ : Ext) : Prop :=
  ∃ its, Skeleton S₁ X₁ its ∧ Skeleton S₂ X₂ its

/-- The skeleton as the commands compute it, with the interpreter of Match and the fuel of
    `ast` (sec-grammar-notation-goal). -/
def skeletonOf (S : Array Nat) (X : Ext) : Option (List Item) :=
  match interp visible S X (fuel S.size) (.ref goal) 0 [] with
  | some (some (j, _, ts)) => if j = S.size then some (items S 0 S.size ts) else none
  | _ => none

/-- **`skeletonOf` computes the skeleton** (sec-grammar-notation-goal). -/
theorem skeletonOf_sound {S : Array Nat} {X : Ext} {its : List Item}
    (h : skeletonOf S X = some its) : Skeleton S X its := by
  unfold skeletonOf at h
  split at h
  · rename_i j Γ ts hr
    split at h
    · rename_i hj
      cases h
      subst hj
      exact ⟨Γ, ts, interp_sound hr, rfl⟩
    · cases h
  · cases h

mutual
/-- The ranges that `_` and `__` matched in a tree, in source order (sec-white-space-syntax). -/
def runsT : PNode → List (Nat × Nat)
  | .node n a b cs => if n = NT.OptionalWhiteSpace ∨ n = NT.RequiredWhiteSpace then [(a, b)]
      else runsL cs
  | .ext _ _ _ => []
/-- The ranges that `_` and `__` matched in a forest, in source order (sec-white-space-syntax). -/
def runsL : Forest → List (Nat × Nat)
  | [] => []
  | t :: ts => runsT t ++ runsL ts
end

/-- The ranges of a sequence of trees (sec-grammar-notation-goal). -/
theorem runsL_append (a b : Forest) : runsL (a ++ b) = runsL a ++ runsL b := by
  induction a with
  | nil => simp [runsL]
  | cons t ts ih => simp [runsL, ih]

end SvelteSyntax.Pkg00Front03
