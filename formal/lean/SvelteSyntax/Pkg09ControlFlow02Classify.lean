/-
  Annex D.4 (SvelteSyntax), work package 09-control-flow-02: the codes of the syntax errors at the
  continuation tags of if, each and await blocks (sec-if-block-syntax-errors,
  sec-each-block-syntax-errors, sec-await-block-syntax-errors), read from the frames of a failure.

  `Pkg09ControlFlow01.classifyBlk` leaves the continuation tags that an if, each or await block does
  not read to `Int.classifyInt`, which finds the tag by scanning the source text backwards, and
  which takes the first failure in the order in which Match tries the alternatives: after an else
  clause the closing tag of the block fails at the same position, outside the frame of the clause,
  and only the order tells that the tag is after it. The rule of this file, `contCode`, reads one
  failure and does not depend on that order. Where a block still allows a clause, Match tries the
  nonterminal of the clause at the tag, reads `{`, white space and `:`, and fails after `:`; where
  the block allows no clause, the farthest failure is that of `!ExpressionTagReservedStart` at `:`,
  directly in the content of the block. The codes are those of `Full.ifContinuationCode`,
  `Full.eachContinuationCode` and `Int.awaitContinuationCode`.

  Where a rule of package 01 applies to a failure, the classifier is `classifyBlk`
  (`classifyCont_eq_blk`), so the codes inside the tags are the same. The theorems about source texts are in
  `Pkg09ControlFlow02Theorems.lean`.
-/
import SvelteSyntax.Pkg09ControlFlow01Classify

namespace SvelteSyntax.Pkg09ControlFlow02

open SvelteCore SvelteSyntax SvelteSyntax.Generated SvelteSyntax.Errors SvelteSyntax.Full
  SvelteSyntax.Int SvelteSyntax.Pkg09ControlFlow01

/-- The code of a continuation tag with its `:` at `u`, from a failure inside the nonterminal `k` of
    a clause that the open block allows (if.continuation-precedence, each.continuation-precedence,
    await.continuation-precedence). An if or each block that allows a clause has no else clause yet.
    When `{:then` (`{:catch`) is tried and the word after `:` is not `then` (`catch`), the code is
    that of an await block that has both clauses: `catch` (`then`) cannot be read there, or Match
    would have read past it. -/
def clauseCode (S : Array Nat) (u k : Nat) : Option String :=
  if k == NT.IfBlockElseIf || k == NT.IfBlockElse then ifContinuationCode S u false
  else if k == NT.EachBlockElse then eachContinuationCode S u false
  else if k == NT.AwaitBlockThen then
    if hasAt S (u + 1) "then" then none else awaitContinuationCode S u true true
  else if k == NT.AwaitBlockCatch then
    if hasAt S (u + 1) "catch" then none else awaitContinuationCode S u true true
  else none

/-- The code of a continuation tag with its `:` at `u` directly in the content of a block that allows
    no clause any more (if.else-duplicate, each.else-duplicate, await.clause-duplicate). -/
def closedCode (S : Array Nat) (u k : Nat) : Option String :=
  if k == NT.IfBlock then ifContinuationCode S u true
  else if k == NT.EachBlock then eachContinuationCode S u true
  else if k == NT.AwaitBlock then awaitContinuationCode S u true true
  else none

/-- The code of a failure at the continuation tag of an if, each or await block
    (sec-if-block-syntax-errors, sec-each-block-syntax-errors, sec-await-block-syntax-errors). -/
def contCode (S : Array Nat) (p : Nat) (x : Failure) : Option String :=
  if x.expected == .notMatched then
    if (x.stack.head?.map (·.1)) == some NT.ExpressionTag && cpAt S p == 58 then
      match innermost x.stack with
      | some (k, _) => closedCode S p k
      | none => none
    else none
  else
    match readTag x.stack with
    | some (k, t) =>
      if cpAt S (markerOf S t) == 58 && markerOf S t < p then clauseCode S (markerOf S t) k else none
    | none => none

/-- The code of a syntax error from the farthest failure (sec-grammar-notation-syntax-errors): the
    codes of `@LexicalDeclaration` and the rules of package 01 (`blockCode`, `tagWeak`), then
    `contCode`, and otherwise `classifyBlk`. -/
def classifyCont (S : Array Nat) (X : Ext) (ts : Bool) (D : DeclOracle) (fl : FarthestL) : String :=
  match declCodeInt S X D fl.decls with
  | some c => c
  | none =>
    match fl.fails.findSome? (fun x => blockCode S X ts fl.pos x.fail) with
    | some c => c
    | none =>
      match fl.fails.findSome? (fun x => tagWeak S fl.pos x.fail) with
      | some c => c
      | none =>
        match fl.fails.findSome? (fun x => contCode S fl.pos x.fail) with
        | some c => c
        | none => classifyBlk S X ts D fl

/-- The syntax error of a source text with the fuel `n` (sec-grammar-notation-syntax-errors), as
    `syntaxErrorBlkWith` with `classifyCont`. -/
def syntaxErrorContWith (n : Nat) (S : Array Nat) (X : Ext) (XTs : Option Ext) (D : DeclOracle) :
    Option SyntaxError :=
  let (r, fl) := runL S X n
  if acceptedL S.size r then none
  else
    let code := tsRetry S X XTs n (classifyCont S X XTs.isNone D fl)
    some { code, pos := fl.pos, expected := fl.fails.map (·.fail.expected.describe),
           stack := (fl.fails.head?.map (·.fail.stack.map (ntName ·.1))).getD [] }

/-- The syntax error of a source text with the fuel `Generated.fuel |S|`
    (sec-grammar-notation-syntax-errors). The command `ast-continuations` runs it. -/
def syntaxErrorCont (S : Array Nat) (X : Ext) (XTs : Option Ext) (D : DeclOracle) :
    Option SyntaxError :=
  syntaxErrorContWith (fuel S.size) S X XTs D

/-- **The rules of package 01 are kept** (sec-blocks-syntax-errors): where the declaration oracle or
    a rule of `classifyBlk` other than `Int.classifyInt` applies to a farthest failure, or where
    `contCode` applies to none, the classifier is `classifyBlk`. -/
theorem classifyCont_eq_blk (S : Array Nat) (X : Ext) (ts : Bool) (D : DeclOracle) (fl : FarthestL)
    (h : (declCodeInt S X D fl.decls).isSome = true ∨
      (∃ x ∈ fl.fails, (blockCode S X ts fl.pos x.fail).isSome = true ∨ (tagWeak S fl.pos x.fail).isSome = true) ∨
      ∀ x ∈ fl.fails, contCode S fl.pos x.fail = none) :
    classifyCont S X ts D fl = classifyBlk S X ts D fl := by
  unfold classifyCont
  cases hd : declCodeInt S X D fl.decls with
  | some c => unfold classifyBlk; rw [hd]
  | none =>
    simp only
    cases hb : fl.fails.findSome? (fun x => blockCode S X ts fl.pos x.fail) with
    | some c => unfold classifyBlk; rw [hd]; simp only [hb]
    | none =>
      simp only
      cases hw : fl.fails.findSome? (fun x => tagWeak S fl.pos x.fail) with
      | some c => unfold classifyBlk; rw [hd]; simp only [hb, hw]
      | none =>
        simp only
        rw [List.findSome?_eq_none_iff] at hb hw
        rcases h with h | ⟨x, hx, h⟩ | h
        · rw [hd] at h; cases h
        · rw [hb x hx, hw x hx] at h; rcases h with h | h <;> cases h
        · rw [List.findSome?_eq_none_iff.mpr h]

/-- **A code exactly for the rejected source texts** (sec-grammar-notation-syntax-errors,
    notation.grammar.whole-input), as `Pkg09ControlFlow01.syntaxErrorBlk_none_iff`. -/
theorem syntaxErrorCont_none_iff (S : Array Nat) (X : Ext) (XTs : Option Ext) (D : DeclOracle)
    (hX : ExtSound External.mayBeEmpty S X) :
    syntaxErrorCont S X XTs D = none ↔ ∃ Γ, Match grammar S X (.ref goal) 0 [] (some (S.size, Γ)) := by
  rw [← syntaxErrorBlk_none_iff S X XTs D hX]
  unfold syntaxErrorCont syntaxErrorContWith syntaxErrorBlk syntaxErrorBlkWith
  rcases runL S X (fuel S.size) with ⟨r, fl⟩
  simp only
  split <;> simp

end SvelteSyntax.Pkg09ControlFlow02
