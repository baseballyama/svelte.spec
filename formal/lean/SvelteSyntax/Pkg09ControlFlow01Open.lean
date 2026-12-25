/-
  Annex D.4 (SvelteSyntax), work package 09-control-flow-01: the innermost open construct at a
  position of a source text (sec-blocks-syntax-errors), defined from Match (sec-match) and the
  text alone.

  sec-blocks-syntax-errors: "The innermost open construct at a position p is the innermost element
  (of any kind) or block whose opening tag ends before p and whose content has not ended before p;
  if there is none, it is the component root". `At S X D t L Γ j₀ b j` is a derivation of that
  statement: starting at the component root, the text up to `j` is read piece by piece, and each
  piece is

  - a whole item of the content that is being read (`item`): one repetition of the production of
    the content, matched by Match, for example a node;
  - in the content of an element whose end tag may be omitted, a whole element without an end tag
    (`omitted`);
  - the opening tag of a block (`block`), of a clause of the block that is being read (`clause`),
    or of an element (`element`), after which the content of that construct is being read.

  `L : Level` says what is being read: the construct and what its production expects after the
  content, `j₀` is the start of the content, and `b` the start of the current item. `Open t κ`
  says that the innermost open construct at `t` is of the kind `κ`. The side conditions `Quiet`
  say that the pieces before `t` are not themselves the place where the source text stops being
  matchable: no path of Match inside them fails after `t`.
-/
import SvelteSyntax.Pkg09ControlFlow01Text

namespace SvelteSyntax.Pkg09ControlFlow01

open SvelteCore SvelteSyntax SvelteSyntax.Generated SvelteSyntax.Errors SvelteSyntax.Full
  SvelteSyntax.RowsFail SvelteSyntax.Pkg00Front01

/-- The kinds of the innermost open construct (sec-blocks-syntax-errors): the component root, a
    component or special element, a regular element, or a block. -/
inductive Kind where
  | root | element | regular | ifBlock | eachBlock | awaitBlock | keyBlock | snippetBlock
deriving DecidableEq, Repr

/-- Whether the innermost open construct is a block (sec-blocks-syntax-errors). -/
def Kind.isBlock : Kind → Bool
  | .root | .element | .regular => false
  | _ => true

/-- What is being read (sec-blocks-syntax-errors, sec-elements-syntax): the construct whose
    content is being read, and what its production expects after that content.

    - `root`: the component; `options`: `<svelte:options>`; `tagged`: a component or a special
      element (their production ends in `EndTag`); `plain`: a regular element whose end tag is not
      omitted before a start tag; `fam n`: a regular element of the `n`-th production whose end
      tag may be omitted (`li`, `dt`/`dd`, `p`, `rt`/`rp`, `optgroup`, `option`, `thead`/`tbody`,
      `tfoot`, `tr`, `td`/`th`);
    - `ifMain`, `ifElse`: an if block before and after its `{:else}`; `eachMain`, `eachElse`;
      `key`; `snippet`;
    - an await block that may still have a then and a catch clause (`awaitBoth`), only a then
      clause (`awaitThen`), only a catch clause (`awaitCatch`), or none (`awaitDone`). -/
inductive Level where
  | root | options | tagged | plain | fam (n : Fin 10)
  | ifMain | ifElse | eachMain | eachElse | key | snippet
  | awaitBoth | awaitThen | awaitCatch | awaitDone
deriving DecidableEq, Repr

/-- The kind of the construct that is being read (sec-blocks-syntax-errors). -/
def Level.kind : Level → Kind
  | .root => .root
  | .options | .tagged => .element
  | .plain | .fam _ => .regular
  | .ifMain | .ifElse => .ifBlock
  | .eachMain | .eachElse => .eachBlock
  | .key => .keyBlock
  | .snippet => .snippetBlock
  | .awaitBoth | .awaitThen | .awaitCatch | .awaitDone => .awaitBlock

/-- The nonterminal of the content (sec-fragments, sec-closed-by-start-tag). -/
def Level.content : Level → Nat
  | .root => NT.Component
  | .fam n => NT.RegularElementLiContent + n
  | _ => NT.Fragment

/-- One item of the content (sec-fragments, sec-closed-by-start-tag, sec-component-syntax): the
    operand of the repetition that the production of the content is. -/
def Level.iter : Level → Expr
  | .root => .choice (.ref NT.ScriptElement) (.choice (.ref NT.StyleElement)
      (.seq (.not (.ref NT.ComponentRawTextStart)) (.ref NT.Node)))
  | .fam n => .seq (.not (.ref (NT.RegularElementClosedByLi + n)))
      (.seq (.star (.ref NT.RegularElementOmittedEnd)) (.ref NT.Node))
  | _ => .ref NT.Node

/-- The optional clauses that the production of the block expects after the content
    (sec-if-block-syntax, sec-each-block-syntax, sec-await-block-syntax). -/
def Level.clauses : Level → Option Expr
  | .ifMain => some (.opt (.ref NT.IfBlockAlternate))
  | .eachMain => some (.opt (.ref NT.EachBlockElse))
  | .awaitBoth => some (.opt (.choice
      (.seq (.ref NT.AwaitBlockThen) (.opt (.ref NT.AwaitBlockCatch)))
      (.seq (.ref NT.AwaitBlockCatch) (.opt (.ref NT.AwaitBlockThen)))))
  | .awaitThen => some (.opt (.ref NT.AwaitBlockThen))
  | .awaitCatch => some (.opt (.ref NT.AwaitBlockCatch))
  | _ => none

/-- What the production of the construct expects at its end (sec-elements-syntax,
    sec-svelte-options-syntax, sec-blocks-syntax); nothing for the component root, whose content ends at
    the end of the source text. -/
def Level.close : Level → Option Expr
  | .root => none
  | .options => some (seqTo [.lit [60, 47, 115, 118, 101, 108, 116, 101, 58, 111, 112, 116, 105, 111, 110, 115] false,
      .ref NT.OptionalWhiteSpace] (.lit [62] false))
  | .tagged => some (.ref NT.EndTag)
  | .plain => some (.choice (.ref NT.EndTag) (.ref NT.RegularElementMismatchedEnd))
  | .fam n => some (.choice (.ref NT.EndTag) (.choice (.and (.ref (NT.RegularElementClosedByLi + n)))
      (.ref NT.RegularElementMismatchedEnd)))
  | .ifMain | .ifElse => some (.ref NT.IfBlockClose)
  | .eachMain | .eachElse => some (.ref NT.EachBlockClose)
  | .key => some (.ref NT.KeyBlockClose)
  | .snippet => some (.ref NT.SnippetBlockClose)
  | .awaitBoth | .awaitThen | .awaitCatch | .awaitDone => some (.ref NT.AwaitBlockClose)

/-! ## Opening tags -/

/-- `{`, optional white space and the literal `cs`: the beginning of a block tag
    (sec-blocks-syntax), then `es` and `e`. -/
def tagExpr (cs : List Nat) (es : List Expr) (e : Expr) : Expr :=
  seqTo ([.lit [123] false, .ref NT.OptionalWhiteSpace, .lit cs false] ++ es) e

/-- `#if` -/
def kIf : List Nat := [35, 105, 102]
/-- `#each` -/
def kEach : List Nat := [35, 101, 97, 99, 104]
/-- `#await` -/
def kAwait : List Nat := [35, 97, 119, 97, 105, 116]
/-- `#key` -/
def kKey : List Nat := [35, 107, 101, 121]
/-- `#snippet` -/
def kSnippet : List Nat := [35, 115, 110, 105, 112, 112, 101, 116]
/-- `:else` -/
def kElse : List Nat := [58, 101, 108, 115, 101]
/-- `:then` -/
def kThen : List Nat := [58, 116, 104, 101, 110]
/-- `:catch` -/
def kCatch : List Nat := [58, 99, 97, 116, 99, 104]

/-- White space, an expression, and optional white space: the expression of an opening tag
    (sec-if-block-syntax, sec-key-block-syntax, sec-await-block-syntax). -/
def exprPart (x : External) : List Expr :=
  [.ref NT.RequiredWhiteSpace, .ext x, .ref NT.OptionalWhiteSpace]

/-- The opening tag of a block from `{` to `}` (sec-if-block-syntax, sec-each-block-syntax,
    sec-key-block-syntax, sec-await-block-syntax, sec-snippet-block), with what is read after it:
    the opening tag of an await block with an inline `then` (`catch`) begins the then (catch)
    clause. -/
inductive BlockTag : Expr → Level → Prop
  | ifTag : BlockTag (tagExpr kIf (exprPart .expression) (.lit [125] false)) .ifMain
  | each : BlockTag (tagExpr kEach (exprPart .eachBlockExpression ++ [.opt (.ref NT.EachBlockContext),
      .opt (.ref NT.EachBlockIndex), .opt (.ref NT.EachBlockKey), .ref NT.OptionalWhiteSpace])
      (.lit [125] false)) .eachMain
  | key : BlockTag (tagExpr kKey (exprPart .expression) (.lit [125] false)) .key
  | snippet : BlockTag (tagExpr kSnippet [.ref NT.RequiredWhiteSpace, .ref NT.Identifier,
      .ref NT.OptionalWhiteSpace, .ext .snippetParameters, .ref NT.OptionalWhiteSpace]
      (.lit [125] false)) .snippet
  | await : BlockTag (tagExpr kAwait (exprPart .expression) (.lit [125] false)) .awaitBoth
  | awaitThen : BlockTag (tagExpr kAwait (exprPart .expression ++ [.lit [116, 104, 101, 110] false,
      .ref NT.AwaitBlockInlineValue]) (.lit [125] false)) .awaitCatch
  | awaitCatch : BlockTag (tagExpr kAwait (exprPart .expression ++ [.lit [99, 97, 116, 99, 104] false,
      .ref NT.AwaitBlockInlineValue]) (.lit [125] false)) .awaitThen

/-- The continuation tags that a block allows, from `{` to `}` (sec-if-block-syntax,
    sec-each-block-syntax, sec-await-block-syntax): the tag, the state of the block before it and
    after it. -/
inductive ClauseTag : Expr → Level → Level → Prop
  | elseIf : ClauseTag (tagExpr kElse ([.ref NT.RequiredWhiteSpace, .lit [105, 102] false] ++
      exprPart .expression) (.lit [125] false)) .ifMain .ifMain
  | ifElse : ClauseTag (tagExpr kElse [.ref NT.OptionalWhiteSpace] (.lit [125] false)) .ifMain .ifElse
  | eachElse : ClauseTag (tagExpr kElse [.ref NT.OptionalWhiteSpace] (.lit [125] false)) .eachMain .eachElse
  | thenFirst : ClauseTag (tagExpr kThen [] (.ref NT.AwaitBlockClauseValue)) .awaitBoth .awaitCatch
  | thenSecond : ClauseTag (tagExpr kThen [] (.ref NT.AwaitBlockClauseValue)) .awaitThen .awaitDone
  | catchFirst : ClauseTag (tagExpr kCatch [] (.ref NT.AwaitBlockClauseValue)) .awaitBoth .awaitThen
  | catchSecond : ClauseTag (tagExpr kCatch [] (.ref NT.AwaitBlockClauseValue)) .awaitCatch .awaitDone

/-- The names of the `n`-th production of a regular element whose end tag may be omitted
    (sec-elements-syntax). -/
def famName : Fin 10 → Expr
  | 0 => .lit [108, 105] false
  | 1 => .choice (.lit [100, 116] false) (.lit [100, 100] false)
  | 2 => .lit [112] false
  | 3 => .choice (.lit [114, 116] false) (.lit [114, 112] false)
  | 4 => .lit [111, 112, 116, 103, 114, 111, 117, 112] false
  | 5 => .lit [111, 112, 116, 105, 111, 110] false
  | 6 => .choice (.lit [116, 104, 101, 97, 100] false) (.lit [116, 98, 111, 100, 121] false)
  | 7 => .lit [116, 102, 111, 111, 116] false
  | 8 => .lit [116, 114] false
  | 9 => .choice (.lit [116, 100] false) (.lit [116, 104] false)

section
variable (S : Array Nat) (X : Ext) (D : DeclOracle) (t : Nat)

/-- No path of Match in the match of `e` at `i` fails after `t`, nor at the end of the source text
    except where a text node ends there, and the declaration oracle rejects no declaration in it
    (sec-grammar-notation-syntax-errors): the source text does not stop being matchable inside
    this piece. -/
def Quiet (e : Expr) (i : Nat) (Γ : Env) : Prop :=
  ∀ fs p ex, Fails S X e i Γ [] fs p ex →
    p ≤ t ∧ (p < S.size ∨ ∃ b, b < p ∧ fs = [(NT.Text, b), (NT.Node, b)]) ∧ DeclOk S X D ex

/-- Every path of Match in the match of `e` at `i` that ends in a failing terminal fails before `j`
    (sec-grammar-notation-syntax-errors): the block tag that ends at `j` is read whole. -/
def Before (e : Expr) (i : Nat) (Γ : Env) (j : Nat) : Prop :=
  ∀ fs p ex, Fails S X e i Γ [] fs p ex → p < j ∧ DeclOk S X D ex

/-- The names of the regular elements that have a production of their own, each with the end of
    the name (sec-elements-syntax): void elements, `script` and `style`, `textarea`, and the
    elements whose end tag may be omitted. It is what `RegularElementExcludedName` tries after the
    names of special elements and components. -/
def ownNames : Expr :=
  .choice (.ref NT.RegularElementVoidName) (.choice (.ref NT.RegularElementRawTextName)
    (.seq (choiceTo [.lit [116, 101, 120, 116, 97, 114, 101, 97] false, .lit [108, 105] false,
      .lit [100, 116] false, .lit [100, 100] false, .lit [112] false, .lit [114, 116] false,
      .lit [114, 112] false, .lit [111, 112, 116, 103, 114, 111, 117, 112] false,
      .lit [111, 112, 116, 105, 111, 110] false, .lit [116, 104, 101, 97, 100] false,
      .lit [116, 98, 111, 100, 121] false, .lit [116, 102, 111, 111, 116] false,
      .lit [116, 114] false, .lit [116, 100] false] (.lit [116, 104] false)) (.ref NT.ElementNameEnd)))

/-- The kind of an element from the text of its name at `j + 1` (sec-elements-syntax,
    sec-special-elements-syntax-grammar, sec-component-elements-syntax): a special element
    (`<svelte:` and not the name `svelte:options`), a component, a regular element whose end tag
    may be omitted, or another regular element with a fragment as its content. The names of the
    kinds do not overlap. -/
inductive ElementKind (j : Nat) (Γ : Env) : Level → Prop
  | special : litAt S false [115, 118, 101, 108, 116, 101, 58] (j + 1) = true →
      Match grammar S X (.seq (.lit [111, 112, 116, 105, 111, 110, 115] false) (.ref NT.ElementNameEnd))
        (j + 8) Γ none → ElementKind j Γ .tagged
  | component {k : Nat} : litAt S false [115, 118, 101, 108, 116, 101, 58] (j + 1) = false →
      Match grammar S X (.ref NT.RegularElementComponentName) (j + 1) Γ (some (k, Γ)) →
      Match grammar S X ownNames (j + 1) Γ none → ElementKind j Γ .tagged
  | fam {n : Fin 10} {k : Nat} : Match grammar S X (.ref NT.RegularElementComponentName) (j + 1) Γ none →
      Match grammar S X (.seq (famName n) (.ref NT.ElementNameEnd)) (j + 1) Γ (some (k, Γ)) →
      ElementKind j Γ (.fam n)
  | plain : Match grammar S X (.ref NT.RegularElementExcludedName) (j + 1) Γ none →
      ElementKind j Γ .plain

/-- An item of the content of the level can begin at `b` (sec-closed-by-start-tag,
    sec-component-syntax): the content of an element whose end tag may be omitted ends before a
    start tag that closes the element, and at the root `<script` and `<style` begin a `script` or
    `style` element. -/
def Enter : Level → Env → Nat → Prop
  | .root, Γ, b => Match grammar S X (.ref NT.ComponentRawTextStart) b Γ none
  | .fam n, Γ, b => Match grammar S X (.ref (NT.RegularElementClosedByLi + n)) b Γ none
  | _, _, _ => True

/-- The text up to `j` read piece by piece (sec-blocks-syntax-errors): the construct of the level
    `L` is open, its content began at `j₀`, the current item of the content begins at `b`, and
    `j` is the position in it after the elements with an omitted end tag. -/
inductive At : Level → Env → Nat → Nat → Nat → Prop
  | root : At .root [] 0 0 0
  | item {L Γ j₀ b b'} : At L Γ j₀ b b → Match grammar S X L.iter b Γ (some (b', Γ)) →
      Quiet S X D t L.iter b Γ → At L Γ j₀ b' b'
  | omitted {n Γ j₀ b j j'} : At (.fam n) Γ j₀ b j → Enter S X (.fam n) Γ b →
      Match grammar S X (.ref NT.RegularElementOmittedEnd) j Γ (some (j', Γ)) →
      Quiet S X D t (.ref NT.RegularElementOmittedEnd) j Γ → At (.fam n) Γ j₀ b j'
  | block {L Γ j₀ b j j' e L'} : At L Γ j₀ b j → Enter S X L Γ b → BlockTag e L' →
      Match grammar S X e j Γ (some (j', Γ)) → Before S X D e j Γ j' → At L' Γ j' j' j'
  | clause {L Γ j₀ b j' e L'} : At L Γ j₀ b b → ClauseTag e L L' →
      Match grammar S X e b Γ (some (j', Γ)) → Before S X D e b Γ j' → At L' Γ j' j' j'
  | element {L Γ j₀ b j n a L'} : At L Γ j₀ b j → Enter S X L Γ b → S[j]? = some 60 →
      litAt S false [60, 33, 45, 45] j = false →
      ElementKind S X j Γ L' → Match grammar S X (.ref NT.ElementName) (j + 1) Γ (some (n, Γ)) →
      Match grammar S X (.ref NT.StartTag) n ((0, slice S (j + 1) n) :: Γ)
        (some (a, (0, slice S (j + 1) n) :: Γ)) →
      Quiet S X D t (.ref NT.StartTag) n ((0, slice S (j + 1) n) :: Γ) → S[a]? = some 62 →
      At L' ((0, slice S (j + 1) n) :: Γ) (a + 1) (a + 1) (a + 1)
  | options {L Γ j₀ b j a} : At L Γ j₀ b j → Enter S X L Γ b →
      Match grammar S X (.seq (.lit [60, 115, 118, 101, 108, 116, 101, 58, 111, 112, 116, 105, 111, 110, 115]
        false) (.not (.ref NT.ComponentTagNameChar))) j Γ (some (j + 15, Γ)) →
      Match grammar S X (.ref NT.RegularElementComponentName) (j + 1) Γ none →
      Match grammar S X (.ref NT.StartTag) (j + 15) Γ (some (a, Γ)) →
      Quiet S X D t (.ref NT.StartTag) (j + 15) Γ → S[a]? = some 62 →
      At .options Γ (a + 1) (a + 1) (a + 1)

/-- **The innermost open construct at `t`** (sec-blocks-syntax-errors): it is of the kind `κ`, and
    `t` is a position at which the next item of its content, or what follows the content, is
    read. -/
def Open (κ : Kind) : Prop := ∃ L Γ j₀, At S X D t L Γ j₀ t t ∧ L.kind = κ

end

end SvelteSyntax.Pkg09ControlFlow01
