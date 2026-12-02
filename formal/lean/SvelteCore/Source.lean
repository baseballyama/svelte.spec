/-
  Annex D.3 (SvelteCore): source text and positions.
  See spec/93-annex-d-formal/03-core.md.
-/
import Lean.Data.Json

namespace SvelteCore

/-- A half-open range `[start, stop)` of the source text [[Source]] of a component or module,
    the text after step 1 of PreprocessComponentSource (a leading U+FEFF removed), in code point
    offsets, which is the unit of positions of the grammar and of the external nonterminals
    (sec-preprocesscomponentsource, sec-external-nonterminals-conventions,
    sec-grammar-notation-semantics). Every node of the abstract syntax records the span of its
    match, so that early errors that depend on the exact source text (for example white space
    between `{` and `#`, sec-blocks-syntax) can be stated on the abstract syntax together with
    the source text. -/
structure Span where
  start : Nat
  stop : Nat
deriving Repr, BEq, DecidableEq, Inhabited, Lean.ToJson, Lean.FromJson

namespace Span

/-- Whether the span `inner` lies within `outer` (used for "the innermost scope that contains a
    reference", sec-identifier-resolution, and for source order, sec-tree-construction). -/
def contains (outer inner : Span) : Bool :=
  outer.start ≤ inner.start && inner.stop ≤ outer.stop

/-- Whether `a` ends at or before the start of `b` ("precedes in source order",
    sec-scriptignorecomment step 1). -/
def precedes (a b : Span) : Bool :=
  a.stop ≤ b.start

/-- The text of the span in the source text `s` (positions in code points,
    sec-external-nonterminals-conventions). -/
def text (s : String) (sp : Span) : String :=
  String.ofList ((s.toList.drop sp.start).take (sp.stop - sp.start))

end Span

/-- An `Identifier` match (sec-identifier-syntax): its name and its span. Used for names in the
    template that the grammar reads with `Identifier`: the index of an each block
    (sec-each-block-syntax), the name of a snippet block (sec-snippet-block-syntax), the
    identifier of an attribute shorthand (sec-attributes-syntax), and the names that the JS
    oracle reports (sec-scopes). -/
structure Ident where
  name : String
  span : Span
deriving Repr, BEq, DecidableEq, Inhabited, Lean.ToJson, Lean.FromJson

end SvelteCore
