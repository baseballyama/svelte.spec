/-
  Annex D.3 (SvelteCore): a syntax oracle given as data.

  The command-line front end (`Main.lean`) cannot parse JavaScript. It receives the answers of
  the syntax oracle as a table, computed outside the model by an ECMAScript parser (for example
  the implementation of the external nonterminals in `grammar/externals.js`), and turns the
  table into a `JsSyntax`. See spec/93-annex-d-formal/03-core.md.
-/
import SvelteCore.Oracle

namespace SvelteCore

/-- One answer of `JsSyntax.external` (sec-external-nonterminals-conventions): the external
    nonterminal, the start position, and the end position of the match, or `none` if it fails.
    The table is for one source text and one value of [TS]. -/
structure ExternalEntry where
  external : External
  start : Nat
  stop : Option Nat
deriving Repr, BEq, DecidableEq, Inhabited, Lean.ToJson, Lean.FromJson

/-- The answers of `JsSyntax` for one fragment, identified by its kind and span. -/
structure FragmentEntry where
  kind : JsKind
  span : Span
  shape : ExprShape
  declarations : List JsBinding
  references : List JsReference
  topLevelAwait : Bool
  topLevel : List TopLevelItem
deriving Repr, BEq, Inhabited, Lean.ToJson, Lean.FromJson

/-- A syntax oracle as data: the answers for the external nonterminals at the positions where
    they are tried, and the facts of the fragments of one source text. -/
structure SyntaxTable where
  externals : List ExternalEntry
  fragments : List FragmentEntry
deriving Repr, BEq, Inhabited, Lean.ToJson, Lean.FromJson

namespace SyntaxTable

/-- The entry of the fragment `f`, if the table has one. -/
def fragment? (t : SyntaxTable) (f : Js) : Option FragmentEntry :=
  t.fragments.find? (fun e => e.kind == f.kind && e.span == f.span)

/-- The syntax oracle that a table defines (sec-external-nonterminals): an external nonterminal
    that the table does not list at a position fails there, and a fragment that the table does
    not list has shape `.other` and no declarations, references, `await` or statements. -/
def toJsSyntax (t : SyntaxTable) : JsSyntax where
  external x _ _ i :=
    match t.externals.find? (fun e => e.external == x && e.start == i) with
    | some e => e.stop
    | none => none
  shape f := (t.fragment? f).elim .other (·.shape)
  declarations f := (t.fragment? f).elim [] (·.declarations)
  references f := (t.fragment? f).elim [] (·.references)
  topLevelAwait f := (t.fragment? f).elim false (·.topLevelAwait)
  topLevel f := (t.fragment? f).elim [] (·.topLevel)

end SyntaxTable

end SvelteCore
