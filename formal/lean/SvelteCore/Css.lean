/-
  Annex D.3 (SvelteCore): the abstract syntax of style sheets (sec-style-sheet-abstract-syntax).
  See spec/93-annex-d-formal/03-core.md.
-/
import SvelteCore.Script

namespace SvelteCore

/-- A combinator of a relative selector (sec-style-sheet-abstract-syntax,
    sec-style-sheet-syntax-selectors): descendant (white space), `>`, `+`, `~`, `||`. -/
inductive CssCombinator where
  | descendant
  | child
  | nextSibling
  | subsequentSibling
  | column
deriving Repr, BEq, DecidableEq, Inhabited, Lean.ToJson, Lean.FromJson

/-- The matcher of an attribute selector (`CssAttributeSelectorMatcher`,
    sec-style-sheet-syntax-selectors): `=`, `~=`, `|=`, `^=`, `$=`, `*=`. -/
inductive CssAttributeMatcher where
  | equals
  | includes
  | dashMatch
  | prefixMatch
  | suffixMatch
  | substringMatch
deriving Repr, BEq, DecidableEq, Inhabited, Lean.ToJson, Lean.FromJson

mutual

/-- A simple selector (sec-style-sheet-abstract-syntax): the nesting selector `&`; a type
    selector with its name (`*` for the universal selector) and optional namespace prefix; an id
    or class selector with its name; an attribute selector with its name, optional matcher,
    optional value (the text between the quotes, or the unquoted text) and flags; a pseudo-class or
    pseudo-element selector with its name and optional arguments (a selector list); an An+B
    expression (`CssNth`, with its text, including an `of` keyword); a percentage. Names are the
    values of their identifiers (escapes replaced, sec-style-sheet-syntax-identifiers). -/
inductive CssSimpleSelector where
  | nesting (span : Span)
  | type (name : String) (ns : Option String) (span : Span)
  | id (name : String) (span : Span)
  | class_ (name : String) (span : Span)
  | attribute (name : String) (matcher : Option CssAttributeMatcher) (value : Option String)
      (flags : String) (span : Span)
  | pseudoClass (name : String) (args : Option CssSelectorList) (span : Span)
  | pseudoElement (name : String) (args : Option CssSelectorList) (span : Span)
  | nth (text : String) (span : Span)
  | percentage (text : String) (span : Span)

/-- A relative selector: a combinator (none for the first relative selector of a complex selector
    that does not begin with an explicit combinator; the last of several consecutive explicit
    combinators otherwise) and a non-empty compound selector (sec-style-sheet-abstract-syntax). -/
structure CssRelativeSelector where
  combinator : Option CssCombinator
  selectors : List CssSimpleSelector
  span : Span

/-- A complex selector: a list of relative selectors (sec-style-sheet-abstract-syntax). -/
structure CssComplexSelector where
  relatives : List CssRelativeSelector
  span : Span

/-- A selector list: a list of complex selectors (`CssSelectorList`,
    sec-style-sheet-abstract-syntax). -/
structure CssSelectorList where
  selectors : List CssComplexSelector
  span : Span

end

/-- A declaration of a block: its property (the text up to the first white space or `:`) and its
    value (`CssValue`, without comments), sec-style-sheet-syntax-rules. -/
structure CssDeclaration where
  property : String
  value : String
  span : Span
deriving Repr, BEq, DecidableEq, Inhabited, Lean.ToJson, Lean.FromJson

mutual

/-- An item of a style sheet or of a block (sec-style-sheet-abstract-syntax): a rule, an at-rule,
    or (inside a block only) a declaration. -/
inductive CssNode where
  | rule (r : CssRule)
  | atRule (a : CssAtRule)
  | declaration (d : CssDeclaration)

/-- A rule: its selector list and its block (sec-style-sheet-abstract-syntax). -/
structure CssRule where
  prelude : CssSelectorList
  block : List CssNode
  span : Span

/-- An at-rule: its name, its prelude (its `CssValue` without leading and trailing white space)
    and its optional block (sec-style-sheet-abstract-syntax). -/
structure CssAtRule where
  name : String
  prelude : String
  block : Option (List CssNode)
  span : Span

end

/-- A style sheet: its top-level rules and at-rules in source order
    (sec-style-sheet-abstract-syntax). -/
structure StyleSheet where
  children : List CssNode
  span : Span

deriving instance Repr, BEq, Inhabited, Lean.ToJson, Lean.FromJson
  for CssSimpleSelector, CssRelativeSelector, CssComplexSelector, CssSelectorList
deriving instance Repr, BEq, Inhabited, Lean.ToJson, Lean.FromJson
  for CssNode, CssRule, CssAtRule
deriving instance Repr, BEq, Inhabited, Lean.ToJson, Lean.FromJson for StyleSheet

/-- A top-level `style` element (sec-style-element): its span, its static attributes (which have
    no meaning, source.style.attributes), the span of its content (the `@StyleSheet` match,
    sec-external-style-sheet) and the style sheet. -/
structure Style where
  span : Span
  attributes : List StaticAttribute
  content : Span
  sheet : StyleSheet
deriving Repr, BEq, Inhabited, Lean.ToJson, Lean.FromJson

end SvelteCore
