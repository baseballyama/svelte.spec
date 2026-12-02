/-
  Annex D.3 (SvelteCore): the abstract syntax of the template and of components.

  The types follow the abstract syntax that the clauses of chapters 01, 02, 09-16 describe in
  prose after their grammar blocks (sec-grammar-notation-abstract-syntax). Every node records its
  span. JavaScript parts are `Js` fragments (the matches of the external nonterminals); their
  structure is given by the syntax oracle (`SvelteCore/Oracle.lean`).
  See spec/93-annex-d-formal/03-core.md.
-/
import SvelteCore.Css

namespace SvelteCore

/-! ## Text, comments, attribute values -/

/-- A text node (`Text`, sec-text-syntax): its raw value (the matched source text) and its value
    (DecodeCharacterReferences(raw, false), sec-decodecharacterreferences). For the content of a
    nested `script` or `style` element, which is a single text node without decoding
    (markup.raw-text.content, sec-raw-text-elements), both are the raw text. -/
structure Text where
  raw : String
  data : String
  span : Span
deriving Repr, BEq, DecidableEq, Inhabited, Lean.ToJson, Lean.FromJson

/-- An HTML comment (`Comment`, sec-comments-syntax): its data, the text between `<!--` and
    `-->`, not decoded (sec-character-references). -/
structure Comment where
  data : String
  span : Span
deriving Repr, BEq, DecidableEq, Inhabited, Lean.ToJson, Lean.FromJson

/-- A chunk of an attribute value (sec-attributes-syntax): a text chunk, a maximal run of text
    with its raw text and its value DecodeCharacterReferences(raw, true)
    (sec-decodecharacterreferences); or an expression chunk (`AttributeValueExpression`,
    sec-attribute-values), with its expression and the span of `{` ... `}`. -/
inductive Chunk where
  | text (raw : String) (data : String) (span : Span)
  | expression (expr : Js) (span : Span)
deriving Repr, BEq, DecidableEq, Inhabited, Lean.ToJson, Lean.FromJson

/-- How an attribute value is written: between double quotes, between single quotes, or
    unquoted (`AttributeValue`, sec-attribute-values). attr.warning.quoted and
    attr.unquoted-sequence (sec-attributes-early-errors, sec-attributes-warnings) depend on it. -/
inductive Quote where
  | double
  | single
  | unquoted
deriving Repr, BEq, DecidableEq, Inhabited, Lean.ToJson, Lean.FromJson

/-- The value of an attribute or directive (sec-attributes-syntax): `boolean` (**true**, no `=`
    and value); an **expression value**, a single unquoted `AttributeValueExpression` (with the
    span of `{` ... `}`) or an `AttributeShorthand` (`shorthand`, whose expression is the
    identifier); otherwise a list of chunks with the way the value is quoted. A quoted value with
    nothing between the quotes is a list with a single empty text chunk, and the value `/` of
    `"/" &">"` is the unquoted list with the single text chunk `/` (sec-attributes-syntax). -/
inductive AttrValue where
  | boolean
  | expression (expr : Js) (shorthand : Bool) (span : Span)
  | chunks (quote : Quote) (chunks : List Chunk)
deriving Repr, BEq, DecidableEq, Inhabited, Lean.ToJson, Lean.FromJson

namespace AttrValue

/-- The list of texts and expression tags of a value (StaticOptionValue step 2,
    sec-staticoptionvalue): a value written `{expr}` is a list of one expression chunk, and a
    boolean attribute has none. -/
def chunkList : AttrValue → List Chunk
  | boolean => []
  | expression e _ sp => [Chunk.expression e sp]
  | chunks _ cs => cs

/-- The expression of a value that is a single expression chunk and nothing else, written
    `{expr}`, `"{expr}"` or `'{expr}'` (or an attribute shorthand), and `none` for any other
    value. This is the **expression value** of an event attribute (sec-event-attributes-syntax),
    the binding expression of a `bind:` directive with a value (bind.syntax.quoted,
    sec-bind-directive-syntax), the parameters expression of a transition or animate directive
    (sec-transition-directive-syntax, sec-animate-directive-syntax), the parameter expression of
    a `use:` directive (sec-use-directive-syntax) and the condition expression of a `class:`
    directive (sec-class-directive-syntax). -/
def singleExpression? : AttrValue → Option Js
  | expression e _ _ => some e
  | chunks _ [Chunk.expression e _] => some e
  | _ => none

end AttrValue

/-! ## Start tags -/

/-- An attribute (`Attribute`, sec-attributes-syntax): its name (the `AttributeName` match, or the
    identifier of an `AttributeShorthand`) and its value. -/
structure Attribute where
  name : String
  nameSpan : Span
  value : AttrValue
  span : Span
deriving Repr, BEq, DecidableEq, Inhabited, Lean.ToJson, Lean.FromJson

/-- The kind of a directive (`Directive`, sec-bind-directive-syntax, the registry of
    sec-grammar-notation and CONTRIBUTING 5.1): `bind:` (sec-bind-directive), `on:`
    (Annex B, sec-annex-b-legacy), `class:` (sec-class-directive), `style:`
    (sec-style-directive), `use:` (sec-use-directive), `transition:`, `in:` and `out:`
    (sec-transition-directive), `animate:` (sec-animate-directive), `let:` (Annex B). -/
inductive DirectiveKind where
  | bind
  | on
  | class_
  | style
  | use
  | transition
  | in_
  | out
  | animate
  | let_
deriving Repr, BEq, DecidableEq, Inhabited, Lean.ToJson, Lean.FromJson

/-- A directive: its kind; its name (the binding name of `bind:`, sec-bind-directive-syntax; the
    class name of `class:`, sec-class-directive-syntax; the property name of `style:`,
    sec-style-directive-syntax; the name of `use:`, `transition:`, `in:`, `out:`, `animate:`,
    sec-use-directive-syntax, sec-transition-directive-syntax; the event type text of `on:` and
    the name of `let:`, Annex B), which may be empty and may contain `:` and `.`; its modifiers
    (the parts after each `|`, in source order); and its value (absent when the directive has no
    value). The name and modifiers of `bind:`, `on:` and `let:` are the directive text split at
    each `|` (sec-bind-directive-syntax). -/
structure Directive where
  kind : DirectiveKind
  name : String
  modifiers : List String
  value : Option AttrValue
  nameSpan : Span
  span : Span
deriving Repr, BEq, DecidableEq, Inhabited, Lean.ToJson, Lean.FromJson

/-- An item of a start tag (`StartTagItem`, sec-attributes-syntax), comments excluded: an
    attribute, a spread attribute `{...e}` (`SpreadAttribute`, attr.syntax.spread), a directive,
    or an attach tag `{@attach e}` (`AttachTag`, sec-attach-tag-syntax), with its expression. -/
inductive AttrItem where
  | attribute (a : Attribute)
  | spread (expr : Js) (span : Span)
  | directive (d : Directive)
  | attach (expr : Js) (span : Span)
deriving Repr, BEq, DecidableEq, Inhabited, Lean.ToJson, Lean.FromJson

/-! ## Tags -/

/-- An expression tag (`ExpressionTag`, sec-expression-tag-syntax), with its expression; also an
    expression chunk of `textarea` content (`RegularElementTextareaContent`,
    sec-raw-text-elements). -/
structure ExpressionTag where
  expr : Js
  span : Span
deriving Repr, BEq, DecidableEq, Inhabited, Lean.ToJson, Lean.FromJson

/-- An HTML tag `{@html e}` (`HtmlTag`, sec-html-tag-syntax). -/
structure HtmlTag where
  expr : Js
  span : Span
deriving Repr, BEq, DecidableEq, Inhabited, Lean.ToJson, Lean.FromJson

/-- A render tag `{@render e}` (`RenderTag`, sec-render-tag-syntax); its call, callee, arguments
    and whether it is optional are read from the shape of `expr`. -/
structure RenderTag where
  expr : Js
  span : Span
deriving Repr, BEq, DecidableEq, Inhabited, Lean.ToJson, Lean.FromJson

/-- A const tag `{@const p = e}` (`ConstTag`, sec-const-tag-syntax): its pattern (`@Pattern`) and
    its initializer (`@Expression`). -/
structure ConstTag where
  pattern : Js
  init : Js
  span : Span
deriving Repr, BEq, DecidableEq, Inhabited, Lean.ToJson, Lean.FromJson

/-- A debug tag (`DebugTag`, sec-debug-tag-syntax): its expression, absent for `{@debug}`; the
    arguments are the operands of the expression if it is a sequence expression and the
    expression itself otherwise. -/
structure DebugTag where
  expr : Option Js
  span : Span
deriving Repr, BEq, DecidableEq, Inhabited, Lean.ToJson, Lean.FromJson

/-- A declaration tag `{let ...}` or `{const ...}` (`DeclarationTag`, sec-declaration-tag-syntax):
    its declaration (`@LexicalDeclaration`, `JsKind.declaration`). -/
structure DeclarationTag where
  declaration : Js
  span : Span
deriving Repr, BEq, DecidableEq, Inhabited, Lean.ToJson, Lean.FromJson

/-! ## Elements and blocks -/

/-- The special elements (`SpecialElement`, sec-special-elements-syntax-grammar,
    sec-special-elements-legacy-syntax): `svelte:head`, `svelte:window`, `svelte:document`,
    `svelte:body`, `svelte:element`, `svelte:boundary`, `svelte:component`, `svelte:self`,
    `svelte:fragment`, and any other `svelte:` name (`SpecialElementUnknown`, rejected by
    markup.classify.special). -/
inductive SpecialKind where
  | head
  | window
  | document
  | body
  | element
  | boundary
  | component
  | self
  | fragment
  | unknown
deriving Repr, BEq, DecidableEq, Inhabited, Lean.ToJson, Lean.FromJson

/-- Which alternative of `Element` matched (sec-elements-syntax): `<svelte:options>`
    (`SvelteOptionsElement`, sec-svelte-options-syntax), a special element, a component
    (`ComponentElement`, sec-component-elements-syntax) or a regular element (`RegularElement`).
    The title and slot elements of ClassifyElement steps 3 and 4 (sec-classifyelement) are
    regular elements of the syntax; their classification depends on ancestors and belongs to the
    static semantics. -/
inductive ElementForm where
  | options
  | special (kind : SpecialKind)
  | component
  | regular
deriving Repr, BEq, DecidableEq, Inhabited, Lean.ToJson, Lean.FromJson

/-- How an element ends (sec-elements-syntax, sec-self-closing-tags, sec-void-elements,
    sec-implicitly-closed-elements): with its own end tag; with `/>`; as a void element written
    without `/>`; or without an end tag because its content was closed implicitly, by a start
    tag (`RegularElementClosedBy...`) or by an end tag that does not name it
    (`RegularElementMismatchedEnd`). -/
inductive ElementEnd where
  | endTag
  | selfClosing
  | void
  | implicit
deriving Repr, BEq, DecidableEq, Inhabited, Lean.ToJson, Lean.FromJson

mutual

/-- A node of a fragment (`Node`, sec-fragments-syntax): a text node, a comment, an expression
    tag, an element, a block (`Block`, sec-blocks-syntax) or a special tag (`SpecialTag`,
    sec-special-tags-syntax). A fragment (`Fragment`) is a `List Node`, in source order
    (sec-tree-construction). -/
inductive Node where
  | text (t : Text)
  | comment (c : Comment)
  | expressionTag (t : ExpressionTag)
  | element (e : Element)
  | ifBlock (b : IfBlock)
  | eachBlock (b : EachBlock)
  | awaitBlock (b : AwaitBlock)
  | keyBlock (b : KeyBlock)
  | snippetBlock (b : SnippetBlock)
  | htmlTag (t : HtmlTag)
  | renderTag (t : RenderTag)
  | constTag (t : ConstTag)
  | debugTag (t : DebugTag)
  | declarationTag (t : DeclarationTag)

/-- An element (sec-elements-syntax): its form, its tag name (`ElementName`, captured as `tag`),
    the items of its start tag in source order (sec-attributes-syntax), its content (the nodes of
    its `Fragment`; empty for a void or self-closing element; the single raw text node of a
    nested `script` or `style` element; the text and expression tags of a `textarea`), and how it
    ends. For a component element (sec-component-elements-syntax) the tag name is the component
    name and the attributes include its directives and attach tags. -/
structure Element where
  form : ElementForm
  name : String
  nameSpan : Span
  attributes : List AttrItem
  children : List Node
  ending : ElementEnd
  span : Span

/-- One branch (*test*, *fragment*) of an if block (sec-if-block-syntax): the expression of the
    opening tag or of an `{:else if}` tag, and the fragment that follows it. -/
structure IfBranch where
  test : Js
  body : List Node
  span : Span

/-- An if block (`IfBlock`, sec-if-block-syntax): its branches in source order (the opening tag
    first, then each `{:else if}`) and its else fragment, if there is one. -/
structure IfBlock where
  branches : List IfBranch
  alternate : Option (List Node)
  span : Span

/-- An each block (`EachBlock`, sec-each-block-syntax): the collection expression
    (`@EachBlockExpression`), the context pattern (`@Pattern`), the index (`Identifier`), the key
    expression (without its enclosing parentheses), the body, and the else fragment. -/
structure EachBlock where
  expression : Js
  context : Option Js
  index : Option Ident
  key : Option Js
  body : List Node
  fallback : Option (List Node)
  span : Span

/-- A then or catch clause of an await block (sec-await-block-syntax): its value pattern or error
    pattern, if any; its fragment; and whether it is written in the opening tag
    (`{#await e then v}`) rather than as a continuation tag. -/
structure AwaitClause where
  pattern : Option Js
  body : List Node
  inOpeningTag : Bool
  span : Span

/-- An await block (`AwaitBlock`, sec-await-block-syntax): its expression, its pending fragment
    (present only when the opening tag ends after the expression), and its then and catch
    clauses (at most one of each, in either order). -/
structure AwaitBlock where
  expression : Js
  pending : Option (List Node)
  thenClause : Option AwaitClause
  catchClause : Option AwaitClause
  span : Span

/-- A key block (`KeyBlock`, sec-key-block-syntax): its key expression and its content. -/
structure KeyBlock where
  expression : Js
  body : List Node
  span : Span

/-- A snippet block (`SnippetBlock`, sec-snippet-block-syntax): its name, its type parameters
    (the text between `<` and `>`, only when [TS] is true), its parameter list (the
    `@SnippetParameters` match without the type parameters, `JsKind.parameters`; the binding
    elements and their default values are read from it by the oracles), and its body. -/
structure SnippetBlock where
  name : Ident
  typeParameters : Option String
  parameters : Js
  body : List Node
  span : Span

end

deriving instance Repr, BEq, Inhabited, Lean.ToJson, Lean.FromJson
  for Node, Element, IfBranch, IfBlock, EachBlock, AwaitClause, AwaitBlock, KeyBlock,
    SnippetBlock

/-- A fragment (`Fragment`, sec-fragments-syntax): its nodes in source order. -/
abbrev Fragment := List Node

/-! ## Components and modules -/

/-- A component (`Component`, sec-component-syntax, sec-component-structure): its source text
    [[Source]] after PreprocessComponentSource (sec-preprocesscomponentsource), the parse
    parameter [TS] (IsTypeScriptSource, sec-istypescriptsource), its top-level `script` and
    `style` elements and `<svelte:options>` elements in source order (more than one script of a
    context, or more than one style, is an early error, sec-component-structure-early-errors, so
    the syntax keeps them all), and its **template**: the `Node` matches of `Component` in source
    order without the `<svelte:options>` elements (sec-scriptelementcontext, the paragraph after
    it), which is the root fragment. -/
structure Component where
  source : String
  ts : Bool
  scripts : List Script
  styles : List Style
  options : List Element
  fragment : Fragment
deriving Repr, BEq, Inhabited, Lean.ToJson, Lean.FromJson

/-- A Svelte module (`.svelte.js` or `.svelte.ts`, sec-svelte-modules): its source text, [TS],
    its program (`JsKind.program`) and its top-level statements in source order. -/
structure Module where
  source : String
  ts : Bool
  program : Js
  body : List TopLevelItem
deriving Repr, BEq, Inhabited, Lean.ToJson, Lean.FromJson

end SvelteCore
