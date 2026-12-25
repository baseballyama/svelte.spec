/-
  Annex D.4 (SvelteSyntax), work package 00-front-03: the abstract syntax of a component without
  the positions (notation.ws.optional: "do not change the meaning of the construct"). The static
  and runtime semantics are defined on the abstract syntax
  (sec-grammar-notation-abstract-syntax); its spans and the copy of the source text are the only
  parts that say where a construct stands, so two components with the same `erase` are the same
  constructs with the same names, texts and fragments.
-/
import SvelteCore

namespace SvelteSyntax.Pkg00Front03

open SvelteCore

/-- The position that `erase` writes for every span (sec-grammar-notation-abstract-syntax). -/
def noSpan : Span := ⟨0, 0⟩

/-- A JavaScript fragment without its position (sec-external-nonterminals): kind and text. -/
def eJs (j : Js) : Js := { j with span := noSpan }
/-- An identifier without its position (sec-identifier). -/
def eIdent (i : Ident) : Ident := { i with span := noSpan }
/-- A chunk of an attribute value without its position (sec-attribute-values). -/
def eChunk : Chunk → Chunk
  | .text raw data _ => .text raw data noSpan
  | .expression e _ => .expression (eJs e) noSpan
/-- An attribute value without its positions (sec-attribute-values). -/
def eValue : AttrValue → AttrValue
  | .boolean => .boolean
  | .expression e s _ => .expression (eJs e) s noSpan
  | .chunks q cs => .chunks q (cs.map eChunk)
/-- A directive without its positions (sec-directives). -/
def eDirective (d : Directive) : Directive :=
  { d with value := d.value.map eValue, nameSpan := noSpan, span := noSpan }
/-- An item of a start tag without its positions (sec-attributes-syntax). -/
def eItem : AttrItem → AttrItem
  | .attribute a => .attribute { name := a.name, nameSpan := noSpan, value := eValue a.value,
                                 span := noSpan }
  | .spread e _ => .spread (eJs e) noSpan
  | .directive d => .directive (eDirective d)
  | .attach e _ => .attach (eJs e) noSpan

mutual
/-- A node of a fragment without its positions (sec-fragments-syntax). -/
def eNode : Node → Node
  | .text t => .text { t with span := noSpan }
  | .comment c => .comment { c with span := noSpan }
  | .expressionTag t => .expressionTag ⟨eJs t.expr, noSpan⟩
  | .element e => .element (eElement e)
  | .ifBlock b => .ifBlock (eIf b)
  | .eachBlock b => .eachBlock (eEach b)
  | .awaitBlock b => .awaitBlock (eAwait b)
  | .keyBlock b => .keyBlock (eKey b)
  | .snippetBlock b => .snippetBlock (eSnippet b)
  | .htmlTag t => .htmlTag ⟨eJs t.expr, noSpan⟩
  | .renderTag t => .renderTag ⟨eJs t.expr, noSpan⟩
  | .constTag t => .constTag ⟨eJs t.pattern, eJs t.init, noSpan⟩
  | .debugTag t => .debugTag ⟨t.expr.map eJs, noSpan⟩
  | .declarationTag t => .declarationTag ⟨eJs t.declaration, noSpan⟩
/-- The nodes of a fragment without their positions (sec-fragments-syntax). -/
def eNodes : List Node → List Node
  | [] => []
  | n :: ns => eNode n :: eNodes ns
/-- An element without its positions (sec-elements-syntax). -/
def eElement : Element → Element
  | ⟨form, name, _, attributes, children, ending, _⟩ =>
    ⟨form, name, noSpan, attributes.map eItem, eNodes children, ending, noSpan⟩
/-- A branch of an if block without its positions (sec-if-block-syntax). -/
def eBranch : IfBranch → IfBranch
  | ⟨test, body, _⟩ => ⟨eJs test, eNodes body, noSpan⟩
/-- The branches of an if block without their positions (sec-if-block-syntax). -/
def eBranches : List IfBranch → List IfBranch
  | [] => []
  | b :: bs => eBranch b :: eBranches bs
/-- An optional fragment without its positions (sec-fragments-syntax). -/
def eOptNodes : Option (List Node) → Option (List Node)
  | none => none
  | some ns => some (eNodes ns)
/-- An if block without its positions (sec-if-block-syntax). -/
def eIf : IfBlock → IfBlock
  | ⟨branches, alternate, _⟩ => ⟨eBranches branches, eOptNodes alternate, noSpan⟩
/-- An each block without its positions (sec-each-block-syntax). -/
def eEach : EachBlock → EachBlock
  | ⟨expression, context, index, key, body, fallback, _⟩ =>
    ⟨eJs expression, context.map eJs, index.map eIdent, key.map eJs, eNodes body,
      eOptNodes fallback, noSpan⟩
/-- A clause of an await block without its positions (sec-await-block-syntax). -/
def eClause : AwaitClause → AwaitClause
  | ⟨pattern, body, o, _⟩ => ⟨pattern.map eJs, eNodes body, o, noSpan⟩
/-- An optional clause of an await block without its positions (sec-await-block-syntax). -/
def eOptClause : Option AwaitClause → Option AwaitClause
  | none => none
  | some c => some (eClause c)
/-- An await block without its positions (sec-await-block-syntax). -/
def eAwait : AwaitBlock → AwaitBlock
  | ⟨expression, pending, thenClause, catchClause, _⟩ =>
    ⟨eJs expression, eOptNodes pending, eOptClause thenClause, eOptClause catchClause, noSpan⟩
/-- A key block without its positions (sec-key-block-syntax). -/
def eKey : KeyBlock → KeyBlock
  | ⟨expression, body, _⟩ => ⟨eJs expression, eNodes body, noSpan⟩
/-- A snippet block without its positions (sec-snippet-block-syntax). -/
def eSnippet : SnippetBlock → SnippetBlock
  | ⟨name, tp, parameters, body, _⟩ => ⟨eIdent name, tp, eJs parameters, eNodes body, noSpan⟩
end

/-- `eNodes` node by node (sec-fragments-syntax). -/
theorem eNodes_map (ns : List Node) : eNodes ns = ns.map eNode := by
  induction ns with
  | nil => rfl
  | cons n ns ih => simp [eNodes, ih]
/-- `eBranches` branch by branch (sec-if-block-syntax). -/
theorem eBranches_map (ns : List IfBranch) : eBranches ns = ns.map eBranch := by
  induction ns with
  | nil => rfl
  | cons n ns ih => simp [eBranches, ih]
/-- `eOptNodes` as a map (sec-fragments-syntax). -/
theorem eOptNodes_map (ns : Option (List Node)) : eOptNodes ns = ns.map eNodes := by
  cases ns <;> rfl
/-- `eOptClause` as a map (sec-await-block-syntax). -/
theorem eOptClause_map (c : Option AwaitClause) : eOptClause c = c.map eClause := by
  cases c <;> rfl

/-- A declarator without its positions (sec-script-content). -/
def eDeclarator (d : Declarator) : Declarator :=
  { pattern := eJs d.pattern, names := d.names.map eIdent, init := d.init.map eJs }
/-- An import specifier without its position (sec-script-content). -/
def eImport : ImportSpecifier → ImportSpecifier
  | .defaultImport i => .defaultImport (eIdent i)
  | .namespaceImport i => .namespaceImport (eIdent i)
  | .named n i t => .named n (eIdent i) t
/-- A top-level statement of a script without its positions (sec-script-content). -/
def eTopLevel : TopLevelItem → TopLevelItem
  | .variableDecl k ds e c => .variableDecl k (ds.map eDeclarator) e (eJs c)
  | .functionDecl n a g e c => .functionDecl (eIdent n) a g e (eJs c)
  | .classDecl n e c => .classDecl (eIdent n) e (eJs c)
  | .importDecl s ss t c => .importDecl s (ss.map eImport) t (eJs c)
  | .exportNamed ss s c => .exportNamed (ss.map fun s => { s with span := noSpan }) s (eJs c)
  | .exportAll s e c => .exportAll s e (eJs c)
  | .exportDefault v c => .exportDefault (eJs v) (eJs c)
  | .labeled l b c => .labeled l (eJs b) (eJs c)
  | .typeOnly c => .typeOnly (eJs c)
  | .statement c => .statement (eJs c)
/-- A static attribute without its position (sec-script-element). -/
def eStatic (a : StaticAttribute) : StaticAttribute := { a with span := noSpan }
/-- A script without its positions (sec-script-element). -/
def eScript (s : Script) : Script :=
  { span := noSpan, attributes := s.attributes.map eStatic, content := eJs s.content,
    body := s.body.map eTopLevel }
/-- A style element as `construct` gives it (sec-style-element), without its positions: its static
    attributes. The style sheet is a function of its text (sec-style-sheet-syntax), which the
    skeleton gives (`style_text`). -/
def eStyle (s : Style) : Style :=
  { span := noSpan, attributes := s.attributes.map eStatic, content := noSpan,
    sheet := { children := [], span := noSpan } }

/-- **The abstract syntax without positions** (sec-grammar-notation-abstract-syntax): every span is
    replaced by `noSpan` and the copy of the source text is dropped. -/
def erase (c : Component) : Component :=
  { source := "", ts := c.ts, scripts := c.scripts.map eScript, styles := c.styles.map eStyle,
    options := c.options.map eElement, fragment := eNodes c.fragment }

end SvelteSyntax.Pkg00Front03
