/-
  Annex D.3 (SvelteStatic): the analysis of a component that the early errors and warnings are
  stated on: its scripts and their top-level bindings, the scopes of the template, every
  JavaScript fragment with the scope in which it occurs, the references of the component, store
  subscriptions and rune references, and the mode.
  See spec/93-annex-d-formal/05-static.md.
-/
import SvelteStatic.Scope
import SvelteStatic.Diagnostic

namespace SvelteStatic

open SvelteCore

/-! ## Strings -/

/-- The string without its first `k` code points (the store name of a dollar reference,
    sec-store-subscription-classification). -/
def dropChars (s : String) (k : Nat) : String := String.ofList (s.toList.drop k)

/-- The code points of a name before its first `.` or `?.` (sec-use-directive-static-semantics). -/
def segmentChars : List Char → List Char
  | [] => []
  | '.' :: _ => []
  | '?' :: '.' :: _ => []
  | c :: cs => c :: segmentChars cs

/-- The first segment of a dotted name (`Foo` of `Foo.Bar`, `fade` of `fade.x`, `a` of `a?.b`; the
    references of component names and directive names, sec-identifier-resolution): the text before
    the first `.` or `?.` (use.name.scope, sec-use-directive-static-semantics). -/
def firstSegment (s : String) : String := String.ofList (segmentChars s.toList)

/-- Whether `c` is an ASCII lowercase letter (store.sub.global). -/
def isAsciiLower (c : Char) : Bool := 'a' ≤ c && c ≤ 'z'

/-- Whether `c` is an *IdentifierStartChar* (ECMA-262: `UnicodeIDStart`, `$` or `_`; store.sub.global).
    The model decides ASCII; outside ASCII, the Unicode property ID_Start is the oracle's
    (`JsStatic.idStart`, the code points that `@UnicodeIDStart` matches, sec-external-unicode). -/
def isIdStart (st : JsStatic) (c : Char) : Bool :=
  if c.toNat < 128 then c.isAlpha || c == '$' || c == '_' else st.idStart c.toNat

/-- Whether `c` is an *IdentifierPartChar* (ECMA-262: `UnicodeIDContinue`, `$`, U+200C or U+200D;
    store.sub.global); outside ASCII the property ID_Continue is the oracle's
    (`JsStatic.idContinue`, sec-external-unicode). -/
def isIdPart (st : JsStatic) (c : Char) : Bool :=
  if c.toNat < 128 then c.isAlphanum || c == '$' || c == '_'
  else st.idContinue c.toNat || c.toNat == 0x200C || c.toNat == 0x200D

/-- Whether `s` is an ECMAScript *IdentifierName* (store.sub.global, ClassifyDollarReferences
    step f, sec-classifydollarreferences): an *IdentifierStartChar* followed by
    *IdentifierPartChar*s. -/
def isIdentifierName (st : JsStatic) (s : String) : Bool :=
  match s.toList with
  | [] => false
  | c :: cs => isIdStart st c && cs.all (isIdPart st)

/-- ECMAScript WhiteSpace and LineTerminator code points, the code points that
    `String.prototype.trim` removes (block.empty, sec-lexical-conventions). -/
def isJsWhitespace (c : Char) : Bool :=
  c == ' ' || c == '\t' || c == '\n' || c == '\r' || c.toNat == 0x0B || c.toNat == 0x0C ||
  c.toNat == 0xA0 || c.toNat == 0xFEFF || c.toNat == 0x1680 ||
  (0x2000 ≤ c.toNat && c.toNat ≤ 0x200A) || c.toNat == 0x2028 || c.toNat == 0x2029 ||
  c.toNat == 0x202F || c.toNat == 0x205F || c.toNat == 0x3000

/-- The string without leading and trailing white space (`String.prototype.trim`; block.empty,
    sec-iskeyedeachblock). -/
def trimWs (s : String) : String :=
  String.ofList (((s.toList.dropWhile isJsWhitespace).reverse.dropWhile isJsWhitespace).reverse)

/-- The code point of the source text at position `i`, if any (positions in code points,
    sec-external-nonterminals-conventions). -/
def charAt (s : String) (i : Nat) : Option Char := s.toList[i]?

/-! ## Scripts -/

/-- ScriptElementContext (sec-scriptelementcontext): a top-level `script` element is the module
    script if it has a `module` attribute or a `context` attribute with the value `module`, and
    the instance script otherwise. -/
def scriptIsModule (s : Script) : Bool :=
  s.attributes.any (fun a => a.name == "module" || (a.name == "context" && a.value == some "module"))

/-- The instance script of a component, if any (sec-component-structure). -/
def instanceScript (c : Component) : Option Script := c.scripts.find? (fun s => !scriptIsModule s)

/-- The module script of a component, if any (sec-component-structure). -/
def moduleScript (c : Component) : Option Script := c.scripts.find? (fun s => scriptIsModule s)

/-- The top-level statements of an optional script (sec-script-content). -/
def itemsOf : Option Script → List TopLevelItem
  | some s => s.body
  | none => []

/-- The binding form of a variable declaration (sec-scopes). -/
def varForm : VarKind → BindingForm
  | .var_ => .var_
  | .let_ => .let_
  | .const_ => .const_

/-- The bindings that a top-level statement declares in the scope `scope` (sec-scope-tree items 1
    and 2): the bound names of its variable declarators with their initializers, the name of a
    function or class declaration, and the local names of an import declaration (type-only
    imports have the form `typeImport`, sec-checkdeclaredname step 2). -/
def itemBindings (scope : ScopeKind) : TopLevelItem → List Binding
  | .variableDecl k ds exp _ =>
    ds.flatMap (fun d => d.names.map (fun i =>
      { name := i.name, span := i.span, form := varForm k, scope, init := d.init,
        exported := exp }))
  | .functionDecl n _ _ exp _ =>
    [{ name := n.name, span := n.span, form := .function_, scope, exported := exp }]
  | .classDecl n exp _ =>
    [{ name := n.name, span := n.span, form := .class_, scope, exported := exp }]
  | .importDecl src specs typeOnly _ =>
    specs.map (fun s =>
      let (i, t) := match s with
        | .defaultImport i => (i, false)
        | .namespaceImport i => (i, false)
        | .named _ i t => (i, t)
      { name := i.name, span := i.span, form := if typeOnly || t then .typeImport else .import_,
        scope, source := some src })
  | _ => []

/-- Whether a binding is declared by an import declaration (scope.import-hoisting,
    sec-script-imports-early-errors). -/
def Binding.isImport (b : Binding) : Bool := b.form == .import_ || b.form == .typeImport

/-- The module scope (sec-scope-tree item 1): the top-level declarations of the module script
    and every import declaration of the component (scope.import-hoisting). The snippets that
    snippet.export.module-visible makes module bindings are in `moduleSnippetFrame`, which the
    references of the module script see after this frame (scope.top-level-snippet-shadows-module:
    a name that this frame declares is not one of them). A type-only import declares nothing: the
    static semantics applies to the program without it (ts.erase.imports, ts.erase.static). -/
def moduleFrame (c : Component) : Frame :=
  { kind := .module,
    bindings := ((itemsOf (moduleScript c)).flatMap (itemBindings .module)).filter
        (·.form != .typeImport) ++
      ((itemsOf (instanceScript c)).flatMap (itemBindings .module)).filter (·.form == .import_) }

/-- The top-level declarations of the instance script other than imports, which declare in the
    module scope (sec-scope-tree item 2, scope.import-hoisting). -/
def declaredInstanceBindings (c : Component) : List Binding :=
  ((itemsOf (instanceScript c)).flatMap (itemBindings .instance)).filter (fun b => !b.isImport)

/-- The snippets at the top level of the root fragment whose names do not start with `$`, visible
    in the instance script as if declared at its top level (scope.top-level-snippet,
    scope.top-level-snippet-dollar). -/
def topSnippetFrame (c : Component) : Frame :=
  { kind := .instance,
    bindings := c.fragment.filterMap (fun
      | .snippetBlock b =>
        if b.name.name.startsWith "$" then none
        else some { name := b.name.name, span := b.name.span, form := .snippet, scope := .instance }
      | _ => none) }

/-- The implicit declarations of the reactive statements (sec-legacy-reactive-implicit,
    legacy.reactive.implicit-declaration): for each statement labelled `$` at the top level of the
    instance script, the identifiers of the left-hand side of its `=` assignment (`boundNames` of
    its body, sec-annex-d-static-javascript) that do not start with `$` and do not resolve to a
    binding of the instance script, of the module script, or of an earlier implicit declaration;
    each is a `let` binding of the instance scope. The snippets of the template do not count
    (scope.top-level-namespace). -/
def implicitBindings (st : JsStatic) (c : Component) : List Binding :=
  let declared := declaredInstanceBindings c ++ (moduleFrame c).bindings
  let cands := (itemsOf (instanceScript c)).flatMap (fun
    | .labeled "$" body _ => st.boundNames body
    | _ => [])
  let rec go : List Ident → List String → List Binding
    | [], _ => []
    | i :: is, seen =>
      if i.name.startsWith "$" || declared.any (·.name == i.name) || seen.contains i.name then
        go is seen
      else { name := i.name, span := i.span, form := .let_, scope := .instance } :: go is (i.name :: seen)
  go cands []

/-- The instance scope (sec-scope-tree item 2): the top-level declarations of the instance script
    other than imports, then the implicit declarations of its reactive statements
    (sec-legacy-reactive-implicit). -/
def instanceFrame (st : JsStatic) (c : Component) : Frame :=
  { kind := .instance, bindings := declaredInstanceBindings c ++ implicitBindings st c }

/-! ## Template declarations -/

/-- The binding form of a declaration tag: `let` or `const`, the first token of its
    *LexicalDeclaration* (sec-declaration-tag-syntax, sec-template-declarations). -/
def declTagForm (t : DeclarationTag) : BindingForm :=
  if t.declaration.text.startsWith "const" then .declConst else .declLet

/-- The bindings of a list of identifiers, each declaring its name in the scope `scope`
    (sec-template-declarations). -/
def identBindings (form : BindingForm) (scope : ScopeKind) (ids : List Ident) : List Binding :=
  ids.map (fun i => { name := i.name, span := i.span, form, scope })

/-- The bindings that a node declares in the scope of its fragment (sec-template-declarations):
    the name of a snippet block, the names of the pattern of a `{@const}` tag, and the names of a
    declaration tag. -/
def nodeDecls (st : JsStatic) (scope : ScopeKind) : Node → List Binding
  | .snippetBlock b => [{ name := b.name.name, span := b.name.span, form := .snippet, scope }]
  | .constTag t => identBindings .constTag scope (st.boundNames t.pattern)
  | .declarationTag t => identBindings (declTagForm t) scope (st.boundNames t.declaration)
  | _ => []

/-- The bindings that the nodes of a fragment declare (scope.fragment). -/
def fragDecls (st : JsStatic) (scope : ScopeKind) (nodes : List Node) : List Binding :=
  nodes.flatMap (nodeDecls st scope)

/-- The bindings of the `let:` directives of an element (sec-template-declarations, Annex B), in the
    scope `scope`: the directive name, or the names of its value when it has one. -/
def letBindings (st : JsStatic) (scope : ScopeKind) (items : List AttrItem) : List Binding :=
  items.flatMap (fun
    | .directive d =>
      if d.kind == .let_ then
        match d.value.bind (·.singleExpression?) with
        | some e => identBindings .letDirective scope (st.boundNames e)
        | none => [{ name := d.name, span := d.nameSpan, form := .letDirective, scope }]
      else []
    | _ => [])

/-- The each scope of an each block (scope.each): its context names, its index, and the
    declarations of the top level of its body. -/
def eachFrame (st : JsStatic) (b : EachBlock) : Frame :=
  { kind := .each,
    bindings := (b.context.elim [] (fun p => identBindings .eachItem .each (st.boundNames p))) ++
      (b.index.elim [] (fun i => identBindings .eachIndex .each [i])) ++
      fragDecls st .each b.body }

/-- The snippet scope of a snippet block (scope.snippet): its parameter names and the declarations
    of the top level of its body. -/
def snippetFrame (st : JsStatic) (b : SnippetBlock) : Frame :=
  { kind := .snippet,
    bindings := identBindings .snippetParam .snippet (st.boundNames b.parameters) ++
      fragDecls st .snippet b.body }

/-- The scope of the parameters of a snippet block, without the declarations of its body: the scope
    of the default values and computed keys of its parameters (scope.snippet). -/
def snippetHead (st : JsStatic) (b : SnippetBlock) : Frame :=
  { kind := .snippet, bindings := identBindings .snippetParam .snippet (st.boundNames b.parameters) }

/-- The scope of the pattern of a `{:then}` or `{:catch}` clause, without the declarations of its
    fragment: the scope of the default values and computed keys of the pattern (scope.await). -/
def awaitHead (st : JsStatic) (form : BindingForm) (cl : AwaitClause) : Frame :=
  { kind := .awaitBranch,
    bindings := cl.pattern.elim [] (fun p => identBindings form .awaitBranch (st.boundNames p)) }

/-- The scope of the fragment of a `{:then}` or `{:catch}` clause (scope.await): the names of its
    pattern and the declarations of the top level of its fragment. -/
def awaitFrame (st : JsStatic) (form : BindingForm) (cl : AwaitClause) : Frame :=
  { kind := .awaitBranch,
    bindings := (cl.pattern.elim [] (fun p => identBindings form .awaitBranch (st.boundNames p))) ++
      fragDecls st .awaitBranch cl.body }

/-- The scope of any other fragment (scope.fragment), with extra bindings (`let:` directives). -/
def plainFrame (st : JsStatic) (kind : ScopeKind) (extra : List Binding) (nodes : List Node) :
    Frame :=
  { kind, bindings := extra ++ fragDecls st kind nodes }

/-- Whether an element is a component element: `Component`, `svelte:component` or `svelte:self`
    (sec-iscomponentname, sec-svelte-component, sec-svelte-self). -/
def isComponentForm (f : ElementForm) : Bool :=
  f == .component || f == .special .component || f == .special .self

/-- The names that the content of an element sees first (scope.fragment, scope.duplicate): the
    declarations of the content and the `let:` directives of the element. On a component element both
    are in the scope of the content. On any other element, `<svelte:fragment>` included, the `let:`
    directives declare in a scope that encloses that of the content: they have the scope `.lets`
    and stand after the declarations of the content, which shadow them, so that a lookup gives
    the same as in two frames. -/
def contentFrame (st : JsStatic) (form : ElementForm) (attrs : List AttrItem) (nodes : List Node) :
    Frame :=
  if isComponentForm form then plainFrame st .fragment (letBindings st .fragment attrs) nodes
  else { kind := .fragment, bindings := fragDecls st .fragment nodes ++ letBindings st .lets attrs }
/-! ## Fragments of the template -/

/-- What encloses a fragment: the element (its form and name, and whether it has a `slot`
    attribute, const.placement) whose content it is, or the kind of block clause it is (the clause
    fragments of sec-blocks-warnings). `eachBody` and `eachElse` record whether the each block
    has a key expression, also one that is the index, and the number of significant nodes of the body
    (animate.placement). -/
inductive FragKind where
  | root
  | children (form : ElementForm) (name : String) (slot : Bool)
  | ifBranch | ifElse
  | eachBody (keyed : Bool) (bodySize : Nat) | eachElse (keyed : Bool) (bodySize : Nat)
  | awaitPending | awaitThen | awaitCatch | keyBody | snippetBody
deriving Repr, BEq, Inhabited

/-- Whether a fragment of this kind is a clause fragment of a block (sec-blocks-warnings). -/
def FragKind.isClause : FragKind → Bool
  | .root | .children _ _ _ => false
  | _ => true

/-- The kind of a block (sec-blocks-syntax, sec-snippet-block-syntax). -/
inductive BlockKind where
  | if_ | each | await | key | snippet
deriving Repr, BEq, DecidableEq, Inhabited

/-- An enclosing construct of a fragment: an element (form, name and the names of its
    attributes) or a block; read by sec-svelte-head-title,
    state.warn.non-reactive-update-bind-this, sec-classifyelement (a `slot` element inside an
    element with a `shadowrootmode` attribute), the owner of a `slot` attribute
    (sec-slot-attribute-early-errors) and legacy.svelte-self.early.placement. -/
inductive Anc where
  | element (form : ElementForm) (name : String) (attrs : List String)
  | block (kind : BlockKind)
deriving Repr, BEq, Inhabited

/-- The entry of `attrNames` for `slot="default"`. No attribute has this name: a name does not
    contain `=` (sec-attributes-syntax). -/
def defaultSlotMark : String := "slot=default"

/-- Whether the value of an attribute is the text `default`. -/
def isDefaultText : AttrValue → Bool
  | .chunks _ [.text _ d _] => d == "default"
  | _ => false

/-- The names of the attributes of a start tag (sec-attributes-syntax), and `defaultSlotMark` if
    one of them is `slot="default"`, which passes the element to the default slot
    (legacy.slot.attribute). -/
def attrNames (items : List AttrItem) : List String :=
  items.filterMap (fun | .attribute a => some a.name | _ => none) ++
    items.filterMap (fun
      | .attribute a => if a.name == "slot" && isDefaultText a.value then some defaultSlotMark
        else none
      | _ => none)

/-- A fragment of the template with its context: its kind, its nodes, the scope chain inside it
    (its own scope first), its enclosing constructs, innermost first (the construct whose fragment
    it is first), and the data of the `svelte-ignore` comments that apply to an enclosing node
    (inherited ignored codes, sec-svelte-ignore-scope). -/
structure FragVisit where
  kind : FragKind
  nodes : List Node
  env : Env
  ancestors : List Anc
  ignores : List String

/-- Whether a node is significant for animate.placement: not a comment, and not a text node that
    consists only of white space. -/
def nodeSignificant : Node → Bool
  | .comment _ | .constTag _ | .declarationTag _ => false
  | .text t => !t.data.toList.all isJsWhitespace
  | _ => true

/-- Whether a comment is a `svelte-ignore` comment (markup.ignore.syntax): its data starts, after
    optional white space, with `svelte-ignore` followed by white space. -/
def isIgnoreComment (data : String) : Bool :=
  let cs := data.toList.dropWhile isJsWhitespace
  let p := "svelte-ignore".toList
  cs.take p.length == p && (cs.drop p.length).head?.any isJsWhitespace

/-- Whether an item of a start tag is an attribute named `slot` (const.placement, Annex B). -/
def hasSlotAttr (items : List AttrItem) : Bool :=
  items.any (fun | .attribute a => a.name == "slot" | _ => false)

mutual

/-- The fragments nested in a node, with their context (sec-template-declarations,
    scope.fragment, scope.each, scope.snippet, scope.await). `ign` are the comment data that apply
    to the node (sec-svelte-ignore-scope). -/
def visitNode (st : JsStatic) (env : Env) (anc : List Anc) (ign : List String) :
    Node → List FragVisit
  | .element e => visitElement st env anc ign e
  | .ifBlock b => visitIf st env anc ign b
  | .eachBlock b => visitEach st env anc ign b
  | .awaitBlock b => visitAwait st env anc ign b
  | .keyBlock b => visitKey st env anc ign b
  | .snippetBlock b => visitSnippet st env anc ign b
  | _ => []

/-- The fragments of the nodes of a fragment; `pend` are the data of the `svelte-ignore` comments
    seen since the last node that is neither a comment nor a text node
    (markup.ignore.text-between, markup.ignore.not-siblings). -/
def visitNodes (st : JsStatic) (env : Env) (anc : List Anc) (ign pend : List String) :
    List Node → List FragVisit
  | [] => []
  | n :: ns =>
    match n with
    | .comment cm =>
      visitNodes st env anc ign (if isIgnoreComment cm.data then pend ++ [cm.data] else pend) ns
    | .text _ => visitNodes st env anc ign pend ns
    | _ => visitNode st env anc (ign ++ pend) n ++ visitNodes st env anc ign [] ns

/-- The content of an element (sec-fragments; its scope, scope.fragment, with the bindings of
    its `let:` directives, sec-snippets-children-let). -/
def visitElement (st : JsStatic) (env : Env) (anc : List Anc) (ign : List String) :
    Element → List FragVisit
  | ⟨form, name, _, attrs, children, _, _⟩ =>
    let env' := contentFrame st form attrs children :: env
    let anc' := Anc.element form name (attrNames attrs) :: anc
    { kind := .children form name (hasSlotAttr attrs), nodes := children, env := env',
      ancestors := anc', ignores := ign } ::
      visitNodes st env' anc' ign [] children

/-- The branches of an if block (sec-if-block, scope.fragment). -/
def visitIf (st : JsStatic) (env : Env) (anc : List Anc) (ign : List String) :
    IfBlock → List FragVisit
  | ⟨branches, alternate, _⟩ =>
    visitBranches st env (Anc.block .if_ :: anc) ign branches ++
      visitElse st env (Anc.block .if_ :: anc) ign alternate

/-- The branches of an if block, in order (sec-if-block). -/
def visitBranches (st : JsStatic) (env : Env) (anc : List Anc) (ign : List String) :
    List IfBranch → List FragVisit
  | [] => []
  | br :: brs => visitBranch st env anc ign br ++ visitBranches st env anc ign brs

/-- One branch of an if block, in its own scope (sec-if-block, scope.fragment). -/
def visitBranch (st : JsStatic) (env : Env) (anc : List Anc) (ign : List String) :
    IfBranch → List FragVisit
  | ⟨_, body, _⟩ =>
    let env' := plainFrame st .fragment [] body :: env
    { kind := .ifBranch, nodes := body, env := env', ancestors := anc, ignores := ign } ::
      visitNodes st env' anc ign [] body

/-- The `{:else}` fragment of an if block, in its own scope (sec-if-block, scope.fragment). -/
def visitElse (st : JsStatic) (env : Env) (anc : List Anc) (ign : List String) :
    Option (List Node) → List FragVisit
  | none => []
  | some body =>
    let env' := plainFrame st .fragment [] body :: env
    { kind := .ifElse, nodes := body, env := env', ancestors := anc, ignores := ign } ::
      visitNodes st env' anc ign [] body

/-- The body (in the each scope) and the `{:else}` fragment of an each block (scope.each). -/
def visitEach (st : JsStatic) (env : Env) (anc : List Anc) (ign : List String) :
    EachBlock → List FragVisit
  | ⟨expr, ctx, idx, key, body, fallback, sp⟩ =>
    let b : EachBlock := ⟨expr, ctx, idx, key, body, fallback, sp⟩
    -- a key expression that is the index counts too (animate.missing-key)
    let keyed := key.isSome
    let size := (body.filter nodeSignificant).length
    let envBody := eachFrame st b :: env
    let anc' := Anc.block .each :: anc
    ({ kind := .eachBody keyed size, nodes := body, env := envBody, ancestors := anc',
       ignores := ign } ::
      visitNodes st envBody anc' ign [] body) ++
    visitEachElse st env anc' ign keyed size fallback

/-- The `{:else}` fragment of an each block, in the scope in which the block occurs (each.scope). -/
def visitEachElse (st : JsStatic) (env : Env) (anc : List Anc) (ign : List String) (keyed : Bool)
    (size : Nat) : Option (List Node) → List FragVisit
  | none => []
  | some body =>
    let env' := plainFrame st .fragment [] body :: env
    { kind := .eachElse keyed size, nodes := body, env := env', ancestors := anc,
      ignores := ign } ::
      visitNodes st env' anc ign [] body

/-- The fragments of an await block (scope.await). -/
def visitAwait (st : JsStatic) (env : Env) (anc : List Anc) (ign : List String) :
    AwaitBlock → List FragVisit
  | ⟨_, pending, thenC, catchC, _⟩ =>
    let anc' := Anc.block .await :: anc
    visitPending st env anc' ign pending ++
      visitClause st env anc' ign .thenValue .awaitThen thenC ++
      visitClause st env anc' ign .catchError .awaitCatch catchC

/-- The pending fragment of an await block, in its own scope (sec-await-block, scope.fragment). -/
def visitPending (st : JsStatic) (env : Env) (anc : List Anc) (ign : List String) :
    Option (List Node) → List FragVisit
  | none => []
  | some body =>
    let env' := plainFrame st .fragment [] body :: env
    { kind := .awaitPending, nodes := body, env := env', ancestors := anc, ignores := ign } ::
      visitNodes st env' anc ign [] body

/-- A then or catch clause of an await block, in the scope of its pattern (scope.await). -/
def visitClause (st : JsStatic) (env : Env) (anc : List Anc) (ign : List String)
    (form : BindingForm) (kind : FragKind) : Option AwaitClause → List FragVisit
  | none => []
  | some ⟨pat, body, inOpen, sp⟩ =>
    let env' := awaitFrame st form ⟨pat, body, inOpen, sp⟩ :: env
    { kind, nodes := body, env := env', ancestors := anc, ignores := ign } ::
      visitNodes st env' anc ign [] body

/-- The content of a key block, in its own scope (sec-key-block, scope.fragment). -/
def visitKey (st : JsStatic) (env : Env) (anc : List Anc) (ign : List String) :
    KeyBlock → List FragVisit
  | ⟨_, body, _⟩ =>
    let env' := plainFrame st .fragment [] body :: env
    let anc' := Anc.block .key :: anc
    { kind := .keyBody, nodes := body, env := env', ancestors := anc', ignores := ign } ::
      visitNodes st env' anc' ign [] body

/-- The body of a snippet block, in the snippet scope (scope.snippet). -/
def visitSnippet (st : JsStatic) (env : Env) (anc : List Anc) (ign : List String) :
    SnippetBlock → List FragVisit
  | ⟨name, tps, params, body, sp⟩ =>
    let env' := snippetFrame st ⟨name, tps, params, body, sp⟩ :: env
    let anc' := Anc.block .snippet :: anc
    { kind := .snippetBody, nodes := body, env := env', ancestors := anc', ignores := ign } ::
      visitNodes st env' anc' ign [] body

end

/-- The scope of the root fragment (the template scope, sec-scope-tree item 3). -/
def rootFrame (st : JsStatic) (c : Component) : Frame := plainFrame st .template [] c.fragment

/-- The scope chain of the root fragment: template, instance and module scopes (sec-scope-tree
    items 1-3). -/
def rootEnv (st : JsStatic) (c : Component) : Env := [rootFrame st c, instanceFrame st c, moduleFrame c]

/-- The scope chain of the instance script (scope.instance-scope, scope.top-level-snippet). -/
def instanceEnv (st : JsStatic) (c : Component) : Env := [topSnippetFrame c, instanceFrame st c, moduleFrame c]

/-- The scope chain of the module script (scope.module-scope). -/
def moduleEnv (c : Component) : Env := [moduleFrame c]

/-- ResolveBinding from the instance scope (ClassifyDollarReferences step c,
    sec-classifydollarreferences). -/
def instanceScopeEnv (st : JsStatic) (c : Component) : Env := [instanceFrame st c, moduleFrame c]

/-- Every fragment of the template with its context, the root fragment first (sec-fragments,
    sec-scope-tree). -/
def fragVisits (st : JsStatic) (c : Component) : List FragVisit :=
  let env := rootEnv st c
  { kind := .root, nodes := c.fragment, env, ancestors := [], ignores := [] } ::
    visitNodes st env [] [] [] c.fragment

/-! ## JavaScript fragments and references -/

/-- Where a fragment occurs: in the module script, in the instance script, or in the template
    (sec-scriptelementcontext, sec-template-expressions). -/
inductive Place where
  | moduleScript | instanceScript | template
deriving Repr, DecidableEq, Inhabited

/-- What a fragment is, as far as the rules below distinguish: a top-level statement of a script,
    the initializer of a `{@const}` tag (state.placement.const-tag), the declaration of a
    declaration tag, a pattern or parameter list of the template, the expression of a directive
    of the given kind, the expression of an attach tag, or another template expression. -/
inductive Role where
  | statement | constInit | declaration | pattern | directive (kind : DirectiveKind) (name : String)
  | attach
  | expression
deriving Repr, BEq, Inhabited

/-- A JavaScript fragment of the component with the scope chain in which it occurs
    (sec-identifier-resolution, sec-scope-tree). -/
structure FragOcc where
  js : Js
  env : Env
  place : Place
  role : Role
  ancestors : List Anc := []

/-- The expressions of an attribute value (sec-attributes-syntax). -/
def valueExprs (v : AttrValue) : List Js :=
  v.chunkList.filterMap (fun | .expression e _ => some e | _ => none)

/-- The fragments of an item of a start tag: attribute values (sec-attributes-syntax), spread
    attributes, directive values (sec-element-directives) and attachments; `let:` directives
    declare (sec-snippets-children-let). -/
def attrFrags (env : Env) (anc : List Anc) : AttrItem → List FragOcc
  | .attribute a => (valueExprs a.value).map (fun e => ⟨e, env, .template, .expression, anc⟩)
  | .spread e _ => [⟨e, env, .template, .expression, anc⟩]
  | .directive d =>
    if d.kind == .let_ then []
    else (d.value.elim [] valueExprs).map (fun e =>
      ⟨e, env, .template, .directive d.kind d.name, anc⟩)
  | .attach e _ => [⟨e, env, .template, .attach, anc⟩]

/-- The fragments of the opening tags and of the tags of a node, each with the scope in which it
    is evaluated (scope.each: the collection in the enclosing scope, the context and key in the
    each scope; scope.snippet; scope.await; the fragment of a `{@const}` tag in the scope of its
    fragment). The content of elements and blocks belongs to the nested fragments. -/
def nodeFrags (st : JsStatic) (env : Env) (anc : List Anc) : Node → List FragOcc
  | .expressionTag t => [⟨t.expr, env, .template, .expression, anc⟩]
  | .element e => e.attributes.flatMap (attrFrags env anc)
  | .ifBlock b => b.branches.map (fun br => ⟨br.test, env, .template, .expression, anc⟩)
  | .eachBlock b =>
    let env' := eachFrame st b :: env
    [⟨b.expression, env, .template, .expression, anc⟩] ++
      b.context.toList.map (fun p => ⟨p, env', .template, .pattern, anc⟩) ++
      b.key.toList.map (fun k => ⟨k, env', .template, .expression, anc⟩)
  | .awaitBlock b =>
    [⟨b.expression, env, .template, .expression, anc⟩] ++
      (b.thenClause.elim [] (fun cl => cl.pattern.toList.map (fun p =>
        ⟨p, awaitHead st .thenValue cl :: env, .template, .pattern, anc⟩))) ++
      (b.catchClause.elim [] (fun cl => cl.pattern.toList.map (fun p =>
        ⟨p, awaitHead st .catchError cl :: env, .template, .pattern, anc⟩)))
  | .keyBlock b => [⟨b.expression, env, .template, .expression, anc⟩]
  | .snippetBlock b => [⟨b.parameters, snippetHead st b :: env, .template, .pattern, anc⟩]
  | .htmlTag t => [⟨t.expr, env, .template, .expression, anc⟩]
  | .renderTag t => [⟨t.expr, env, .template, .expression, anc⟩]
  | .constTag t => [⟨t.pattern, env, .template, .pattern, anc⟩, ⟨t.init, env, .template, .constInit, anc⟩]
  | .debugTag t => t.expr.toList.map (fun e => ⟨e, env, .template, .expression, anc⟩)
  | .declarationTag t => [⟨t.declaration, env, .template, .declaration, anc⟩]
  | _ => []

/-- Every JavaScript fragment of the component: the top-level statements of the module script
    and of the instance script (sec-script-content), and the fragments of the template
    (sec-template-expressions). -/
def fragOccs (st : JsStatic) (c : Component) : List FragOcc :=
  (itemsOf (moduleScript c)).map (fun it => ⟨itemCode it, moduleEnv c, .moduleScript, .statement, []⟩) ++
  (itemsOf (instanceScript c)).map (fun it => ⟨itemCode it, instanceEnv st c, .instanceScript, .statement, []⟩) ++
  (fragVisits st c).flatMap (fun v => v.nodes.flatMap (nodeFrags st v.env v.ancestors))
where
  itemCode : TopLevelItem → Js
    | .variableDecl _ _ _ code | .functionDecl _ _ _ _ code | .classDecl _ _ code
    | .importDecl _ _ _ code | .exportNamed _ _ code | .exportAll _ _ code | .exportDefault _ code
    | .labeled _ _ code | .typeOnly code | .statement code => code

/-- A reference of the component: a free reference that the syntax oracle reports for one of its
    fragments, with the fragment it occurs in (sec-identifier-resolution). -/
structure RefOcc where
  ref : JsReference
  occ : FragOcc

/-- The name of the reference (sec-identifier-resolution). -/
def RefOcc.name (r : RefOcc) : String := r.ref.name

/-- The binding that the reference denotes: ResolveBinding(name, the scope of the reference)
    (scope.resolution, sec-resolvebinding). -/
def RefOcc.binding (r : RefOcc) : Option Binding := resolve r.occ.env r.ref.name

/-- The references that the template contains outside JavaScript fragments
    (sec-identifier-resolution): the names of shorthand `bind:`, `class:` and `style:`
    directives, the first segment of the names of `use:`, `transition:`, `in:`, `out:` and
    `animate:` directives, and the first segment of the tag name of a component. A shorthand
    `bind:` directive also assigns its name (sec-assignments). -/
def nameRefs (v : FragVisit) : List RefOcc :=
  v.nodes.flatMap (fun
    | .element e =>
      let mk (n : String) (sp : Span) (role : RefRole) : RefOcc :=
        ⟨⟨n, sp, role, 0, false⟩, ⟨⟨.expression, sp, n⟩, v.env, .template, .expression, v.ancestors⟩⟩
      (if e.form == .component then [mk (firstSegment e.name) e.nameSpan .read] else []) ++
      e.attributes.flatMap (fun
        | .directive d =>
          match d.kind with
          | .use | .transition | .in_ | .out | .animate => [mk (firstSegment d.name) d.nameSpan .read]
          | .bind | .class_ | .style => if d.value.isNone then [mk d.name d.nameSpan .read] else []
          | _ => []
        | _ => [])
    | _ => [])

/-- The references of the template (sec-identifier-resolution): the free references of its
    JavaScript fragments and the references outside JavaScript fragments (`nameRefs`). -/
def templateRefOccs (syn : JsSyntax) (st : JsStatic) (c : Component) : List RefOcc :=
  ((fragOccs st c).filter (·.place == .template)).flatMap
    (fun f => (syn.references f.js).map (fun r => ⟨r, f⟩)) ++
  (fragVisits st c).flatMap nameRefs

/-- The snippet blocks at the top level of the root fragment (sec-isexportablesnippet step 2). -/
def rootSnippets (c : Component) : List SnippetBlock :=
  c.fragment.filterMap (fun | .snippetBlock b => some b | _ => none)

/-- IsExportableSnippet(snippet, visited) (sec-isexportablesnippet) for a snippet block at the top
    level of the root fragment, over the references `refs` of the template: every reference in
    its parameters and body (a reference whose span lies in the span of the block) is unresolved
    (a global; a dollar reference is a store subscription, and `$$props` and `$$restProps` are,
    in legacy mode, bindings of the instance scope, step c, legacy.props.dollar-props-scope), or
    resolves to a binding of the module scope (step c), to a binding declared inside the
    snippet (step d: its parameters, the declarations of its body, and its own name), or to a
    snippet block at the top level of the root fragment that is visited or exportable (step e).
    `visited` holds the names of the visited snippets (the names of the snippets at the top level
    of the root fragment are distinct, scope.duplicate). The recursion is bounded by `fuel`: each
    level adds a name to `visited`, so `fuel` greater than the number of top-level snippets is
    never exhausted. The model treats an unresolved `$$props` or `$$restProps` as a binding of
    the instance scope in both modes: the mode depends on the references, which depend on this
    function, and in runes mode the component is rejected with `legacy_props_invalid` anyway
    (sec-annex-d-static-simplifications). -/
def isExportableSnippet (refs : List RefOcc) (roots : List SnippetBlock) :
    Nat → List String → SnippetBlock → Bool
  | 0, _, _ => false
  | fuel + 1, visited, s =>
    (refs.filter (fun r => s.span.contains r.ref.span)).all (fun r =>
      match r.binding with
      | none => !(r.name.startsWith "$" && r.name != "$" && !r.name.startsWith "$$") &&
          r.name != "$$props" && r.name != "$$restProps"
      | some b =>
        b.scope == .module || s.span.contains b.span ||
        (b.form == .snippet && b.scope == .template &&
          (visited.contains b.name ||
            match roots.find? (·.name.name == b.name) with
            | some s' => isExportableSnippet refs roots fuel (b.name :: visited) s'
            | none => false)))

/-- Whether a snippet block at the top level of the root fragment is exportable
    (IsExportableSnippet with an empty visited list, sec-isexportablesnippet). -/
def snippetExportable (syn : JsSyntax) (st : JsStatic) (c : Component) (s : SnippetBlock) : Bool :=
  let roots := rootSnippets c
  isExportableSnippet (templateRefOccs syn st c) roots (roots.length + 1) [] s

/-- The snippet blocks that are bindings of the module scope (snippet.export.module-visible):
    the exportable snippet blocks whose names the module frame does not declare
    (scope.top-level-snippet-shadows-module, scope.module-scope) and do not start with `$`
    (scope.top-level-snippet-dollar). -/
def moduleSnippetFrame (syn : JsSyntax) (st : JsStatic) (c : Component) : Frame :=
  { kind := .module,
    bindings := (rootSnippets c).filterMap (fun s =>
      if ((moduleFrame c).lookup s.name.name).isSome || s.name.name.startsWith "$" then none
      else if snippetExportable syn st c s then
        some { name := s.name.name, span := s.name.span, form := .snippet, scope := .module }
      else none) }

/-- Every reference of the component (sec-identifier-resolution). A reference of the module script
    resolves in the module scope, which also holds the module-visible snippets
    (`moduleSnippetFrame`, snippet.export.module-visible); they come after the module frame, which
    never declares their names, so the order does not matter. -/
def refOccs (syn : JsSyntax) (st : JsStatic) (c : Component) : List RefOcc :=
  let msf := moduleSnippetFrame syn st c
  (fragOccs st c).flatMap (fun f =>
    let f := if f.place == .moduleScript then { f with env := f.env ++ [msf] } else f
    (syn.references f.js).map (fun r => ⟨r, f⟩)) ++
  (fragVisits st c).flatMap nameRefs

/-- The names of the class expressions of the component that do not resolve inside their
    fragment (`JsStatic.classNames`) nor in the scopes in which the fragment occurs, and that start
    with `$`, as references from the scope that
    contains the class expression (scope.dollar.class-expression: "the name of a class expression
    is reserved in the same way as a reference"; "an early error if the name starts with `$` and
    does not resolve to a binding from the scope that contains the class expression"). -/
def classRefOccs (syn : JsSyntax) (st : JsStatic) (c : Component) : List RefOcc :=
  let msf := moduleSnippetFrame syn st c
  (fragOccs st c).flatMap (fun f =>
    let f := if f.place == .moduleScript then { f with env := f.env ++ [msf] } else f
    ((st.classNames f.js).filter (fun i =>
        i.name.startsWith "$" && (resolve f.env i.name).isNone)).map
      (fun i => ⟨⟨i.name, i.span, .read, 0, false⟩, f⟩))

/-! ## Spans and comments of the component -/

/-- The span of a node (sec-fragments-syntax). -/
def nodeSpan : Node → Span
  | .text t => t.span
  | .comment cm => cm.span
  | .expressionTag t => t.span
  | .element e => e.span
  | .ifBlock b => b.span
  | .eachBlock b => b.span
  | .awaitBlock b => b.span
  | .keyBlock b => b.span
  | .snippetBlock b => b.span
  | .htmlTag t => t.span
  | .renderTag t => t.span
  | .constTag t => t.span
  | .debugTag t => t.span
  | .declarationTag t => t.span

/-- ScriptIgnoreComment(script) (sec-scriptignorecomment): the data of the comment, among the
    top-level nodes of the template and the `<svelte:options>` elements that precede the start
    tag of the script, that is the last of them before only white-space text, when the last node
    ends immediately before the start tag. -/
def scriptIgnoreComment (c : Component) (s : Script) : Option String :=
  let nodes := ((c.fragment ++ c.options.map Node.element).filter
    (fun n => (nodeSpan n).stop ≤ s.span.start)).mergeSort
    (fun a b => (nodeSpan a).start ≤ (nodeSpan b).start)
  match nodes.getLast? with
  | none => none
  | some last =>
    if (nodeSpan last).stop != s.span.start then none
    else
      let rec back : List Node → Option String
        | [] => none
        | .comment cm :: _ => some cm.data
        | .text t :: rest => if t.data.toList.all isJsWhitespace then back rest else none
        | _ :: _ => none
      back nodes.reverse

/-! ## Runes -/

/-- The rune names that are identifiers (sec-rune-names). -/
def isBaseRuneName (n : String) : Bool := Rune.baseNames.contains n

/-- TypeScript erasure of an expression (ts.erase.static, sec-typescript-erasure): the operand of
    the TypeScript-only wrappers, at any depth. The recursion is on the length of the source text:
    the operand of a wrapper is a proper part of its text; an oracle answer that is not (which no
    ECMAScript parser gives) ends the erasure. -/
def eraseTs (syn : JsSyntax) (e : Js) : Js :=
  match syn.shape e with
  | .tsWrapper e' => if e'.text.length < e.text.length then eraseTs syn e' else e
  | _ => e
termination_by e.text.length

/-- The name of an expression that is an IdentifierReference, possibly in parentheses or TypeScript
    wrappers, at any depth (sec-iskeyedeachblock step 2, sec-typescript-erasure). The recursion is on
    the length of the source text, as for `eraseTs`. -/
def referenceName (syn : JsSyntax) (e : Js) : Option String :=
  match syn.shape e with
  | .identifier n => some n
  | .paren e' | .tsWrapper e' =>
    if e'.text.length < e.text.length then referenceName syn e' else none
  | _ => none
termination_by e.text.length

/-- IsKeyedEachBlock(block) (sec-iskeyedeachblock, each.keyed-determination): the block has a key
    expression, and the key is not an IdentifierReference to the index. -/
def isKeyedEachBlock (syn : JsSyntax) (key : Option Js) (index : Option Ident) : Bool :=
  match key with
  | none => false
  | some k => !(index.any (fun i => referenceName syn k == some i.name))

/-- Steps 2-5 of GetRuneName (sec-getrunename) on a callee: the identifier at the root of the
    member chain (after an optional call of an identifier, step 4) and the keypath, at any depth
    (recursion on the length of the source text, as for `eraseTs`). -/
def calleePath (syn : JsSyntax) (n : Js) : Option (String × String) :=
  match syn.shape n with
  | .identifier b => some (b, "")
  | .member obj (.name p) _ =>
    if obj.text.length < n.text.length then
      (calleePath syn obj).map (fun (b, kp) => (b, kp ++ "." ++ p))
    else none
  | .call callee _ _ => match syn.shape callee with
    | .identifier b => some (b, "()")
    | _ => none
  | .tsWrapper e => if e.text.length < n.text.length then calleePath syn e else none
  | _ => none
termination_by n.text.length

/-- GetRuneName(call, scope) (sec-getrunename) of an expression, after TypeScript erasure: the
    rune that it calls, if it is a rune call. -/
def getRuneName (syn : JsSyntax) (env : Env) (e : Js) : Option Rune :=
  match syn.shape (eraseTs syn e) with
  | .call callee _ _ =>
    match calleePath syn callee with
    | some (b, kp) => if (resolve env b).isSome then none else Rune.ofName? (b ++ kp)
    | none => none
  | _ => none

/-- The scope chain of the instance scope without the implicit declarations of reactive
    statements. A rune name starts with `$` and an implicit declaration never does
    (sec-legacy-reactive-implicit), so GetRuneName resolves alike in it and in
    `instanceScopeEnv`. -/
def declaredScopeEnv (c : Component) : Env :=
  [{ kind := .instance, bindings := declaredInstanceBindings c }, moduleFrame c]

/-- The rune of the initializer of a script binding (sec-state-variables, sec-derived-variables,
    sec-props-rune), resolved from the scope that declares it. -/
def bindingRune (syn : JsSyntax) (c : Component) (b : Binding) : Option Rune :=
  b.init.bind (getRuneName syn (if b.scope == .module then moduleEnv c else declaredScopeEnv c))

/-! ## Store subscriptions -/

/-- The effective `runes` option (ResolveComponentOptions step 4, sec-resolvecomponentoptions):
    the `runes` attribute of `<svelte:options>` (StaticOptionValue, sec-staticoptionvalue: a
    boolean attribute is true, a single expression that is a Boolean literal is its value) if
    present, and the compile option otherwise. -/
def effectiveRunes (syn : JsSyntax) (o : CheckOptions) (c : Component) : Option Bool :=
  let attr := c.options.head?.bind (fun e => e.attributes.findSome? (fun
    | .attribute a => if a.name == "runes" then some a.value else none
    | _ => none))
  match attr with
  | some AttrValue.boolean => some true
  | some v => match v.singleExpression?.map (fun e => syn.shape e) with
    | some (.literal (.boolean b)) => some b
    | _ => o.runes
  | none => o.runes

/-- IsStoreSubscription(N, D, component) (sec-isstoresubscription), with D = ResolveBinding(S,
    the instance scope). -/
def isStoreSubscription (syn : JsSyntax) (st : JsStatic) (o : CheckOptions) (c : Component)
    (n : String) : Bool :=
  if effectiveRunes syn o c == some false then true
  else if !isBaseRuneName n then true
  else
    let s := dropChars n 1
    match resolve (instanceScopeEnv st c) s with
    | none => false
    | some d =>
      let step7 := !(n == "$derived" && d.form == .import_ && d.source == some "svelte/store")
      match bindingRune syn c d with
      | some r => if r != .props then false else if s == "props" then false else step7
      | none => step7

/-- A dollar reference (sec-store-subscription-classification): a reference whose name starts
    with `$`, is not `$`, does not start with `$$`, and does not resolve to a binding. -/
def RefOcc.isDollar (r : RefOcc) : Bool :=
  r.name.startsWith "$" && r.name != "$" && !r.name.startsWith "$$" && r.binding.isNone

/-- Whether the dollar reference `r` is a store subscription (ClassifyDollarReferences step d,
    sec-classifydollarreferences). Steps e to h apply to these references; one of them does not denote
    the subscription when `RefOcc.isModuleRuneCallee` holds (store.sub.module-script-rune-callee). -/
def RefOcc.isStoreSub (syn : JsSyntax) (st : JsStatic) (o : CheckOptions) (c : Component)
    (r : RefOcc) : Bool :=
  r.isDollar && isStoreSubscription syn st o c r.name

/-- Whether the exception of ClassifyDollarReferences step h applies to the reference
    (sec-classifydollarreferences, store.sub.module-script-rune-callee): it is in the module script,
    its name is a base rune name, and it is the callee of a call expression. Such a reference does
    not denote the store subscription of its name, which step i declares in the instance scope. -/
def RefOcc.isModuleRuneCallee (st : JsStatic) (r : RefOcc) : Bool :=
  r.occ.place == .moduleScript && isBaseRuneName r.name &&
    (match (st.site r.ref.span).steps with
      | .callee .. :: _ => true
      | _ => false)

/-- A rune reference of a component in runes mode (sec-rune-references): a reference whose name is a
    base rune name, that does not resolve to a binding, and that is not a store subscription or is
    one to which the exception of ClassifyDollarReferences step h applies
    (store.sub.module-script-rune-callee). With the runes option `false` there is none. The mode is
    not part of the condition: `Ctx.runeRefs` has these references in runes mode only. -/
def RefOcc.isRune (syn : JsSyntax) (st : JsStatic) (o : CheckOptions) (c : Component)
    (r : RefOcc) : Bool :=
  isBaseRuneName r.name && r.binding.isNone &&
    (!r.isStoreSub syn st o c ||
      (effectiveRunes syn o c != some false && r.isModuleRuneCallee st))

/-! ## Mode -/

/-- The two modes (sec-mode-determination). -/
inductive Mode where
  | runes | legacy
deriving Repr, DecidableEq, Inhabited, Lean.ToJson, Lean.FromJson

/-- IsStoreSubscriptionCandidate(n, component) (sec-isstoresubscriptioncandidate). -/
def isStoreCandidate (syn : JsSyntax) (st : JsStatic) (c : Component) (n : String) : Bool :=
  let s := dropChars n 1
  match (instanceFrame st c).lookup s <|> (moduleFrame c).lookup s with
  | none => false
  | some d =>
    if n == "$derived" && d.form == .import_ && d.source == some "svelte/store" then false
    else match bindingRune syn c d with
      | some .props => s != "props"
      | some _ => false
      | none => true

/-- FreeRuneReference(r, component) (sec-freerunereference). -/
def RefOcc.isFreeRune (syn : JsSyntax) (st : JsStatic) (c : Component) (r : RefOcc) : Bool :=
  isBaseRuneName r.name && r.binding.isNone && !isStoreCandidate syn st c r.name

/-- ContainsTopLevelAwait of the instance script and of the template (sec-containstoplevelawait,
    DetermineComponentMode steps 5 and 6). -/
def hasTopLevelAwait (syn : JsSyntax) (st : JsStatic) (c : Component) : Bool :=
  (instanceScript c).any (fun s => syn.topLevelAwait s.content) ||
  (fragOccs st c).any (fun f => f.place == .template && syn.topLevelAwait f.js)

/-- DetermineComponentMode(component, effective) (sec-determinecomponentmode). -/
def determineMode (syn : JsSyntax) (st : JsStatic) (o : CheckOptions) (c : Component) : Mode :=
  match effectiveRunes syn o c with
  | some true => .runes
  | some false => .legacy
  | none =>
    if hasTopLevelAwait syn st c || (refOccs syn st c).any (·.isFreeRune syn st c) then .runes
    else .legacy

/-- Whether a legacy component is unmarked (sec-unmarked-legacy): no `runes` option, no free
    reference to `$$props` or `$$restProps`, no labeled statement and no exported `let` at the
    top level of the instance script. -/
def isUnmarked (syn : JsSyntax) (st : JsStatic) (o : CheckOptions) (c : Component) : Bool :=
  let inst := itemsOf (instanceScript c)
  let letNames := (declaredInstanceBindings c ++ (moduleFrame c).bindings).filter (·.form == .let_)
  effectiveRunes syn o c == none &&
  !(refOccs syn st c).any (fun r => (r.name == "$$props" || r.name == "$$restProps") && r.binding.isNone) &&
  !inst.any (fun | .labeled _ _ _ => true | _ => false) &&
  !inst.any (fun
    | .variableDecl .let_ _ true _ => true
    | .exportNamed specs none _ => specs.any (fun s => letNames.any (·.name == s.localName))
    | _ => false)

end SvelteStatic
