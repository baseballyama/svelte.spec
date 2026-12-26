/-
  Annex D.6 (SvelteRender), package 02-markup-08: the DOM nodes that the text, the comments and the
  regular elements of a template become (sec-text, sec-comments, sec-expression-tag-runtime,
  sec-instantiateregularelement, sec-template-element).

  The lowering `lowerFragX` is that of `Unify.lowerFragU` (white space `cleanN`, namespaces, blocks,
  components, snippets) with what `render` leaves out: the compile option `preserveComments`,
  `noscript`, nested `script` elements, a static `is` attribute, spread attributes that are object
  literals, and the elements whose tag name has upper-case letters. The core language is unchanged, so
  the machine is `mount` and `update` of `SvelteRender/Semantics.lean`. What the core language cannot say
  is written in the tag of the element (`encTag`): a code point that no tag name of the syntax contains
  separates the name from the `is` value, and a comment is an element whose tag starts with `!`. `Inst.dom`
  reads the DOM of an instance back: text nodes, comments, elements with their `is` value, their children
  and the contents of a `template`, each with its identity.

  Clause references: sec-instantiatefragment, sec-cleanfragmentnodes, sec-instantiateregularelement,
  sec-elementnamespace, sec-raw-text-elements.
-/
import SvelteRender.UnifyLower
import SvelteRender.Attrs

namespace SvelteRender.Pkg02Markup08

open SvelteCore SvelteRender.Unify SvelteRender.Lower SvelteRender.BindEventsExt

/-! ## The DOM -/

/-- A node of the DOM of an instance, with its identity (sec-annex-d-render-dom): a `Text` node, the nodes
    of an HTML tag as their markup, a `Comment` node (markup.comment.preserved), or an element with its
    namespace, local name, `is` value (markup.element.is-static), state, children, and template contents
    (html.template.content; empty for every other element). -/
inductive DomNode (V : Type) where
  | text (id : NodeId) (data : String)
  | raw (id : NodeId) (html : String)
  | comment (id : NodeId) (data : String)
  | elem (id : NodeId) (ns : Ns) (tag : String) (is : Option String) (d : EData V)
      (children contents : List (DomNode V))

/-- What the tag of a lowered element says (sec-instantiateregularelement, sec-comments): a comment with
    its data, or an element with its local name and its `is` value. -/
inductive TagInfo where
  | comment (data : String)
  | elem (tag : String) (is : Option String)
deriving Repr, DecidableEq

/-- The tag of a lowered comment (markup.comment.preserved). -/
def encComment (data : String) : String := String.ofList ('!' :: data.toList)

/-- The tag of a lowered element with its `is` value (markup.element.is-static). -/
def encTag (tag : String) : Option String → String
  | none => tag
  | some v => String.ofList (tag.toList ++ ' ' :: v.toList)

/-- Whether a name can be the tag name of an element: no space, and no `!` at the start (the tag names of
    sec-elements-syntax). The lowering rejects any other. -/
def tagOk (tag : String) : Bool := !tag.toList.contains ' ' && tag.toList.head? != some '!'

/-- Reads the tag of a lowered element (`encTag`, `encComment`; markup.element.create). -/
def decTag (t : String) : TagInfo :=
  match t.toList with
  | '!' :: ds => .comment (String.ofList ds)
  | cs => match cs.dropWhile (· != ' ') with
    | [] => .elem t none
    | _ :: v => .elem (String.ofList (cs.takeWhile (· != ' '))) (some (String.ofList v))

/-- The DOM node of an instance of a regular element or a comment (sec-instantiateregularelement): the
    content of a `template` element of HTML is its template contents (html.template.content). -/
def mkNode {V : Type} (id : NodeId) (ns : Ns) (t : String) (d : EData V) (content : List (DomNode V)) :
    DomNode V :=
  match decTag t with
  | .comment data => .comment id data
  | .elem tag is => if ns = .html ∧ tag = "template" then .elem id ns tag is d [] content
    else .elem id ns tag is d content []

mutual
/-- The DOM nodes of an instance, in document order (sec-instantiatefragment, markup.fragment.order). The
    element of `svelte:element` has the tag that its expression gave (sec-createdynamicelement). -/
def dom {V : Type} : Inst V → List (DomNode V)
  | .text id s => [.text id s]
  | .raw id _ s => [.raw id s]
  | .elem id ns t d cs => [mkNode id ns t d (domL cs)]
  | .none => []
  | .ifb _ c => domL c
  | .each items _ fb => domL items ++ domL fb
  | .item _ c => domL c
  | .key _ c => domL c
  | .await _ c => domL c
  | .call _ c => domL c
  | .comp c => domL c
  | .dyn _ c => match c with
    | [.elem id ns t d cs] => [.elem id ns t none d (domL cs) []]
    | _ => []
  | .boundary _ c => domL c
/-- The DOM nodes of a list of instances (markup.fragment.order). -/
def domL {V : Type} : List (Inst V) → List (DomNode V)
  | [] => []
  | x :: xs => dom x ++ domL xs
end

/-! ## Start tags -/

/-- The configuration of the lowering: the compile option `preserveComments` (sec-compile-options),
    whether the output is that of the server (sec-rendercomponent), and the reading of a spread attribute
    as the properties of an object literal (sec-applyspreadattributes). -/
structure Cfg where
  preserveComments : Bool := false
  server : Bool := false
  spread : Js → Option (List (String × Js))

/-- The names that a spread attribute of the model may set: attributes that ApplyAttribute sets as content
    attributes whatever the element (sec-applyattribute). -/
def spreadName (n : String) : Bool :=
  ["is", "title", "id", "lang"].contains n || plainAttrName n

/-- An item of a start tag with a spread attribute replaced by its properties, each an attribute with an
    expression (sec-applyspreadattributes). -/
def expandItem (cfg : Cfg) : AttrItem → Except String (List AttrItem)
  | .spread e sp => match cfg.spread e with
    | some ps =>
      if ps.all (fun p => spreadName p.1) then
        pure (ps.map fun p => .attribute { name := p.1, nameSpan := sp, value := .expression p.2 false sp, span := sp })
      else throw "unsupported: a spread attribute with this property"
    | none => throw "unsupported: a spread attribute that is not an object literal"
  | it => pure [it]

/-- The items of a start tag without spread attributes (sec-applyspreadattributes). -/
def expandItems (cfg : Cfg) : List AttrItem → Except String (List AttrItem)
  | [] => pure []
  | it :: rest => do
    let a ← expandItem cfg it
    let b ← expandItems cfg rest
    pure (a ++ b)

/-- The value of an attribute named `is` whose value is text-only (markup.element.is-static). -/
def staticIs : List AttrItem → Option String
  | [] => none
  | .attribute a :: rest =>
    if a.name = "is" then match avalOf a.value with
      | .text s => some s
      | _ => staticIs rest
    else staticIs rest
  | _ :: rest => staticIs rest

/-- The `is` value that the element is created with (markup.element.is-static): on the client, in the HTML
    namespace. -/
def isValue (cfg : Cfg) (ens : Ns) (items : List AttrItem) : Option String :=
  if cfg.server = false ∧ ens = .html then staticIs items else none

/-- The local name of a regular element (markup.element.lowercase): in the HTML namespace the ASCII
    lowercase form of the tag name, otherwise the tag name as written. -/
def localName (name : String) (ens : Ns) : String := if ens = .html then name.toLower else name

/-- The raw text of the content of a `script` element (sec-raw-text-elements). -/
def rawOf : List Node → String
  | [] => ""
  | .text t :: rest => t.data ++ rawOf rest
  | _ :: rest => rawOf rest

/-- The content of a nested `script` element, an element named exactly `script` (sec-raw-text-elements,
    markup.element.script): one text node with its raw text, and
    none when it is empty. -/
def scriptKids (children : List Node) : List RNode :=
  if rawOf children = "" then [] else [.text [.text (rawOf children)]]

/-! ## The lowering -/

/-- Whether a node belongs to a text run (sec-expression-tag-runtime). -/
def isRun : Node → Bool
  | .text _ | .expressionTag _ => true
  | _ => false

/-- The part of a text run that a node is (sec-evaluatetextrun). -/
def partOf : Node → Option TPart
  | .text t => some (.text t.data)
  | .expressionTag t => some (.expr t.expr)
  | _ => none

/-- The parts of a text run (sec-evaluatetextrun). -/
def partsOf (run : List Node) : List TPart := run.filterMap partOf

/-- The context of white space processing (sec-cleanfragmentnodes): that of `Unify.wctx` with the compile
    option `preserveComments` (markup.comment.preserved). -/
def wctxX (cfg : Cfg) (f : FCtx) (fns : Ns) : Markup.WCtx :=
  { wctx f fns with preserveComments := cfg.preserveComments }

/-- The snippet blocks of a fragment (sec-snippet-block). -/
def snippetsOf (nodes : List Node) : List SnippetBlock :=
  nodes.filterMap fun nd => match nd with
    | .snippetBlock b => some b
    | _ => none

/-- Allocates the ids of the snippets of a fragment (sec-annex-d-render-core). -/
def allocGroup : List SnippetBlock → List (String × Nat) → LM (List (String × Nat))
  | [], acc => pure acc
  | b :: bs, acc => do
    let sid ← alloc
    allocGroup bs (acc ++ [(b.name.name, sid)])

/-- The tag expression of a `svelte:element` (sec-svelte-element-static-semantics). -/
def tagExpr (attrs : List AttrItem) : Option Js :=
  attrs.findSome? fun a => match a with
    | .attribute a => if a.name == "this" then a.value.singleExpression? else none
    | _ => none

/-- Whether a fragment has a node that the model leaves out (Annex D.6): `svelte:head`, `svelte:window`,
    `svelte:document` and `svelte:body`, and declaration tags. -/
def leftOut : Node → Bool
  | .declarationTag _ => true
  | .element e => match e.form with
    | .special .head | .special .window | .special .document | .special .body => true
    | _ => false
  | _ => false

section
variable (cfg : Cfg) (comps : List String) (renderCall : Js → Option (String × List Js × Bool))

mutual
/-- Lower a fragment (sec-instantiatefragment step 1): its namespace (sec-fragment-namespace), white space
    processing (`cleanN`, sec-cleanfragmentnodes), then the nodes in order (markup.fragment.order). -/
def lowerFragX : Nat → FCtx → PKind → List Node → LM (List RNode)
  | 0, _, _, _ => throw "lowering bound exhausted"
  | n + 1, f, parent, nodes => do
    if nodes.any leftOut then throw "unsupported node"
    let group ← allocGroup (snippetsOf nodes) []
    let decls ← lowerDeclsX n (f.resetC (fragNs f.cls f.inh parent nodes)) group nodes
    let body ← lowerRunsX n (f.below (fragNs f.cls f.inh parent nodes)) (fragNs f.cls f.inh parent nodes)
      (cleanN (wctxX cfg f (fragNs f.cls f.inh parent nodes)) nodes)
    pure (decls ++ body)

/-- Const tags and snippet blocks, which bind names and own no DOM node (sec-const-tag,
    sec-snippet-block). -/
def lowerDeclsX : Nat → FCtx → List (String × Nat) → List Node → LM (List RNode)
  | 0, _, _, _ => throw "lowering bound exhausted"
  | _ + 1, _, _, [] => pure []
  | n + 1, f, group, nd :: rest => do
    let tail ← lowerDeclsX n f group rest
    match nd with
    | .constTag t => pure (.constTag t.pattern t.init :: tail)
    | .snippetBlock b => do
      let body ← lowerFragX n f .rootLike b.body
      register ((group.lookup b.name.name).getD 0)
        { params := paramsOf b.parameters, body := body, group := group }
      pure (.snippet b.name.name ((group.lookup b.name.name).getD 0) :: tail)
    | _ => pure tail

/-- Text runs (sec-expression-tag-runtime) and the other nodes, in order (markup.fragment.order). -/
def lowerRunsX : Nat → FCtx → Ns → List Node → LM (List RNode)
  | 0, _, _, _ => throw "lowering bound exhausted"
  | _ + 1, _, _, [] => pure []
  | n + 1, f, fns, nd :: rest =>
    if isRun nd then do
      let tail ← lowerRunsX n f fns (rest.dropWhile isRun)
      pure (.text (partsOf (nd :: rest.takeWhile isRun)) :: tail)
    else do
      let r ← lowerNodeX n f fns nd
      let tail ← lowerRunsX n f fns rest
      pure (r ++ tail)

/-- One node that renders in place (sec-instantiatefragment step 2.a). -/
def lowerNodeX : Nat → FCtx → Ns → Node → LM (List RNode)
  | 0, _, _, _ => throw "lowering bound exhausted"
  | n + 1, f, fns, nd =>
    match nd with
    | .comment c =>
      -- markup.comment.removed, markup.comment.preserved
      if cfg.preserveComments && !cfg.server then pure [.element .html (encComment c.data) [] []]
      else throw "unsupported: a comment in server output"
    | .htmlTag t => pure [.html t.expr]
    | .renderTag t => match renderCall t.expr with
      | some (fn, args, opt) => pure [.render fn args opt]
      | none => throw "unsupported render tag"
    | .ifBlock b => do
      let alt ← lowerFragX n f .block (b.alternate.getD [])
      b.branches.foldrM (fun br acc => do
        let body ← lowerFragX n f .block br.body
        pure [RNode.ifb br.test body acc]) alt
    | .eachBlock b => do
      let body ← lowerFragX n f .block b.body
      let fb ← lowerFragX n f .block (b.fallback.getD [])
      pure [.each b.expression b.context (b.index.map (·.name)) b.key body fb]
    | .keyBlock b => do
      let body ← lowerFragX n f .block b.body
      pure [.key b.expression body]
    | .awaitBlock b => do
      let pend ← lowerFragX n f .block (b.pending.getD [])
      let tb ← lowerFragX n f .block ((b.thenClause.map (·.body)).getD [])
      let cb ← lowerFragX n f .block ((b.catchClause.map (·.body)).getD [])
      pure [.await b.expression pend (b.thenClause.bind (·.pattern)) tb (b.catchClause.bind (·.pattern)) cb
        b.catchClause.isSome]
    | .element e => match e.form with
      | .regular =>
        -- sec-instantiateregularelement: markup.element.create, markup.element.lowercase
        if !tagOk (localName e.name (elemNs e.name fns f.encl)) then throw "unsupported tag name"
        else if !cfg.server && localName e.name (elemNs e.name fns f.encl) == "noscript" then
          -- markup.element.noscript
          pure [.element (elemNs e.name fns f.encl) (localName e.name (elemNs e.name fns f.encl)) [] []]
        else do
          let items ← liftM (expandItems cfg e.attributes)
          liftM (checkBindings e.name items)
          let attrs ← liftM (lowerAttrs items)
          -- markup.element.script
          let kids ← if e.name == "script" then
              pure (scriptKids e.children)
            else (lowerFragX n
              (f.inside e.name (elemNs e.name fns f.encl)
                (ofM (Markup.childNs e.name (clsU f.cls e.name e.children))))
              (.regular e.name (clsU f.cls e.name e.children)) e.children)
          pure [.element (elemNs e.name fns f.encl)
            (encTag (localName e.name (elemNs e.name fns f.encl)) (isValue cfg (elemNs e.name fns f.encl) items))
            attrs kids]
      | .component => do
        liftM (checkComp comps e)
        let props ← liftM (compProps e.attributes)
        let group ← allocGroup (snippetsOf e.children) []
        let _ ← lowerDeclsX n (f.resetC fns) group e.children
        if passesContent f.preserve e.attributes e.children then do
          let sid ← alloc
          let body ← lowerFragX n (f.resetC fns) .rootLike
            (e.children.filter (fun nd => match nd with | .snippetBlock _ => false | _ => true))
          register sid { params := none, body := body, group := group }
          pure [.comp e.name props (group.filter (fun g => g.1 != "children") ++ [("children", sid)])]
        else pure [.comp e.name props group]
      | .special .element => match tagExpr e.attributes with
        | none => throw "svelte:element: the tag must be an expression"
        | some tagE => do
          let items ← liftM (expandItems cfg (e.attributes.filter (fun a => match a with
            | .attribute a => a.name != "this"
            | _ => true)))
          if items.any (isAttrNamed "xmlns") then throw "unsupported: an xmlns attribute on svelte:element"
          liftM (checkBindings "svelte:element" items)
          let attrs ← liftM (lowerAttrs items)
          let kids ← lowerFragX n { f.resetC f.seNs with seNs := f.seNs } (.fixed f.seNs) e.children
          pure [.dynamic f.seNs tagE attrs kids]
      | .special .boundary =>
        if !e.attributes.isEmpty then throw "unsupported: attributes of svelte:boundary"
        else do
          let group ← allocGroup (snippetsOf e.children) []
          let _ ← lowerDeclsX n (f.resetC fns) group e.children
          let kids ← lowerFragX n f .block (e.children.filter (fun nd => match nd with
            | .snippetBlock b => b.name.name != "failed" && b.name.name != "pending"
            | _ => true))
          pure [.boundary (group.lookup "failed") kids]
      | _ => throw "unsupported element"
    | _ => throw "unsupported node"
end

/-- Lower the template of a component (sec-instantiatefragment), with the options of `<svelte:options>`
    as in `Unify.lowerComponent`. -/
def lowerComponentX (fragment : List Node) : LM (List RNode) :=
  lowerFragX cfg comps renderCall 100000
    { inh := (runOptions fragment).ns, cls := { seCls := clsOfNs (runOptions fragment).ns },
      seNs := (runOptions fragment).ns, optNs := (runOptions fragment).ns,
      preserve := (runOptions fragment).preserveWhitespace }
    .rootLike fragment

end

end SvelteRender.Pkg02Markup08
