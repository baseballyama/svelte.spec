/-
  Annex D.12 (SvelteElements), package "01-source-text-12": the compile options that change what a
  component renders (sec-compile-options-semantics, sec-svelte-options).

  The evaluator below renders a template with all options that change the output: `namespace` and
  `preserveWhitespace` (compile option or `<svelte:options>`, `SvelteRender/RowsOptions.lean`),
  `preserveComments` and `fragments`. It uses the parts of blocks, components and snippets of
  `SvelteElements/Pkg22CustomRenderers03.lean` and the white space processing and namespaces of
  `SvelteRender/Unify*.lean`.

  As the implementation does, it creates the nodes of a fragment in two steps:

  * `skel` is the template of a fragment: its static texts, one space for each run with an expression
    tag, its comments, its regular elements with their static attributes, and an empty comment as the
    anchor of each other node. A `Creator` makes nodes from it: `mkHtml` parses its serialization
    (`fragments: "html"`), `mkTree` runs one DOM call for each node (`fragments: "tree"`);
  * `fill` goes through the created nodes and the source together: it sets the data of the dynamic
    texts and the dynamic attributes and renders the content of blocks at their anchors. It fails when
    the created nodes do not have the shape that it expects.

  The result is a tree of `T` with the namespace in the name of an element (`qn`). A mount and its updates
  are `runUI` on the trees of the steps, which keeps the identity of nodes.

  Outside the model (an error): directives, spreads and attachments on elements, dynamic `class` and
  `style`, an `xmlns` attribute of `svelte:element`, `noscript` and a `textarea` with dynamic content;
  `svelte:head` and the other special elements that render outside the tree are skipped as
  CleanFragmentNodes does (`renderHead` of `Pkg01SourceText12Parts.lean` renders the content of `svelte:head`).
-/
import SvelteElements.Pkg22CustomRenderers03Exact
import SvelteRender.RowsOptions
import SvelteSSR.RoundTrip

namespace SvelteElements.Pkg01SourceText12

open SvelteCore SvelteRender SvelteRender.Unify SvelteRender.BindEventsExt SvelteRender.Rows
open SvelteElements.Pkg22CustomRenderers03
open SvelteSSR (Str DNode serList parseHtml wfList lowerS Frame addKid)

set_option autoImplicit false

/-! ## Names -/

/-- The letter of a namespace in an encoded name. -/
def nsC : Ns → Char
  | .html => 'h'
  | .svg => 's'
  | .mathml => 'm'

/-- The name of an element of the tree: its namespace and its local name, which is ASCII lowercase in the
    HTML namespace (markup.element.lowercase). -/
def qn (ns : Ns) (name : Str) : String :=
  String.ofList (nsC ns :: ':' :: (if ns = .html then lowerS name else name))

/-- The name of the pseudo element that holds the markup of an HTML tag, whose nodes are created in the
    namespace. -/
def rawName (ns : Ns) : String := String.ofList ['r', ':', nsC ns]

/-- An attribute name in the namespace of its element. -/
def attrNm (ns : Ns) (name : String) : Str := if ns = .html then lowerS name.toList else name.toList

/-! ## Creating the nodes of a template -/

/-- A node of a template: `DNode` without listeners. -/
abbrev DN := DNode Unit

/-- How the nodes of a template are created, given the namespace of the fragment; `none` when this gives no
    fragment. -/
abbrev Creator := Ns → List DN → Option (List DN)

/-- `fragments: "html"`: the serialization of the template is parsed. The parser starts in HTML content,
    so the template of an SVG or MathML fragment is wrapped in an `svg` or `math` element and its
    children are taken. -/
def mkHtml : Creator := fun ns sk =>
  match ns with
  | .html => some (parseHtml (serList sk))
  | .svg => match (parseHtml (serList [DNode.element .svg SvelteSSR.svgName [] [] sk]) : List DN) with
    | [.element _ _ _ _ kids] => some kids
    | _ => none
  | .mathml => match (parseHtml (serList [DNode.element .mathml SvelteSSR.mathName [] [] sk]) : List DN) with
    | [.element _ _ _ _ kids] => some kids
    | _ => none

/-- One DOM call of `fragments: "tree"`: create an element and make it the current parent, set an attribute
    of it, append a text or a comment to it, or go back to its parent. -/
inductive DomOp where
  | open_ (ns : Ns) (name : Str)
  | attr (k v : Str)
  | text (d : Str)
  | comment (d : Str)
  | close
deriving Repr, DecidableEq

mutual
/-- The calls that create a node. -/
def domOps : DN → List DomOp
  | .text d => [.text d]
  | .comment d => [.comment d]
  | .element ns n as _ cs => .open_ ns n :: (as.map (fun a => .attr a.1 a.2) ++ (domOpsL cs ++ [.close]))
  | .raw _ => []
/-- `domOps` for a list. -/
def domOpsL : List DN → List DomOp
  | [] => []
  | t :: ts => domOps t ++ domOpsL ts
end

/-- One call on the open elements, innermost first; the last one is the document fragment. -/
def execOp : List (Frame Unit) → DomOp → List (Frame Unit)
  | st, .open_ ns n => ⟨ns, n, [], []⟩ :: st
  | fr :: st, .attr k v => { fr with attrs := fr.attrs ++ [(k, v)] } :: st
  | st, .text d => addKid (.text d) st
  | st, .comment d => addKid (.comment d) st
  | fr :: p :: st, .close => addKid fr.close (p :: st)
  | st, _ => st

/-- `fragments: "tree"`: the calls of the template are run on an empty document fragment. -/
def mkTree : Creator := fun _ sk =>
  match (domOpsL sk).foldl execOp [⟨.html, [], [], []⟩] with
  | [fr] => some fr.kids.reverse
  | _ => none

/-- Whether the HTML parser gives a template back as it is written (`wfList`): this depends on the elements,
    their nesting and their namespaces. -/
def tplOK (ns : Ns) (sk : List DN) : Bool :=
  match ns with
  | .html => wfList .html sk
  | .svg => wfList .html [DNode.element .svg SvelteSSR.svgName [] [] sk]
  | .mathml => wfList .html [DNode.element .mathml SvelteSSR.mathName [] [] sk]

/-- The creator that gives the template itself, and nothing when the HTML parser may change it. -/
def mkChk : Creator := fun ns sk => if tplOK ns sk then some sk else none

/-! ## Templates -/

variable {V : Type} (cfg : Cfg V) (co : CompileRun)

/-- The text of a run without an expression tag. -/
def staticRun : List TPart → Option Str
  | [] => some []
  | .text s :: ps => (staticRun ps).map (s.toList ++ ·)
  | .expr _ :: _ => none

/-- The static attributes of a start tag: those without a value or with a text (sec-applyattribute). -/
def statics (ns : Ns) : List AttrItem → List (Str × Str)
  | [] => []
  | .attribute a :: its => match Lower.avalOf a.value with
    | .bool => (attrNm ns a.name, []) :: statics ns its
    | .text s => (attrNm ns a.name, s.toList) :: statics ns its
    | _ => statics ns its
  | _ :: its => statics ns its

/-- The namespace of a regular element in a fragment of namespace `fns` (ns.element). -/
def regNs (f : FCtx) (fns : Ns) (e : Element) : Ns := elemNs e.name fns f.encl

/-- The content of a regular element as a part: its context, its parent, its scope and its nodes. -/
def kidPart (f : FCtx) (fns : Ns) (sc : EScope V) (e : Element) : Part V :=
  ⟨.br 0, f.inside e.name (regNs f fns e) (ofM (Markup.childNs e.name (clsU f.cls e.name e.children))),
    .regular e.name (clsU f.cls e.name e.children), sc, e.children⟩

/-- The namespace of the fragment of a part (sec-fragment-namespace). -/
def partNs (q : Part V) : Ns := fragNs q.f.cls q.f.inh q.par q.body

/-- The nodes of a part after white space processing (sec-cleanfragmentnodes). -/
def partNodes (q : Part V) : List Node := cleanC cfg q.f (partNs q) q.body

/-- The template of the nodes of a fragment. The first argument bounds the depth. -/
def skel : Nat → FCtx → Ns → List Node → List DN
  | 0, _, _, _ => []
  | _ + 1, _, _, [] => []
  | n + 1, f, fns, nd :: rest =>
    if isRun nd then
      DNode.text ((staticRun (runParts ((nd :: rest).takeWhile isRun))).getD [' ']) ::
        skel n f fns ((nd :: rest).dropWhile isRun)
    else (match nd with
      | .comment c => DNode.comment c.data.toList
      | .element e => if e.form == .regular then
          let q : Part V := kidPart f fns [] e
          DNode.element (regNs f fns e)
            (if regNs f fns e = .html then lowerS e.name.toList else e.name.toList)
            (statics (regNs f fns e) e.attributes) []
            (skel n (q.f.below (partNs q)) (partNs q) (partNodes cfg q))
        else DNode.comment []
      | _ => DNode.comment []) :: skel n f fns rest

/-! ## Attributes -/

/-- The attributes of a list of names and Strings, as items. -/
def strItems (as : List (Str × Str)) : List (String × V) :=
  as.map fun a => (String.ofList a.1, cfg.C.ofString (String.ofList a.2))

/-- The items that effects set after creation: an attribute whose value has an expression tag, unless it is
    nullish (attr.set.nullish), and an event attribute under `on:` and the event type. -/
def dynItems (ns : Ns) (sc : EScope V) : List AttrItem → R V (List (String × V))
  | [] => pure []
  | .attribute a :: its => do
    let one ← match Lower.avalOf a.value with
      | .bool | .text _ => pure []
      | .concat ps =>
        if a.name == "class" || a.name == "style" then throw (.model "unsupported: dynamic class or style")
        else do
          let s ← textRun cfg.C (vals sc) ps
          pure [(String.ofList (attrNm ns a.name), cfg.C.ofString s)]
      | .expr e =>
        if a.name == "class" || a.name == "style" then throw (.model "unsupported: dynamic class or style")
        else do
          let v ← cfg.C.eval (vals sc) e
          if isEvent a then pure [("on:" ++ String.ofList (a.name.toList.drop 2), v)]
          else if cfg.C.nullish v then pure []
          else do
            let s ← cfg.C.text v
            pure [(String.ofList (attrNm ns a.name), cfg.C.ofString s)]
    let r ← dynItems ns sc its
    pure (one ++ r)
  | _ :: _ => throw (.model "unsupported: directive, spread or attachment")

/-- Whether the client renders the content of a regular element in another way than node by node: `noscript`, which it
    creates empty (markup.element.noscript), and a `textarea` whose content is not static, which becomes its
    value. -/
def ownContent (e : Element) : Bool :=
  lowerS e.name.toList == "noscript".toList ||
    (lowerS e.name.toList == "textarea".toList && e.children.any fun n => match n with
      | .text _ => false
      | _ => true)

/-- `dynItems` of a regular element that is inside the model. -/
def regItems (ns : Ns) (sc : EScope V) (e : Element) : R V (List (String × V)) :=
  if ownContent e then throw (.model "unsupported: noscript, or a dynamic textarea") else dynItems cfg ns sc e.attributes

theorem regItems_ok {ns : Ns} {sc : EScope V} {e : Element} {d : List (String × V)} (h : regItems cfg ns sc e = .ok d) :
    dynItems cfg ns sc e.attributes = .ok d := by
  unfold regItems at h
  split at h
  · cases h
  · exact h

/-- The items of an element: the static attributes, then the dynamic ones. -/
def itemsOf (ns : Ns) (sc : EScope V) (its : List AttrItem) : R V (List (String × V)) := do
  let d ← dynItems cfg ns sc its
  pure (strItems cfg (statics ns its) ++ d)

/-- The data of the text of a run whose created node has the data `d`: `d` for a run without an expression
    tag, and otherwise the String that an effect sets. -/
def runText (sc : EScope V) (ps : List TPart) (d : Str) : R V String := match staticRun ps with
  | some _ => pure (String.ofList d)
  | none => textRun cfg.C (vals sc) ps

/-- Whether an element has an `xmlns` attribute. -/
def hasXmlns (its : List AttrItem) : Bool := (attrNamed "xmlns" its).isSome

/-! ## Rendering -/

/-- The parts of a block, render tag, component or boundary: `plan`, where the content of a component has
    the root context of its own source, that is, of the compile options and its own `<svelte:options>`. -/
def planO (f : FCtx) (fns : Ns) (sc : EScope V) (nd : Node) : R V (List (Part V)) := do
  let ps ← plan cfg f fns sc nd
  pure (match nd with
    | .element e => if e.form == .component then ps.map fun q => { q with f := rootCtxCo co q.body } else ps
    | _ => ps)

variable (mk : Creator)

mutual
/-- The content of a part (sec-instantiatefragment): the nodes of its template are created by `mk` and
    filled. The first argument bounds the depth. -/
def evF : Nat → Part V → R V (List (T V Unit))
  | 0, _ => throw (.model "recursion bound exhausted")
  | n + 1, q => do
    let sc ← fragSc cfg (q.f.resetC (partNs q)) q.sc q.body
    match mk (partNs q) (skel cfg n (q.f.below (partNs q)) (partNs q) (partNodes cfg q)) with
    | none => throw (.model "no template")
    | some made => fill n (q.f.below (partNs q)) (partNs q) sc 0 (partNodes cfg q) made

/-- The nodes of a fragment in a scope: the created nodes with their dynamic parts. -/
def fill : Nat → FCtx → Ns → EScope V → Nat → List Node → List DN → R V (List (T V Unit))
  | 0, _, _, _, _, _, _ => throw (.model "recursion bound exhausted")
  | _ + 1, _, _, _, _, [], [] => pure []
  | _ + 1, _, _, _, _, [], _ :: _ => throw (.model "template: more nodes than expected")
  | _ + 1, _, _, _, _, _ :: _, [] => throw (.model "template: fewer nodes than expected")
  | n + 1, f, fns, sc, i, nd :: rest, m :: ms =>
    if isRun nd then match m with
      | .text d => do
        let s ← runText cfg sc (runParts ((nd :: rest).takeWhile isRun)) d
        let tl ← fill n f fns sc (i + 1) ((nd :: rest).dropWhile isRun) ms
        pure (.text [.pos i] () s :: tl)
      | _ => throw (.model "template: a text was expected")
    else do
      let a ← fillNode n f fns sc nd m
      let tl ← fill n f fns sc (i + 1) rest ms
      pure (a.map (T.pre (.pos i)) ++ tl)

/-- One node of the source and the node that was created for it. -/
def fillNode : Nat → FCtx → Ns → EScope V → Node → DN → R V (List (T V Unit))
  | 0, _, _, _, _, _ => throw (.model "recursion bound exhausted")
  | n + 1, f, fns, sc, nd, m =>
    match nd, m with
    | .comment _, .comment d => pure [.comment [] () false (String.ofList d)]
    | .comment _, _ => throw (.model "template: a comment was expected")
    | .htmlTag t, .comment _ => do
      let v ← cfg.C.eval (vals sc) t.expr
      let s ← cfg.C.text v
      pure [.elem [] () (rawName fns) [("html", cfg.C.ofString s)] [], marker cfg]
    | .element e, m => match e.form with
      | .regular => match m with
        | .element ns name as _ made => do
          let d ← regItems cfg (regNs f fns e) sc e
          let q := kidPart f fns sc e
          let sc' ← fragSc cfg (q.f.resetC (partNs q)) sc e.children
          let kids ← fill n (q.f.below (partNs q)) (partNs q) sc' 0 (partNodes cfg q) made
          pure [.elem [] () (qn ns name) (strItems cfg as ++ d) kids]
        | _ => throw (.model "template: an element was expected")
      | .special .element =>
        if hasXmlns e.attributes then throw (.model "unsupported: xmlns of svelte:element") else do
        let v ← dynTag cfg sc e.attributes
        if cfg.C.truthy v then match cfg.C.string? v with
          | none => throw (.model "svelte:element: the tag is not a String")
          | some t => do
            let items ← itemsOf cfg f.seNs sc (e.attributes.filter notThis)
            let kids ← evF n ⟨.br 0, f.resetC f.seNs, .fixed f.seNs, sc, e.children⟩
            pure [.elem [.tag t] () (qn f.seNs t.toList) items kids, marker cfg]
        else pure [marker cfg]
      | _ => do
        let ps ← planO cfg co f fns sc nd
        let ts ← evParts (evF n) ps
        pure (ts ++ [marker cfg])
    | nd, _ => do
      let ps ← planO cfg co f fns sc nd
      let ts ← evParts (evF n) ps
      pure (ts ++ [marker cfg])
end

/-- The template of a component with its resolved options (sec-resolvecomponentoptions), in a scope. -/
def rootQ (src : List Node) (sc : EScope V) : Part V := ⟨.br 0, rootCtxCo co src, .rootLike, sc, src⟩

/-- **What a component renders** in a scope, with the compile options `co`, `cfg.preserveComments` and the
    creator `mk` of the option `fragments`. -/
def render (n : Nat) (src : List Node) (sc : EScope V) : R V (List (T V Unit)) :=
  evF cfg co mk n (rootQ co src sc)

/-- `render` in each scope of a run. -/
def renders (n : Nat) (src : List Node) : List (EScope V) → R V (List (List (T V Unit)))
  | [] => pure []
  | sc :: scs => do
    let t ← render cfg co mk n src sc
    let ts ← renders n src scs
    pure (t :: ts)

/-- A mount in the first scope and an update for each further one, under the node `p`: the calls, with the
    identities of the nodes, and the mounted tree. -/
def runO (n : Nat) (src : List Node) (scs : List (EScope V)) (p len : Nat) :
    R V (Res V (List (T V Nat))) := do
  let ts ← renders cfg co mk n src scs
  pure (runUI cfg p [] ts len)

/-! ## The server -/

/-- The namespace and the local name of an encoded name; `none` for the markup of an HTML tag. -/
def unqn (s : String) : Option (Ns × Str) := match s.toList with
  | 'h' :: ':' :: n => some (.html, n)
  | 's' :: ':' :: n => some (.svg, n)
  | 'm' :: ':' :: n => some (.mathml, n)
  | _ => none

/-- The attributes of an element in the server output: without the event attributes (attr.server.event). -/
def srvAttrs (items : List (String × V)) : List (Str × Str) :=
  items.flatMap fun p => match p.1.toList with
    | 'o' :: 'n' :: ':' :: _ => []
    | k => [(k, ((cfg.C.string? p.2).getD "").toList)]

mutual
/-- A node in the server output: an empty text gives nothing. -/
def srvT : T V Unit → List DN
  | .text _ _ s => if s.toList = [] then [] else [.text s.toList]
  | .comment _ _ _ d => [.comment d.toList]
  | .elem _ _ q items kids => match unqn q with
    | some (ns, n) => [.element ns n (srvAttrs cfg items) [] (srvL kids)]
    | none => [.raw (((items.head?.bind fun p => cfg.C.string? p.2).getD "").toList)]
/-- `srvT` for a list. -/
def srvL : List (T V Unit) → List DN
  | [] => []
  | t :: ts => srvT t ++ srvL ts
end

/-- The creator of the server: there is no template, the nodes are written in order. -/
def mkId : Creator := fun _ sk => some sk

/-- **The server output of a component** (sec-ssr): the serialization of what it renders. -/
def serverHtml (n : Nat) (src : List Node) (sc : EScope V) : R V Str := do
  let ts ← render cfg co mkId n src sc
  pure (serList (srvL cfg ts))

end SvelteElements.Pkg01SourceText12
