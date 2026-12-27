/-
  Annex D.6 (SvelteRender), render unification, part 2: the lowering that the subcommand `render`
  uses. It is the lowering of `SvelteRender/Lower.lean` with the static steps of chapter 02 taken
  from their models instead of the approximations of `Lower.lean`:

  * white space: CleanFragmentNodes (`cleanN`, `SvelteRender/UnifyWs.lean`, which is `cleanP`
    by `cleanN_proj`: `Markup.clean` with the step 7 of markup.whitespace.pre-newline), with step
    1 (comments, the nodes that do not render in place, the `title` elements of `svelte:head`),
    step 4 from the namespace of the fragment and the enclosing `text` elements, and step 7 (a
    leading line feed in `pre`);
  * namespaces: InferFragmentNamespace, ChildNamespace and ElementNamespace of
    `SvelteRender/BindEventsExtMarkup.lean` (`Markup.inferNs`, `Markup.childNs`,
    `Markup.elementNs`), over the classification IsSvgElement of sec-namespace-classification
    with its `a` and `title` rules (`isSvgEl`: ns.svg-a-title, ns.svg-a-children), and
    SvelteElementNamespace (sec-svelteelementnamespace) with its step 2;
  * `<svelte:options>` at run time (sec-svelteoptionsrecord, sec-compile-options-semantics): its
    `namespace` is the inherited namespace of the root fragment (ns.option,
    options.element.namespace-uri) and its `preserveWhitespace` preserves white space in every
    fragment (markup.whitespace.preserve-option);
  * render tags whose callee is a conditional expression whose branches are snippet identifiers or
    `null`/`undefined` (`{@render (c ? a : b)(x)}`, sec-renderrendertag): lowered to an `#if` block
    on the test whose branches render `a` and `b` (`condCall`); why this is the DOM and the
    identities of RenderRenderTag is argued, not proved, in sec-annex-d-render-unify-rcall.

  Everything else is as in `Lower.lean`. See spec/93-annex-d-formal/06-render.md,
  sec-annex-d-render-unify.
-/
import SvelteRender.UnifyWs

namespace SvelteRender.Unify

open SvelteCore SvelteRender.BindEventsExt

/-! ## Namespaces -/

/-- The namespaces of the model of sec-namespaces as those of `render` (sec-namespaces). -/
def ofM : Markup.Ns → Ns
  | .html => .html
  | .svg => .svg
  | .mathml => .mathml

/-- The namespaces of `render` as those of the model of sec-namespaces (sec-namespaces). -/
def toM : Ns → Markup.Ns
  | .html => .html
  | .svg => .svg
  | .mathml => .mathml

/-- What the classification of an element needs from its place (sec-namespace-classification):
    IsSvgElementByAncestry of the nearest enclosing regular element in the component (`anc`,
    `none` without one; found through blocks, snippet blocks, components and special elements),
    and whether the element has a nearest enclosing regular element in the sense of
    sec-content-restrictions (`crParent`; that walk stops at components, `svelte:element`,
    `svelte:fragment` and snippet blocks), and the classification that step 2.b.i of
    InferFragmentNamespace gives a `svelte:element` without a text `xmlns` attribute (`seCls`): its
    static namespace (sec-svelteelementnamespace), which for a `svelte:element` that the walk of step
    2.b reaches is the namespace of the `namespace` option (step 2.a or 3), since the walk descends
    into blocks only. -/
structure ClsCtx where
  anc : Option Bool := none
  crParent : Bool := false
  seCls : Markup.Cls := .html
  deriving Repr, DecidableEq

/-- IsSvgElementByAncestry (sec-issvgelement): an SVG element name, or `a` or `title` whose
    nearest enclosing regular element is an SVG element by ancestry (ns.svg-names, ns.svg-a-title). -/
def svgByAnc (anc : Option Bool) (name : String) : Bool :=
  Markup.svgNames.contains name || ((name == "a" || name == "title") && anc == some true)

/-- Whether a node is a regular element whose tag name is an SVG element name other than `svg`
    (sec-issvgelement step 2; such a child of an `a` element is an SVG element whatever its
    ancestry, since its nearest enclosing regular element is the `a` element). -/
def svgChild : Node → Bool
  | .element k => k.form == .regular && Markup.svgNames.contains k.name && k.name != "svg"
  | _ => false

/-- IsSvgElement (sec-issvgelement): by ancestry, or an `a` element without a nearest enclosing
    regular element in the sense of sec-content-restrictions with a child regular element, other
    than `svg`, that is an SVG element (ns.svg-a-children). -/
def isSvgEl (c : ClsCtx) (name : String) (children : List Node) : Bool :=
  svgByAnc c.anc name || (name == "a" && !c.crParent && children.any svgChild)

/-- The classification of a regular element (sec-namespace-classification): IsSvgElement, else
    IsMathMLElement (ns.mathml-names), else neither. -/
def clsU (c : ClsCtx) (name : String) (children : List Node) : Markup.Cls :=
  if isSvgEl c name children then .svg
  else if Markup.mathNames.contains name then .mathml else .html

/-- The context of the elements of the content of a regular element (sec-namespace-classification). -/
def ClsCtx.inside (c : ClsCtx) (name : String) : ClsCtx :=
  { anc := some (svgByAnc c.anc name), crParent := true, seCls := c.seCls }

/-- The classification of a namespace (sec-svelteelementnamespace): SVG as an SVG element, MathML as
    a MathML element, HTML as neither. -/
def clsOfNs : Ns → Markup.Cls
  | .html => .html
  | .svg => .svg
  | .mathml => .mathml

/-- A `svelte:element` as step 2.b.i of InferFragmentNamespace classifies it
    (sec-inferfragmentnamespace): by its static namespace (sec-svelteelementnamespace), from a text
    `xmlns` attribute (step 1) or else from `seCls` (steps 2.a and 3; an `xmlns` attribute whose value
    is not text does not count, as in step 1). -/
def seClsOf (c : ClsCtx) (e : Element) : Markup.Cls :=
  match e.attributes.findSome? (fun a => match a with
      | .attribute a => if a.name == "xmlns" then some a.value else none
      | _ => none) with
  | some v => match Lower.avalOf v with
    | .text t => if t == "http://www.w3.org/2000/svg" then .svg
        else if t == "http://www.w3.org/1998/Math/MathML" then .mathml else .html
    | _ => c.seCls
  | none => c.seCls

/-- The context of the content of a component, `svelte:element` or a snippet block: the ancestry
    goes through them, the content restrictions stop at them (sec-namespace-classification). -/
def ClsCtx.reset (c : ClsCtx) : ClsCtx := { c with crParent := false }

mutual
/-- The leaves that the walk of step 2.b of InferFragmentNamespace (sec-inferfragmentnamespace)
    reaches in a node: it descends into `if`, `each`, `await` and `key` blocks, not into elements;
    a `svelte:element` is classified by its static namespace (step 2.b.i, `seClsOf`). -/
def leavesN (c : ClsCtx) : Nat → Node → List Markup.Leaf
  | 0, _ => []
  | _ + 1, .text t => [.text t.data.toList]
  | _ + 1, .element e => match e.form with
    | .regular => [.elem (clsU c e.name e.children)]
    | .special .element => [.elem (seClsOf c e)]
    | _ => [.other]
  | n + 1, .ifBlock b =>
    (b.branches.flatMap fun br => leavesNL c n br.body) ++ leavesNL c n (b.alternate.getD [])
  | n + 1, .eachBlock b => leavesNL c n b.body ++ leavesNL c n (b.fallback.getD [])
  | n + 1, .awaitBlock b => leavesNL c n (b.pending.getD []) ++
      leavesNL c n ((b.thenClause.map (·.body)).getD []) ++
      leavesNL c n ((b.catchClause.map (·.body)).getD [])
  | n + 1, .keyBlock b => leavesNL c n b.body
  | _ + 1, _ => [.other]
/-- `leavesN` for a list of nodes (sec-inferfragmentnamespace). -/
def leavesNL (c : ClsCtx) : Nat → List Node → List Markup.Leaf
  | 0, _ => []
  | _ + 1, [] => []
  | n + 1, x :: xs => leavesN c n x ++ leavesNL c n xs
end

/-- A node of a fragment as InferFragmentNamespace sees it (sec-inferfragmentnamespace): a regular
    element with its tag name and classification, a block with the leaves of the walk, a text
    node, or another node. -/
def nnodeOf (c : ClsCtx) (fuel : Nat) : Node → Markup.NNode
  | .text t => .text t.data.toList
  | .element e => match e.form with
    | .regular => .elem e.name (clsU c e.name e.children)
    | .special .element => .block [.elem (seClsOf c e)]
    | _ => .other
  | n@(.ifBlock _) | n@(.eachBlock _) | n@(.awaitBlock _) | n@(.keyBlock _) => .block (leavesN c fuel n)
  | _ => .other

/-- The parent of a fragment (sec-inferfragmentnamespace): a regular element (with its tag name
    and its context), the component root or a component, snippet block or other parent of step 2,
    a block or `svelte:boundary` (step 3), or a parent whose fragment has a given namespace
    (`svelte:element`, its static namespace; `svelte:head`, HTML). -/
inductive PKind where
  | regular (name : String) (cls : Markup.Cls)
  | rootLike
  | block
  | fixed (ns : Ns)

/-- The namespace of a fragment (sec-fragment-namespace): InferFragmentNamespace(inherited,
    parent, nodes) (`Markup.inferNs`) for the parents of steps 1 to 3. -/
def fragNs (c : ClsCtx) (inh : Ns) (parent : PKind) (nodes : List Node) : Ns :=
  match parent with
  | .regular name cls => ofM (Markup.childNs name cls)
  | .rootLike => ofM (Markup.inferNs (toM inh) .rootLike (nodes.map (nnodeOf c 100000)))
  | .block => ofM (Markup.inferNs (toM inh) .block (nodes.map (nnodeOf c 100000)))
  | .fixed ns => ns

/-- ElementNamespace (sec-elementnamespace, ns.element, ns.svg-root-element, ns.nested-foreign):
    `encl` is the name of the nearest enclosing regular element of the element in its component. -/
def elemNs (name : String) (fns : Ns) (encl : Option String) : Ns :=
  ofM (Markup.elementNs name (toM fns) encl.isSome (encl == some "annotation-xml"))

/-! ## The lowering -/

/-- The context of a fragment for the lowering (sec-annex-d-render-unify): the inherited namespace
    (the namespace of the enclosing fragment), the classification context, the name of the nearest
    enclosing regular element in the component (`encl`, ElementNamespace), the static namespace
    that a `svelte:element` would take here (step 2 of SvelteElementNamespace, `seNs`), the
    namespace of the `namespace` option (`optNs`), whether white space is preserved (inside `pre`
    or `textarea`, or `preserveWhitespace`), whether the parent element or an enclosing regular
    element is a `text` element (`inText`, step 4.a of CleanFragmentNodes), whether the parent is a
    `pre` or `textarea` element (step 7) and whether it is one of the elements of step 4.b. -/
structure FCtx where
  inh : Ns := .html
  cls : ClsCtx := {}
  encl : Option String := none
  seNs : Ns := .html
  optNs : Ns := .html
  preserve : Bool := false
  inText : Bool := false
  parentPre : Bool := false
  removableParent : Bool := false

/-- The context of white space processing of a fragment (sec-cleanfragmentnodes): step 4 from the
    namespace of the fragment and the enclosing `text` elements (markup.whitespace.removable,
    markup.whitespace.svg-text). Comments are not preserved (the compile option
    `preserveComments` is not read). -/
def wctx (f : FCtx) (fns : Ns) : Markup.WCtx :=
  { preserved := f.preserve, preserveComments := false,
    removable := (fns == .svg && !f.inText) || f.removableParent, parentPre := f.parentPre }

/-- The context of the fragments below a node that is not a regular element (blocks, boundaries):
    the inherited namespace is the namespace of the fragment of the node; the parent is not an
    element (sec-cleanfragmentnodes steps 4.b and 7). -/
def FCtx.below (f : FCtx) (fns : Ns) : FCtx :=
  { f with inh := fns, parentPre := false, removableParent := false }

/-- The context of the content of a component, of a snippet block or of `svelte:element`
    (sec-namespace-classification, sec-svelteelementnamespace step 2.a). -/
def FCtx.resetC (f : FCtx) (fns : Ns) : FCtx :=
  { f.below fns with cls := f.cls.reset, seNs := f.optNs }

/-- The context of the content of a regular element named `name`, created in the namespace `ens`
    (sec-namespace-classification, sec-svelteelementnamespace step 2.b and 2.c,
    sec-cleanfragmentnodes). -/
def FCtx.inside (f : FCtx) (name : String) (ens fns : Ns) : FCtx where
  inh := fns
  cls := ClsCtx.inside f.cls name
  encl := some name
  seNs := if name == "foreignObject" then .html else ens
  optNs := f.optNs
  preserve := f.preserve || name == "pre" || name == "textarea"
  inText := f.inText || name == "text"
  parentPre := name == "pre" || name == "textarea"
  removableParent := ["select", "datalist", "table", "tbody", "thead", "tfoot", "tr",
    "colgroup"].contains name

/-- A render tag as the lowering reads it (sec-renderrendertag): a call of a snippet identifier,
    or a call of a conditional expression whose branches are snippet identifiers or nullish
    (`none`). -/
inductive RCall where
  | ident (f : String) (args : List Js) (opt : Bool)
  | cond (test : Js) (a b : Option String) (args : List Js) (opt : Bool)

/-- The end of a balanced group that starts after an opening parenthesis, skipping strings
    (sec-renderrendertag): the content of the group and what follows it. -/
def groupEnd : Nat → Nat → Option Char → List Char → List Char → Option (List Char × List Char)
  | 0, _, _, _, _ => none
  | _ + 1, _, _, [], _ => none
  | n + 1, d, some q, c :: cs, acc =>
    if c == '\\' then match cs with
      | x :: r => groupEnd n d (some q) r (x :: c :: acc)
      | [] => none
    else groupEnd n d (if c == q then none else some q) cs (c :: acc)
  | n + 1, d, none, c :: cs, acc =>
    if c == '"' || c == '\'' || c == '`' then groupEnd n d (some c) cs (c :: acc)
    else if c == '(' || c == '[' || c == '{' then groupEnd n (d + 1) none cs (c :: acc)
    else if c == ')' || c == ']' || c == '}' then
      (if d == 0 then (if c == ')' then some (acc.reverse, cs) else none)
       else groupEnd n (d - 1) none cs (c :: acc))
    else groupEnd n d none cs (c :: acc)

/-- The positions of a character at depth 0, outside strings (sec-renderrendertag). -/
def topSplit (target : Char) : Nat → Nat → Option Char → List Char → List Char →
    Option (List Char × List Char)
  | 0, _, _, _, _ => none
  | _ + 1, _, _, [], _ => none
  | n + 1, d, some q, c :: cs, acc =>
    if c == '\\' then match cs with
      | x :: r => topSplit target n d (some q) r (x :: c :: acc)
      | [] => none
    else topSplit target n d (if c == q then none else some q) cs (c :: acc)
  | n + 1, d, none, c :: cs, acc =>
    if c == '"' || c == '\'' || c == '`' then topSplit target n d (some c) cs (c :: acc)
    else if c == '(' || c == '[' || c == '{' then topSplit target n (d + 1) none cs (c :: acc)
    else if c == ')' || c == ']' || c == '}' then topSplit target n (d - 1) none cs (c :: acc)
    else if d == 0 && c == target && (target != '?' ||
        (match cs with | '.' :: _ | '?' :: _ => false | _ => true) &&
        (match acc with | '?' :: _ => false | _ => true)) then
      some (acc.reverse, cs)
    else topSplit target n d none cs (c :: acc)

/-- Whether a String is an identifier, for the snippet names of a conditional callee
    (sec-renderrendertag): letters, digits, `_` and `$`, not starting with a digit (ASCII and
    Unicode letters as `Char.isAlpha` reads them; not ECMAScript IdentifierName). -/
def isIdentS (s : String) : Bool :=
  match s.toList with
  | [] => false
  | c :: cs => (c.isAlpha || c == '_' || c == '$') && cs.all (fun c => c.isAlphanum || c == '_' || c == '$')

/-- A branch of a conditional callee: a snippet identifier, or `none` for `null` or `undefined`
    (sec-renderrendertag step 3.b). -/
def branchOf (s : String) : Option (Option String) :=
  let t := s.trimAscii.toString
  if t == "null" || t == "undefined" then some none
  else if isIdentS t then some (some t) else none

/-- A render tag whose callee is `(test ? a : b)` (sec-renderrendertag): the test, the branches,
    and the arguments and optional chain read by the parser of identifier calls `rc` on the rest
    of the call. -/
def condCall (rc : Js → Option (String × List Js × Bool)) (js : Js) : Option RCall := do
  let cs := js.text.trimAscii.toString.toList
  let rest ← match cs with
    | '(' :: r => some r
    | _ => none
  let (inner, after) ← groupEnd (cs.length + 1) 0 none rest []
  let (test, branches) ← topSplit '?' (inner.length + 1) 0 none inner []
  let (a, b) ← topSplit ':' (branches.length + 1) 0 none branches []
  let ba ← branchOf (String.ofList a)
  let bb ← branchOf (String.ofList b)
  let (_, args, opt) ← rc { js with text := "f" ++ String.ofList after }
  pure (.cond { js with text := (String.ofList test).trimAscii.toString } ba bb args opt)

/-- The render call of a render tag (sec-renderrendertag): an identifier callee by `rc`, else a
    conditional callee (`condCall`). -/
def readCall (rc : Js → Option (String × List Js × Bool)) (js : Js) : Option RCall :=
  match rc js with
  | some (f, args, opt) => some (.ident f args opt)
  | none => condCall rc js

/-- The lowering of a render tag with a conditional callee (sec-renderrendertag): an `#if` block on
    the test whose branches render the snippet of each branch (render.renders,
    render.callee-change); a nullish branch renders nothing for an optional call
    (render.optional) and is outside the model otherwise (render.nullish). The same identifier in
    both branches is the same snippet, which RenderRenderTag keeps: a plain render tag. -/
def condNodes (test : Js) (a b : Option String) (args : List Js) (opt : Bool) :
    Except String (List RNode) := do
  let br : Option String → Except String (List RNode)
    | some f => pure [.render f args opt]
    | none => if opt then pure [] else throw "unsupported: a non-optional render tag with a nullish callee"
  if a.isSome && a == b then br a
  else do
    let ca ← br a
    let cb ← br b
    pure [.ifb test ca cb]

/-- Whether a node is a `title` element (sec-cleanfragmentnodes step 1: the `title` elements of
    `svelte:head` do not render in place). -/
def isTitleNode : Node → Bool
  | .element e => e.form == .regular && e.name == "title"
  | _ => false

/-! ## Component elements -/

/-- Whether a node is an element with an attribute named `slot`, which a component element passes to
    a legacy named slot (Annex B, sec-snippets-children-content). -/
def hasSlotAttr : Node → Bool
  | .element e => e.attributes.any fun a => match a with
    | .attribute a => a.name == "slot"
    | _ => false
  | _ => false

/-- Whether a direct child of a component element makes the element pass its content as the prop
    `children` (sec-createcomponentprops step 5): not a snippet block (a prop of its own,
    component.props.snippets), not a comment, and not a text node that consists of children white
    space (component.props.children-absent) unless white space is preserved
    (component.props.children-preserve-whitespace). Const, declaration and debug tags count. -/
def isContentN (preserve : Bool) : Node → Bool
  | .snippetBlock _ | .comment _ => false
  | .text t => preserve || !t.data.toList.all Lower.isWs
  | _ => true

/-- Whether an item of a start tag is an attribute with the given name (sec-attributes-syntax). -/
def isAttrNamed (name : String) : AttrItem → Bool
  | .attribute a => a.name == name
  | _ => false

/-- Whether a component element passes its content as the prop `children`
    (sec-createcomponentprops step 5): the content has a node that counts (`isContentN`), and the
    element has no attribute named `children` (component.props.children-attribute). -/
def passesContent (preserve : Bool) (attrs : List AttrItem) (children : List Node) : Bool :=
  children.any (isContentN preserve) && !attrs.any (isAttrNamed "children")

/-- What the lowering of a component element does not model (Annex D.6): a component that is not
    in the program, and content for legacy named slots. -/
def checkComp (comps : List String) (e : Element) : Except String Unit :=
  if !comps.contains e.name then throw s!"unknown component {e.name}"
  else if e.children.any hasSlotAttr then throw "unsupported: a slot attribute in the content of a component"
  else pure ()

/-- The attribute props of a component element, in source order (sec-createcomponentprops step 2.b).
    `bind:`, `on:` and `let:` directives, spread attributes and custom properties are outside the
    model (Annex D.6); an attachment is a Symbol-keyed prop, which a component without rest props
    never reads. -/
def compProps : List AttrItem → Except String (List (String × AVal))
  | [] => pure []
  | .attribute a :: as =>
    if a.name.startsWith "--" then throw s!"unsupported: the custom property {a.name} on a component"
    else do
      let r ← compProps as
      pure ((a.name, Lower.avalOf a.value) :: r)
  | .attach _ _ :: as => compProps as
  | .directive d :: _ => throw s!"unsupported: directive {d.name} on a component"
  | .spread _ _ :: _ => throw "unsupported: spread props"

section
variable (comps : List String) (renderCall : Js → Option (String × List Js × Bool))

open Lower in
mutual
/-- Lower a fragment (sec-instantiatefragment step 1): its namespace (sec-fragment-namespace),
    white space processing (`cleanN`, sec-cleanfragmentnodes), then the nodes. -/
def lowerFragU : Nat → FCtx → PKind → List Node → LM (List RNode)
  | 0, _, _, _ => throw "lowering bound exhausted"
  | n + 1, f, parent, nodes => do
    let fns := fragNs f.cls f.inh parent nodes
    let snips := nodes.filterMap fun nd => match nd with
      | .snippetBlock b => some b
      | _ => none
    let mut group : List (String × Nat) := []
    for b in snips do
      let sid ← alloc
      group := group ++ [(b.name.name, sid)]
    let decls ← lowerDeclsU n (f.resetC fns) group nodes
    let specials ← lowerSpecialsU n f nodes
    let cleaned := cleanN (wctx f fns) nodes
    let body ← lowerRunsU n (f.below fns) fns cleaned
    pure (decls ++ specials ++ body)

/-- `svelte:window`, `svelte:document`, `svelte:body` and `svelte:head`, as in `Lower.lean`; the
    `title` elements of `svelte:head` are not part of its white space processing
    (sec-cleanfragmentnodes step 1) and come after its other content. -/
def lowerSpecialsU : Nat → FCtx → List Node → LM (List RNode)
  | 0, _, _ => throw "lowering bound exhausted"
  | _ + 1, _, [] => pure []
  | n + 1, f, nd :: rest => do
    let tail ← lowerSpecialsU n f rest
    match nd with
    | .element e => match e.form with
      | .special .window => do
        let a ← lowerTargetAttrs e.attributes
        pure (.element .html "svelte:window" a [] :: tail)
      | .special .document => do
        let a ← lowerTargetAttrs e.attributes
        pure (.element .html "svelte:document" a [] :: tail)
      | .special .body => do
        let a ← lowerTargetAttrs e.attributes
        pure (.element .html "svelte:body" a [] :: tail)
      | .special .head => do
        -- SvelteElementNamespace step 2 does not stop at `svelte:head`, which is at the root of
        -- the component, so step 3 gives the `namespace` option (sec-svelteelementnamespace)
        let hc : ClsCtx := { seCls := clsOfNs f.optNs }
        let hf : FCtx := { cls := hc, optNs := f.optNs, seNs := f.optNs, preserve := f.preserve }
        let kids ← lowerFragU n hf (.fixed .html) (e.children.filter (fun c => !isTitleNode c))
        let titles ← lowerRunsU n hf .html (e.children.filter isTitleNode)
        pure (.element .html "svelte:head" [] (kids ++ titles) :: tail)
      | _ => pure tail
    | _ => pure tail

/-- Const tags and snippet blocks (sec-annex-d-render-core); a snippet body is a fragment whose
    parent is a snippet block (sec-inferfragmentnamespace step 2). -/
def lowerDeclsU : Nat → FCtx → List (String × Nat) → List Node → LM (List RNode)
  | 0, _, _, _ => throw "lowering bound exhausted"
  | _ + 1, _, _, [] => pure []
  | n + 1, f, group, nd :: rest => do
    let tail ← lowerDeclsU n f group rest
    match nd with
    | .constTag t => pure (.constTag t.pattern t.init :: tail)
    | .snippetBlock b =>
      let sid := (group.lookup b.name.name).getD 0
      let body ← lowerFragU n f .rootLike b.body
      register sid { params := paramsOf b.parameters, body := body, group := group }
      pure (.snippet b.name.name sid :: tail)
    | _ => pure tail

/-- Text runs (sec-expression-tag-runtime) and the other nodes, in order; `fns` is the namespace
    of the fragment. -/
def lowerRunsU : Nat → FCtx → Ns → List Node → LM (List RNode)
  | 0, _, _, _ => throw "lowering bound exhausted"
  | _ + 1, _, _, [] => pure []
  | n + 1, f, fns, nodes@(nd :: rest) =>
    match nd with
    | .text _ | .expressionTag _ =>
      let run := nodes.takeWhile (fun x => match x with | .text _ | .expressionTag _ => true | _ => false)
      let after := nodes.drop run.length
      let parts := run.filterMap fun x => match x with
        | .text t => some (TPart.text t.data)
        | .expressionTag t => some (TPart.expr t.expr)
        | _ => none
      do
        let tail ← lowerRunsU n f fns after
        pure (.text parts :: tail)
    | _ => do
      let r ← lowerNodeU n f fns nd
      let tail ← lowerRunsU n f fns rest
      pure (r ++ tail)

/-- One node that renders in place (sec-annex-d-render-core); `fns` is the namespace of its
    fragment. -/
def lowerNodeU : Nat → FCtx → Ns → Node → LM (List RNode)
  | 0, _, _, _ => throw "lowering bound exhausted"
  | n + 1, f, fns, nd =>
    match nd with
    | .htmlTag t => pure [.html t.expr]
    | .renderTag t => match readCall renderCall t.expr with
      | some (.ident fn args opt) => pure [.render fn args opt]
      | some (.cond test a b args opt) => match condNodes test a b args opt with
        | .ok r => pure r
        | .error m => throw m
      | none => throw s!"unsupported render tag {t.expr.text}"
    | .ifBlock b => do
      let alt ← match b.alternate with
        | some a => lowerFragU n f .block a
        | none => pure []
      let r ← b.branches.foldrM (fun br acc => do
        let body ← lowerFragU n f .block br.body
        pure [RNode.ifb br.test body acc]) alt
      pure r
    | .eachBlock b => do
      let body ← lowerFragU n f .block b.body
      let fb ← match b.fallback with
        | some x => lowerFragU n f .block x
        | none => pure []
      pure [.each b.expression b.context (b.index.map (·.name)) b.key body fb]
    | .keyBlock b => do
      let body ← lowerFragU n f .block b.body
      pure [.key b.expression body]
    | .awaitBlock b => do
      let pend ← match b.pending with
        | some p => lowerFragU n f .block p
        | none => pure []
      let (tp, tb) ← match b.thenClause with
        | some c => do pure (c.pattern, ← lowerFragU n f .block c.body)
        | none => pure (none, [])
      let (cp, cb, hasCatch) ← match b.catchClause with
        | some c => do pure (c.pattern, ← lowerFragU n f .block c.body, true)
        | none => pure (none, [], false)
      pure [.await b.expression pend tp tb cp cb hasCatch]
    | .element e => match e.form with
      | .regular => do
        let cls := clsU f.cls e.name e.children
        let ens := elemNs e.name fns f.encl
        let tag := if ens == .html then e.name.toLower else e.name
        checkBindings e.name e.attributes
        let attrs ← lowerAttrs e.attributes
        let kids ← lowerFragU n (f.inside e.name ens (ofM (Markup.childNs e.name cls)))
          (.regular e.name cls) e.children
        pure [.element ens tag attrs kids]
      | .component => do
        checkComp comps e
        let props ← compProps e.attributes
        let snips := e.children.filterMap fun nd => match nd with
          | .snippetBlock b => some b
          | _ => none
        let mut group : List (String × Nat) := []
        for b in snips do
          let sid ← alloc
          group := group ++ [(b.name.name, sid)]
        let fc := f.resetC fns
        let _ ← lowerDeclsU n fc group e.children
        if passesContent f.preserve e.attributes e.children then
          let rest := e.children.filter (fun nd => match nd with | .snippetBlock _ => false | _ => true)
          let sid ← alloc
          let body ← lowerFragU n fc .rootLike rest
          register sid { params := none, body := body, group := group }
          -- the content replaces a snippet block named `children` (snippet.props.children-override)
          pure [.comp e.name props (group.filter (fun g => g.1 != "children") ++ [("children", sid)])]
        else pure [.comp e.name props group]
      | .special .element => do
        let tagE ← match e.attributes.findSome? (fun a => match a with
            | .attribute a => if a.name == "this" then a.value.singleExpression? else none
            | _ => none) with
          | some t => pure t
          | none => throw "svelte:element: the tag must be an expression"
        -- SvelteElementNamespace (sec-svelteelementnamespace): a text `xmlns` (step 1), else the
        -- namespace of step 2 (`f.seNs`)
        let xmlns := e.attributes.findSome? (fun a => match a with
          | .attribute a => if a.name == "xmlns" then some a.value else none
          | _ => none)
        let sns ← match xmlns with
          | none => pure f.seNs
          | some v => match avalOf v with
            | .text t => pure (if t == "http://www.w3.org/2000/svg" then Ns.svg
                else if t == "http://www.w3.org/1998/Math/MathML" then Ns.mathml else Ns.html)
            | _ => throw "unsupported: an xmlns expression on svelte:element"
        checkBindings "svelte:element" e.attributes
        let attrs ← lowerAttrs (e.attributes.filter (fun a => match a with
          | .attribute a => a.name != "this"
          | _ => true))
        let kids ← lowerFragU n { f.resetC sns with seNs := sns } (.fixed sns) e.children
        pure [.dynamic sns tagE attrs kids]
      | .special .boundary => do
        if !e.attributes.isEmpty then throw "unsupported: attributes of svelte:boundary"
        let snips := e.children.filterMap fun nd => match nd with
          | .snippetBlock b => some b
          | _ => none
        let mut group : List (String × Nat) := []
        for b in snips do
          let sid ← alloc
          group := group ++ [(b.name.name, sid)]
        let _ ← lowerDeclsU n (f.resetC fns) group e.children
        let rest := e.children.filter (fun nd => match nd with
          | .snippetBlock b => b.name.name != "failed" && b.name.name != "pending"
          | _ => true)
        let kids ← lowerFragU n f .block rest
        pure [.boundary (group.lookup "failed") kids]
      | _ => throw s!"unsupported element {e.name}"
    | _ => throw "unsupported node"
end

end

/-! ## `<svelte:options>` at run time -/

/-- The fields of the options record (SvelteOptionsRecord, sec-svelteoptionsrecord) that change
    the DOM that the client creates: `namespace` and `preserveWhitespace`. -/
structure RunOptions where
  ns : Ns := .html
  preserveWhitespace : Bool := false

/-- The static value of an option attribute that the model reads (StaticOptionValue,
    sec-staticoptionvalue): `true` without a value, the text of a text value, the Boolean of a
    single expression `true` or `false`. -/
def staticOpt : AttrValue → Option (Sum Bool String)
  | .boolean => some (.inl true)
  | .chunks _ [] => some (.inl true)
  | .chunks _ [.text _ d _] => some (.inr d)
  | v => match v.singleExpression? with
    | some e => let t := e.text.trimAscii.toString
      if t == "true" then some (.inl true) else if t == "false" then some (.inl false) else none
    | none => none

/-- The options of the `<svelte:options>` element of a template (sec-svelteoptionsrecord step 2.c
    and 2.d, options.element.namespace-uri); other attributes do not change the DOM of the
    client in the model. -/
def runOptions (fragment : List Node) : RunOptions :=
  let attrs := fragment.flatMap fun nd => match nd with
    | .element e => if e.form == .options then e.attributes else []
    | _ => []
  attrs.foldl (fun o it => match it with
    | .attribute a =>
      if a.name == "namespace" then match staticOpt a.value with
        | some (.inr "svg") | some (.inr "http://www.w3.org/2000/svg") => { o with ns := .svg }
        | some (.inr "mathml") | some (.inr "http://www.w3.org/1998/Math/MathML") =>
          { o with ns := .mathml }
        | _ => { o with ns := .html }
      else if a.name == "preserveWhitespace" then match staticOpt a.value with
        | some (.inl b) => { o with preserveWhitespace := b }
        | _ => o
      else o
    | _ => o) {}

/-- Lower the template of a component (sec-instantiatefragment): the root fragment, whose inherited
    namespace is the `namespace` option (ns.option) and whose white space is preserved with the
    `preserveWhitespace` option (markup.whitespace.preserve-option). -/
def lowerComponent (comps : List String) (renderCall : Js → Option (String × List Js × Bool))
    (fragment : List Node) : Lower.LM (List RNode) :=
  let o := runOptions fragment
  lowerFragU comps renderCall 100000
    { inh := o.ns, cls := { seCls := clsOfNs o.ns }, seNs := o.ns, optNs := o.ns,
      preserve := o.preserveWhitespace }
    .rootLike fragment

end SvelteRender.Unify
