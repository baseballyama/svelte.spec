/-
  Annex D.8 (SvelteStyle), work package 17-styling-12: `style` elements inside the template
  (sec-nested-style-elements), from the abstract syntax of the components to the document.

  * `lowFrag` lowers a template to the core language of `SvelteRender`, which `mount`, `update` (the client) and
    `ssrTree` (the server) run: white space processing (`cleanN`), namespaces and attributes are those of
    `render`, and the content of an element named exactly `style` or `script` is one text with its raw text
    (sec-raw-text-elements), without white space processing.
  * `inHead`, `inBody` read the contents of the `style` elements of a document, in tree order
    (css.nested-style.as-is).
  * `ShowsF` says which `style` elements of the source a fragment shows in a scope, and with which contents: a
    relation on the abstract syntax alone, which follows the blocks and the components (css.nested-style.lifecycle).

  The theorems are in `Pkg17Styling12Shows.lean` (the document of every instance has exactly the contents that
  `ShowsF` gives), `Pkg17Styling12Source.lean` (from the source text), `Pkg17Styling12Server.lean` and
  `Pkg17Styling12Scope.lean` (css.scope.mark-stable). See spec/93-annex-d-formal/08-style.md.
-/
import SvelteRender.Pkg02Markup08
import SvelteRender.Semantics
import SvelteRender.Events

namespace SvelteStyle.Pkg17Styling12

open SvelteCore SvelteRender SvelteRender.Unify SvelteRender.Lower SvelteRender.BindEventsExt
open SvelteRender.Pkg02Markup08 (localName rawOf scriptKids isRun partsOf)

/-! ## From the template to the core language -/

/-- The nodes that this model leaves out: snippet blocks and render tags, declarations, HTML tags
    (their markup could contain `style` elements that are not in the template), and the special elements other
    than `svelte:head`. A template with one is rejected. -/
def leftOut : Node → Bool
  | .text _ | .comment _ | .expressionTag _ | .ifBlock _ | .eachBlock _ | .keyBlock _ | .awaitBlock _ => false
  | .element e => match e.form with
    | .regular | .component | .special .head => false
    | _ => true
  | _ => true

/-- A `<svelte:head>` element (sec-svelte-head). -/
def isHead : Node → Bool
  | .element e => match e.form with
    | .special .head => true
    | _ => false
  | _ => false

/-- Whether the content of an element is raw text (sec-raw-text-elements): an element named exactly `style` or
    `script`. -/
def isRaw (name : String) : Bool := name == "style" || name == "script"

mutual
/-- Lower a fragment (sec-instantiatefragment): its `svelte:head` elements first, as pseudo-elements
    (svelte-head.client.insert), then the nodes that CleanFragmentNodes gives (`cleanN`), in order. -/
def lowFrag : Nat → FCtx → PKind → List Node → Except String (List RNode)
  | 0, _, _, _ => throw "lowering bound exhausted"
  | n + 1, f, parent, nodes => do
    if nodes.any leftOut then throw "unsupported node"
    let heads ← lowHeads n nodes
    let body ← lowRuns n (f.below (fragNs f.cls f.inh parent nodes)) (fragNs f.cls f.inh parent nodes)
      (cleanN (wctx f (fragNs f.cls f.inh parent nodes)) nodes)
    pure (heads ++ body)

/-- The `svelte:head` elements of a fragment (sec-svelte-head). -/
def lowHeads : Nat → List Node → Except String (List RNode)
  | 0, _ => throw "lowering bound exhausted"
  | _ + 1, [] => pure []
  | n + 1, nd :: rest => do
    let tail ← lowHeads n rest
    match nd with
    | .element e => match e.form with
      | .special .head => do
        let kids ← lowFrag n {} .rootLike e.children
        pure (.element .html "svelte:head" [] kids :: tail)
      | _ => pure tail
    | _ => pure tail

/-- Text runs (sec-expression-tag-runtime) and the other nodes, in order (markup.fragment.order). -/
def lowRuns : Nat → FCtx → Ns → List Node → Except String (List RNode)
  | 0, _, _, _ => throw "lowering bound exhausted"
  | _ + 1, _, _, [] => pure []
  | n + 1, f, fns, nd :: rest =>
    if isRun nd then do
      let tail ← lowRuns n f fns (rest.dropWhile isRun)
      pure (.text (partsOf (nd :: rest.takeWhile isRun)) :: tail)
    else do
      let r ← lowNode n f fns nd
      let tail ← lowRuns n f fns rest
      pure (r ++ tail)

/-- One node that renders in place (sec-instantiatefragment step 2.a). The content of an element with raw text is
    one text with that raw text, white space included (css.nested-style.as-is, css.nested-style.raw-text,
    markup.element.script); that of any other element is a fragment. An element named, say, `STYLE`, whose content
    is not raw text but which makes a `style` element in the DOM, is left out. -/
def lowNode : Nat → FCtx → Ns → Node → Except String (List RNode)
  | 0, _, _, _ => throw "lowering bound exhausted"
  | n + 1, f, fns, nd =>
    match nd with
    | .ifBlock b => do
      let alt ← lowFrag n f .block (b.alternate.getD [])
      lowBranches n f b.branches alt
    | .eachBlock b => do
      let body ← lowFrag n f .block b.body
      let fb ← lowFrag n f .block (b.fallback.getD [])
      pure [.each b.expression b.context (b.index.map (·.name)) b.key body fb]
    | .keyBlock b => do
      let body ← lowFrag n f .block b.body
      pure [.key b.expression body]
    | .awaitBlock b => do
      let pend ← lowFrag n f .block (b.pending.getD [])
      let tb ← lowFrag n f .block ((b.thenClause.map (·.body)).getD [])
      let cb ← lowFrag n f .block ((b.catchClause.map (·.body)).getD [])
      pure [.await b.expression pend (b.thenClause.bind (·.pattern)) tb (b.catchClause.bind (·.pattern)) cb
        b.catchClause.isSome]
    | .element e => match e.form with
      | .regular =>
        if isSpecialTag (localName e.name (elemNs e.name fns f.encl)) ||
            localName e.name (elemNs e.name fns f.encl) == "noscript" ||
            (localName e.name (elemNs e.name fns f.encl) == "style" && e.name != "style") then
          throw "unsupported element"
        else do
          checkBindings e.name e.attributes
          let attrs ← lowerAttrs e.attributes
          let kids ← if isRaw e.name then pure (scriptKids e.children)
            else (lowFrag n
              (f.inside e.name (elemNs e.name fns f.encl)
                (ofM (Markup.childNs e.name (clsU f.cls e.name e.children))))
              (.regular e.name (clsU f.cls e.name e.children)) e.children)
          pure [.element (elemNs e.name fns f.encl) (localName e.name (elemNs e.name fns f.encl)) attrs kids]
      | .component =>
        if !e.children.isEmpty then throw "unsupported: content of a component element"
        else do
          let props ← compProps e.attributes
          pure [.comp e.name props []]
      | _ => throw "unsupported element"
    | _ => throw "unsupported node"

/-- The branches of an if block, an `{:else if}` branch in the alternative of the branch before it
    (sec-createifblock). -/
def lowBranches : Nat → FCtx → List IfBranch → List RNode → Except String (List RNode)
  | 0, _, _, _ => throw "lowering bound exhausted"
  | _ + 1, _, [], alt => pure alt
  | n + 1, f, br :: brs, alt => do
    let rest ← lowBranches n f brs alt
    let body ← lowFrag n f .block br.body
    pure [.ifb br.test body rest]
end

/-- The declaration of a component: its props with their default values, and its template. -/
abbrev Decl := List (String × Option Js) × List Node

/-- Lower the template of a component (sec-instantiatefragment), with the options of `<svelte:options>`. -/
def lowComponent (nodes : List Node) : Except String (List RNode) :=
  lowFrag 100000
    { inh := (runOptions nodes).ns, cls := { seCls := clsOfNs (runOptions nodes).ns },
      seNs := (runOptions nodes).ns, optNs := (runOptions nodes).ns,
      preserve := (runOptions nodes).preserveWhitespace } .rootLike nodes

/-- The components of a program, lowered one by one (sec-annex-d-render-core). -/
def lowComps : List (String × Decl) → Except String (List (String × CompDef))
  | [] => pure []
  | (name, d) :: rest => do
    let body ← lowComponent d.2
    let tail ← lowComps rest
    pure ((name, { props := d.1, body := body }) :: tail)

mutual
/-- The nodes that the lowering makes: text runs, elements, `svelte:head`, if, each, key and await blocks, and component
    elements whose component is in the program (component.name.capitalized). -/
def plainP (P : Prog) : RNode → Bool
  | .text _ => true
  | .element _ _ _ cs => plainPL P cs
  | .ifb _ c a => plainPL P c && plainPL P a
  | .each _ _ _ _ b f => plainPL P b && plainPL P f
  | .key _ b => plainPL P b
  | .await _ p _ t _ c _ => plainPL P p && plainPL P t && plainPL P c
  | .comp name _ _ => (P.comp name).isSome
  | _ => false
/-- `plainP` for a fragment. -/
def plainPL (P : Prog) : List RNode → Bool
  | [] => true
  | n :: ns => plainP P n && plainPL P ns
end

/-- The program of a list of components (sec-annex-d-render-core); it is rejected when a component element has no
    component. -/
def lowProg (cs : List (String × Decl)) : Except String Prog := do
  let comps ← lowComps cs
  if comps.all (fun c => plainPL { snippets := [], comps := comps } c.2.body) then
    pure { snippets := [], comps := comps }
  else throw "unknown component"

/-! ## The style elements of a document -/

section
variable {V : Type}

/-- The character data of the text children of an element ([DOM, child text content](https://dom.spec.whatwg.org/#concept-child-text-content)),
    which is the style sheet of a `style` element (css.nested-style.as-is). -/
def childText : List (Tree V) → String
  | [] => ""
  | .text s :: ts => s ++ childText ts
  | _ :: ts => childText ts

mutual
/-- The contents of the `style` elements of a tree, in tree order (css.nested-style.as-is). -/
def sheets : Tree V → List String
  | .elem _ t _ cs => (if t = "style" then [childText cs] else []) ++ sheetsL cs
  | _ => []
/-- `sheets` for a list of trees. -/
def sheetsL : List (Tree V) → List String
  | [] => []
  | t :: ts => sheets t ++ sheetsL ts
end

/-- The contents of the `style` elements that the `svelte:head` elements of a page put in the head
    (svelte-head.client.insert), in order. -/
def inHead (ts : List (Tree V)) : List String := sheetsL (headL ts)

/-- The contents of the `style` elements in the body of a page, in tree order. -/
def inBody (ts : List (Tree V)) : List String := sheetsL (Tree.stripL ts)

/-- What a browser does with style sheets (CSS Syntax, Selectors): the rules that a text has, and whether a rule
    applies to an element of the document, given by its ancestors and itself. Nothing in it can depend on the
    component of the `style` element or of the element (css.nested-style.as-is). -/
structure Css (V : Type) where
  R : Type
  rules : String → List R
  applies : R → Ns × String × EData V → Bool

/-- The rules of the `style` elements of the page that apply to an element of the document, whatever component
    the element is from (css.nested-style.as-is): those of the head, then those of the body. -/
def applied (css : Css V) (ts : List (Tree V)) (el : Ns × String × EData V) : List css.R :=
  ((inHead ts ++ inBody ts).flatMap css.rules).filter (css.applies · el)

/-! ## The style elements of the source that a fragment shows -/

variable (C : RCtx V)

/-- The fragment that an if block shows (sec-createifblock; if.select, if.truthiness): that of the first branch
    with a truthy condition, or the else fragment. -/
def pick (sc : Scope V) (alt : List Node) : List IfBranch → R V (List Node)
  | [] => pure alt
  | br :: brs => do
    let v ← C.eval sc br.test
    if C.truthy v then pure br.body else pick sc alt brs

/-- The scopes of the items of an each block (sec-createeachblock; each.render), empty when it shows its else
    fragment. -/
def itemScopes (sc : Scope V) (b : EachBlock) : R V (List (Scope V)) := do
  let v ← C.eval sc b.expression
  let xs ← C.list v
  (indexed xs 0).mapM (fun (x, i) => itemScope C sc b.context (b.index.map (·.name)) x i)

/-- The scope and the fragment that an await block shows (sec-createawaitblock; await.pending, await.fulfilled,
    await.rejected, await.non-thenable, await.missing-clauses, await.rejected-without-catch): by the state of its
    promise, the pending, then or catch fragment, with the names of the pattern bound. -/
def pickAwait (sc : Scope V) (b : AwaitBlock) : R V (Scope V × List Node) := do
  let v ← C.eval sc b.expression
  let st ← C.awaitState v
  match st with
  | .pending => pure (sc, b.pending.getD [])
  | .value w => do
    let bs ← match b.thenClause.bind (·.pattern) with
      | none => pure []
      | some p => C.bind sc p w
    pure (valBinds bs ++ sc, (b.thenClause.map (·.body)).getD [])
  | .rejected w =>
    if b.catchClause.isSome then do
      let bs ← match b.catchClause.bind (·.pattern) with
        | none => pure []
        | some p => C.bind sc p w
      pure (valBinds bs ++ sc, (b.catchClause.map (·.body)).getD [])
    else throw (.js w)

/-- The scope of the template of a component element (sec-component-instantiation; component.props.live). -/
def compScope (sc : Scope V) (d : Decl) (props : List (String × AVal)) : R V (Scope V) := do
  let vals ← props.mapM (fun (n, a) => do
    let v ← attrValue C sc a
    pure (n, v))
  propScope C sc { props := d.1, body := [] } vals []

/-- The nodes that have no `style` element in them: text, comments, expression tags. -/
def silent : Node → Bool
  | .text _ | .comment _ | .expressionTag _ => true
  | _ => false

variable (T : String → Option Decl)

mutual
/-- **The `style` elements of a fragment of the source that are in the document** in the scope `sc`, by their raw
    texts (css.nested-style.lifecycle): `h` those in the head, `b` those in the body. The `svelte:head` elements
    of the fragment come before the other nodes. `T` gives the components. -/
inductive ShowsF : Scope V → List Node → List String → List String → Prop
  | mk {sc : Scope V} {nodes : List Node} {h1 h2 b : List String} :
      ShowsH sc nodes h1 → ShowsL sc nodes h2 b → ShowsF sc nodes (h1 ++ h2) b
/-- The `svelte:head` elements of a fragment: the `style` elements of their content are in the head. -/
inductive ShowsH : Scope V → List Node → List String → Prop
  | nil {sc : Scope V} : ShowsH sc [] []
  | other {sc : Scope V} {nd : Node} {ns : List Node} {h : List String} :
      isHead nd = false → ShowsH sc ns h → ShowsH sc (nd :: ns) h
  | head {sc : Scope V} {e : Element} {ns : List Node} {h1 b1 h : List String} :
      e.form = .special .head → ShowsF sc e.children h1 b1 → ShowsH sc ns h →
        ShowsH sc (.element e :: ns) (b1 ++ h1 ++ h)
/-- The other nodes of a fragment, in order. -/
inductive ShowsL : Scope V → List Node → List String → List String → Prop
  | nil {sc : Scope V} : ShowsL sc [] [] []
  | skip {sc : Scope V} {nd : Node} {ns : List Node} {h b : List String} :
      (silent nd || isHead nd) = true → ShowsL sc ns h b → ShowsL sc (nd :: ns) h b
  /-- A `style` element is there with the raw text of the source. -/
  | style {sc : Scope V} {e : Element} {ns : List Node} {h b : List String} :
      e.form = .regular → e.name = "style" → ShowsL sc ns h b →
        ShowsL sc (.element e :: ns) h (rawOf e.children :: b)
  | script {sc : Scope V} {e : Element} {ns : List Node} {h b : List String} :
      e.form = .regular → e.name = "script" → ShowsL sc ns h b → ShowsL sc (.element e :: ns) h b
  | element {sc : Scope V} {e : Element} {ns : List Node} {h1 b1 h b : List String} :
      e.form = .regular → isRaw e.name = false → ShowsF sc e.children h1 b1 → ShowsL sc ns h b →
        ShowsL sc (.element e :: ns) (h1 ++ h) (b1 ++ b)
  | comp {sc s : Scope V} {e : Element} {ns : List Node} {props : List (String × AVal)} {d : Decl}
      {h1 b1 h b : List String} :
      e.form = .component → compProps e.attributes = .ok props → T e.name = some d →
        compScope C sc d props = .ok s → ShowsF s d.2 h1 b1 → ShowsL sc ns h b →
        ShowsL sc (.element e :: ns) (h1 ++ h) (b1 ++ b)
  /-- Only the fragment that an if block shows counts. -/
  | ifb {sc : Scope V} {b : IfBlock} {ns body : List Node} {h1 b1 h b' : List String} :
      pick C sc (b.alternate.getD []) b.branches = .ok body → ShowsF sc body h1 b1 → ShowsL sc ns h b' →
        ShowsL sc (.ifBlock b :: ns) (h1 ++ h) (b1 ++ b')
  /-- The body of an each block counts once for each item. -/
  | each {sc : Scope V} {b : EachBlock} {ns : List Node} {scs : List (Scope V)} {h1 b1 h b' : List String} :
      itemScopes C sc b = .ok scs → scs ≠ [] → ShowsI scs b.body h1 b1 → ShowsL sc ns h b' →
        ShowsL sc (.eachBlock b :: ns) (h1 ++ h) (b1 ++ b')
  | eachElse {sc : Scope V} {b : EachBlock} {ns : List Node} {h1 b1 h b' : List String} :
      itemScopes C sc b = .ok [] → ShowsF sc (b.fallback.getD []) h1 b1 → ShowsL sc ns h b' →
        ShowsL sc (.eachBlock b :: ns) (h1 ++ h) (b1 ++ b')
  | key {sc : Scope V} {b : KeyBlock} {ns : List Node} {h1 b1 h b' : List String} :
      ShowsF sc b.body h1 b1 → ShowsL sc ns h b' → ShowsL sc (.keyBlock b :: ns) (h1 ++ h) (b1 ++ b')
  /-- Only the fragment of the current state of the promise counts. -/
  | await {sc s : Scope V} {b : AwaitBlock} {ns body : List Node} {h1 b1 h b' : List String} :
      pickAwait C sc b = .ok (s, body) → ShowsF s body h1 b1 → ShowsL sc ns h b' →
        ShowsL sc (.awaitBlock b :: ns) (h1 ++ h) (b1 ++ b')
/-- The items of an each block, in order. -/
inductive ShowsI : List (Scope V) → List Node → List String → List String → Prop
  | nil {body : List Node} : ShowsI [] body [] []
  | cons {s : Scope V} {scs : List (Scope V)} {body : List Node} {h1 b1 h b : List String} :
      ShowsF s body h1 b1 → ShowsI scs body h b → ShowsI (s :: scs) body (h1 ++ h) (b1 ++ b)
end

end

/-! ## A page and its updates -/

section
variable {V : Type} (P : Prog) (C : RCtx V) (fuel : Nat) (ns : List RNode)

/-- The instance after the updates to the scopes `scs`, in order, from the instance `is` (sec-term-flush). -/
def steps : Nat → List (Inst V) → List (Scope V) → R V (List (Inst V))
  | _, is, [] => pure is
  | g, is, sc :: scs => do
    let is' ← update P C g fuel [] sc ns is
    steps (g + 1) is' scs

/-- **A page**: the instance after mounting the fragment in the scope `sc` and updating it to the scopes `scs`,
    in order (sec-term-mount, sec-term-flush). -/
def page (sc : Scope V) (scs : List (Scope V)) : R V (List (Inst V)) := do
  let is ← mount P C 0 fuel [] sc ns
  steps P C fuel ns 1 is scs

end

end SvelteStyle.Pkg17Styling12
