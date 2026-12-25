/-
  Annex D.12 (SvelteElements), package "22-custom-renderers-04": the `class`, `style` and spread
  attributes of custom renderer content, the scoping class, and the wrapper of a component with custom
  property attributes (sec-custom-renderer-attributes, sec-custom-renderer-custom-properties,
  renderer.css.scoping-class).

  Package 03 evaluates a template whose components all have the same renderer. This file extends its
  evaluation, with the same trees `T`, so that its theorems on the calls of an update apply:

  * `Own`: what a node of a template takes from the component that it is written in: its renderer, the
    namespace of its root fragment and the scoping class of its elements;
  * `classX`: the class String of an element: ClassTokenSet as a String (`toClass` of
    `SvelteRender/Pkg14ElementDirectives03.lean`) of the values that a DOM element with the same start
    tag has, with the scoping class;
  * `styleX`: the declarations of `StyleDeclarations` (`declarations` of
    `SvelteRender/Pkg14ElementDirectives04.lean`) as one String;
  * `itemsX`: the attribute items of a start tag: those of `elemItems`, with these two;
  * `wrapX`: the wrapper of a component with custom property attributes: one element around its
    content;
  * `evFragX`, `evRunsX`, `evNodeX`: the tree of a fragment. The content of a component or a snippet
    whose renderer is not the current one is the content of a *crossing*: a node of the tree that
    stands for the node of the connection in the host and for its container in the guest;
  * `rcT`, `rcL`: the calls of an update, each with the renderer that it is made on;
  * `marksOf`: the scoping class from the style sheet analysis of `SvelteStyle`.

  The names of the elements of a tree are coded (`elN`, `crN`), because a tree has no other place that
  tells an element from a crossing.
-/
import SvelteElements.Pkg22CustomRenderers03Exact
import SvelteElements.Crossing
import SvelteRender.Pkg14ElementDirectives03Reqs
import SvelteRender.Pkg14ElementDirectives04Reqs
import SvelteStyle.Pkg17Styling01
import SvelteStyle.R17SlotsOrder

namespace SvelteElements.Pkg22CustomRenderers04

open SvelteCore SvelteRender SvelteRender.Unify SvelteRender.BindEventsExt
open SvelteElements (NewKind Prog Rd place)
open SvelteRender.BindEventsExt.Markup (oget ohas oset merge lastOf)
open SvelteElements.Pkg22CustomRenderers03
open SvelteRender.Pkg14ElementDirectives03 (toClass tokenSet attrTokens ValidName)
open SvelteRender.Pkg14ElementDirectives04 (Css declarations dirValue Decl)

set_option autoImplicit false

/-! ## Names -/

/-- The name in a tree of an element with the name `n`. -/
def elN (n : String) : String := String.ofList ('<' :: n.toList)

/-- The name in a tree of a crossing whose guest is `g` (sec-crossrenderers). -/
def crN : Rd → String
  | .dom => ">"
  | .custom i e h => String.ofList ('>' :: (if e then 'e' else '-') :: (if h then 'h' else '-') :: List.replicate i 'i')

/-- The guest of a crossing, from the name of its node; none for an element. -/
def crossOf (s : String) : Option Rd := match s.toList with
  | ['>'] => some .dom
  | '>' :: a :: b :: r => some (.custom r.length (a == 'e') (b == 'h'))
  | _ => none

/-- The name of an element, from its name in a tree. -/
def unEl (s : String) : String := String.ofList (s.toList.drop 1)

theorem cross_elN (n : String) : crossOf (elN n) = none := by
  simp [crossOf, elN]

theorem unEl_elN (n : String) : unEl (elN n) = n := by
  simp [unEl, elN]

theorem cross_crN (g : Rd) : crossOf (crN g) = some g := by
  cases g with
  | dom => rfl
  | custom i e h => cases e <;> cases h <;> simp [crossOf, crN]

/-- The renderer of the children of a node with this name in content of `r`
    (sec-custom-renderer-component-instantiation): the guest of a crossing, and `r` for an element. -/
def under (r : Rd) (s : String) : Rd := (crossOf s).getD r

/-! ## Configurations -/

/-- What the nodes of a template take from its component: its renderer (sec-custom-renderer-module), the
    namespace of its root fragment (`namespace` option) and, for each element, the scoping class if the
    style sheet may match it (sec-css-scoped-elements). -/
structure Own where
  rd : Rd
  ns : Ns
  scope : Element → Option String

/-- What rendering depends on here, beside `Cfg` of package 03: the component of a component element and
    the one in which a snippet is written (by the position of the snippet block, or of the component
    element for its other content); what the class and the style of a DOM element depend on (`SX` of
    `SvelteRender/Pkg14ElementDirectives03Tree.lean` and `…04Tree.lean`: the properties of a spread
    value, and CSS); and the choices that Annex E leaves to the
    implementation: whether an element without a `style:` directive keeps a `style` String that has no
    declaration, and the wrapper of a component in an SVG position: its name and whether its `style`
    has `display: contents`. `nameOf` is the component that a value is, if it is one (dynamic components). -/
structure CfgX (V : Type) where
  base : Cfg V
  comp : String → Own
  snip : Nat → Own
  nameOf : V → Option String
  cls : Pkg14ElementDirectives03.SX V
  sty : Pkg14ElementDirectives04.SX V
  keepStyle : Bool
  svgName : String
  svgDisplay : Bool

variable {V : Type} (x : CfgX V)

/-! ## The class -/

/-- The class String from the base `b` and the directives of ClassTokenSet and the scoping class
    (renderer.attr.class); `none` when the start tag has no `class` value (`has`), no directive and no
    scoping class. The base itself is used when it is the only one. -/
def classOut (has : Bool) (b hash : Option String) (dirs : List (String × Bool)) : Option (Option String) :=
  if dirs.isEmpty && hash.isNone then (if has then some b else none) else some (toClass b hash dirs)

/-- The items of a start tag that say something about the class: the `class` attribute, spread
    attributes and `class:` directives. -/
def isClassItem : AttrItem → Bool
  | .attribute a => a.name == "class"
  | .directive d => d.kind == .class_
  | .spread _ _ => true
  | .attach _ _ => false

/-- The items of a start tag that say something about the style: the `style` attribute, spread
    attributes and `style:` directives. -/
def isStyleItem : AttrItem → Bool
  | .attribute a => a.name == "style"
  | .directive d => d.kind == .style
  | .spread _ _ => true
  | .attach _ _ => false

/-- **The class of an element** with the scoping class `hash` (renderer.attr.class): the base and the
    directives are those of a DOM element with the same start tag (`startTag` of
    `SvelteRender/Pkg14ElementDirectives03Tree.lean`; `class_items` shows that the other items of the
    start tag do not matter). `raw` are the attributes and spread properties. -/
def classX (dyn : Bool) (hash : Option String) (sc : EScope V) (its : List AttrItem) (raw : List (String × V)) :
    R V (Option (Option String)) := do
  let u ← Pkg14ElementDirectives03.startTag x.cls x.base.C dyn (vals sc) (its.filter isClassItem)
  pure (classOut (raw.any (·.1 == "class") || u.1.isSome) u.1 hash u.2)

/-! ## The style -/

/-- The String of a list of declarations; none for an empty list (renderer.attr.style). -/
def styleText (ds : List Decl) : Option String := if ds.isEmpty then none else some (declText ds)

/-- The style String from the base and the directives of StyleDeclarations (renderer.attr.style). Without
    directives it is the base itself, which is its own list of declarations; if it has none, the
    attribute is removed, or the implementation keeps the String (`keepStyle`). -/
def styleOut (hasDirs : Bool) (base : Option String) (dirs : List (String × Option String × Bool)) : Option String :=
  if hasDirs then styleText (declarations x.sty.css base dirs)
  else if (declarations x.sty.css base []).isEmpty && !x.keepStyle then none else base

/-- **The style of an element** (renderer.attr.style): when it has a `style:` directive, a `style`
    attribute with an expression tag or a spread `style` property (`spStyle`); `none` otherwise, for a
    `style` attribute that is only text (renderer.attr.style-static). The base and the directives are
    those of a DOM element with the same start tag (`startTag` of
    `SvelteRender/Pkg14ElementDirectives04Tree.lean`; `style_items`). -/
def styleX (dyn spStyle : Bool) (sc : EScope V) (its : List AttrItem) : R V (Option (Option String)) :=
  if its.any (isDir .style) || spStyle || its.any isDynStyle then do
    let u ← Pkg14ElementDirectives04.startTag x.sty x.base.C dyn (vals sc) (its.filter isStyleItem)
    pure (some (styleOut x (its.any (isDir .style)) u.1 u.2))
  else pure none

/-! ## The items of a start tag -/

/-- An item set to a String, or to `undefined` when there is none (the attribute is removed); unchanged
    when the start tag has nothing for it. -/
def putS (k : String) (s : Option (Option String)) (items : List (String × V)) : List (String × V) :=
  match s with
  | none => items
  | some s => oset items k (ofOpt x.base s)

/-- **The attribute items of an element** whose scoping class is `hash`: those of package 03
    (`elemItems`) with the class of `classX` and the style of `styleX`. In a merged object (an element
    with a spread attribute, `svelte:element`) the key `on` is an event handler too
    (event.spread.handler). -/
def itemsX (dyn : Bool) (hash : Option String) (sc : EScope V) (its : List AttrItem) : R V (List (String × V)) := do
  let items ← elemItems x.base dyn sc its
  let raw ← rawVals x.base (spreadMode dyn its) sc its
  let sp ← rawVals x.base (spreadMode dyn its) sc (its.filter isSpread)
  let c ← classX x dyn hash sc its raw
  let s ← styleX x dyn (sp.any (·.1 == "style")) sc its
  pure (putS x "class" c (putS x "style" s
    (if spreadMode dyn its then items.filter (·.1 != "on") else items)))

/-! ## Custom properties of components -/

/-- A custom property attribute (sec-component-custom-properties). -/
def isCustom : AttrItem → Bool
  | .attribute a => a.name.startsWith "--"
  | _ => false

/-- The names and values of the custom property attributes of a start tag, in order. -/
def customs : List AttrItem → List (String × AVal)
  | [] => []
  | .attribute a :: its => if a.name.startsWith "--" then (a.name, Lower.avalOf a.value) :: customs its else customs its
  | _ :: its => customs its

/-- The value of each custom property: none when it is null, undefined or the empty String
    (css.custom-property.nullish), and otherwise its String. -/
def customVals (sc : EScope V) : List (String × AVal) → R V (List (String × Option String))
  | [] => pure []
  | (n, a) :: cs => do
    let v ← dirValue x.base.C (vals sc) a
    let r ← customVals sc cs
    pure ((n, v) :: r)

/-- The declarations of the custom properties that have a value, in order
    (renderer.attr.custom-properties). -/
def customDecls (vs : List (String × Option String)) : List Decl :=
  vs.filterMap fun (n, v) => v.map fun s => (n, s, false)

/-- The name of the wrapper in a position of the namespace `fns`
    (renderer.attr.custom-properties-wrapper). -/
def wrapName (fns : Ns) : String := if fns == .svg then x.svgName else "svelte-css-wrapper"

/-- The declarations of the wrapper (renderer.attr.custom-properties,
    renderer.attr.custom-properties-wrapper): `display: contents` first, then the custom properties. -/
def wrapDecls (fns : Ns) (vs : List (String × Option String)) : List Decl :=
  (if fns == .svg && !x.svgDisplay then [] else [("display", "contents", false)]) ++ customDecls vs

/-- **The wrapper of a component** (renderer.attr.custom-properties): without a custom property attribute
    its content `kids`; otherwise one element whose `style` is the String of `wrapDecls`, with the
    content inside. The element is a node of the content that contains the component, so its renderer is
    the one that is current there, also when `kids` is a crossing. -/
def wrapX (fns : Ns) (sc : EScope V) (its : List AttrItem) (kids : List (T V Unit)) : R V (List (T V Unit)) :=
  match customs its with
  | [] => pure kids
  | c :: cs => do
    let vs ← customVals x sc (c :: cs)
    pure [.elem [] () (elN (wrapName x fns)) [("style", ofOpt x.base (styleText (wrapDecls x fns vs)))] kids]

/-- Whether an element renders a component: a component element (static or dynamic) or `svelte:component`
    (sec-component-instance-creation, sec-legacy-svelte-component). -/
def isComp (e : Element) : Bool := e.form == .component || e.form == .special .component

/-- `wrapX` for an element that renders a component; the content itself for the other nodes. -/
def wrapN (fns : Ns) (sc : EScope V) (nd : Node) (kids : List (T V Unit)) : R V (List (T V Unit)) := match nd with
  | .element e => if isComp e then wrapX x fns sc e.attributes kids else pure kids
  | _ => pure kids

/-! ## The parts of blocks -/

/-- The element `e` as a component element for the component `m`, without its custom property attributes,
    which are not props (css.custom-property.not-prop), and without the `this` of `svelte:component`. -/
def asComp (m : String) (e : Element) : Element :=
  { e with form := .component, name := m,
           attributes := e.attributes.filter fun it => !isCustom it && (e.form == .component || notThis it) }

/-- The value that a dynamic component follows (component.dynamic.reactive): that of `this` of a
    `svelte:component`, or of the reactive value that the name of a component element refers to; none for a
    static component element, whose name is no value of the scope. -/
def dynOf (sc : EScope V) (e : Element) : R V (Option V) :=
  if e.form == .special .component then do
    let v ← dynTag x.base sc e.attributes
    pure (some v)
  else match sc.lookup e.name with
    | some (.val v) => pure (some v)
    | _ => pure none

/-- **The component that an element renders** in a scope, with the key of its instance: a static component
    element always renders the component of its name; a dynamic one renders the component that its value is,
    another instance for another value (component.dynamic.switch), and nothing when the value is null or
    undefined (component.dynamic.nullish), or falsy for `svelte:component` (legacy.svelte-component.falsy). -/
def shown (sc : EScope V) (e : Element) : R V (Option (KS V × String)) := do
  match ← dynOf x sc e with
  | none => pure (some (.br 0, e.name))
  | some v =>
    if x.base.C.nullish v || (e.form == .special .component && !x.base.C.truthy v) then pure none
    else match x.nameOf v with
      | some m => pure (some (.key v, m))
      | none => throw (.model "not a component")

/-- The context of the root fragment of a component with the namespace `ns` (sec-namespaces). -/
def rootCtx (ns : Ns) : FCtx := { inh := ns, cls := { seCls := clsOfNs ns }, seNs := ns, optNs := ns }

/-- The component in which a part of a node is written: the component that an element renders (from the key
    of the part, `shown`), the one of the snippet of a render tag, and otherwise the component `o` of the
    node. -/
def ownOf (o : Own) (nd : Node) (q : Part V) : Own := match nd with
  | .element e =>
    if isComp e then match q.key with
      | .key v => ((x.nameOf v).map x.comp).getD o
      | _ => x.comp e.name
    else o
  | .renderTag _ => match q.key with
    | .br sid => x.snip sid
    | _ => o
  | _ => o

/-- The parts of a node (`plan` of package 03). For an element that renders a component: none, or the root
    fragment of the component (`shown`) in the namespace of the component, without the custom property
    attributes among the props. -/
def planX (f : FCtx) (fns : Ns) (sc : EScope V) : Node → R V (List (Part V))
  | .element e =>
    if isComp e then do
      match ← shown x sc e with
      | none => pure []
      | some (k, m) => do
        let ps ← plan x.base f fns sc (.element (asComp m e))
        pure (ps.map fun q => { q with key := k, f := rootCtx (x.comp m).ns })
    else plan x.base f fns sc (.element e)
  | nd => plan x.base f fns sc nd

/-! ## Evaluation -/

/-- Content of the renderer `g` where `r` is current (sec-custom-renderer-component-instantiation,
    sec-crossrenderers): in place when they are the same; otherwise in a crossing, followed by its end
    marker in the container, or the runtime error `renderer_cannot_cross`. -/
def crossed (r g : Rd) (ts : List (T V Unit)) : R V (List (T V Unit)) := match place r g with
  | .inPlace => pure ts
  | .cannotCross => throw (.model "renderer_cannot_cross")
  | _ => pure [.elem [] () (crN g) [] (ts ++ [marker x.base])]

mutual
/-- **The tree of a fragment** that is written in the component `o`, whose renderer is current
    (`evFrag` of package 03). The first argument bounds the depth. -/
def evFragX : Nat → Own → Part V → R V (List (T V Unit))
  | 0, _, _ => throw (.model "recursion bound exhausted")
  | n + 1, o, q => do
    let fns := fragNs q.f.cls q.f.inh q.par q.body
    let sc ← fragSc x.base (q.f.resetC fns) q.sc q.body
    evRunsX n o (q.f.below fns) fns sc 0 (cleanC x.base q.f fns q.body)

/-- The trees of the nodes of a fragment after white space processing (`evRuns` of package 03). -/
def evRunsX : Nat → Own → FCtx → Ns → EScope V → Nat → List Node → R V (List (T V Unit))
  | 0, _, _, _, _, _, _ => throw (.model "recursion bound exhausted")
  | _ + 1, _, _, _, _, _, [] => pure []
  | n + 1, o, f, fns, sc, i, nd :: rest =>
    if isRun nd then do
      let s ← textRun x.base.C (vals sc) (runParts ((nd :: rest).takeWhile isRun))
      let tl ← evRunsX n o f fns sc (i + 1) ((nd :: rest).dropWhile isRun)
      pure (.text [.pos i] () s :: tl)
    else do
      let a ← evNodeX n o f fns sc nd
      let tl ← evRunsX n o f fns sc (i + 1) rest
      pure (a.map (T.pre (.pos i)) ++ tl)

/-- **The trees of one node** (`evNode` of package 03): an element has the items of `itemsX` with the
    scoping class that its component gives it; the content of the other nodes is that of their parts,
    each in a crossing when its renderer is not the current one, with a marker, and the content of a
    component in its wrapper (`wrapX`). -/
def evNodeX : Nat → Own → FCtx → Ns → EScope V → Node → R V (List (T V Unit))
  | 0, _, _, _, _, _ => throw (.model "recursion bound exhausted")
  | n + 1, o, f, fns, sc, nd =>
    let blk : R V (List (T V Unit)) := do
      let ps ← planX x f fns sc nd
      let ts ← evParts (fun q => do
        let ts ← evFragX n (ownOf x o nd q) q
        crossed x o.rd (ownOf x o nd q).rd ts) ps
      wrapN x fns sc nd (ts ++ [marker x.base])
    match nd with
    | .comment c => pure [.comment [] () false c.data]
    | .element e => match e.form with
      | .regular => do
        let cls := clsU f.cls e.name e.children
        let ens := elemNs e.name fns f.encl
        let items ← itemsX x false (o.scope e) sc e.attributes
        let kids ← evFragX n o ⟨.br 0, f.inside e.name ens (ofM (Markup.childNs e.name cls)),
          .regular e.name cls, sc, e.children⟩
        pure [.elem [] () (elN e.name) items kids]
      | .special .element => do
        let v ← dynTag x.base sc e.attributes
        if x.base.C.truthy v then match x.base.C.string? v with
          | none => throw (.model "svelte:element: the tag is not a String")
          | some t => do
            let items ← itemsX x true (o.scope e) sc (e.attributes.filter notThis)
            let kids ← evFragX n o ⟨.br 0, f.resetC f.seNs, .fixed f.seNs, sc, e.children⟩
            pure [.elem [.tag t] () (elN t) items kids, marker x.base]
        else pure [marker x.base]
      | _ => blk
    | _ => blk
end

/-- The root fragment of a component in the scope of its template. -/
def rootP (o : Own) (root : List Node) (sc : EScope V) : Part V := ⟨.br 0, rootCtx o.ns, .rootLike, sc, root⟩

/-- **The tree of a component** `o` that is mounted where the renderer `r` is current (sec-custom-renderer-mount,
    renderer.cross.mount-dom-target): across a crossing if its renderer is another one. -/
def evRootX (n : Nat) (r : Rd) (o : Own) (root : List Node) (sc : EScope V) : R V (List (T V Unit)) := do
  let ts ← evFragX x n o (rootP o root sc)
  crossed x r o.rd ts

/-! ## The calls with their renderers -/

mutual
/-- **The calls of `updT` for a node of content of the renderer `r`, each with the renderer that it is made
    on** (sec-custom-renderer-component-instantiation): the calls about a node on the renderer of the
    content that it is in, and those about the children of a crossing on its guest. A creation of a node
    named `crN g` stands for the creation of the crossing: `embed` or `host`, and the insertion of the
    node of the connection. -/
def rcT (r : Rd) (p : Nat) (o : Option (T V Nat)) : T V Unit → Nat → List (Rd × Call V)
  | .text k _ s, len => (updT x.base p o (.text k () s) len).calls.map (r, ·)
  | .comment k _ m d, len => (updT x.base p o (.comment k () m d) len).calls.map (r, ·)
  | .elem _ _ n as cs, len => match o with
    | some (.elem _ y _ as0 cs0) =>
      ((ops x.base as0 as).map fun a => (r, AOp.call y a)) ++ (rcL (under r n) y cs0 cs len ++ [(r, .insert p y)])
    | _ =>
      (r, .create false (.element n)) :: (((ops x.base [] as).map fun a => (r, AOp.call len a)) ++
        (rcL (under r n) len [] cs (len + 1) ++ [(r, .insert p len)]))

/-- `rcT` for the children of a node (`updL`). -/
def rcL (r : Rd) (p : Nat) (av : List (T V Nat)) : List (T V Unit) → Nat → List (Rd × Call V)
  | [], _ => av.map fun o => (r, .remove o.at)
  | t :: ts, len => rcT r p (pick x.base t av).1 t len ++
      rcL r p (pick x.base t av).2 ts (updT x.base p (pick x.base t av).1 t len).len
end

/-! ## The scoping class -/

/-- The value of an attribute as the style sheet analysis reads it (sec-possibleattributevalues); `gx`
    gives the form of an expression. -/
def styVal (gx : Js → SvelteStyle.GExpr) : AttrValue → SvelteStyle.AVal
  | .boolean => .none
  | .expression e _ _ => .chunks [.expr (gx e) ""]
  | .chunks _ [] => .text ""
  | .chunks _ [.text _ d _] => .text d
  | .chunks _ cs => .chunks (cs.map fun c => match c with
    | .text _ d _ => .text d
    | .expression e _ => .expr (gx e) "")

/-- An item of a start tag as the style sheet analysis reads it (sec-attributemightmatch); actions,
    attachments, transitions and event directives give no attribute. -/
def styAttr (gx : Js → SvelteStyle.GExpr) : AttrItem → List SvelteStyle.Attr
  | .attribute a => [.attr a.name (styVal gx a.value)]
  | .spread _ _ => [.spread []]
  | .directive d => match d.kind with
    | .class_ => [.classDir d.name true]
    | .style => [.styleDir d.name]
    | .bind => [.bind d.name]
    | _ => []
  | .attach _ _ => []

mutual
/-- A node of the template as the style sheet analysis reads it (sec-css-analysis-template); an element is
    identified by its position in the source text. The content of a snippet block and of a boundary is
    read as that of a component element. The first argument bounds the depth. -/
def styNode (gx : Js → SvelteStyle.GExpr) : Nat → Node → List SvelteStyle.Node
  | 0, _ => []
  | n + 1, .element e => match e.form with
    | .regular => [.el e.span.start e.name (e.attributes.flatMap (styAttr gx)) (styFrag gx n e.children)]
    | .special .element =>
      [.dyn e.span.start none ((e.attributes.filter notThis).flatMap (styAttr gx)) (styFrag gx n e.children)]
    | _ => [.comp (styFrag gx n e.children)]
  | n + 1, .ifBlock b =>
    [.cond (b.branches.map (fun br => some (styFrag gx n br.body)) ++ [b.alternate.map (styFrag gx n)]) 0]
  | n + 1, .eachBlock b => [.each (styFrag gx n b.body) (b.fallback.map (styFrag gx n)) 1]
  | n + 1, .awaitBlock b => [.cond [b.pending.map (styFrag gx n), b.thenClause.map fun c => styFrag gx n c.body,
      b.catchClause.map fun c => styFrag gx n c.body] 0]
  | n + 1, .keyBlock b => [.cond [some (styFrag gx n b.body)] 0]
  | n + 1, .snippetBlock b => [.comp (styFrag gx n b.body)]
  | _ + 1, .text _ => [.text]
  | _ + 1, .expressionTag _ => [.text]
  | _ + 1, _ => []
/-- `styNode` for a fragment. -/
def styFrag (gx : Js → SvelteStyle.GExpr) : Nat → List Node → List SvelteStyle.Node
  | 0, _ => []
  | _ + 1, [] => []
  | n + 1, nd :: ns => styNode gx n nd ++ styFrag gx n ns
end

/-- What PruneStyleSheet marks in a component (sec-prunestylesheet): none without a style sheet. -/
def marksOf (gx : Js → SvelteStyle.GExpr) (n : Nat) (c : Component) : SvelteStyle.Marks := match c.styles.head? with
  | some s => SvelteStyle.Integ.pruneSlotV (SvelteStyle.Pkg17Styling01.ofSheet s.sheet) (styFrag gx n c.fragment)
  | none => {}

/-- The scoping class of an element of a component (renderer.css.scoping-class): the class `hash` of the
    component for the elements that PruneStyleSheet marks as scoped (css.scope.mark). The renderer of the
    component is not an argument. -/
def scopeOf (gx : Js → SvelteStyle.GExpr) (n : Nat) (hash : String) (c : Component) (e : Element) : Option String :=
  if (marksOf gx n c).els.contains e.span.start then some hash else none

end SvelteElements.Pkg22CustomRenderers04
