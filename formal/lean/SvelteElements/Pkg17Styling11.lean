/-
  Annex D.8 (SvelteStyle), package "17-styling-11": component custom properties
  (sec-component-custom-properties) in the rendering of a whole component by the DOM and by the server.

  Package 22-custom-renderers-04 evaluates the templates of components (`evFragX`), also those of DOM
  components, but its trees have no namespaces, and a wrapper is an element like any other. This file
  evaluates the same templates to a tree that keeps both:

  * `NT V`: a node of a rendered tree with the namespace of every element, and with the wrapper of a
    component as a node of its own;
  * `evFragN`, `evRunsN`, `evNodeN`: the tree of a fragment;
  * `domL`: the tree as the DOM renderer has it (the trees `T` of packages 22-custom-renderers-03 and 04, so
    that their theorems on updates apply: `dom_ev` in `Pkg17Styling11Tree.lean`);
  * `srvL`: the tree as server rendering outputs it (`DNode` of `SvelteSSR`, with its serialization);
  * `effect`: one run of the render effect of a wrapper on its inline style;
  * `compL`: the computed values of a CSS custom property in a tree (inheritance), and `varOf`: `var()`;
  * `selfL`: `svelte:self` as a component element for the component that it is written in.
-/
import SvelteElements.Pkg22CustomRenderers04Wrap
import SvelteElements.Pkg22CustomRenderers04Command
import SvelteSSR.Server
import SvelteStyle.FullRuntime

namespace SvelteElements.Pkg17Styling11

open SvelteCore SvelteRender SvelteRender.Unify SvelteRender.BindEventsExt
open SvelteElements (Rd)
open SvelteElements.Pkg22CustomRenderers03 SvelteElements.Pkg22CustomRenderers04
open SvelteSSR (DNode Str)

set_option autoImplicit false

/-! ## Trees -/

/-- A node of a rendered tree (sec-component-custom-properties-client): a text; a comment, which is a marker
    when `mark` is true; an element with its namespace (sec-elementnamespace), its name, its attribute items and
    its children; or the wrapper of a component in a position of the namespace `ns`, with the value of each
    custom property attribute (none for null, undefined and the empty String) and the content of the
    component. `k` is the place in the template. -/
inductive NT (V : Type) where
  | text (k : List (KS V)) (s : String)
  | comment (k : List (KS V)) (mark : Bool) (d : String)
  | elem (k : List (KS V)) (ns : Ns) (name : String) (items : List (String × V)) (kids : List (NT V))
  | wrapper (k : List (KS V)) (ns : Ns) (vs : List (String × Option String)) (kids : List (NT V))

variable {V : Type} (x : CfgX V)

/-- A node with one more step at the start of its place (sec-component-custom-properties-client). -/
def NT.pre (s : KS V) : NT V → NT V
  | .text k t => .text (s :: k) t
  | .comment k m d => .comment (s :: k) m d
  | .elem k ns n as cs => .elem (s :: k) ns n as cs
  | .wrapper k ns vs cs => .wrapper (s :: k) ns vs cs

/-- The marker after the content of a block or component (sec-hydration-markers). -/
def markerN : NT V := .comment [] true x.base.markData

/-! ## Evaluation -/

/-- **The wrapper of a component** (css.custom-property.wrapper, css.custom-property.svg,
    css.custom-property.mathml, sec-component-custom-properties-client): the content `kids` of an element that
    renders a component is in one wrapper, in the namespace `fns` of the fragment that contains the element,
    when the element has a custom property attribute; any other content stays as it is. -/
def wrapT (fns : Ns) (sc : EScope V) (nd : Node) (kids : List (NT V)) : R V (List (NT V)) := match nd with
  | .element e =>
    if isComp e then match customs e.attributes with
      | [] => pure kids
      | c :: cs => do
        let vs ← customVals x sc (c :: cs)
        pure [.wrapper [] fns vs kids]
    else pure kids
  | _ => pure kids

/-- The content of the parts of a node, each under its key (sec-blocks). -/
def evPartsN (ev : Part V → R V (List (NT V))) : List (Part V) → R V (List (NT V))
  | [] => pure []
  | q :: qs => do
    let a ← ev q
    let b ← evPartsN ev qs
    pure (a.map (NT.pre q.key) ++ b)

mutual
/-- **The tree of a fragment** that is written in the component `o` (sec-instantiatefragment), for components
    that the DOM renders. The first argument bounds the depth. -/
def evFragN : Nat → Own → Part V → R V (List (NT V))
  | 0, _, _ => throw (.model "recursion bound exhausted")
  | n + 1, o, q => do
    let fns := fragNs q.f.cls q.f.inh q.par q.body
    let sc ← fragSc x.base (q.f.resetC fns) q.sc q.body
    evRunsN n o (q.f.below fns) fns sc 0 (cleanC x.base q.f fns q.body)

/-- The trees of the nodes of a fragment after white space processing, in order (sec-instantiatefragment). -/
def evRunsN : Nat → Own → FCtx → Ns → EScope V → Nat → List Node → R V (List (NT V))
  | 0, _, _, _, _, _, _ => throw (.model "recursion bound exhausted")
  | _ + 1, _, _, _, _, _, [] => pure []
  | n + 1, o, f, fns, sc, i, nd :: rest =>
    if isRun nd then do
      let s ← textRun x.base.C (vals sc) (runParts ((nd :: rest).takeWhile isRun))
      let tl ← evRunsN n o f fns sc (i + 1) ((nd :: rest).dropWhile isRun)
      pure (.text [.pos i] s :: tl)
    else do
      let a ← evNodeN n o f fns sc nd
      let tl ← evRunsN n o f fns sc (i + 1) rest
      pure (a.map (NT.pre (.pos i)) ++ tl)

/-- **The trees of one node** (sec-instantiatefragment): an element with its namespace; for the others the
    content of their parts and a marker, in the wrapper of the component if there is one (`wrapT`). -/
def evNodeN : Nat → Own → FCtx → Ns → EScope V → Node → R V (List (NT V))
  | 0, _, _, _, _, _ => throw (.model "recursion bound exhausted")
  | n + 1, o, f, fns, sc, nd =>
    let blk : R V (List (NT V)) := do
      let ps ← planX x f fns sc nd
      let ts ← evPartsN (fun q => evFragN n (ownOf x o nd q) q) ps
      wrapT x fns sc nd (ts ++ [markerN x])
    match nd with
    | .comment c => pure [.comment [] false c.data]
    | .element e => match e.form with
      | .regular => do
        let cls := clsU f.cls e.name e.children
        let ens := elemNs e.name fns f.encl
        let items ← itemsX x false (o.scope e) sc e.attributes
        let kids ← evFragN n o ⟨.br 0, f.inside e.name ens (ofM (Markup.childNs e.name cls)),
          .regular e.name cls, sc, e.children⟩
        pure [.elem [] ens e.name items kids]
      | .special .element => do
        let v ← dynTag x.base sc e.attributes
        if x.base.C.truthy v then match x.base.C.string? v with
          | none => throw (.model "svelte:element: the tag is not a String")
          | some t => do
            let items ← itemsX x true (o.scope e) sc (e.attributes.filter notThis)
            let kids ← evFragN n o ⟨.br 0, f.resetC f.seNs, .fixed f.seNs, sc, e.children⟩
            pure [.elem [.tag t] f.seNs t items kids, markerN x]
        else pure [markerN x]
      | _ => blk
    | _ => blk
end

/-! ## The wrapper element -/

/-- The name of the wrapper element (css.custom-property.wrapper, css.custom-property.svg,
    css.custom-property.mathml). -/
def wrapTag : Ns → String
  | .svg => "g"
  | _ => "svelte-css-wrapper"

/-- The inline style of a new wrapper element, before the first run of its effect
    (sec-component-custom-properties-client). -/
def initStyle : Ns → List (String × String)
  | .svg => []
  | _ => [("display", "contents")]

/-- The custom properties that a run of the effect sets (css.custom-property.nullish), in order: `setProperty` with
    the empty String, which an object can have as its String, removes the property (CSSOM). -/
def liveDecls (vs : List (String × Option String)) : List (String × String) :=
  ((customDecls vs).map fun d => (d.1, d.2.1)).filter (·.2 != "")

/-- **One run of the render effect of a wrapper** (css.custom-property.dynamic,
    sec-component-custom-properties-client), on its inline style `st`: `removeProperty` or `setProperty` for
    each custom property attribute, in order. The effect runs when a value is another one than in the last run
    (`old`), and first when the wrapper is created (`old = none`). -/
def effect (old : Option (List (String × Option String))) (vs : List (String × Option String))
    (st : List (String × String)) : List (String × String) :=
  if old = some vs then st else SvelteStyle.applyCustomProps st vs

/-- The inline style of a wrapper after the values `vss`, one list for each update from the mount on
    (css.custom-property.dynamic). -/
def styleAfter (ns : Ns) (vss : List (List (String × Option String))) :
    Option (List (String × Option String)) × List (String × String) :=
  vss.foldl (fun (old, st) vs => (some vs, effect old vs st)) (none, initStyle ns)

/-! ## The DOM -/

mutual
/-- A node as the DOM renderer has it (sec-component-custom-properties-client): the wrapper is an element whose
    `style` attribute has the declarations of its inline style. -/
def domT : NT V → T V Unit
  | .text k s => .text k () s
  | .comment k m d => .comment k () m d
  | .elem k _ n as cs => .elem k () (elN n) as (domL cs)
  | .wrapper k ns vs cs =>
    .elem k () (elN (wrapName x ns)) [("style", ofOpt x.base (styleText (wrapDecls x ns vs)))] (domL cs)
/-- `domT` for a list (sec-component-custom-properties-client). -/
def domL : List (NT V) → List (T V Unit)
  | [] => []
  | t :: ts => domT t :: domL ts
end

/-! ## The server -/

/-- An attribute item in the server output (attr.server.serialize): a nullish value gives none, a boolean attribute
    of HTML is present with the empty value or absent, any other value is its String. -/
def srvItem (ns : Ns) (p : String × V) : Option (Str × Str) :=
  if x.base.C.nullish p.2 then none
  else if ns == .html && SvelteSSR.isBooleanAttr p.1 then
    (if x.base.C.truthy p.2 then some (p.1.toList, []) else none)
  else match x.base.C.text p.2 with
    | .ok s => some (p.1.toList, s.toList)
    | .error _ => none

/-- The `style` String of a wrapper in the server output (css.custom-property.server): `display: contents;`
    except in an SVG position, then `name: value;` for each custom property that has a value, in order. -/
def srvStyle (ns : Ns) (vs : List (String × Option String)) : String :=
  (if ns == .svg then "" else "display: contents; ") ++ declText (customDecls vs)

mutual
/-- **A node in the server output** (css.custom-property.server, markup.element.server): the wrapper of a
    component is an element with the one attribute `style`, around the output of the component. -/
def srvT : NT V → List (DNode Unit)
  | .text _ s => if s = "" then [] else [.text s.toList]
  | .comment _ _ d => [.comment d.toList]
  | .elem _ ns n as cs =>
    [.element ns (if ns == .html then n.toLower else n).toList (as.filterMap (srvItem x ns)) [] (srvL cs)]
  | .wrapper _ ns vs cs => [.element ns (wrapTag ns).toList [("style".toList, (srvStyle ns vs).toList)] [] (srvL cs)]
/-- `srvT` for a list (css.custom-property.server). -/
def srvL : List (NT V) → List (DNode Unit)
  | [] => []
  | t :: ts => srvT t ++ srvL ts
end

/-- The HTML text of a tree in the server output (sec-ssr-construct-output). -/
def srvHtml (ts : List (NT V)) : Str := SvelteSSR.serList (srvL x ts)

/-! ## Inheritance -/

/-- The CSS-wide keywords that give the inherited value for a custom property
    ([CSS Cascade](https://drafts.csswg.org/css-cascade-5/#defaulting-keywords)). -/
def inheritWords : List String := ["inherit", "unset", "revert", "revert-layer"]

/-- Whether a value stands for itself (css.custom-property.inherit): it is not a CSS-wide keyword and has no
    `var()` of its own. -/
def Plain (s : String) : Prop :=
  s.toLower ∉ inheritWords ∧ s.toLower ≠ "initial" ∧ ¬ "var(".toList <:+: s.toLower.toList

/-- The computed value of a custom property from the declared value and the inherited value
    ([CSS Custom Properties](https://drafts.csswg.org/css-variables/#defining-variables)): an inherited property
    without a declaration, or with a keyword for it, has the value of the parent; the initial value is the
    guaranteed-invalid value (`none`). -/
def computed (decl inh : Option String) : Option String := match decl with
  | none => inh
  | some s => if s.toLower ∈ inheritWords then inh else if s.toLower = "initial" then none else some s

/-- The value that the cascade gives the custom property `m` on an element, from its path in the document, namespace,
    name and items: that of its inline style, and the style sheets, whose selectors can depend on the whole
    document (css.custom-property.inherit). -/
abbrev Cascade (V : Type) := List Nat → Ns → String → List (String × V) → Option String

/-- The declared value of `m` on a wrapper: its custom property (css.custom-property.inherit). A wrapper has no
    class and no attribute but its inline style, which has precedence over the rules of style sheets. -/
def wrapDecl (vs : List (String × Option String)) (m : String) : Option String :=
  SvelteStyle.styleGet (liveDecls vs) m

mutual
/-- **The computed values of the custom property `m`** of the elements of a node, in document order, when the parent
    has the computed value `inh` (css.custom-property.inherit): the path `pa` of each element (the positions from
    the root down), its name and its value; the wrappers are elements too. -/
def compT (D : Cascade V) (m : String) (inh : Option String) (pa : List Nat) :
    NT V → List (List Nat × String × Option String)
  | .elem _ ns n as cs => (pa, n, computed (D pa ns n as) inh) :: compL D m (computed (D pa ns n as) inh) pa 0 cs
  | .wrapper _ ns vs cs =>
    (pa, wrapTag ns, computed (wrapDecl vs m) inh) :: compL D m (computed (wrapDecl vs m) inh) pa 0 cs
  | _ => []
/-- `compT` for the children of the element `pa` from the position `i` on (css.custom-property.inherit). -/
def compL (D : Cascade V) (m : String) (inh : Option String) (pa : List Nat) (i : Nat) :
    List (NT V) → List (List Nat × String × Option String)
  | [] => []
  | t :: ts => compT D m inh (pa ++ [i]) t ++ compL D m inh pa (i + 1) ts
end

/-- What `var(--m, fallback)` stands for on an element with the computed value `v` of `--m`
    ([CSS Custom Properties](https://drafts.csswg.org/css-variables/#using-variables)) (css.custom-property.inherit). -/
def varOf (v : Option String) (fallback : String) : String := v.getD fallback

/-! ## svelte:self -/

/-- The name under which a component is in the table of components for its `svelte:self` elements
    (sec-legacy-svelte-self). It is no identifier, so no value of a scope has it. -/
def selfName (m : String) : String := "svelte:self " ++ m

mutual
/-- A node of the template of the component `m` with component elements for its `svelte:self` elements
    (css.custom-property.wrapper, sec-legacy-svelte-self): a `svelte:self` renders the component that it is written
    in. The first argument bounds the depth. -/
def selfN (m : String) : Nat → Node → Node
  | 0, nd => nd
  | n + 1, .element e =>
    let e := { e with children := selfL m n e.children }
    .element (if e.form == .special .self then { e with form := .component, name := selfName m } else e)
  | n + 1, .ifBlock b => .ifBlock { b with
      branches := b.branches.map fun br => { br with body := selfL m n br.body }, alternate := b.alternate.map (selfL m n) }
  | n + 1, .eachBlock b => .eachBlock { b with body := selfL m n b.body, fallback := b.fallback.map (selfL m n) }
  | n + 1, .awaitBlock b => .awaitBlock { b with
      pending := b.pending.map (selfL m n)
      thenClause := b.thenClause.map fun c => { c with body := selfL m n c.body }
      catchClause := b.catchClause.map fun c => { c with body := selfL m n c.body } }
  | n + 1, .keyBlock b => .keyBlock { b with body := selfL m n b.body }
  | n + 1, .snippetBlock b => .snippetBlock { b with body := selfL m n b.body }
  | _ + 1, nd => nd
/-- `selfN` for a fragment (sec-legacy-svelte-self). -/
def selfL (m : String) : Nat → List Node → List Node
  | 0, ns => ns
  | _ + 1, [] => []
  | n + 1, nd :: ns => selfN m n nd :: selfL m n ns
end

end SvelteElements.Pkg17Styling11
