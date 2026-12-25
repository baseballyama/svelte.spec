/-
  Annex D.12 (SvelteElements), package "22-custom-renderers-03": how the implementation renders the
  template of a custom renderer component (sec-custom-renderer-nodes, sec-custom-renderer-attributes,
  sec-custom-renderer-constructs).

  The client model `SvelteRender` lowers a template for the DOM: names of HTML elements and the tag of
  `svelte:element` are lowercased, attribute values are Strings, comments are dropped. For a custom
  renderer none of this holds, so this file evaluates the abstract syntax of `SvelteCore` itself:

  * `T V P`: a tree of renderer nodes with attribute values of the generic type `V` (no conversion),
    a key that says from which place of the template a node comes, and an annotation `P` (nothing for
    the tree that the template denotes, the variable of the node for a mounted tree);
  * `evFrag`, `evRuns`, `evNode`: the tree that a fragment denotes in a scope: text runs, comments with
    `preserveComments`, elements under the name in the markup with the items of `elemItems`,
    `svelte:element` under the value of `this`, and for every block, render tag, component and boundary
    the content of its parts (`plan`) followed by one marker;
  * `ops`: the `setAttribute` and `removeAttribute` calls that take an element from its previous
    attribute items to the new ones;
  * `updT`, `updL`: the calls that take the children of a node from the mounted trees to the new
    ones; a mount is the case without mounted trees;
  * `runUI`: a mount followed by updates; `toProg`: the calls as a renderer-generic program
    (`SvelteElements/Renderer.lean`).

  The calls are one admissible sequence (sec-renderer-objects, last paragraph). What Annex E leaves to
  the implementation is a field of `Cfg`.
-/
import SvelteElements.Independence
import SvelteRender.UnifyLower
import SvelteRender.UnifySpread
import SvelteRender.Attrs

namespace SvelteElements.Pkg22CustomRenderers03

open SvelteCore SvelteRender SvelteRender.Unify SvelteRender.BindEventsExt
open SvelteElements (NewKind Prog)
open SvelteRender.BindEventsExt.Markup (oget ohas oset merge lastOf otherCaseOn)
open SvelteRender.Unify.Spread (otherOnKey)

set_option autoImplicit false

/-! ## Trees -/

/-- A step of the key of a node: the position in a fragment, the key of an each item or key block, the
    tag of `svelte:element`, the number of a branch, or the else fragment of an each block. -/
inductive KS (V : Type) where
  | pos (i : Nat)
  | key (v : V)
  | tag (s : String)
  | br (i : Nat)
  | fb
deriving BEq

/-- A tree of renderer nodes (sec-custom-renderer-nodes): a text; a comment, which is a marker when
    `mark` is true (renderer.tree.markers) and a comment of the markup otherwise; or an element with
    its name, its attribute items (a nullish value means no attribute) and its children. -/
inductive T (V P : Type) where
  | text (k : List (KS V)) (p : P) (s : String)
  | comment (k : List (KS V)) (p : P) (mark : Bool) (d : String)
  | elem (k : List (KS V)) (p : P) (name : String) (items : List (String × V)) (kids : List (T V P))

section trees
variable {V P : Type}

/-- The key of a node. -/
def T.keyOf : T V P → List (KS V)
  | .text k _ _ | .comment k _ _ _ | .elem k _ _ _ _ => k

/-- The annotation of a node: for a mounted tree the variable of the node. -/
def T.at : T V P → P
  | .text _ p _ | .comment _ p _ _ | .elem _ p _ _ _ => p

/-- A node with one more step at the start of its key. -/
def T.pre (s : KS V) : T V P → T V P
  | .text k p x => .text (s :: k) p x
  | .comment k p m d => .comment (s :: k) p m d
  | .elem k p n as cs => .elem (s :: k) p n as cs

mutual
/-- A mounted tree without the variables of its nodes. -/
def erase : T V P → T V Unit
  | .text k _ s => .text k () s
  | .comment k _ m d => .comment k () m d
  | .elem k _ n as cs => .elem k () n as (eraseL cs)
/-- `erase` for each node of a list. -/
def eraseL : List (T V P) → List (T V Unit)
  | [] => []
  | t :: ts => erase t :: eraseL ts
end

mutual
/-- The variables of a mounted tree, in document order. -/
def posT : T V Nat → List Nat
  | .text _ x _ | .comment _ x _ _ => [x]
  | .elem _ x _ _ cs => x :: posL cs
/-- `posT` for a list. -/
def posL : List (T V Nat) → List Nat
  | [] => []
  | t :: ts => posT t ++ posL ts
end

/-- What a rendered element or comment of the markup is: its name and attribute items, or its
    data. -/
inductive Entry (V : Type) where
  | elem (name : String) (items : List (String × V))
  | comment (d : String)

mutual
/-- The elements and the comments of the markup in a tree, in document order (without texts and
    markers). -/
def entT : T V P → List (Entry V)
  | .text _ _ _ => []
  | .comment _ _ m d => if m then [] else [.comment d]
  | .elem _ _ n as cs => .elem n as :: entL cs
/-- `entT` for a list. -/
def entL : List (T V P) → List (Entry V)
  | [] => []
  | t :: ts => entT t ++ entL ts
end

end trees

/-! ## Configurations -/

/-- The scope of a template of a custom renderer component: values, and snippets with their parameters,
    their body, the snippets of their fragment (snippet.scope.recursion), the context of their
    fragment and the scope they close over (snippet.scope.closure). `sid` tells snippets apart. -/
inductive EBind (V : Type) where
  | val (v : V)
  | snip (sid : Nat) (params : Option Js) (body : List Node) (group : List SnippetBlock) (f : FCtx)
      (clo : List (String × EBind V))

/-- A scope, innermost binding first. -/
abbrev EScope (V : Type) := List (String × EBind V)

/-- The scope as the evaluation of an expression sees it. -/
def vals {V : Type} (sc : EScope V) : Scope V :=
  sc.map fun (n, b) => (n, match b with
    | .val v => .val v
    | .snip sid _ _ _ _ _ => .snip sid [])

/-- Values as bindings. -/
def vb {V : Type} (bs : List (String × V)) : EScope V := bs.map fun (n, v) => (n, .val v)

/-- A component: the props it declares, with their default values, and its template. -/
structure CompSrc where
  props : List (String × Option Js)
  body : List Node

/-- What rendering depends on: the operations on JavaScript values; the own enumerable properties of a
    spread object; the components; the reader of render tags; the compile option `preserveComments`;
    and the choices that Annex E leaves to the implementation: whether an attribute
    without a value is `true` or the empty String (`bare`, which may depend on the name and on whether
    the element has a spread; renderer.attr.boolean), whether a falsy
    `autofocus` of a spread is removed, whether `removeAttribute` is called for an initial nullish
    value, when two values count as the same so that `setAttribute` is not called again, and the data
    of the markers. -/
structure Cfg (V : Type) where
  C : RCtx V
  entries : V → R V (List (String × V))
  comps : List (String × CompSrc)
  renderCall : Js → Option (String × List Js × Bool)
  preserveComments : Bool
  bare : Bool → String → Bool
  autofocusRm : Bool
  rmInit : V → Bool
  same : V → V → Bool
  markData : String

variable {V : Type} (cfg : Cfg V)

/-! ## Attributes -/

/-- EvaluateAttributeValue (sec-evaluateattributevalue) for a custom renderer: the value itself of a
    single expression tag, quoted or not (renderer.attr.value-as-is, renderer.attr.text-value), the
    text, the concatenation, or `true` or the empty String without a value (renderer.attr.boolean).
    `name` is the name of the attribute. -/
def attrVal (spread : Bool) (name : String) (sc : EScope V) : AVal → R V V
  | .bool => pure (if cfg.bare spread name then cfg.C.true_ else cfg.C.ofString "")
  | .text s => pure (cfg.C.ofString s)
  | .expr e => cfg.C.eval (vals sc) e
  | .concat ps => do
    let s ← textRun cfg.C (vals sc) ps
    pure (cfg.C.ofString s)

/-- Whether an attribute of an element without a spread is an event attribute
    (sec-event-attributes-syntax). -/
def isEvent (a : Attribute) : Bool :=
  a.name.startsWith "on" && a.name.length > 2 && a.value.singleExpression?.isSome

/-- The names and values that one item of a start tag gives, in order: an attribute its name as written
    and its value, a spread its properties (sec-applyspreadattributes steps 1 and 2); an event
    attribute, a directive and an attachment none. -/
def itemVals (spread : Bool) (sc : EScope V) : AttrItem → R V (List (String × V))
  | .attribute a =>
    if !spread && isEvent a then pure []
    else do
      let v ← attrVal cfg spread a.name sc (Lower.avalOf a.value)
      pure [(a.name, v)]
  | .spread e _ => do
    let v ← cfg.C.eval (vals sc) e
    cfg.entries v
  | _ => pure []

/-- `itemVals` of every item, in source order. -/
def rawVals (spread : Bool) (sc : EScope V) : List AttrItem → R V (List (String × V))
  | [] => pure []
  | it :: its => do
    let a ← itemVals cfg spread sc it
    let b ← rawVals spread sc its
    pure (a ++ b)

/-- Whether an item is a spread. -/
def isSpread : AttrItem → Bool
  | .spread _ _ => true
  | _ => false

/-- Whether an item is a directive of the kind. -/
def isDir (k : DirectiveKind) : AttrItem → Bool
  | .directive d => d.kind == k
  | _ => false

/-- Whether an item is a `style` attribute with an expression tag. -/
def isDynStyle : AttrItem → Bool
  | .attribute a => a.name == "style" && (match Lower.avalOf a.value with | .expr _ | .concat _ => true | _ => false)
  | _ => false

/-- The conditions of the `class:` directives. -/
def classDirs (sc : EScope V) : List AttrItem → R V (List (String × Bool))
  | [] => pure []
  | .directive d :: its => do
    let r ← classDirs sc its
    if d.kind == .class_ then do
      let v ← cfg.C.eval (vals sc) ((d.value.bind AttrValue.singleExpression?).getD (Lower.identJs d.name d.nameSpan))
      pure ((d.name, cfg.C.truthy v) :: r)
    else pure r
  | _ :: its => classDirs sc its

/-- The values of the `style:` directives; none for a nullish or empty one. -/
def styleDirs (sc : EScope V) : List AttrItem → R V (List (String × Option String × Bool))
  | [] => pure []
  | .directive d :: its => do
    let r ← styleDirs sc its
    if d.kind == .style then do
      let v ← attrVal cfg true d.name sc (match d.value with
        | some v => Lower.avalOf v
        | none => .expr (Lower.identJs d.name d.nameSpan))
      let s ← styleBaseV cfg.C v
      pure ((d.name, s.filter (· != ""), d.modifiers.contains "important") :: r)
    else pure r
  | _ :: its => styleDirs sc its

/-- An optional String as a value; `undefined` without one. -/
def ofOpt (s : Option String) : V := match s with
  | some s => cfg.C.ofString s
  | none => cfg.C.undefined

/-- The declarations as one String (renderer.attr.style). -/
def declText (ds : List (String × String × Bool)) : String :=
  " ".intercalate (ds.map fun (n, v, i) => n ++ ": " ++ v ++ (if i then " !important;" else ";"))

/-- The combined `class` of an element, when it has a `class` attribute, a `class:` directive or a
    spread `class` property (renderer.attr.class): the item to add. -/
def classItem (spread : Bool) (sc : EScope V) (its : List AttrItem) (raw : List (String × V)) :
    R V (List (String × V)) := do
  let dirs ← classDirs cfg sc its
  if raw.any (·.1 == "class") || !dirs.isEmpty then do
    let base ← match lastOf raw "class" with
      | some v => cfg.C.classOf (spread || its.any fun it => match it with
          | .attribute a => a.name == "class" && (match a.value with | .expression _ _ _ => true | _ => false)
          | _ => false) v
      | none => pure none
    let s := if dirs.isEmpty then base else
      (classState (some base) (some base) dirs).map (" ".intercalate ·)
    pure [("class", ofOpt cfg s)]
  else pure []

/-- The combined `style` of an element, when it has a `style:` directive, a `style` attribute with an
    expression tag or a spread `style` property (renderer.attr.style): the item to add. A `style`
    attribute that is only text gives none: it stays an ordinary text attribute
    (renderer.attr.style-static). Without a directive, a value that is a String is passed as it is. -/
def styleItem (spreadStyle : Bool) (sc : EScope V) (its : List AttrItem) (raw : List (String × V)) :
    R V (List (String × V)) := do
  let dirs ← styleDirs cfg sc its
  if its.any (isDir .style) then do
    let base ← match lastOf raw "style" with
      | some v => styleBaseV cfg.C v
      | none => pure none
    pure [("style", ofOpt cfg ((styleState (some base) dirs).map declText))]
  else if spreadStyle || its.any isDynStyle then
    match lastOf raw "style" with
    | some v =>
      if (cfg.C.string? v).isSome then pure [("style", v)]
      else do
        let s ← styleBaseV cfg.C v
        pure [("style", ofOpt cfg s)]
    | none => pure []
  else pure []

/-- The keys of a merged object that are attributes (renderer.attr.spread): not `$$…`, not an event
    handler `on…`, and not another case variant of `on…`. -/
def keyOK (k : String) : Bool :=
  !k.startsWith "$$" && !(k.startsWith "on" && k.length > 2) && !otherOnKey k

/-- A property of a merged object as an attribute item: a falsy `autofocus` can be removed
    (renderer.attr.value-as-is, the exception). -/
def fixAuto (p : String × V) : String × V :=
  if cfg.autofocusRm && p.1 == "autofocus" && !cfg.C.truthy p.2 then (p.1, cfg.C.undefined) else p

/-- **The attribute items of an element** (sec-custom-renderer-attributes, sec-applyspreadattributes):
    the names and values of its start tag, the last one for each name, with the combined `class` and
    `style`; for an element with a spread and for `svelte:element` (`dyn`), without the keys that are
    not attributes. A name occurs once; a nullish value means that there is no attribute. -/
def elemItems (dyn : Bool) (sc : EScope V) (its : List AttrItem) : R V (List (String × V)) := do
  let spread := dyn || its.any isSpread
  let raw ← rawVals cfg spread sc its
  let sp ← rawVals cfg spread sc (its.filter isSpread)
  let c ← classItem cfg spread sc its raw
  let s ← styleItem cfg (sp.any (·.1 == "style")) sc its raw
  let o := merge (raw ++ (c ++ s))
  pure (if spread then (o.filter fun p => keyOK p.1).map (fixAuto cfg) else o)

/-! ## The parts of blocks -/

/-- One part of a block: a fragment that is rendered, with its key, context, parent and scope. -/
structure Part (V : Type) where
  key : KS V
  f : FCtx
  par : PKind
  sc : EScope V
  body : List Node

/-- The snippet blocks of a fragment. -/
def snipsOf : List Node → List SnippetBlock
  | [] => []
  | .snippetBlock b :: ns => b :: snipsOf ns
  | _ :: ns => snipsOf ns

/-- The bindings of a group of snippet blocks, closing over `clo`. -/
def bindGroup (f : FCtx) (clo : EScope V) (all : List SnippetBlock) (gs : List SnippetBlock) : EScope V :=
  gs.map fun b => (b.name.name, .snip b.span.start (Lower.paramsOf b.parameters) b.body all f clo)

/-- The const tags of a fragment, in source order (sec-const-tag). Declaration tags are outside the
    model. -/
def constScope (sc : EScope V) : List Node → R V (EScope V)
  | [] => pure sc
  | .constTag t :: ns => do
    let v ← cfg.C.eval (vals sc) t.init
    let bs ← cfg.C.bind (vals sc) t.pattern v
    constScope (vb bs ++ sc) ns
  | .declarationTag _ :: _ => throw (.model "unsupported: declaration tag")
  | _ :: ns => constScope sc ns

/-- The scope of the nodes of a fragment. -/
def fragSc (f : FCtx) (sc : EScope V) (ns : List Node) : R V (EScope V) := do
  let sc1 ← constScope cfg sc ns
  pure (bindGroup f sc1 (snipsOf ns) (snipsOf ns) ++ sc1)

/-- The selected branch of an if block, with its number (sec-createifblock). -/
def selBranch (sc : EScope V) (alt : List Node) : List IfBranch → Nat → R V (Nat × List Node)
  | [], i => pure (i, alt)
  | b :: bs, i => do
    let v ← cfg.C.eval (vals sc) b.test
    if cfg.C.truthy v then pure (i, b.body) else selBranch sc alt bs (i + 1)

/-- The bindings of an optional pattern for a value; none without a pattern. -/
def bindOpt (sc : EScope V) (p : Option Js) (v : V) : R V (List (String × V)) := match p with
  | none => pure []
  | some p => cfg.C.bind (vals sc) p v

/-- The binding of the index of an each block. -/
def idxBind (ix : Option Ident) (i : Nat) : EScope V := match ix with
  | none => []
  | some n => [(n.name, .val (cfg.C.index i))]

/-- The items of an each block (sec-createeachblock step 3.d). -/
def eachScopes (sc : EScope V) (b : EachBlock) : List V → Nat → R V (List (EScope V))
  | [], _ => pure []
  | x :: xs, i => do
    let bs ← bindOpt cfg sc b.context x
    let r ← eachScopes sc b xs (i + 1)
    pure ((vb bs ++ idxBind cfg b.index i ++ sc) :: r)

/-- The key of one item. -/
def itemKs (key : Option Js) (s : EScope V) (i : Nat) : R V (KS V) := match key with
  | some e => do
    let v ← cfg.C.eval (vals s) e
    pure (KS.key v)
  | none => pure (KS.br i)

/-- The key of each item: the value of the key expression, or the position. -/
def eachKs (key : Option Js) : List (EScope V) → Nat → R V (List (KS V))
  | [], _ => pure []
  | s :: ss, i => do
    let k ← itemKs cfg key s i
    let r ← eachKs key ss (i + 1)
    pure (k :: r)

/-- Equality of key steps: SameValueZero for the keys of items (each.key.equality, key.equality). -/
def ksEq : KS V → KS V → Bool
  | .pos i, .pos j => i == j
  | .key a, .key b => cfg.C.sameValueZero a b
  | .tag a, .tag b => a == b
  | .br i, .br j => i == j
  | .fb, .fb => true
  | _, _ => false

/-- Equality of keys, step by step. -/
def keyEq : List (KS V) → List (KS V) → Bool
  | [], [] => true
  | a :: as, b :: bs => ksEq cfg a b && keyEq as bs
  | _, _ => false

/-- Whether two steps of a list are equal (each.key.duplicate). -/
def dupKs : List (KS V) → Bool
  | [] => false
  | k :: ks => ks.any (ksEq cfg k) || dupKs ks

/-- The body of a component element without its snippet blocks, when it renders something. -/
def implicitChildren (e : Element) : List Node :=
  let rest := e.children.filter fun nd => match nd with | .snippetBlock _ => false | _ => true
  if (rest.filter Lower.rendersInPlace).all (fun nd => match nd with
    | .text t => Lower.allWs t.data
    | _ => false) then [] else rest

/-- The props of a component element: its attributes (sec-component-instantiation). A prop without a
    value is `true`. -/
def compProps (sc : EScope V) : List AttrItem → R V (List (String × V))
  | [] => pure []
  | .attribute a :: its => do
    let v ← match a.value with
      | .boolean => pure cfg.C.true_
      | v => attrVal cfg true a.name sc (Lower.avalOf v)
    let r ← compProps sc its
    pure ((a.name, v) :: r)
  | _ :: _ => throw (.model "unsupported: an item of a component element")

/-- The snippets that a component element passes: its snippet blocks, and `children` for its other
    content (component.props.snippets, component.props.children). -/
def compSnips (f : FCtx) (fns : Ns) (sc : EScope V) (e : Element) : EScope V :=
  bindGroup (f.resetC fns) sc (snipsOf e.children) (snipsOf e.children) ++
    if (implicitChildren e).isEmpty then [] else
      [("children", .snip e.span.start none (implicitChildren e) (snipsOf e.children) (f.resetC fns) sc)]

/-- The default value of a prop. -/
def propDflt (d : Option Js) : R V (EBind V) := match d with
  | some e => do
    let v ← cfg.C.eval [] e
    pure (.val v)
  | none => pure (.val cfg.C.undefined)

/-- The binding of a prop: the attribute, the snippet or the default value. -/
def propBind (vs : List (String × V)) (sn : EScope V) (n : String) (d : Option Js) : R V (EBind V) :=
  match vs.lookup n with
  | some v => if cfg.C.isUndefined v then propDflt cfg d else pure (.val v)
  | none => match sn.lookup n with
    | some b => pure b
    | none => propDflt cfg d

/-- The scope of a component: each declared prop is the attribute, the snippet or the default value. -/
def compScope (vs : List (String × V)) (sn : EScope V) : List (String × Option Js) → R V (EScope V)
  | [] => pure []
  | (n, d) :: ps => do
    let b ← propBind cfg vs sn n d
    let r ← compScope vs sn ps
    pure ((n, b) :: r)

/-- The part of a then or catch clause (sec-createawaitblock). -/
def clausePart (f : FCtx) (sc : EScope V) (i : Nat) (c : AwaitClause) (w : V) : R V (List (Part V)) := do
  let bs ← bindOpt cfg sc c.pattern w
  pure [⟨.br i, f, .block, vb bs ++ sc, c.body⟩]

/-- The bindings of the parameters of a snippet (sec-render-tag). -/
def paramBinds (clo : EScope V) (ps : Option Js) (vs : List V) : R V (List (String × V)) := match ps with
  | none => pure []
  | some p => cfg.C.bindParams (vals clo) p vs

/-- **The parts of a block, render tag, component or boundary** (sec-blocks, sec-render-tag,
    sec-component-instantiation, sec-svelte-boundary): the fragments it renders now, each with a key.
    A part with the same key as before is updated in place, the others are created and removed. An
    exception that a boundary would handle is outside the model. -/
def plan (f : FCtx) (fns : Ns) (sc : EScope V) : Node → R V (List (Part V))
  | .ifBlock b => do
    let r ← selBranch cfg sc (b.alternate.getD []) b.branches 0
    pure [⟨.br r.1, f, .block, sc, r.2⟩]
  | .eachBlock b => do
    let v ← cfg.C.eval (vals sc) b.expression
    let xs ← cfg.C.list v
    if xs.isEmpty then pure [⟨.fb, f, .block, sc, b.fallback.getD []⟩]
    else do
      let scs ← eachScopes cfg sc b xs 0
      let ks ← eachKs cfg b.key scs 0
      if dupKs cfg ks then throw (.js cfg.C.duplicateKey)
      else pure ((ks.zip scs).map fun q => ⟨q.1, f, .block, q.2, b.body⟩)
  | .keyBlock b => do
    let v ← cfg.C.eval (vals sc) b.expression
    pure [⟨.key v, f, .block, sc, b.body⟩]
  | .awaitBlock b => do
    let v ← cfg.C.eval (vals sc) b.expression
    let st ← cfg.C.awaitState v
    match st with
    | .pending => pure [⟨.br 0, f, .block, sc, b.pending.getD []⟩]
    | .value w => match b.thenClause with
      | some c => clausePart cfg f sc 1 c w
      | none => pure []
    | .rejected w => match b.catchClause with
      | some c => clausePart cfg f sc 2 c w
      | none => throw (.js w)
  | .renderTag t => match cfg.renderCall t.expr with
    | none => throw (.model "unsupported render tag")
    | some (fn, args, opt) => match sc.lookup fn with
      | some (.snip sid ps body group sf clo) => do
        let vs ← args.mapM (cfg.C.eval (vals sc))
        let bs ← paramBinds cfg (bindGroup sf clo group group ++ clo) ps vs
        pure [⟨.br sid, sf, .rootLike, vb bs ++ (bindGroup sf clo group group ++ clo), body⟩]
      | some (.val v) =>
        if opt && cfg.C.nullish v then pure [] else throw (.model "render tag: not a snippet")
      | none => throw (.model "render tag: unknown snippet")
  | .element e => match e.form with
    | .component => match cfg.comps.lookup e.name with
      | none => throw (.model "unknown component")
      | some c => do
        let vs ← compProps cfg sc e.attributes
        let s ← compScope cfg vs (compSnips f fns sc e) c.props
        pure [⟨.br 0, {}, .rootLike, s, c.body⟩]
    | .special .boundary => pure [⟨.br 0, f, .block, sc, e.children⟩]
    | _ => throw (.model "unsupported element")
  | _ => throw (.model "unsupported node")

/-! ## Evaluation -/

/-- The marker of a block (renderer.tree.markers): one comment after its content. -/
def marker : T V Unit := .comment [] () true cfg.markData

/-- The content of the parts, each under its key. -/
def evParts (ev : Part V → R V (List (T V Unit))) : List (Part V) → R V (List (T V Unit))
  | [] => pure []
  | q :: qs => do
    let a ← ev q
    let b ← evParts ev qs
    pure (a.map (T.pre q.key) ++ b)

/-- The value of an attribute by its name. -/
def attrNamed (n : String) : List AttrItem → Option AttrValue
  | [] => none
  | .attribute a :: its => if a.name == n then some a.value else attrNamed n its
  | _ :: its => attrNamed n its

/-- The value of the tag expression of `svelte:element` (sec-svelte-element-static-semantics): the
    single expression of `this`, or the first chunk of a value that is not one expression. -/
def dynTag (sc : EScope V) (its : List AttrItem) : R V V := match attrNamed "this" its with
  | some (.expression e _ _) | some (.chunks _ (.expression e _ :: _)) => cfg.C.eval (vals sc) e
  | some (.chunks _ (.text _ data _ :: _)) => pure (cfg.C.ofString data)
  | _ => throw (.model "svelte:element: no tag")

/-- The items of `svelte:element` other than `this`. -/
def notThis : AttrItem → Bool
  | .attribute a => a.name != "this"
  | _ => true

/-- Whether an item of a run of text (sec-expression-tag-runtime). -/
def isRun : Node → Bool
  | .text _ | .expressionTag _ => true
  | _ => false

/-- The parts of a text run. -/
def runParts : List Node → List TPart
  | [] => []
  | .text t :: ns => .text t.data :: runParts ns
  | .expressionTag t :: ns => .expr t.expr :: runParts ns
  | _ :: ns => runParts ns

/-- White space processing (sec-cleanfragmentnodes) with the option `preserveComments`. -/
def cleanC (f : FCtx) (fns : Ns) (ns : List Node) : List Node :=
  cleanN { wctx f fns with preserveComments := cfg.preserveComments } ns

mutual
/-- **The tree of a fragment** in a scope (sec-instantiatefragment, sec-custom-renderer-nodes). The
    first argument bounds the depth. -/
def evFrag : Nat → Part V → R V (List (T V Unit))
  | 0, _ => throw (.model "recursion bound exhausted")
  | n + 1, q => do
    let fns := fragNs q.f.cls q.f.inh q.par q.body
    let sc ← fragSc cfg (q.f.resetC fns) q.sc q.body
    evRuns n (q.f.below fns) fns sc 0 (cleanC cfg q.f fns q.body)

/-- The trees of the nodes of a fragment after white space processing, in order; the node at position
    `i` has a key that starts with `i`. A run of adjacent texts and expression tags is one text. -/
def evRuns : Nat → FCtx → Ns → EScope V → Nat → List Node → R V (List (T V Unit))
  | 0, _, _, _, _, _ => throw (.model "recursion bound exhausted")
  | _ + 1, _, _, _, _, [] => pure []
  | n + 1, f, fns, sc, i, nd :: rest =>
    if isRun nd then do
      let s ← textRun cfg.C (vals sc) (runParts ((nd :: rest).takeWhile isRun))
      let tl ← evRuns n f fns sc (i + 1) ((nd :: rest).dropWhile isRun)
      pure (.text [.pos i] () s :: tl)
    else do
      let a ← evNode n f fns sc nd
      let tl ← evRuns n f fns sc (i + 1) rest
      pure (a.map (T.pre (.pos i)) ++ tl)

/-- **The trees of one node**: a comment of the markup (renderer.tree.comments); an element under its
    name as written (renderer.tree.elements); the element of `svelte:element` under the value of `this`,
    if that is truthy, keyed by it, and a marker (renderer.construct.svelte-element); for the others
    the content of their parts and a marker. -/
def evNode : Nat → FCtx → Ns → EScope V → Node → R V (List (T V Unit))
  | 0, _, _, _, _ => throw (.model "recursion bound exhausted")
  | n + 1, f, fns, sc, nd =>
    match nd with
    | .comment c => pure [.comment [] () false c.data]
    | .element e => match e.form with
      | .regular => do
        let cls := clsU f.cls e.name e.children
        let ens := elemNs e.name fns f.encl
        let items ← elemItems cfg false sc e.attributes
        let kids ← evFrag n ⟨.br 0, f.inside e.name ens (ofM (Markup.childNs e.name cls)),
          .regular e.name cls, sc, e.children⟩
        pure [.elem [] () e.name items kids]
      | .special .element => do
        let v ← dynTag cfg sc e.attributes
        if cfg.C.truthy v then match cfg.C.string? v with
          | none => throw (.model "svelte:element: the tag is not a String")
          | some t => do
            let items ← elemItems cfg true sc (e.attributes.filter notThis)
            let kids ← evFrag n ⟨.br 0, f.resetC f.seNs, .fixed f.seNs, sc, e.children⟩
            pure [.elem [.tag t] () t items kids, marker cfg]
        else pure [marker cfg]
      | _ => do
        let ps ← plan cfg f fns sc nd
        let ts ← evParts (evFrag n) ps
        pure (ts ++ [marker cfg])
    | _ => do
      let ps ← plan cfg f fns sc nd
      let ts ← evParts (evFrag n) ps
      pure (ts ++ [marker cfg])
end

/-- The tree of a component in the scope of its template. -/
def evRoot (n : Nat) (root : List Node) (sc : EScope V) : R V (List (T V Unit)) :=
  evFrag cfg n ⟨.br 0, {}, .rootLike, sc, root⟩

/-! ## Calls -/

/-- A call of the implementation on a renderer (sec-renderer-objects); nodes are variables in the order
    of creation. A creation says whether the node is a marker. -/
inductive Call (V : Type) where
  | create (mark : Bool) (k : NewKind)
  | setText (x : Nat) (s : String)
  | setAttr (x : Nat) (k : String) (v : V)
  | remAttr (x : Nat) (k : String)
  | insert (p x : Nat)
  | remove (x : Nat)

/-- The calls as a renderer-generic program (`SvelteElements/Renderer.lean`); nodes are inserted at the
    end of their parent. -/
def toProg : List (Call V) → Prog V → Prog V
  | [], next => next
  | .create _ k :: cs, next => .create k (toProg cs next)
  | .setText x s :: cs, next => .setText x s (toProg cs next)
  | .setAttr x k v :: cs, next => .setAttribute x k v (toProg cs next)
  | .remAttr x k :: cs, next => .removeAttribute x k (toProg cs next)
  | .insert p x :: cs, next => .insert p x none (toProg cs next)
  | .remove x :: cs, next => .remove x (toProg cs next)

/-- A change of one attribute. -/
inductive AOp (V : Type) where
  | set (k : String) (v : V)
  | rem (k : String)

/-- The attribute that a change is about. -/
def AOp.name : AOp V → String
  | .set k _ => k
  | .rem k => k

/-- The call that makes a change on the element `x`. -/
def AOp.call (x : Nat) : AOp V → Call V
  | .set k v => .setAttr x k v
  | .rem k => .remAttr x k

/-- Whether an element with these items has the attribute, and its value: the item, unless it is
    nullish (renderer.attr.nullish). -/
def want (items : List (String × V)) (k : String) : Option V :=
  (oget items k).filter fun v => !cfg.C.nullish v

/-- The change for one item, given the previous items (renderer.attr.update, renderer.attr.nullish):
    `removeAttribute` for a nullish value when the element has the attribute (or initially, if the
    implementation does so); `setAttribute` with the value otherwise, unless it is the same as
    before. -/
def opOf (old : List (String × V)) (p : String × V) : List (AOp V) :=
  if cfg.C.nullish p.2 then
    (if (want cfg old p.1).isSome || (!ohas old p.1 && cfg.rmInit p.2) then [.rem p.1] else [])
  else match want cfg old p.1 with
    | some v0 => if cfg.same v0 p.2 then [] else [.set p.1 p.2]
    | none => [.set p.1 p.2]

/-- **The attribute calls of an element** from its previous items to the new ones: the attributes
    whose item is gone are removed, then `opOf` for each item. -/
def ops (old new : List (String × V)) : List (AOp V) :=
  (((old.map (·.1)).filter fun k => !ohas new k && (want cfg old k).isSome).map .rem) ++
    new.flatMap (opOf cfg old)

/-- Whether a mounted node can be kept for a new one: the same place and the same kind (for an element
    the same name). -/
def compat (o : T V Nat) (t : T V Unit) : Bool :=
  keyEq cfg o.keyOf t.keyOf && match o, t with
    | .text _ _ _, .text _ _ _ => true
    | .comment _ _ m d, .comment _ _ m' d' => m == m' && d == d'
    | .elem _ _ n _ _, .elem _ _ n' _ _ => n == n'
    | _, _ => false

/-- The first mounted node that can be kept, and the others. -/
def pick (t : T V Unit) : List (T V Nat) → Option (T V Nat) × List (T V Nat)
  | [] => (none, [])
  | o :: os => if compat cfg o t then (some o, os) else ((pick t os).1, o :: (pick t os).2)

/-- The result of an update of a node or a list: the calls, the mounted trees and the number of
    variables. -/
structure Res (V L : Type) where
  calls : List (Call V)
  lay : L
  len : Nat

mutual
/-- **The calls for one node** under the parent `p`, keeping the mounted node `o` if there is one; `len`
    variables are bound. A kept text gets `setText` if its text differs; a kept element gets the changes
    of its attributes and the update of its children; any other node is created with its kind, filled
    and inserted. -/
def updT (p : Nat) (o : Option (T V Nat)) : T V Unit → Nat → Res V (T V Nat)
  | .text k _ s, len => match o with
    | some (.text _ x s0) => ⟨(if s0 = s then [] else [.setText x s]) ++ [.insert p x], .text k x s, len⟩
    | _ => ⟨[.create false (.text s), .insert p len], .text k len s, len + 1⟩
  | .comment k _ m d, len => match o with
    | some (.comment _ x _ _) => ⟨[.insert p x], .comment k x m d, len⟩
    | _ => ⟨[.create m (.comment d), .insert p len], .comment k len m d, len + 1⟩
  | .elem k _ n as cs, len => match o with
    | some (.elem _ x _ as0 cs0) =>
      let r := updL x cs0 cs len
      ⟨(ops cfg as0 as).map (AOp.call x) ++ (r.calls ++ [.insert p x]), .elem k x n as r.lay, r.len⟩
    | _ =>
      let r := updL len [] cs (len + 1)
      ⟨.create false (.element n) :: ((ops cfg [] as).map (AOp.call len) ++ (r.calls ++ [.insert p len])),
        .elem k len n as r.lay, r.len⟩

/-- **The calls for the children of `p`**: the mounted children are `avail`; the new ones in order, each
    keeping the first mounted child it can; then the mounted children that were not kept are removed.
    With `avail = []` this is the mount. -/
def updL (p : Nat) (avail : List (T V Nat)) : List (T V Unit) → Nat → Res V (List (T V Nat))
  | [], len => ⟨avail.map fun o => .remove o.at, [], len⟩
  | t :: ts, len =>
    let a := updT p (pick cfg t avail).1 t len
    let b := updL p (pick cfg t avail).2 ts a.len
    ⟨a.calls ++ b.calls, a.lay :: b.lay, b.len⟩
end

/-- **A run**: the trees to show one after the other under `p`, from the mounted trees `lay`; with
    `lay = []` the first is the mount and the others are updates. -/
def runUI (p : Nat) : List (T V Nat) → List (List (T V Unit)) → Nat → Res V (List (T V Nat))
  | lay, [], len => ⟨[], lay, len⟩
  | lay, t :: ts, len =>
    let a := updL cfg p lay t len
    let b := runUI p a.lay ts a.len
    ⟨a.calls ++ b.calls, b.lay, b.len⟩

end SvelteElements.Pkg22CustomRenderers03
