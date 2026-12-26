/-
  Annex D.12 (SvelteElements), package "22-custom-renderers-05": the events of custom renderer content
  (sec-custom-renderer-events, sec-custom-renderer-on).

  Packages 03 and 04 evaluate a template to a tree and give the calls of a mount and of its updates for
  nodes and attributes. This file adds the event listeners, with the same trees `T`:

  * `Evs`: what the start tag of an element says about listeners: its event attributes, whose handler is
    evaluated when the listener is called (`Hd.late`), or, on an element with a spread attribute, the
    event handlers of the merged object (`Hd.val`); and its actions and attachments, whose functions can
    call `on` of `svelte/events`. `evsX` derives it from the start tag;
  * `evFragE`, `evRunsE`, `evNodeE`: the evaluation of package 04 (`evFragX`), whose elements carry `Evs`;
  * `ElSt`: the state of the listeners of one element; `elNew`, `elUpd`, `elDel`: the calls of its
    creation, its update and its destruction;
  * `upT`, `upL`: `updT` and `updL` of package 03 with the listeners, and with the renderer on which each
    call is made;
  * `RunSt`, `stepR`: a run: a mount, updates, an unmount, and calls of the functions that `on` returned.

  The calls that a listener makes are in `Pkg22CustomRenderers05Call.lean`.
-/
import SvelteElements.Pkg22CustomRenderers04
import SvelteRender.Pkg12Events02

namespace SvelteElements.Pkg22CustomRenderers05

open SvelteCore SvelteRender SvelteRender.Unify SvelteRender.BindEventsExt
open SvelteElements (NewKind Rd place)
open SvelteRender.BindEventsExt.Markup (merge)
open SvelteRender.Pkg12Events02 (eventAttributeTarget startsWithOn)
open SvelteElements.Pkg22CustomRenderers03
open SvelteElements.Pkg22CustomRenderers04

set_option autoImplicit false

/-! ## The start tag -/

/-- The handler of an event attribute: an expression with its scope, evaluated at each call of the
    listener (sec-createhandlerfunction step 5), or a value of the merged object
    (sec-applyspreadeventhandler step 5). -/
inductive Hd (V : Type) where
  | late (e : Js) (sc : EScope V)
  | val (v : V)

/-- An action (`once`: it is called when the element is created) or an attachment (it is called again when
    its function is another one), with its function. -/
structure Act (V : Type) where
  once : Bool
  fn : V

/-- What a start tag says about listeners: whether its attributes are merged (an element with a spread
    attribute, `svelte:element`), the names and handlers of its event attributes, and its actions and
    attachments. -/
structure Evs (V : Type) where
  merged : Bool
  hs : List (String × Hd V)
  acts : List (Act V)

/-- Nothing about listeners. -/
def Evs.none {V : Type} : Evs V := ⟨false, [], []⟩

/-- An operation of an action or attachment that is about listeners (sec-custom-renderer-on): a call of
    `on(element, type, handler, options)`, or a call of the function that the `i`-th call of `on` in the
    same run returned. -/
inductive UOp (V : Type) where
  | on (type : String) (h opts : V)
  | off (i : Nat)

/-- What rendering depends on, beside `CfgX` of package 04: what the function of an action or attachment
    does with listeners when it is called, and which functions of `on` its teardown calls (nothing for a value
    that is not a function, attach.falsy); and when two values are the same function. -/
structure CfgE (V : Type) where
  x : CfgX V
  user : V → List (UOp V) × List Nat
  sameFn : V → V → Bool

variable {V : Type} (c : CfgE V)

/-- Whether an attribute is an event attribute (sec-iseventattribute): its name begins with `on`, case
    sensitively, and its value is one expression. The name can be `on` itself (event.attr.empty-type). -/
def isEv (a : Attribute) : Bool := startsWithOn a.name && a.value.singleExpression?.isSome

/-- The event attributes of a start tag without a spread, each with its handler expression, which is not
    evaluated (event.handler.reevaluated). -/
def lateEvs (sc : EScope V) : List AttrItem → List (String × Hd V)
  | [] => []
  | .attribute a :: its => match a.value.singleExpression? with
    | some e => if isEv a then (a.name, .late e sc) :: lateEvs sc its else lateEvs sc its
    | none => lateEvs sc its
  | _ :: its => lateEvs sc its

/-- The event handlers of a merged object (event.spread.handler): the properties whose key begins with
    `on`. -/
def mergedEvs (raw : List (String × V)) : List (String × Hd V) :=
  ((merge raw).filter fun p => startsWithOn p.1).map fun p => (p.1, .val p.2)

/-- The actions and attachments of a start tag, in order, with the values of their expressions. -/
def actsOf (sc : EScope V) : List AttrItem → R V (List (Act V))
  | [] => pure []
  | .attach e _ :: its => do
    let v ← c.x.base.C.eval (vals sc) e
    let r ← actsOf sc its
    pure (⟨false, v⟩ :: r)
  | .directive d :: its =>
    if d.kind == .use then do
      let v ← c.x.base.C.eval (vals sc) (Lower.identJs d.name d.nameSpan)
      let r ← actsOf sc its
      pure (⟨true, v⟩ :: r)
    else actsOf sc its
  | _ :: its => actsOf sc its

/-- **What a start tag says about listeners** (sec-custom-renderer-events). `dyn`: a `svelte:element`. Two
    event attributes with the same name are an early error (attribute_duplicate, sec-attributes-early-errors). -/
def evsX (dyn : Bool) (sc : EScope V) (its : List AttrItem) : R V (Evs V) := do
  let hs ← if spreadMode dyn its then do
      let raw ← rawVals c.x.base true sc its
      pure (mergedEvs raw)
    else if ((lateEvs sc its).map (·.1)).Nodup then pure (lateEvs sc its)
    else throw (.model "attribute_duplicate")
  let as ← actsOf c sc its
  pure ⟨spreadMode dyn its, hs, as⟩

/-- `evsX` for an element in content of the renderer `r`; the listeners of DOM elements are the subject of
    chapter 12 (sec-events) and not of this model. -/
def evsIn (r : Rd) (dyn : Bool) (sc : EScope V) (its : List AttrItem) : R V (Evs V) := match r with
  | .dom => pure Evs.none
  | .custom _ _ _ => evsX c dyn sc its

/-- The attribute items of an element: those of `itemsX`, without the attribute `on` when it is an event
    attribute (event.attr.empty-type). -/
def itemsE (dyn : Bool) (hash : Option String) (sc : EScope V) (its : List AttrItem) : R V (List (String × V)) := do
  let items ← itemsX c.x dyn hash sc its
  pure (if (lateEvs sc its).any (·.1 == "on") then items.filter (·.1 != "on") else items)

/-! ## Evaluation -/

/-- `evParts` for any annotation. -/
def evPartsE {P : Type} (ev : Part V → R V (List (T V P))) : List (Part V) → R V (List (T V P))
  | [] => pure []
  | q :: qs => do
    let a ← ev q
    let b ← evPartsE ev qs
    pure (a.map (T.pre q.key) ++ b)

/-- The marker of a block. -/
def markerE : T V (Evs V) := .comment [] Evs.none true c.x.base.markData

/-- `crossed` of package 04: content of the renderer `g` where `r` is current. -/
def crossedE (r g : Rd) (ts : List (T V (Evs V))) : R V (List (T V (Evs V))) := match place r g with
  | .inPlace => pure ts
  | .cannotCross => throw (.model "renderer_cannot_cross")
  | _ => pure [.elem [] Evs.none (crN g) [] (ts ++ [markerE c])]

/-- `wrapN` of package 04: the content of a component in the wrapper of its custom properties. -/
def wrapE (fns : Ns) (sc : EScope V) (nd : Node) (kids : List (T V (Evs V))) : R V (List (T V (Evs V))) := do
  let w ← wrapN c.x fns sc nd []
  pure (match w with
    | [.elem k _ n as _] => [.elem k Evs.none n as kids]
    | _ => kids)

mutual
/-- **The tree of a fragment** that is written in the component `o` (`evFragX` of package 04), whose
    elements carry what their start tag says about listeners. The first argument bounds the depth. -/
def evFragE : Nat → Own → Part V → R V (List (T V (Evs V)))
  | 0, _, _ => throw (.model "recursion bound exhausted")
  | n + 1, o, q => do
    let fns := fragNs q.f.cls q.f.inh q.par q.body
    let sc ← fragSc c.x.base (q.f.resetC fns) q.sc q.body
    evRunsE n o (q.f.below fns) fns sc 0 (cleanC c.x.base q.f fns q.body)

/-- The trees of the nodes of a fragment after white space processing (`evRunsX`). -/
def evRunsE : Nat → Own → FCtx → Ns → EScope V → Nat → List Node → R V (List (T V (Evs V)))
  | 0, _, _, _, _, _, _ => throw (.model "recursion bound exhausted")
  | _ + 1, _, _, _, _, _, [] => pure []
  | n + 1, o, f, fns, sc, i, nd :: rest =>
    if isRun nd then do
      let s ← textRun c.x.base.C (vals sc) (runParts ((nd :: rest).takeWhile isRun))
      let tl ← evRunsE n o f fns sc (i + 1) ((nd :: rest).dropWhile isRun)
      pure (.text [.pos i] Evs.none s :: tl)
    else do
      let a ← evNodeE n o f fns sc nd
      let tl ← evRunsE n o f fns sc (i + 1) rest
      pure (a.map (T.pre (.pos i)) ++ tl)

/-- **The trees of one node** (`evNodeX`): an element has the listeners of its start tag. -/
def evNodeE : Nat → Own → FCtx → Ns → EScope V → Node → R V (List (T V (Evs V)))
  | 0, _, _, _, _, _ => throw (.model "recursion bound exhausted")
  | n + 1, o, f, fns, sc, nd =>
    let blk : R V (List (T V (Evs V))) := do
      let ps ← planX c.x f fns sc nd
      let ts ← evPartsE (fun q => do
        let ts ← evFragE n (ownOf c.x o nd q) q
        crossedE c o.rd (ownOf c.x o nd q).rd ts) ps
      wrapE c fns sc nd (ts ++ [markerE c])
    match nd with
    | .comment d => pure [.comment [] Evs.none false d.data]
    | .element e => match e.form with
      | .regular => do
        let cls := clsU f.cls e.name e.children
        let ens := elemNs e.name fns f.encl
        let items ← itemsE c false (o.scope e) sc e.attributes
        let ev ← evsIn c o.rd false sc e.attributes
        let kids ← evFragE n o ⟨.br 0, f.inside e.name ens (ofM (Markup.childNs e.name cls)),
          .regular e.name cls, sc, e.children⟩
        pure [.elem [] ev (elN e.name) items kids]
      | .special .element => do
        let v ← dynTag c.x.base sc e.attributes
        if c.x.base.C.truthy v then match c.x.base.C.string? v with
          | none => throw (.model "svelte:element: the tag is not a String")
          | some t => do
            let items ← itemsE c true (o.scope e) sc (e.attributes.filter notThis)
            let ev ← evsIn c o.rd true sc (e.attributes.filter notThis)
            let kids ← evFragE n o ⟨.br 0, f.resetC f.seNs, .fixed f.seNs, sc, e.children⟩
            pure [.elem [.tag t] ev (elN t) items kids, markerE c]
        else pure [markerE c]
      | _ => blk
    | _ => blk
end

/-- **The tree of a component** `o` that is mounted where the renderer `r` is current. -/
def evRootE (n : Nat) (r : Rd) (o : Own) (root : List Node) (sc : EScope V) : R V (List (T V (Evs V))) := do
  let ts ← evFragE c n o (rootP o root sc)
  crossedE c r o.rd ts

/-! ## The listeners of one element -/

/-- The options of a call: `{ capture }` for an event attribute, or the value that `on` was called with. -/
inductive Opts (V : Type) where
  | capture (b : Bool)
  | given (v : V)

/-- A listener function of an element: the `k`-th one that an event attribute of the element added, or the
    one of the `i`-th call of `on` in the `g`-th run of an action or attachment of the element. -/
inductive Lis where
  | attr (k : Nat)
  | user (g i : Nat)
deriving DecidableEq, Repr

/-- A call of `addEventListener` or `removeEventListener` of a renderer (sec-renderer-objects) for the
    element `x`. -/
inductive LOp (V : Type) where
  | add (x : Nat) (type : String) (o : Opts V) (l : Lis)
  | rem (x : Nat) (type : String) (o : Opts V) (l : Lis)

/-- A call of `on` that was made (sec-custom-renderer-on): its arguments. -/
structure OnRec (V : Type) where
  type : String
  h : V
  opts : V

/-- A run of an action or attachment: its function, the calls of `on` that it made, and which of the
    returned functions its teardown calls. -/
structure URun (V : Type) where
  fn : V
  ons : List (OnRec V)
  tear : List Nat

/-- The state of the listeners of an element: what its start tag says now, the event attributes that have a
    listener, with its number, the number of the next one, all runs of its actions and attachments, and the
    run of each action and attachment now. -/
structure ElSt (V : Type) where
  src : Evs V
  att : List (String × Nat)
  next : Nat
  runs : List (URun V)
  cur : List Nat

/-- Whether an event attribute has a listener with this handler (renderer.event.spread): not when it is a
    value of a merged object that is nullish. -/
def live : Hd V → Bool
  | .late _ _ => true
  | .val v => !c.x.base.C.nullish v

/-- The names of the event attributes that have a listener: all without a spread (renderer.event.listener),
    and in a merged object those with a handler (renderer.event.spread). -/
def wanted (ev : Evs V) : List String := (ev.hs.filter fun p => !ev.merged || live c p.2).map (·.1)

/-- The type for the event attribute `name` (renderer.event.capture). -/
def attrType (name : String) : String := (eventAttributeTarget name).type
/-- The options for the event attribute `name` (renderer.event.capture). -/
def attrOpts (name : String) : Opts V := .capture (eventAttributeTarget name).capture

/-- The listeners that are not wanted any more, and those that stay. -/
def dropped (w : List String) (att : List (String × Nat)) : List (String × Nat) :=
  att.filter fun a => !w.contains a.1
/-- The listeners that stay. -/
def stay (w : List String) (att : List (String × Nat)) : List (String × Nat) :=
  att.filter fun a => w.contains a.1
/-- The new listeners, numbered from `n`. -/
def fresh (w : List String) (att : List (String × Nat)) (n : Nat) : List (String × Nat) :=
  (w.filter fun k => !att.any (·.1 == k)).zipIdx n

/-- **The calls for the event attributes of the element `x`** (sec-applyspreadeventhandler,
    sec-attacheventattribute), from the attached listeners `att` to the wanted names `w`: a listener whose
    name is not wanted is removed, and a wanted name without a listener gets one. -/
def syncOps (x : Nat) (w : List String) (att : List (String × Nat)) (n : Nat) : List (LOp V) :=
  (dropped w att).map (fun a => .rem x (attrType a.1) (attrOpts a.1) (.attr a.2)) ++
    (fresh w att n).map fun a => .add x (attrType a.1) (attrOpts a.1) (.attr a.2)

/-- A call of the function that `on` returned (renderer.event.on), for the `i`-th call of `on` in the run
    `g` with the calls `ons`. -/
def offOp (x g : Nat) (ons : List (OnRec V)) (i : Nat) : List (LOp V) := match ons[i]? with
  | some r => [.rem x r.type (.given r.opts) (.user g i)]
  | none => []

/-- The operations of the run `g` of an action or attachment, and the calls of `on` that it made. -/
def runOps (x g : Nat) : List (UOp V) → List (OnRec V) → List (LOp V) × List (OnRec V)
  | [], ons => ([], ons)
  | .on t h o :: us, ons =>
    let r := runOps x g us (ons ++ [⟨t, h, o⟩])
    (.add x t (.given o) (.user g ons.length) :: r.1, r.2)
  | .off i :: us, ons =>
    let r := runOps x g us ons
    (offOp x g ons i ++ r.1, r.2)

/-- The run `g` of the function `fn` on the element `x`. -/
def startRun (x g : Nat) (fn : V) : List (LOp V) × URun V :=
  let r := runOps x g (c.user fn).1 []
  (r.1, ⟨fn, r.2, (c.user fn).2⟩)

/-- The teardown of the run `g`. -/
def tearRun (x g : Nat) (u : URun V) : List (LOp V) := u.tear.flatMap (offOp x g u.ons)

/-- The run that an action or attachment keeps (attach.same, attach.change): that of an action, and that of
    an attachment whose function is the same. -/
def keptRun (runs : List (URun V)) (g : Option Nat) (a : Act V) : Option Nat := match g with
  | none => none
  | some g => match runs[g]? with
    | some u => if a.once || c.sameFn u.fn a.fn then some g else none
    | none => none

/-- The teardowns of the attachments of an element whose function is another one, each with its run so far
    (none: no run). They are made by the block effects of the attachments (sec-applyattachment), so all of them
    come before the new runs, which are effects. -/
def tearActs (x : Nat) (runs : List (URun V)) (as : List (Option Nat × Act V)) : List (LOp V) :=
  as.flatMap fun q => match keptRun c runs q.1 q.2, q.1.bind fun g => (runs[g]?).map fun u => (g, u) with
    | none, some (g, u) => tearRun x g u
    | _, _ => []

/-- The new runs of the actions and attachments of an element, and the run of each of them now. -/
def stepActs (x : Nat) : List (URun V) → List (Option Nat × Act V) → List (LOp V) × List (URun V) × List Nat
  | runs, [] => ([], runs, [])
  | runs, (g, a) :: rest =>
    match keptRun c runs g a with
    | some g =>
      let r := stepActs x runs rest
      (r.1, r.2.1, g :: r.2.2)
    | none =>
      let s := startRun c x runs.length a.fn
      let r := stepActs x (runs ++ [s.2]) rest
      (s.1 ++ r.1, r.2.1, runs.length :: r.2.2)

/-- An element without listeners. -/
def ElSt.init : ElSt V := ⟨Evs.none, [], 0, [], []⟩

/-- **An update of the listeners of the element `x`** to what its start tag says now: the event attributes,
    then the actions and attachments (event.attach.before-actions). -/
def elUpd (x : Nat) (st : ElSt V) (ev : Evs V) : List (LOp V) × ElSt V :=
  let w := wanted c ev
  let as := (List.range ev.acts.length).map (fun i => st.cur[i]?) |>.zip ev.acts
  let u := stepActs c x st.runs as
  (syncOps x w st.att st.next ++ (tearActs c x st.runs as ++ u.1),
    ⟨ev, stay w st.att ++ fresh w st.att st.next, st.next + (fresh w st.att st.next).length, u.2.1, u.2.2⟩)

/-- **The destruction of the element `x`** (sec-destroyeffect): the teardowns of the current runs of its
    actions and attachments. Its event attributes have no teardown. -/
def elDel (x : Nat) (st : ElSt V) : List (LOp V) :=
  st.cur.flatMap fun g => match st.runs[g]? with
    | some u => tearRun x g u
    | none => []

/-- A call of the function that the `i`-th `on` of the run `g` returned, at any time. -/
def elOff (x : Nat) (st : ElSt V) (g i : Nat) : List (LOp V) := match st.runs[g]? with
  | some u => offOp x g u.ons i
  | none => []

/-! ## Updates of trees -/

/-- What happens to an element. -/
inductive ElEv (V : Type) where
  | new (x : Nat) (ev : Evs V)
  | upd (x : Nat) (st : ElSt V) (ev : Evs V)
  | del (x : Nat) (st : ElSt V)
  | off (x : Nat) (st : ElSt V) (g i : Nat)

/-- The listener calls of what happens to an element. A creation is an update from nothing. -/
def ElEv.ops : ElEv V → List (LOp V)
  | .new x ev => (elUpd c x ElSt.init ev).1
  | .upd x st ev => (elUpd c x st ev).1
  | .del x st => elDel x st
  | .off x st g i => elOff x st g i

/-- A step of the implementation on the renderer `r`: a call about nodes and attributes, or what happens to
    the listeners of an element. -/
inductive Step (V : Type) where
  | node (r : Rd) (a : Call V)
  | el (r : Rd) (e : ElEv V)

/-- A call on a renderer. -/
inductive Cl (V : Type) where
  | node (a : Call V)
  | lis (a : LOp V)

/-- The calls of a step, with the renderer that they are made on. -/
def Step.calls : Step V → List (Rd × Cl V)
  | .node r a => [(r, .node a)]
  | .el r e => (e.ops c).map fun a => (r, .lis a)

/-- A mounted tree: each node with its variable and the state of its listeners. -/
abbrev M (V : Type) := T V (Nat × ElSt V)

/-- A mounted element with its renderer. -/
structure El (V : Type) where
  r : Rd
  x : Nat
  st : ElSt V

mutual
/-- The elements of a mounted tree in content of `r`, in document order. -/
def elts (r : Rd) : M V → List (El V)
  | .text _ _ _ | .comment _ _ _ _ => []
  | .elem _ a n _ cs => ⟨r, a.1, a.2⟩ :: eltsL (under r n) cs
/-- `elts` for a list. -/
def eltsL (r : Rd) : List (M V) → List (El V)
  | [] => []
  | t :: ts => elts r t ++ eltsL r ts
end

/-- A tree without its children and with another annotation: what `compat` of package 03 looks at. -/
def shell {P Q : Type} (q : Q) : T V P → T V Q
  | .text k _ s => .text k q s
  | .comment k _ m d => .comment k q m d
  | .elem k _ n _ _ => .elem k q n [] []

/-- Whether two start tags can be the same one at two times: with a spread or not, the names of the event
    attributes (without a spread) and the number and kinds of the actions and attachments do not
    change. -/
def sameTag (a b : Evs V) : Bool :=
  a.merged == b.merged && (a.merged || a.hs.map (·.1) == b.hs.map (·.1)) &&
    a.acts.map (·.once) == b.acts.map (·.once)

/-- Whether a mounted node is kept for a new one: the same place and kind (`compat` of package 03), and for
    an element the same start tag. -/
def compatE (o : M V) (t : T V (Evs V)) : Bool :=
  compat c.x.base (shell o.at.1 o) (shell () t) && sameTag o.at.2.src t.at

/-- The first mounted node that is kept, and the others (`pick` of package 03). -/
def pickE (t : T V (Evs V)) : List (M V) → Option (M V) × List (M V)
  | [] => (none, [])
  | o :: os => if compatE c o t then (some o, os) else ((pickE t os).1, o :: (pickE t os).2)

/-- The steps that destroy a mounted node (sec-destroyeffect): what happens to the elements in it, and the
    removal of the node. -/
def destroy (r : Rd) (o : M V) : List (Step V) :=
  (elts r o).map (fun e => .el e.r (.del e.x e.st)) ++ [.node r (.remove o.at.1)]

/-- The result of an update. -/
structure Rs (V L : Type) where
  steps : List (Step V)
  lay : L
  len : Nat

mutual
/-- **The steps for one node** (`updT` of package 03) in content of the renderer `r`: a new element gets its
    attributes and its listeners; a kept one the changes. -/
def upT (r : Rd) (p : Nat) (o : Option (M V)) : T V (Evs V) → Nat → Rs V (M V)
  | .text k _ s, len => match o with
    | some (.text _ a s0) => ⟨(if s0 = s then [] else [.node r (.setText a.1 s)]) ++ [.node r (.insert p a.1)],
        .text k a s, len⟩
    | _ => ⟨[.node r (.create false (.text s)), .node r (.insert p len)], .text k (len, ElSt.init) s, len + 1⟩
  | .comment k _ m d, len => match o with
    | some (.comment _ a _ _) => ⟨[.node r (.insert p a.1)], .comment k a m d, len⟩
    | _ => ⟨[.node r (.create m (.comment d)), .node r (.insert p len)], .comment k (len, ElSt.init) m d, len + 1⟩
  | .elem k ev n as cs, len => match o with
    | some (.elem _ a _ as0 cs0) =>
      let q := upL (under r n) a.1 cs0 cs len
      ⟨((ops c.x.base as0 as).map fun b => .node r (b.call a.1)) ++
          .el r (.upd a.1 a.2 ev) :: (q.steps ++ [.node r (.insert p a.1)]),
        .elem k (a.1, (elUpd c a.1 a.2 ev).2) n as q.lay, q.len⟩
    | _ =>
      let q := upL (under r n) len [] cs (len + 1)
      ⟨.node r (.create false (.element n)) :: (((ops c.x.base [] as).map fun b => .node r (b.call len)) ++
          .el r (.new len ev) :: (q.steps ++ [.node r (.insert p len)])),
        .elem k (len, (elUpd c len ElSt.init ev).2) n as q.lay, q.len⟩

/-- **The steps for the children of `p`** (`updL` of package 03): the mounted nodes that are not kept are
    destroyed. With `avail = []` this is the mount, and with no new trees the unmount. -/
def upL (r : Rd) (p : Nat) (avail : List (M V)) : List (T V (Evs V)) → Nat → Rs V (List (M V))
  | [], len => ⟨avail.flatMap (destroy r), [], len⟩
  | t :: ts, len =>
    let a := upT r p (pickE c t avail).1 t len
    let b := upL r p (pickE c t avail).2 ts a.len
    ⟨a.steps ++ b.steps, a.lay :: b.lay, b.len⟩
end

/-! ## Runs -/

/-- The state of a run: the mounted trees, the number of variables, the destroyed elements, whose functions
    of `on` can still be called, and the steps so far. -/
structure RunSt (V : Type) where
  lay : List (M V)
  len : Nat
  dead : List (El V)
  tr : List (Step V)

/-- An input of a run: the trees to show (none: the component is unmounted), or a call of the function that
    the `i`-th `on` of the run `g` of the element `x` returned. -/
inductive Inp (V : Type) where
  | show (ts : List (T V (Evs V)))
  | off (x g i : Nat)

/-- The elements that a list of steps destroys. -/
def deadOf : List (Step V) → List (El V)
  | [] => []
  | .el r (.del x st) :: ss => ⟨r, x, st⟩ :: deadOf ss
  | _ :: ss => deadOf ss

/-- The element with the variable `x`. -/
def findEl (x : Nat) (es : List (El V)) : Option (El V) := es.find? (·.x == x)

/-- **One input** under the node `p` in content of the renderer `r`. -/
def stepR (r : Rd) (p : Nat) (s : RunSt V) : Inp V → RunSt V
  | .show ts =>
    let u := upL c r p s.lay ts s.len
    ⟨u.lay, u.len, s.dead ++ deadOf u.steps, s.tr ++ u.steps⟩
  | .off x g i => match findEl x (eltsL r s.lay ++ s.dead) with
    | some e => { s with tr := s.tr ++ [.el e.r (.off e.x e.st g i)] }
    | none => s

/-- **A run**: a mount, updates, calls of the functions of `on`, an unmount. -/
def runR (r : Rd) (p len : Nat) (is : List (Inp V)) : RunSt V := is.foldl (stepR c r p) ⟨[], len, [], []⟩

/-- The calls of a list of steps. -/
def callsOf (ss : List (Step V)) : List (Rd × Cl V) := ss.flatMap (Step.calls c)

/-! ## What a listener calls -/

/-- **The handler that a listener of an element calls** (renderer.event.listener, renderer.event.spread,
    renderer.event.on): for an event attribute the handler that the start tag gives for its name now, and
    for `on` the handler that it was called with. -/
def handlerOf (st : ElSt V) : Lis → Option (Hd V)
  | .attr k => match st.att.find? (·.2 == k) with
    | some a => (st.src.hs.find? (·.1 == a.1)).map (·.2)
    | none => none
  | .user g i => ((st.runs[g]?).bind (·.ons[i]?)).map fun r => .val r.h

end SvelteElements.Pkg22CustomRenderers05
