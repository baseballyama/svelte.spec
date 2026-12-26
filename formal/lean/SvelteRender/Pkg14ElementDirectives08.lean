/-
  Annex D.6 (SvelteRender), work package 14-element-directives-08: attachment keys, attachments in spread
  attributes and attachments on components (sec-attachment-keys, sec-attach-spread, sec-attach-component).

  * `Tmpl`: component tags, nested in each other to any depth, with attributes, spread attributes and
    attach tags, and the elements of their components, with attributes and spread attributes. A spread is
    one of the views of the props object (`$props()`, a rest object, `$$props`, `$$restProps`) or any
    other object.
  * `number` gives each attach tag its own attachment key; `propsOf` is CreateComponentProps
    (sec-createcomponentprops), layer by layer, `viewOf` CreateRestProps (sec-createrestprops), and
    `hostObjs` the merged objects of the elements (sec-applyspreadattributes).
  * The attachment expressions are evaluated (`evalSites`) when the props object is created, and again
    only when a signal that they read has changed. The property holds either the value or a function that
    evaluates the expression when it is called (`World.lazy`), the two forms that Annex E allows.
  * `planHost`: ApplySpreadAttachments (sec-applyspreadattachments) as the list of the DestroyEffect and
    CreateEffect that it performs; `exec` performs them, with the exceptions of the cleanups
    (sec-runteardown, sec-handleerror); `userPass` are the runs of the `user` effects.
  * `run`: the life of a page: the mount, assignments of variables, the removal by a block, the unmount,
    and another component under the same dynamic component tag.

  JavaScript enters as `JsOracle` and the parameters of `World`. The events are those of package
  14-element-directives-07 without the evaluations, which are implementation-defined here.
-/
import SvelteRender.Pkg14ElementDirectives07
import SvelteRender.IntegAttach
import SvelteRender.UnifySpread

namespace SvelteRender.Pkg14ElementDirectives08

open SvelteCore
open SvelteStatic (Mode)
open SvelteRender.Integ (PKey getP)
open SvelteRender.Unify.Spread (SO EK ElS)
open SvelteRender.Pkg14ElementDirectives05 (HM hostH)
open SvelteRender.Pkg14ElementDirectives07 (Ev Deps Phase callClean changed assign)

/-! ## Values of properties -/

/-- A property value: a JavaScript value, or the function that an implementation may store for an attach
    tag on a component, which evaluates the attachment expression each time it is called (Annex E,
    sec-attach-component); `key` is the attachment key, which tells these functions apart. -/
inductive PV (V : Type) where
  | js (v : V)
  | wrap (key : Nat) (e : Js)

/-- An object: its own properties in order (sec-attachment-keys: a key is a String or a Symbol). -/
abbrev Obj (V : Type) := List (PKey × PV V)

/-- What the model needs of ECMAScript and of the program:
  * `D`: the variables that an expression refers to and those that a function reads (sec-applyattachment);
  * `own`: the own enumerable properties of a value that is spread;
  * `lazy`: whether the property of an attach tag holds the function `PV.wrap` (Annex E);
  * `so`, `ek`: the facts of values and of the elements that ApplySpreadAttributes reads;
  * `el`: the elements. -/
structure World (V H : Type) where
  O : JsOracle V H
  D : Deps V
  own : V → List (PKey × V)
  lazy : Js → Bool
  so : SO V
  ek : EK
  el : Nat → V

/-! ## Templates -/

/-- The views of the props object of a component (sec-props-rest, sec-legacy-dollar-props), with the String
    keys that they leave out: `$props()` as a whole, a rest property next to other names, `$$props`, and
    `$$restProps` with the names of the declared props and the exports. -/
inductive View where
  | props
  | rest (names : List String)
  | dollarProps
  | dollarRestProps (names : List String)

/-- The keys reserved by the implementation, and `children`, that `$$props` leaves out
    (sec-legacy-dollar-props, sec-props-conventions). -/
def reserved : List String := ["$$slots", "$$events", "$$legacy"]

/-- The excluded keys of a view (sec-createrestprops). -/
def View.hidden : View → List String
  | .props => reserved
  | .rest ns => ns ++ reserved
  | .dollarProps => "children" :: reserved
  | .dollarRestProps ns => ns ++ "children" :: reserved

/-- An attribute, a spread of a view of the props object, or a spread of another object
    (sec-attributes-syntax); `α` is the expression. -/
inductive Part (α : Type) where
  | attr (name : String) (a : α)
  | view (w : View)
  | obj (a : α)

/-- An item of a component tag (sec-createcomponentprops): these, or an attach tag. -/
inductive CItem (α : Type) where
  | part (p : Part α)
  | attach (a : α)

/-- A component tag: the component (by its position) whose template contains it, if any, and its items. -/
structure Comp (α : Type) where
  parent : Option Nat
  items : List (CItem α)

/-- An element with spread attributes: the component whose template contains it, and its items. -/
structure Host (α : Type) where
  owner : Nat
  parts : List (Part α)

/-- What one branch of the page renders: component tags, each after the one whose component contains it,
    and the elements of their components, in tree order. -/
structure Tmpl (α : Type) where
  comps : List (Comp α)
  hosts : List (Host α)

/-- An expression in a template: its number, and whether it is the expression of an attach tag. -/
structure Site where
  n : Nat
  e : Js
  att : Bool

section
variable {α : Type}

/-- The expression of an item. -/
def Part.sites : Part α → List α
  | .attr _ a => [a]
  | .view _ => []
  | .obj a => [a]

/-- The expression of an item of a component tag. -/
def CItem.sites : CItem α → List α
  | .part p => p.sites
  | .attach a => [a]

/-- The expressions of a template, in order. -/
def Tmpl.sites (T : Tmpl α) : List α :=
  T.comps.flatMap (fun c => c.items.flatMap CItem.sites) ++ T.hosts.flatMap (fun h => h.parts.flatMap Part.sites)

end

/-- Numbers the expressions of an item from `n` on. -/
def numPart (n : Nat) : Part Js → Part Site × Nat
  | .attr s e => (.attr s ⟨n, e, false⟩, n + 1)
  | .view w => (.view w, n)
  | .obj e => (.obj ⟨n, e, false⟩, n + 1)

/-- Numbers the expression of an item of a component tag. The number of an attach tag stands for the call
    of `createAttachmentKey` that makes its key (attach.component.prop). -/
def numItem (n : Nat) : CItem Js → CItem Site × Nat
  | .part p => (.part (numPart n p).1, (numPart n p).2)
  | .attach e => (.attach ⟨n, e, true⟩, n + 1)

/-- Numbers a list, one element after the other. -/
def numList {α β : Type} (f : Nat → α → β × Nat) : Nat → List α → List β × Nat
  | n, [] => ([], n)
  | n, a :: as =>
    let r := f n a
    let s := numList f r.2 as
    (r.1 :: s.1, s.2)

/-- Numbers the expressions of a component tag. -/
def numComp (n : Nat) (c : Comp Js) : Comp Site × Nat :=
  let r := numList numItem n c.items
  (⟨c.parent, r.1⟩, r.2)

/-- Numbers the expressions of an element. -/
def numHost (n : Nat) (h : Host Js) : Host Site × Nat :=
  let r := numList numPart n h.parts
  (⟨h.owner, r.1⟩, r.2)

/-- The template with its expressions numbered from 0 on, and how many there are: what an instance
    creates once, when it is created. -/
def number (T : Tmpl Js) : Tmpl Site × Nat :=
  let c := numList numComp 0 T.comps
  let h := numList numHost c.2 T.hosts
  (⟨c.1, h.1⟩, h.2)

/-! ## The props objects and the merged objects -/

section
variable {V H : Type} (W : World V H)

/-- Property assignment: an existing key keeps its place (ECMA-262). -/
def setP : Obj V → PKey → PV V → Obj V
  | [], k, v => [(k, v)]
  | p :: o, k, v => if p.1 = k then (k, v) :: o else p :: setP o k v

/-- Copies the properties `q` into `o`, in order (as by object spread). -/
def putAll (o q : Obj V) : Obj V := q.foldl (fun o p => setP o p.1 p.2) o

/-- The own keys of a view of the props object: a String key that is excluded is left out; no Symbol is
    (sec-createrestprops). -/
def viewOf (w : View) (P : Obj V) : Obj V :=
  P.filter (fun p => match p.1 with
    | .str s => !w.hidden.contains s
    | _ => true)

/-- The own enumerable properties of the value of a spread attribute. -/
def ownObj : PV V → Obj V
  | .js v => putAll [] ((W.own v).map (fun p => (p.1, .js p.2)))
  | .wrap _ _ => []

/-- Adds an attribute or a spread attribute to an object (sec-applyspreadattributes step 2;
    sec-createcomponentprops steps 2.b and 2.c). `P` is the props object of the component that contains
    the tag, and `vals` the values of the expressions. -/
def addPart (vals : Nat → PV V) (P : Obj V) (o : Obj V) : Part Site → Obj V
  | .attr name s => setP o (.str name) (vals s.n)
  | .view w => putAll o (viewOf w P)
  | .obj s => putAll o (ownObj W (vals s.n))

/-- Adds an item of a component tag to its props object. An attach tag adds a property whose key is its own
    attachment key (sec-createcomponentprops step 2.e, attach.component.prop); `base` numbers the keys of
    the instance. -/
def addItem (vals : Nat → PV V) (base : Nat) (P : Obj V) (o : Obj V) : CItem Site → Obj V
  | .part p => addPart W vals P o p
  | .attach s => setP o (.att (base + s.n)) (vals s.n)

/-- CreateComponentProps (sec-createcomponentprops) for a component tag in a component with the props `P`. -/
def compObj (vals : Nat → PV V) (base : Nat) (P : Obj V) (items : List (CItem Site)) : Obj V :=
  items.foldl (addItem W vals base P) []

/-- The props object of a component that contains a tag; the page itself has none. -/
def propsAt (ps : List (Obj V)) : Option Nat → Obj V
  | none => []
  | some j => ps.getD j []

/-- The props objects of the component instances, in order. -/
def propsOf (vals : Nat → PV V) (base : Nat) (cs : List (Comp Site)) : List (Obj V) :=
  cs.foldl (fun ps c => ps ++ [compObj W vals base (propsAt ps c.parent) c.items]) []

/-- The merged object of an element (sec-applyspreadattributes steps 1 and 2, sec-attach-spread). -/
def hostObj (vals : Nat → PV V) (P : Obj V) (parts : List (Part Site)) : Obj V :=
  parts.foldl (addPart W vals P) []

/-- The merged objects of the elements, in tree order. -/
def hostObjs (vals : Nat → PV V) (base : Nat) (T : Tmpl Site) : List (Obj V) :=
  T.hosts.map (fun h => hostObj W vals (propsAt (propsOf W vals base T.comps) (some h.owner)) h.parts)

/-- `Object.keys` of an object: its String keys, in order (attach.component.prop). -/
def objectKeys (o : Obj V) : List String :=
  o.filterMap (fun p => match p.1 with | .str s => some s | _ => none)

/-- The String-keyed properties of an object: what the steps of ApplySpreadAttributes after step 2 read
    (sec-applyspreadattributes). -/
def strs (o : Obj V) : List (String × V) :=
  o.filterMap (fun p => match p with | (.str s, .js v) => some (s, v) | _ => none)

/-! ## ToBoolean, IsStrictlyEqual -/

/-- ToBoolean of a property value (sec-applyspreadattachments step 1): functions are truthy. -/
def truthy : PV V → Bool
  | .js v => W.O.toBoolean v
  | .wrap _ _ => true

/-- IsStrictlyEqual of property values (sec-applyspreadattachments step 2.b). -/
def strictEq : PV V → PV V → Bool
  | .js a, .js b => W.O.isStrictlyEqual a b
  | .wrap a e, .wrap b e' => decide (a = b ∧ e = e')
  | _, _ => false

/-! ## The state of the page -/

/-- An effect that applies an attachment: the element and the key (`effects` of sec-attach-spread is a
    mapping of the element), the value, the function that the last call returned, the variables that the
    attachment read, and whether the `user` effect waits for its first run. -/
structure Kid (V : Type) where
  id : Nat × Nat
  fn : PV V
  clean : Option V
  own : List String
  due : Bool

/-- An event of the attachment under the key `id.2` on the element `id.1`; `live`: whether the element is in
    the document at that time. -/
structure Entry (V : Type) where
  id : Nat × Nat
  ev : Ev V
  live : Bool

/-- An element: the last merged object (`previous` of sec-attach-spread), and what ApplySpreadAttributes made
    of it, with the object that it returned. -/
structure HostSt (V : Type) where
  obj : Option (Obj V)
  dom : ElS V × List (String × V)

/-- The state of the page: the heap, the events, the exceptions that the error boundary handled, the
    variables, whether the elements are in the document, the template and the values of its expressions, the
    first attachment key and the first element of this instance (`base`, `hb`) and of the next one (`next`,
    `nextHost`), the elements, the keys of the mappings `effects` in the order in which they were added, and
    the effects of the attachments in tree order. -/
structure Page (V H : Type) where
  heap : H
  log : List (Entry V)
  handled : List V
  sc : Scope V
  phase : Phase
  tmpl : Tmpl Site
  vals : Nat → PV V
  base : Nat
  next : Nat
  hb : Nat
  nextHost : Nat
  hosts : List (HostSt V)
  keys : List (Nat × Nat)
  kids : List (Kid V)

/-! ## The effects of the attachments -/

/-- What a run of a `user` effect does. -/
structure KR (V H : Type) where
  clean : Option V
  own : List String
  heap : H
  evs : List (Ev V)
  err : Option (Err V)

/-- The call of a truthy value with the element (sec-applyattachment step 3.e.i.1): a TypeError if it is not
    callable; a returned function is the cleanup (sec-runeffect step 8). -/
def callAtt (sc : Scope V) (el v : V) (h : H) : KR V H :=
  if W.O.isCallable h v then
    match (W.O.call (hostH sc) v W.O.undefined [el] : HM V H V) h with
    | (.error e, h') => ⟨none, W.D.fn v, h', [.call v W.O.undefined [el]], some e⟩
    | (.ok r, h') => ⟨if W.O.isCallable h' r then some r else none, W.D.fn v, h',
        [.call v W.O.undefined [el], .ret r (W.O.isCallable h' r)], none⟩
  else ⟨none, [], h, [], some (.js (W.O.intrinsic "TypeError"))⟩

/-- The call of a property value with the element. The function `PV.wrap` evaluates the attachment
    expression, and calls the value if it is truthy (attach.component.update). -/
def callPV (sc : Scope V) (el : V) : PV V → H → KR V H
  | .js v, h => callAtt W sc el v h
  | .wrap _ e, h =>
    match (W.O.evaluate (hostH sc) e : HM V H V) h with
    | (.error x, h') => ⟨none, [], h', [], some x⟩
    | (.ok v, h') => if W.O.toBoolean v then callAtt W sc el v h' else ⟨none, [], h', [], none⟩

/-- RunEffect of the `user` effect of an attachment (sec-runeffect): the teardown, then the call. -/
def runKid (sc : Scope V) (el : V) (c : Kid V) (h : H) : KR V H :=
  let t := callClean W.O (hostH sc) c.clean h
  match t.2.2 with
  | some e => ⟨none, c.own, t.1, t.2.1, some e⟩
  | none =>
    let r := callPV W sc el c.fn t.1
    { r with evs := t.2.1 ++ r.evs }

/-- The variables that the attachment expression reads when the effect calls the property value. -/
def fnDeps : PV V → List String
  | .js _ => []
  | .wrap _ e => W.D.expr e

/-- What ApplySpreadAttachments and the flush do, one step each: an element gets its new merged object, whose
    attributes are applied; an effect of the mapping `effects` is destroyed (step 1); it is destroyed, if there is
    one, and a new one applies a value (step 2.b); the `user` effect of an attachment runs. -/
inductive Cmd (V : Type) where
  | merge (i : Nat) (next : Obj V)
  | destroy (x : Nat × Nat)
  | apply (x : Nat × Nat) (n : PV V)
  | run (x : Nat × Nat)

/-- The effect of the attachment `x`. -/
def Page.kidAt (p : Page V H) (x : Nat × Nat) : Option (Kid V) := p.kids.find? (fun c => c.id = x)

/-- The events of the attachment `x`. -/
def Page.logAt (p : Page V H) (x : Nat × Nat) : List (Ev V) :=
  p.log.filterMap (fun e => if e.id = x then some e.ev else none)

/-- Adds events of the attachment `x`. -/
def Page.mark (p : Page V H) (x : Nat × Nat) (evs : List (Ev V)) : List (Entry V) :=
  p.log ++ evs.map (fun e => ⟨x, e, decide (p.phase = .shown)⟩)

/-- Adds an effect to those of its element, after them: the effects are in tree order. -/
def ins (c : Kid V) (l : List (Kid V)) : List (Kid V) :=
  l.takeWhile (fun d => decide (d.id.1 ≤ c.id.1)) ++ c :: l.dropWhile (fun d => decide (d.id.1 ≤ c.id.1))

/-- DestroyEffect of the effect of the attachment `x`: the returned function is called (sec-runteardown); the
    effect is gone also when that throws. -/
def destroyAt (p : Page V H) (x : Nat × Nat) : Page V H × Option (Err V) :=
  match p.kidAt x with
  | none => (p, none)
  | some c =>
    let r := callClean W.O (hostH p.sc) c.clean p.heap
    ({ p with heap := r.1, kids := p.kids.filter (fun d => d.id ≠ x), log := p.mark x r.2.1 }, r.2.2)

/-- `effects[x]` becomes an effect that applies the value `n` (sec-applyspreadattachments step 2.b.ii). An
    effect with a falsy value calls nothing (sec-applyattachment step 3.e), and is left out. -/
def createAt (p : Page V H) (x : Nat × Nat) (n : PV V) : Page V H :=
  { p with keys := if x ∈ p.keys then p.keys else p.keys ++ [x],
           kids := if truthy W n then ins ⟨x, n, none, [], true⟩ p.kids else p.kids }

/-- One step. When the cleanup of the previous attachment throws, the new value is not applied: the
    exception leaves ApplySpreadAttachments, or the boundary has destroyed the element
    (sec-applyspreadattachments step 2.b.i). -/
def doCmd (p : Page V H) : Cmd V → Page V H × Option (Err V)
  | .merge i next =>
    ({ p with hosts := p.hosts.modify i (fun s =>
        ⟨some next, Unify.Spread.apply W.so W.ek s.dom.1 s.dom.2 (strs next)⟩) }, none)
  | .destroy x => destroyAt W p x
  | .apply x n =>
    let r := destroyAt W p x
    match r.2 with
    | none => (createAt W r.1 x n, none)
    | some e => (r.1, some e)
  | .run x =>
    match p.kidAt x with
    | none => (p, none)
    | some c =>
      let r := runKid W p.sc (W.el x.1) c p.heap
      ({ p with
          heap := r.heap
          kids := p.kids.map (fun d => if d.id = x then ⟨x, c.fn, r.clean, r.own, false⟩ else d)
          log := p.mark x r.evs }, r.err)

/-! ## Exceptions and the destruction -/

/-- The destruction of the effects `xs`, in order (sec-destroyeffectchildren, sec-runteardown): an exception
    goes to the error boundary if there is a live one, and the destruction goes on; otherwise it goes out of
    the operation. -/
def tearAll (live : Bool) : List (Nat × Nat) → Page V H → Page V H × Option (Err V)
  | [], p => (p, none)
  | x :: xs, p =>
    let r := doCmd W p (.destroy x)
    match r.2 with
    | none => tearAll live xs r.1
    | some (.js v) =>
      if live then tearAll live xs { r.1 with handled := r.1.handled ++ [v] } else (r.1, some (.js v))
    | some e => (r.1, some e)

/-- The branch of the elements is destroyed: they leave the document, then the attachments are destroyed
    (sec-destroyeffect). -/
def remove (live : Bool) (p : Page V H) : Page V H × Option (Err V) :=
  if p.phase = .gone then (p, none) else tearAll W live (p.kids.map (·.id)) { p with phase := .gone }

/-- A flush that ends with an exception drops the effects that have not run
    (reactivity.error.effect-no-boundary-ends-flush). -/
def Page.drop (p : Page V H) : Page V H := { p with kids := p.kids.map (fun c => { c with due := false }) }

/-- HandleError (sec-handleerror): the error boundary (`b`: there is one) destroys its content and handles
    the exception; otherwise it ends the flush. -/
def fail (b : Bool) (p : Page V H) : Err V → Page V H × Option (Err V)
  | .js v =>
    if b then
      let r := remove W true p
      ({ r.1 with handled := r.1.handled ++ [v] }, r.2)
    else (p.drop, some (.js v))
  | e => (p.drop, some e)

/-- The steps, in order, up to the first exception. -/
def exec (b : Bool) : List (Cmd V) → Page V H → Page V H × Option (Err V)
  | [], p => (p, none)
  | c :: cs, p =>
    let r := doCmd W p c
    match r.2 with
    | none => exec b cs r.1
    | some e => fail W b r.1 e

/-! ## ApplySpreadAttachments -/

/-- Whether the attachment under `k` is not applied any more: `next` has no truthy value under it
    (sec-applyspreadattachments step 1). -/
def gone (next : Obj V) (k : Nat) : Bool := !((getP next (.att k)).map (truthy W)).getD false

/-- Whether the value under `k` is a new one (sec-applyspreadattachments step 2.b). -/
def isNew (prev : Option (Obj V)) (k : Nat) (n : PV V) : Bool :=
  match prev with
  | none => true
  | some pr => match getP pr (.att k) with
    | none => true
    | some o => !strictEq W n o

/-- Step 2 of ApplySpreadAttachments for one property. -/
def planProp (i : Nat) (prev : Option (Obj V)) (p : PKey × PV V) : List (Cmd V) :=
  match p.1 with
  | .att k => if isNew W prev k p.2 then [.apply (i, k) p.2] else []
  | _ => []

/-- ApplySpreadAttachments(el, next, previous, effects) (sec-applyspreadattachments) for the element `i`;
    `ks` are the keys of `effects`. -/
def planAtt (i : Nat) (prev : Option (Obj V)) (next : Obj V) (ks : List Nat) : List (Cmd V) :=
  (ks.filter (gone W next)).map (fun k => .destroy (i, k)) ++ next.flatMap (planProp W i prev)

/-- The `block` effect of the element at position `j` with spread attributes: the attributes, then the
    attachments (sec-attach-spread). -/
def planHost (p : Page V H) (j : Nat) (prev : Option (Obj V)) (next : Obj V) : List (Cmd V) :=
  .merge j next :: planAtt W (p.hb + j) prev next ((p.keys.filter (·.1 = p.hb + j)).map (·.2))

/-- The `block` effects of the elements, in tree order. An element whose merged object has the same values
    under the attachment keys has nothing to do. -/
def blockPass (p : Page V H) : List (Cmd V) :=
  ((p.hosts.zip (hostObjs W p.vals p.base p.tmpl)).zipIdx).flatMap
    (fun q => planHost W p q.2 q.1.1.obj q.1.2)

/-- Whether the `user` effect of an attachment runs: it is new, or a signal that it read has changed: `cs`
    are the variables that have changed (attach.tracking). -/
def wants (cs : List String) (c : Kid V) : Bool := c.due || (fnDeps W c.fn ++ c.own).any cs.contains

/-- The runs of the `user` effects, in tree order (sec-runusereffects). -/
def userPass (cs : List String) (p : Page V H) : List (Cmd V) :=
  (p.kids.filter (wants W cs)).map (fun c => .run c.id)

/-! ## The expressions -/

/-- The evaluation of an expression of the template. The expression of an attach tag is not evaluated here
    if the property holds the function `PV.wrap`. -/
def evalSite (sc : Scope V) (base : Nat) (s : Site) (h : H) : Except (Err V) (PV V) × H :=
  if s.att && W.lazy s.e then (.ok (.wrap (base + s.n) s.e), h)
  else match (W.O.evaluate (hostH sc) s.e : HM V H V) h with
    | (.ok v, h') => (.ok (.js v), h')
    | (.error e, h') => (.error e, h')

/-- The evaluation of the expressions that `sel` selects, in order; the others keep their values. -/
def evalSites (sc : Scope V) (base : Nat) (sel : Site → Bool) :
    List Site → (Nat → PV V) → H → (Nat → PV V) × H × Option (Err V)
  | [], vals, h => (vals, h, none)
  | s :: ss, vals, h =>
    if sel s then
      match evalSite W sc base s h with
      | (.ok v, h') => evalSites sc base sel ss (fun n => if n = s.n then v else vals n) h'
      | (.error e, h') => (vals, h', some e)
    else evalSites sc base sel ss vals h

/-- Whether an expression is evaluated again: a variable that it refers to has changed. -/
def stale (cs : List String) (s : Site) : Bool := (W.D.expr s.e).any cs.contains

/-! ## The operations -/

/-- The evaluation of expressions and the `block` effects of the elements. -/
def refresh (b : Bool) (sel : Site → Bool) (p : Page V H) : Page V H × Option (Err V) :=
  let r := evalSites W p.sc p.base sel p.tmpl.sites p.vals p.heap
  let q := { p with vals := r.1, heap := r.2.1 }
  match r.2.2 with
  | some e => fail W b q e
  | none => exec W b (blockPass W q) q

/-- The instance of a template before its expressions are evaluated. The attachment keys and the elements are
    new ones (attach.component.prop). -/
def Page.enter (p : Page V H) (T : Tmpl Js) : Page V H :=
  { p with
    phase := .built
    tmpl := (number T).1
    vals := fun _ => .js W.O.undefined
    base := p.next
    next := p.next + (number T).2
    hb := p.nextHost
    nextHost := p.nextHost + (number T).1.hosts.length
    hosts := (number T).1.hosts.map (fun _ => ⟨none, ElS.init, []⟩) }

/-- The mount of a template: the props objects and the elements are created, the elements are inserted into
    the document, and the `user` effects run. -/
def mountOn (b : Bool) (p : Page V H) (T : Tmpl Js) : Page V H × Option (Err V) :=
  let r := refresh W b (fun _ => true) (p.enter W T)
  match r.2, r.1.phase with
  | none, .built => let q := { r.1 with phase := .shown }; exec W b (userPass W [] q) q
  | _, _ => ({ r.1 with phase := .gone }, r.2)

/-- What happens to the page: assignments to variables and a flush; a block removes the elements; the
    component is unmounted; the value of the dynamic component changes, and the branch of the old one is
    destroyed and `T` is mounted (attach.component.spread). -/
inductive Act (V : Type) where
  | write (sets : List (String × V))
  | remove
  | unmount
  | swap (T : Tmpl Js)

/-- A flush after the variables `cs` have changed. -/
def flush (b : Bool) (cs : List String) (p : Page V H) : Page V H × Option (Err V) :=
  let r := refresh W b (stale W cs) p
  match r.2, r.1.phase with
  | none, .shown => exec W b (userPass W cs r.1) r.1
  | _, _ => r

/-- One operation, on a page of a component of mode `m`. -/
def step (b : Bool) (m : Mode) (p : Page V H) : Act V → Page V H × Option (Err V)
  | .write sets =>
    let q := { p with sc := assign p.sc sets }
    if p.phase = .shown then flush W b (changed W.O m p.sc sets) q else (q, none)
  | .remove => remove W b p
  | .unmount => remove W false p
  | .swap T =>
    if p.phase = .shown then
      let r := remove W b p
      if r.2.isNone && r.1.handled.length == p.handled.length then mountOn W b r.1 T else r
    else (p, none)

/-- The operations in order, with the exception of each. -/
def steps (b : Bool) (m : Mode) : Page V H → List (Act V) → Page V H × List (Option (Err V))
  | p, [] => (p, [])
  | p, a :: as =>
    let r := step W b m p a
    let s := steps b m r.1 as
    (s.1, r.2 :: s.2)

/-- The page before the mount. `k0` is the number of the next attachment key. -/
def blank (sc : Scope V) (h : H) (k0 : Nat) : Page V H :=
  ⟨h, [], [], sc, .gone, ⟨[], []⟩, fun _ => .js W.O.undefined, k0, k0, 0, 0, [], [], []⟩

/-- **The life of a page** with the template `T`: this is what the subcommand `component-attachments` runs. -/
def run (b : Bool) (m : Mode) (T : Tmpl Js) (sc : Scope V) (h : H) (k0 : Nat) (as : List (Act V)) :
    Page V H × List (Option (Err V)) :=
  let r := mountOn W b (blank W sc h k0) T
  let s := steps W b m r.1 as
  (s.1, r.2 :: s.2)

end

end SvelteRender.Pkg14ElementDirectives08
