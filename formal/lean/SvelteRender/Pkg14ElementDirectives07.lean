/-
  Annex D.6 (SvelteRender), work package 14-element-directives-07: ApplyAttachment
  (sec-applyattachment) with the this value and the arguments of the call, exceptions, and the life of
  a host element with any number of attach tags.

  * `evalTag`: the function of the `block` effect of ApplyAttachment (step 3) for one attach tag;
    `runTag`: a run of the `user` effect of step 3.e.i (sec-runeffect: its teardown, then the call of
    the attachment); `tearTag`: the destruction of the child effect (sec-destroyeffect).
  * `Page`, `run`: a host element rendered by a block, optionally inside an error boundary. The mount
    instantiates the element (`SvelteRender.mount`, the function of the subcommand `render`) and
    performs ApplyAttachment for its attach tags, inserts it into the document, and flushes the `user`
    effects; then follow changes, the removal of the element and the unmount of the component.
    Exceptions go to the boundary or out of the operation (sec-handleerror, sec-runteardown).
  * `runWrites`: the same page driven by assignments to the variables of a component in runes mode or
    legacy mode, which differ in the comparison of the new value with the old one.

  Every event has the state of the document at that time (`live`, `dom`). Which expressions and
  attachments a change concerns is an input of `Op.change` (attach.change and attach.tracking are about
  it). `Pkg14ElementDirectives07Reqs.lean` has the requirements.
-/
import SvelteRender.Pkg14ElementDirectives05
import SvelteRender.UpdateProofs
import SvelteStatic.Analysis

namespace SvelteRender.Pkg14ElementDirectives07

open SvelteCore
open SvelteStatic (Mode)
open SvelteRender.Pkg14ElementDirectives05 (HM hostH safeEq)

/-! ## One attach tag -/

/-- The events of ApplyAttachment (sec-applyattachment):
  * `eval v`: the attachment expression is evaluated to `v` (step 3.a);
  * `call f t args`: the attachment `f` is called with the this value `t` (step 3.e.i.1);
  * `ret r callable`: that call returned `r`; `callable` is IsCallable(r), then (step 8.a of
    sec-runeffect);
  * `clean g t args`: the returned function `g` is called (sec-runteardown). -/
inductive Ev (V : Type) where
  | eval (v : V)
  | call (f this : V) (args : List V)
  | ret (r : V) (callable : Bool)
  | clean (g this : V) (args : List V)

/-- The child of the `block` effect (step 3.e.i of sec-applyattachment): the `branch` effect with the
    `user` effect that calls `fn`; `cleanup` is the teardown of the last run of the user effect, and
    `due` whether the user effect has been created and is waiting for its first run. -/
structure Child (V : Type) where
  fn : V
  cleanup : Option V
  due : Bool

/-- An attach tag of a mounted element: its expression and the variables `current` and `child` of
    ApplyAttachment (steps 1 and 2 of sec-applyattachment). -/
structure Att (V : Type) where
  expr : Js
  cur : V
  child : Option (Child V)

/-- What a run of an effect of an attach tag does: the tag and the heap after it, its events, and the
    exception that it throws. -/
structure TR (V H : Type) where
  att : Att V
  heap : H
  evs : List (Ev V)
  err : Option (Err V)

/-- The function that the attachment returned, if it has not been called yet. -/
def Att.cleanup? {V : Type} (a : Att V) : Option V := a.child.bind (·.cleanup)

section
variable {V H : Type} (O : JsOracle V H) (hst : JsHost (HM V H) V H)

/-- RunTeardown (sec-runteardown, steps 2 to 5): the call of the teardown, if there is one. -/
def callClean (g : Option V) (h : H) : H × List (Ev V) × Option (Err V) :=
  match g with
  | none => (h, [], none)
  | some g =>
    let r := (O.call hst g O.null [] : HM V H V) h
    (r.2, [.clean g O.null []], match r.1 with
      | .ok _ => none
      | .error e => some e)

/-- The function of the `block` effect (step 3 of sec-applyattachment): nothing for a value that is
    strictly equal to `current`; otherwise the child is destroyed and a truthy value gets a new one. -/
def evalTag (a : Att V) (h : H) : TR V H :=
  match (O.evaluate hst a.expr : HM V H V) h with
  | (.error e, h1) => ⟨a, h1, [], some e⟩
  | (.ok v, h1) =>
    if O.isStrictlyEqual v a.cur then ⟨a, h1, [.eval v], none⟩
    else
      let c := callClean O hst a.cleanup? h1
      match c.2.2 with
      | some e => ⟨{ a with cur := v, child := none }, c.1, .eval v :: c.2.1, some e⟩
      | none => ⟨{ a with cur := v, child := if O.toBoolean v then some ⟨v, none, true⟩ else none },
          c.1, .eval v :: c.2.1, none⟩

/-- RunEffect (sec-runeffect) for the `user` effect of an attach tag: its teardown, then the call of the
    attachment with the element (step 3.e.i.1 of sec-applyattachment), which throws a TypeError if the
    value is not callable (ECMA-262 7.3.14), and the new teardown (step 8 of sec-runeffect). -/
def runTag (el : V) (a : Att V) (h : H) : TR V H :=
  match a.child with
  | none => ⟨a, h, [], none⟩
  | some c =>
    let t := callClean O hst c.cleanup h
    let a0 : Att V := { a with child := some ⟨c.fn, none, false⟩ }
    match t.2.2 with
    | some e => ⟨a0, t.1, t.2.1, some e⟩
    | none =>
      if O.isCallable t.1 c.fn then
        match (O.call hst c.fn O.undefined [el] : HM V H V) t.1 with
        | (.error e, h2) => ⟨a0, h2, t.2.1 ++ [.call c.fn O.undefined [el]], some e⟩
        | (.ok r, h2) =>
          ⟨{ a with child := some ⟨c.fn, if O.isCallable h2 r then some r else none, false⟩ }, h2,
            t.2.1 ++ [.call c.fn O.undefined [el], .ret r (O.isCallable h2 r)], none⟩
      else ⟨a0, t.1, t.2.1, some (.js (O.intrinsic "TypeError"))⟩

/-- DestroyEffect of the effects of an attach tag (sec-destroyeffect). -/
def tearTag (a : Att V) (h : H) : TR V H :=
  let t := callClean O hst a.cleanup? h
  ⟨{ a with child := none }, t.1, t.2.1, t.2.2⟩

end

/-- A flush that ends with an exception drops the effects that have not run
    (reactivity.error.effect-no-boundary-ends-flush). -/
def Att.drop {V : Type} (a : Att V) : Att V :=
  { a with child := a.child.map (fun c => { c with due := false }) }

/-! ## The host element -/

/-- The host element: created and not inserted yet; in the document; or not in the document any more
    (or never, when its creation failed). -/
inductive Phase where
  | built
  | shown
  | gone
deriving Repr, DecidableEq

/-- An event of the attach tag at a position of the start tag, with the state of the document at that
    time: whether the element is in it, and the element with its attributes and content. (In a flush of
    a change `dom` is the element after all its render effects; their order relative to the `block`
    effects of the attach tags is implementation-defined.) -/
structure Entry (V : Type) where
  pos : Nat
  ev : Ev V
  live : Bool
  dom : List (Tree V)

/-- The state of the page: the heap, the events, the exceptions that the error boundary handled, the
    scope of the element, the element, the generation of its last update, and its attach tags. -/
structure Page (V H : Type) where
  heap : H
  log : List (Entry V)
  handled : List V
  sc : Scope V
  phase : Phase
  inst : List (Inst V)
  gen : Nat
  atts : List (Att V)

/-- The host element as `render` has it: a regular element with its namespace, tag name, attributes,
    `class:` and `style:` directives and content, and what its rendering needs besides the scope. -/
structure Tmpl (V : Type) where
  prog : Prog
  fuel : Nat
  settled : V → Option (AwaitState V)
  ns : Ns
  tag : String
  attrs : List RAttr
  kids : List RNode

/-- The host element as a node (sec-instantiateregularelement). -/
def Tmpl.node {V : Type} (T : Tmpl V) : RNode := .element T.ns T.tag T.attrs T.kids

/-- The operations on a mounted page:
  * `change sc re rr`: a flush in which the scope becomes `sc`, the `block` effects of the attach tags
    at the positions `re` run again (a signal that the expression read has changed, attach.change), and
    so do the `user` effects at the positions `rr` (attach.tracking);
  * `remove`: the block removes the element;
  * `unmount`: the component, with its boundary, is destroyed. -/
inductive Op (V : Type) where
  | change (sc : Scope V) (re rr : Nat → Bool)
  | remove
  | unmount

section
variable {V H : Type} (O : JsOracle V H)

/-- The events of a run of an effect of the tag at `i`, on the page `p`. -/
def Page.mark (p : Page V H) (i : Nat) (evs : List (Ev V)) : List (Entry V) :=
  evs.map (fun e => ⟨i, e, decide (p.phase = .shown), Inst.viewL p.inst⟩)

/-- Adds what a run of an effect of the attach tag at position `i` did. -/
def Page.add (p : Page V H) (i : Nat) (o : TR V H) : Page V H :=
  { p with heap := o.heap, atts := p.atts.set i o.att, log := p.log ++ p.mark i o.evs }

/-- The destruction of the attach tags at the positions `is`, in order (sec-destroyeffectchildren,
    sec-runteardown): an exception goes to the boundary if it is `live`, which does not end the
    sequence (reactivity.error.teardown), and otherwise out of the operation
    (reactivity.error.teardown-no-boundary). -/
def tearAll (live : Bool) : List Nat → Page V H → Page V H × Option (Err V)
  | [], p => (p, none)
  | i :: is, p =>
    match p.atts[i]? with
    | none => tearAll live is p
    | some a =>
      let o := tearTag O (hostH p.sc) a p.heap
      match o.err with
      | none => tearAll live is (p.add i o)
      | some (.js v) =>
        if live then tearAll live is { p.add i o with handled := p.handled ++ [v] }
        else (p.add i o, some (.js v))
      | some e => (p.add i o, some e)

/-- The positions of the attach tags, in source order. -/
def Page.all (p : Page V H) : List Nat := List.range p.atts.length

/-- DestroyEffect of the branch of the element (sec-destroyeffect): the element leaves the document,
    then the effects of its attach tags are destroyed. -/
def remove (live : Bool) (p : Page V H) : Page V H × Option (Err V) :=
  if p.phase = .gone then (p, none) else tearAll O live p.all { p with phase := .gone }

/-- HandleError (sec-handleerror) for an effect of the element: the boundary, if there is one, destroys
    its content and handles the exception; otherwise the exception ends the flush. -/
def fail (b : Bool) (p : Page V H) : Err V → Page V H × Option (Err V)
  | .js v =>
    if b then
      let r := remove O true p
      ({ r.1 with handled := r.1.handled ++ [v] }, r.2)
    else ({ p with atts := p.atts.map Att.drop }, some (.js v))
  | e => ({ p with atts := p.atts.map Att.drop }, some e)

/-- The runs of one kind of effect of the attach tags at the positions `is` that `sel` selects, in
    order, up to the first exception (step 8 of sec-processbatch). -/
def pass (f : JsHost (HM V H) V H → Att V → H → TR V H) (sel : Nat → Att V → Bool) (b : Bool) :
    List Nat → Page V H → Page V H × Option (Err V)
  | [], p => (p, none)
  | i :: is, p =>
    match p.atts[i]? with
    | none => pass f sel b is p
    | some a =>
      if sel i a then
        let o := f (hostH p.sc) a p.heap
        match o.err with
        | none => pass f sel b is (p.add i o)
        | some e => fail O b (p.add i o) e
      else pass f sel b is p

/-- The runs of the `block` effects at the positions `re`. When the call of a cleanup throws and a boundary
    handles it, the boundary has destroyed the `block` effect, and the run ends without a new child (step 3.d
    of sec-applyattachment). -/
def evalAll (b : Bool) (re : Nat → Bool) (p : Page V H) : Page V H × Option (Err V) :=
  pass O (evalTag O) (fun i _ => re i) b p.all p

/-- The runs of the `user` effects: those that have been created in this flush, and those at the
    positions `rr`. -/
def flush (b : Bool) (el : V) (rr : Nat → Bool) (p : Page V H) : Page V H × Option (Err V) :=
  pass O (fun hst => runTag O hst el) (fun i a => a.child.any (fun c => c.due || rr i)) b p.all p

/-- The page before the element exists: `current` is undefined and `child` is null for each attach tag
    (steps 1 and 2 of sec-applyattachment). -/
def start (exprs : List Js) (sc : Scope V) (h : H) : Page V H :=
  ⟨h, [], [], sc, .built, [], 0, exprs.map (fun e => ⟨e, O.undefined, none⟩)⟩

/-- The instantiation of the element (sec-instantiateregularelement): the element with its attributes,
    `class:` and `style:` directives and content, and then ApplyAttachment for each attach tag, whose
    `block` effect runs at once. -/
def create (b : Bool) (T : Tmpl V) (exprs : List Js) (sc : Scope V) (h : H) : Page V H × Option (Err V) :=
  match mount T.prog (ctxOf O ⟨h, T.settled⟩) 0 T.fuel [] sc [T.node] with
  | .error e => fail O b (start O exprs sc h) e
  | .ok is => evalAll O b (fun _ => true) { start O exprs sc h with inst := is }

/-- The mount: the element is created, inserted into the document, and the `user` effects run. When its
    creation throws, it is not inserted (reactivity.error.creation). -/
def mountPage (b : Bool) (T : Tmpl V) (el : V) (exprs : List Js) (sc : Scope V) (h : H) :
    Page V H × Option (Err V) :=
  let r := create O b T exprs sc h
  match r.2, r.1.phase with
  | none, .built => flush O b el (fun _ => false) { r.1 with phase := .shown }
  | _, _ => ({ r.1 with phase := .gone }, r.2)

/-- One operation: the page after it, and the exception that it throws. In a flush the element and the
    `block` effects are updated before the `user` effects run (sec-processbatch). -/
def step (b : Bool) (T : Tmpl V) (el : V) (p : Page V H) : Op V → Page V H × Option (Err V)
  | .change sc re rr =>
    if p.phase = .shown then
      let p1 := { p with sc := sc, gen := p.gen + 1 }
      match update T.prog (ctxOf O ⟨p.heap, T.settled⟩) (p.gen + 1) T.fuel [] sc [T.node] p.inst with
      | .error e => fail O b p1 e
      | .ok is =>
        let r := evalAll O b re { p1 with inst := is }
        match r.2, r.1.phase with
        | none, .shown => flush O b el rr r.1
        | _, _ => r
    else ({ p with sc := sc }, none)
  | .remove => remove O b p
  | .unmount => remove O false p

/-- The operations in order; the exception of each. -/
def steps (b : Bool) (T : Tmpl V) (el : V) : Page V H → List (Op V) → Page V H × List (Option (Err V))
  | p, [] => (p, [])
  | p, o :: os =>
    let r := step O b T el p o
    let s := steps b T el r.1 os
    (s.1, r.2 :: s.2)

/-- The attachment expressions of a start tag, in source order (sec-attach-tag-syntax). -/
def attachExprs (items : List AttrItem) : List Js :=
  items.filterMap (fun
    | .attach e _ => some e
    | _ => none)

/-- **The life of a host element** `T` with the attachment expressions `exprs`: the page after the mount
    and the operations, and the exception of each. `b` is whether there is an error boundary around the
    block that renders the element. -/
def run (b : Bool) (T : Tmpl V) (el : V) (exprs : List Js) (sc : Scope V) (h : H) (ops : List (Op V)) :
    Page V H × List (Option (Err V)) :=
  let m := mountPage O b T el exprs sc h
  let s := steps O b T el m.1 ops
  (s.1, m.2 :: s.2)

/-! ## Assignments in runes mode and in legacy mode -/

/-- What the user does to the page: assignments to variables of the component followed by a flush, the
    removal of the element, or the unmount. -/
inductive Act (V : Type) where
  | write (sets : List (String × V))
  | remove
  | unmount

/-- The variables that an attachment expression refers to, and those that an attachment reads. -/
structure Deps (V : Type) where
  expr : Js → List String
  fn : V → List String

/-- Whether an assignment notifies the reactions of the variable (sec-set): in runes mode when the value
    is not strictly equal to the old one, in legacy mode when it is not SafeEquals to it
    (sec-safeequals), so that an object always does. -/
def notifies (m : Mode) (old new : V) : Bool :=
  match m with
  | .runes => !O.isStrictlyEqual old new
  | .legacy => !safeEq O old new

/-- The names of the variables that the assignments notify. -/
def changed (m : Mode) (sc : Scope V) (sets : List (String × V)) : List String :=
  sets.filterMap (fun s => match sc.lookup s.1 with
    | some (.val w) => if notifies O m w s.2 then some s.1 else none
    | _ => none)

/-- The scope after the assignments. -/
def assign (sc : Scope V) (sets : List (String × V)) : Scope V :=
  sc.map (fun q => match sets.lookup q.1 with
    | some v => (q.1, .val v)
    | none => q)

/-- The operation of the page that an action of the user is: the assignments re-run the effects that read
    a variable which they notify. -/
def opOf (m : Mode) (D : Deps V) (p : Page V H) : Act V → Op V
  | .write sets =>
    let cs := changed O m p.sc sets
    .change (assign p.sc sets)
      (fun i => p.atts[i]?.any (fun a => (D.expr a.expr).any cs.contains))
      (fun i => p.atts[i]?.any (fun a => a.child.any (fun c => (D.fn c.fn).any cs.contains)))
  | .remove => .remove
  | .unmount => .unmount

/-- The operations that the actions of the user are, one after the other. -/
def opsOf (m : Mode) (D : Deps V) (b : Bool) (T : Tmpl V) (el : V) : Page V H → List (Act V) → List (Op V)
  | _, [] => []
  | p, x :: xs =>
    let o := opOf O m D p x
    o :: opsOf m D b T el (step O b T el p o).1 xs

/-- **The life of a host element in a component of mode `m`** (sec-determinecomponentmode), driven by the
    actions of the user. This is what the subcommand `apply-attachment` runs. -/
def runWrites (m : Mode) (D : Deps V) (b : Bool) (T : Tmpl V) (el : V) (exprs : List Js) (sc : Scope V)
    (h : H) (acts : List (Act V)) : Page V H × List (Option (Err V)) :=
  run O b T el exprs sc h (opsOf O m D b T el (mountPage O b T el exprs sc h).1 acts)

end

end SvelteRender.Pkg14ElementDirectives07
