/-
  Annex D.1, package 21-stdlib-motion-14: `fromAction` of `svelte/attachments` (sec-fromaction).

  A page is one element with one attach tag, whose expression evaluates to a falsy value, to an
  attachment `fromAction(action, fn)`, or to any other attachment. The code of all functions, the
  sources and deriveds, IsDirty and the effects that user code creates are those of package
  14-element-directives-06 (`Code`, `exec`, `stale`, `Eff`, `visitL`, `killL`), over the extended
  machine.

  `evalTag` is the block effect of ApplyAttachment (sec-applyattachment). Its user effect is
  `Kid.plain`, an effect node, or `Kid.conv` for the function that fromAction returns: `apply` is
  step 2 of the algorithm of sec-fromaction, `rerun` a later run of the render effect of step
  2.d.ii, and `killAp` the destruction of the effect of the attachment, which calls the function that
  step 2.e registered. Every call of `fn`, `action`, `update` and `destroy` is an event with the
  function, its this value and its arguments, and so is how the call ends.

  Clause references: sec-fromaction, sec-applyattachment, sec-applyaction, sec-untrack, sec-isdirty,
  sec-destroyeffect, sec-processbatch, sec-flush, sec-handleerror.
-/
import SvelteReactivity.Pkg14ElementDirectives06Settled

set_option linter.unusedSectionVars false

namespace SvelteReactivity.Pkg21StdlibMotion14

open SvelteReactivity SvelteReactivity.XM SvelteReactivity.Pkg14ElementDirectives06
export SvelteReactivity.Pkg14ElementDirectives06 (Eff Status Op)

/-- Which function of a `fromAction` attachment a call calls (sec-fromaction). -/
inductive Role where
  | fn
  | action
  | update
  | destroy
  deriving DecidableEq, Repr

/-- The events of a page, in order (instrumentation):
  * `expr f`: the attachment expression evaluated to `f` (step 3.a of sec-applyattachment);
  * `new f`: the effect that applies the attachment `f` is created (step 3.e.i);
  * `gone`: the effect of the attachment has been destroyed (sec-destroyeffect);
  * `call r f this args`: Call(f, this, args) begins; `ret r v`: it returns `v`; `threw r x`: it
    throws `x`;
  * `inner e`: what the code of the functions and the effects that it created do. -/
inductive CEv (V X : Type) where
  | expr (f : V)
  | new (f : V)
  | gone
  | call (r : Role) (f this : V) (args : List V)
  | ret (r : Role) (v : V)
  | threw (r : Role) (x : X)
  | inner (e : Ev V X)

/-- What the model asks of ECMAScript, of the page and of the user functions (an oracle, never an
  axiom), besides `Host`:
  * `call f this args`: the code of Call(f, this, args); the call of a value that is not callable is
    code that throws a TypeError;
  * `updateOf r`, `destroyOf r`: Get(ToObject(r), "update") and Get(ToObject(r), "destroy") of a value
    that is not undefined or null (step 2.c of sec-fromaction; data properties);
  * `conv f`: `some (action, fn)` if `f` is a function that `fromAction(action, fn)` returned, with
    `fn` undefined if it was not given;
  * `el`: the element of the attach tag;
  * `tdThis`: the this value of the functions that a destroyed effect calls (step 2.e). -/
structure Env (V X : Type) where
  h : Host V X
  call : V → V → List V → Code V X
  updateOf : V → V
  destroyOf : V → V
  conv : V → Option (V × V)
  el : V
  tdThis : V

variable {V X R : Type}

/-- Steps 2.b to 2.e of sec-fromaction for one property of the result `r`: undefined and null count as an
  empty object, and a falsy value as no function. -/
def Env.method (E : Env V X) (get : V → V) (r : V) : Option V :=
  if E.h.nullish r then none else if E.h.truthy (get r) then some (get r) else none

/-- Step 1 of sec-fromaction: without `fn` (undefined), `none` stands for the function that returns
  undefined. -/
def Env.thunk [DecidableEq V] (E : Env V X) (fn : V) : Option V := if fn = E.h.undef then none else some fn

/-- The memory of the page: that of the machine, whose own log is empty between the steps, and the
  events. -/
structure W (V X R : Type) where
  m : Mem V X R
  log : List (CEv V X)

/-- The memory given to a step of the machine. -/
def W.off (w : W V X R) : Mem V X R := { w.m with log := [] }
/-- The memory after a step of the machine, whose events are appended. -/
def W.on (w : W V X R) (m : Mem V X R) : W V X R := ⟨{ m with log := [] }, w.log ++ m.log.map .inner⟩
/-- Appends an event. -/
def W.push (w : W V X R) (e : CEv V X) : W V X R := { w with log := w.log ++ [e] }
/-- An exception propagates (sec-handleerror). -/
def W.raise (w : W V X R) (x : X) : W V X R := { w with m := w.m.raise x }
/-- Counts a run of an effect (instrumentation). -/
def W.tick (w : W V X R) : W V X R := { w with m := w.m.tick }
/-- The sources and deriveds after a check of dependencies. -/
def W.bring (w : W V X R) (d : DS V X R) : W V X R := { w with m := { w.m with ds := d } }

/-- The render effect of step 2.d.ii of sec-fromaction: the function `update`, the dependencies of the last
  run and the effects that it created. -/
structure Upd (V X : Type) where
  f : V
  deps : List (Dep (Except X V))
  kids : List (Eff V X)

/-- An applied `fromAction` attachment: the dependencies of the effect that called it, the effects that the
  call of the action created, the render effect, and the function registered in step 2.e. -/
structure Ap (V X : Type) where
  deps : List (Dep (Except X V))
  kids : List (Eff V X)
  upd : Option (Upd V X)
  destroy : Option V

/-- The user effect of step 3.e.i of sec-applyattachment: of an attachment `fromAction(action, fn)`, `none`
  until it has run, or of another attachment. -/
inductive Kid (V X : Type) where
  | conv (action : V) (fn : Option V) (ap : Option (Ap V X))
  | plain (e : Eff V X)

/-- The state of the attach tag (sec-applyattachment): whether its block effect has run, its dependencies,
  `current` and `child`. -/
structure Tag (V X : Type) where
  ran : Bool
  deps : List (Dep (Except X V))
  cur : V
  kid : Option (Kid V X)

/-- The result of a call: the value or exception, the dependencies, the effects created and the memory. -/
structure CR (V X R : Type) where
  res : Except X V
  acc : List (Dep (Except X V))
  kids : List (Eff V X)
  w : W V X R

section ops
variable [Inhabited V] [DecidableEq V] (g : XGraph V X R) (E : Env V X)

/-- Call(f, this, args), as an event with its end. `tr`: reads are tracked; `act`: an effect is active. -/
def callR (tr act : Bool) (r : Role) (f this : V) (args : List V) (acc : List (Dep (Except X V)))
    (ks : List (Eff V X)) (w : W V X R) : CR V X R :=
  let w1 := w.push (.call r f this args)
  let o := exec g E.h tr act (E.call f this args) acc ks w1.off
  match o.res.toVal with
  | .ok v => ⟨.ok v, o.acc, o.kids, (w1.on o.m).push (.ret r v)⟩
  | .error x => ⟨.error x, o.acc, o.kids, (w1.on o.m).push (.threw r x)⟩

/-- Call(fn, undefined): of the default function of step 1 of sec-fromaction, without an event. -/
def callFn (tr : Bool) (fn : Option V) (acc : List (Dep (Except X V))) (ks : List (Eff V X)) (w : W V X R) : CR V X R :=
  match fn with
  | none => ⟨.ok E.h.undef, acc, ks, w⟩
  | some f => callR g E tr true .fn f E.h.undef [] acc ks w

/-- The call of the attachment `fromAction(action, fn)` with the element, in its user effect (step 2 of
  sec-fromaction): `fn` and `action` are called in Untrack (step 2.a). If the result has a truthy
  `update`, the render effect runs at once: it calls `fn`, tracked, and not `update` (`ran` is false,
  step 2.d). A truthy `destroy` is registered (step 2.e). The effects created by a first run of the
  render effect that throws are destroyed with it; they have not run. -/
def apply (a : V) (fn : Option V) (w : W V X R) : Ap V X × W V X R :=
  let p := callFn g E false fn [] [] w.tick
  match p.res with
  | .error x => (⟨p.acc, p.kids, none, none⟩, p.w.raise x)
  | .ok v =>
    let c := callR g E false true .action a E.h.undef [E.el, v] p.acc p.kids p.w
    match c.res with
    | .error x => (⟨c.acc, c.kids, none, none⟩, c.w.raise x)
    | .ok r =>
      match E.method E.updateOf r with
      | none => (⟨c.acc, c.kids, none, E.method E.destroyOf r⟩, c.w)
      | some u =>
        let q := callFn g E true fn [] [] c.w
        match q.res with
        | .error x => (⟨c.acc, c.kids, none, none⟩, q.w.raise x)
        | .ok _ => (⟨c.acc, c.kids, some ⟨u, q.acc, q.kids⟩, E.method E.destroyOf r⟩, q.w)

/-- A later run of the render effect of step 2.d.ii of sec-fromaction (`ran` is true): `fn` is called, and
  `update` with its value as the only argument. -/
def rerun (fn : Option V) (u : Upd V X) (w : W V X R) : Upd V X × W V X R :=
  let p := callFn g E true fn [] [] (w.on (killL g E.h u.kids w.off)).tick
  match p.res with
  | .error x => (⟨u.f, p.acc, p.kids⟩, p.w.raise x)
  | .ok v =>
    let c := callR g E true true .update u.f E.h.undef [v] p.acc p.kids p.w
    match c.res with
    | .error x => (⟨u.f, c.acc, c.kids⟩, c.w.raise x)
    | .ok _ => (⟨u.f, c.acc, c.kids⟩, c.w)

/-- The destruction of the effects below an applied attachment: those that the call of the action created,
  then those of the render effect (sec-destroyeffectchildren). -/
def killSubs (ap : Ap V X) (w : W V X R) : W V X R :=
  let w1 := w.on (killL g E.h ap.kids w.off)
  match ap.upd with
  | some u => w1.on (killL g E.h u.kids w1.off)
  | none => w1

/-- DestroyEffect of the effect of an applied `fromAction` attachment (sec-destroyeffect): the effects below
  it, then the call of the registered `destroy` without arguments (step 2.e of sec-fromaction). An
  exception of it does not propagate here (sec-runteardown). -/
def killAp (ap : Ap V X) (w : W V X R) : W V X R :=
  match ap.destroy with
  | some d => (callR g E false false .destroy d E.tdThis [] [] [] (killSubs g E ap w)).w
  | none => killSubs g E ap w

/-- DestroyEffect of the child of the block effect (step 3.d of sec-applyattachment). -/
def killKid (k : Kid V X) (w : W V X R) : W V X R :=
  (match k with
  | .plain e => w.on (kill g E.h e w.off)
  | .conv _ _ (some ap) => killAp g E ap w
  | .conv _ _ none => w).push .gone

/-- The same, if there is a child. -/
def killOpt (k : Option (Kid V X)) (w : W V X R) : W V X R :=
  match k with
  | some k => killKid g E k w
  | none => w

/-- The effect for a new value of the expression, before its first run (step 3.e.i of sec-applyattachment). -/
def newKid (f : V) (w : W V X R) : Kid V X × W V X R :=
  match E.conv f with
  | some (a, fn) => (.conv a (E.thunk fn) none, w.push (.new f))
  | none => (.plain (.mk w.m.next (.attach 0 f 0) (E.call f E.h.undef [E.el]) false [] none []),
      { w with m := { w.m with next := w.m.next + 1 } }.push (.new f))

/-- A run of the block effect (step 3 of sec-applyattachment); `e` is the code of the expression. -/
def evalTag (e : Code V X) (t : Tag V X) (w : W V X R) : Tag V X × W V X R :=
  let o := exec g E.h true false e [] [] w.tick.off
  let w1 := w.on o.m
  match o.res.toVal with
  | .error x => (⟨true, o.acc, t.cur, t.kid⟩, w1.raise x)
  | .ok f =>
    let w2 := w1.push (.expr f)
    if E.h.strictEq f t.cur then (⟨true, o.acc, t.cur, t.kid⟩, w2) else
    let w3 := killOpt g E t.kid w2
    if E.h.truthy f then
      let k := newKid E f w3
      (⟨true, o.acc, f, some k.1⟩, k.2)
    else (⟨true, o.acc, f, none⟩, w3)

/-- Phase 1 of a round (step 5 of sec-processbatch): the block effect. -/
def stepA (e : Code V X) (t : Tag V X) (w : W V X R) : Tag V X × W V X R :=
  if w.m.exc.isSome then (t, w) else
  if !t.ran then evalTag g E e t w else
  let r := stale g t.deps w.m.ds
  if r.1 then evalTag g E e t (w.bring r.2) else (t, w.bring r.2)

/-- Phase 2 of a round (step 8 of sec-processbatch): the render effect of step 2.d.ii of sec-fromaction. -/
def stepB (t : Tag V X) (w : W V X R) : Tag V X × W V X R :=
  if w.m.exc.isSome then (t, w) else
  match t.kid with
  | some (.conv a fn (some ap)) =>
    match ap.upd with
    | some u =>
      let r := stale g u.deps w.m.ds
      if r.1 then
        let q := rerun g E fn u (w.bring r.2)
        ({ t with kid := some (.conv a fn (some { ap with upd := some q.1 })) }, q.2)
      else (t, w.bring r.2)
    | none => (t, w)
  | _ => (t, w)

/-- The visit of the effects below an applied attachment that does not run (sec-runusereffects). -/
def visitAp (ap : Ap V X) (w : W V X R) : Ap V X × W V X R :=
  let q := visitL g E.h ap.kids w.off
  let w1 := w.on q.2
  match ap.upd with
  | some u =>
    let q' := visitL g E.h u.kids w1.off
    ({ ap with kids := q.1, upd := some { u with kids := q'.1 } }, w1.on q'.2)
  | none => ({ ap with kids := q.1 }, w1)

/-- Phase 3 of a round (sec-runusereffects): the user effects. That of the attachment runs if it has not run,
  and again, like any effect, if one of its dependencies has changed: the attachment is then cleaned up
  and applied again. -/
def stepC (t : Tag V X) (w : W V X R) : Tag V X × W V X R :=
  if w.m.exc.isSome then (t, w) else
  match t.kid with
  | some (.conv a fn none) =>
    let q := apply g E a fn w
    ({ t with kid := some (.conv a fn (some q.1)) }, q.2)
  | some (.conv a fn (some ap)) =>
    let r := stale g ap.deps w.m.ds
    if r.1 then
      let q := apply g E a fn (killAp g E ap (w.bring r.2))
      ({ t with kid := some (.conv a fn (some q.1)) }, q.2)
    else
      let q := visitAp g E ap (w.bring r.2)
      ({ t with kid := some (.conv a fn (some q.1)) }, q.2)
  | some (.plain e) =>
    let q := visit g E.h e w.off
    ({ t with kid := some (.plain q.1) }, w.on q.2)
  | none => (t, w)

end ops

/-- A page: the code of the attachment expression, the state of the attach tag, the memory, whether the
  element exists, and whether the component is in an error boundary that handles exceptions. -/
structure Page (V X R : Type) where
  expr : Code V X
  t : Tag V X
  w : W V X R
  alive : Bool
  boundary : Bool

section page
variable [Inhabited V] [DecidableEq V] (g : XGraph V X R) (E : Env V X)

/-- The element is removed: the effect of the attachment is destroyed (sec-destroyeffect). -/
def Page.remove (p : Page V X R) : Page V X R :=
  if p.alive then
    { p with t := { p.t with kid := none }, alive := false, w := killOpt g E p.t.kid p.w }
  else p

/-- One round of a flush (sec-processbatch). -/
def Page.round (p : Page V X R) : Page V X R :=
  let a := stepA g E p.expr p.t p.w
  let b := stepB g E a.1 a.2
  let c := stepC g E b.1 b.2
  { p with t := c.1, w := c.2 }

/-- HandleError (sec-handleerror): the boundary destroys its content, or the exception leaves the
  operation. -/
def Page.fail (x : X) (p : Page V X R) : Page V X R :=
  let p0 := { p with w := { p.w with m := { p.w.m with exc := none } } }
  if p.boundary then
    let q := p0.remove g E
    { q with w := q.w.push (.inner (.handled x)) }
  else { p0 with w := p0.w.push (.inner (.uncaught x)) }

/-- `flushSync()` (sec-flush): rounds until one of them runs nothing. -/
def Page.flush : Nat → Page V X R → Page V X R × Status X
  | 0, p => (p, .over)
  | n + 1, p =>
    let p' := p.round g E
    match p'.w.m.exc with
    | some x => (p'.fail g E x, .failed x)
    | none => if p'.w.m.runs = p.w.m.runs then (p', .settled) else Page.flush n p'

/-- Performs an operation: the code of an event handler, `flushSync()`, or the removal of the element. -/
def Page.step (p : Page V X R) : Op V X → Page V X R
  | .handler c =>
    let o := exec g E.h false false c [] [] p.w.off
    match o.res with
    | .throw x => { p with w := (p.w.on o.m).push (.inner (.uncaught x)) }
    | _ => { p with w := p.w.on o.m }
  | .flush n => if p.alive then (p.flush g E n).1 else p
  | .remove => p.remove g E

/-- The page before the block effect has run (steps 1 and 2 of sec-applyattachment). -/
def blank (vals : Nat → V) (e : Code V X) (boundary : Bool) : Page V X R :=
  ⟨e, ⟨false, [], E.h.undef, none⟩, ⟨⟨DS.init vals, 0, [], none, 0⟩, []⟩, true, boundary⟩

/-- The creation of the element: the block effect runs at once; the user effect waits for the flush. -/
def mount (vals : Nat → V) (e : Code V X) (boundary : Bool) : Page V X R :=
  let p : Page V X R := blank E vals e boundary
  let q := stepA g E e p.t p.w
  let p' := { p with t := q.1, w := q.2 }
  match q.2.m.exc with
  | some x => p'.fail g E x
  | none => p'

/-- The page after any operations. -/
def Page.runOps (p : Page V X R) (ops : List (Op V X)) : Page V X R := ops.foldl (fun p o => p.step g E o) p

end page

end SvelteReactivity.Pkg21StdlibMotion14
