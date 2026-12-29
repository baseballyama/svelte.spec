/-
  Annex D.7 (SvelteSSR), work package 00-front-27: one machine for whole components (conformance.runtime.client,
  conformance.profile.hydration).

  `StZ` is the machine `W` of package 00-front-26 (signals, effect tree, batches, tasks, promises, exceptions) with the document of package
  00-front-25 (what the user gave to the elements, `document.title`, the focus, the calls of `update`). Its operations (`OpZ`) are those of
  both. New are the places where the two meet:

  * a dispatch goes through the stations of package 00-front-25 (`stations`), but its functions change the whole machine: `execZ` runs a
    handler on `W`, so that a handler can call the `reset()` of a boundary, and each write starts a batch;
  * an exception in a handler, from `throw`, from an expression or from a derived that the handler reads (`guardL`), ends the function and is
    reported to the window; no boundary takes it;
  * the documents are read from the tree after each operation, also after a promise or a task has changed them. A binding of `value` writes the
    bound value again in a microtask (bind.value.resync), so after `flushSync()` alone the text of the user can still be there (`holdF`).

  Simplifications: see spec/93-annex-d-formal/07-ssr.md.
-/
import SvelteSSR.Pkg00Front27Lang

namespace SvelteSSR.Pkg00Front27

open SvelteSSR SvelteRender SvelteSSR.Pkg00Front11 SvelteSSR.Pkg00Front19 SvelteSSR.Pkg00Front22 SvelteSSR.Pkg00Front23
open SvelteSSR.Pkg00Front25 (Evt sub El Key Station Fields Fld Ov Ups StY stations fieldsOf passiveTypes titleIn seenEvs resync reran propOf attrOf
  propName numOf Step')
open SvelteSSR.Pkg00Front26 (W Halt OpE Bnd bnds callE reset flushSync guardL latchL tookL thrown)

set_option autoImplicit false

/-! ## A handler on the machine -/

/-- What a handler logs: the labels of `encL` are those of the program times 8, and the others are operations. -/
def ownLogs (evs : List Ev) : List Ev := evs.filterMap fun
  | .log t l v => if l % 8 = 0 && l < guardL then some (.log t (l / 8) v) else none
  | _ => none

/-- `f` with an empty list of side effects, and what it adds. -/
def alone (f : W → W) (w : W) : W × List Ev :=
  let r := f { w with evs := [] }
  ({ r with evs := w.evs }, r.evs)

/-- The boundary whose reset function a statement calls. -/
def resets (w : W) : CAct → Option Bnd
  | .set s _ => (bnds w.t).find? (·.req = s)
  | _ => none

/-- **A call of a reset function in a handler** (svelte-boundary.reset, svelte-boundary.reset-noop). The functions that the handlers of an event can call are those of the `failed` snippets
    that were there when the event was dispatched. After the first call the function does nothing but warn, also if a `flushSync()` in the handler has shown the `failed` snippet of a new
    exception, which has a new reset function (svelte-boundary.reset-again). -/
def resetH (b : Bnd) (w : W) : W := if w.used.contains b.req then w.add [.log none Pkg00Front26.noopL .undef] else
  let r := reset b w
  { r with used := b.req :: r.used }

/-- **A statement of a handler**: the call of a reset function (svelte-boundary.reset), or a statement of the machine. -/
def act (a : CAct) (w : W) : W × List Ev := match resets w a with
  | some b => alone (resetH b) w
  | none => let r := alone (fun w => (callE [a] w).1) w; (r.1, ownLogs r.2)

/-- The boundary around the owner of the derived whose exception `v` the function read, and the function goes on (step 4 of sec-handleerror). -/
def heldBy (w : W) (v : Val) : Option Bnd := (Pkg00Front26.Val.notes 8 v).1.findSome? fun m =>
  (w.t.specs.find? fun s => s.l = Pkg00Front26.ownM && match s.fn with
    | [.log i _] => i = m
    | _ => false).bind fun s => Pkg00Front26.nearest none s.t.1 (w.holders w.t)

/-- The boundary `b` takes the exception `v` during a handler. The batch is only for the changes that this makes. -/
def hold (b : Bnd) (v : Val) (w : W) : W × List Ev :=
  alone (fun w' => (Pkg00Front26.catches (Pkg00Front26.after false .out) .out w.t [] none b v w').ensure) w

/-- The label of the statement `flushSync()` of a handler, which is a log for the packages before this one. -/
def syncL : Nat := 536870912

/-- The same on the machine. -/
def flushM : Nat := 8 * syncL

/-- The statement is `flushSync()`. -/
def flushes : CAct → Bool
  | .log l _ => l = flushM
  | _ => false

/-- **`flushSync()` in a handler** (sec-flushsync): no flush is running, so it is the whole one. An exception that leaves the flush is one of the function that called it, and what had not
    been flushed yet waits for the next one (a component that is unmounted has no handlers, so `dead` is only for the proofs). The bound is that of batch.depth-limit in the model. -/
def syncH (w : W) : W := let r := flushSync 100 w; if r.halt.isSome || r.dead then r.ensure else r

/-- What a function has done: the machine, the event, the statements that ran, with the values of the event in them, the side effects that
    the program sees, and the exception that left it. -/
structure OutZ where
  w : W
  q : Evt
  done : List CAct
  evs : List Ev
  err : Option Val

/-- The outcome of a statement that itself ended with an exception (a `reset()` whose content throws): it is one of the handler. -/
def OutZ.caught (o : OutZ) : OutZ := match o.w.halt, o.err with
  | some (.threw v), none => { o with w := { o.w with halt := none }, err := some v }
  | _, _ => o

/-- One more statement before the others. -/
def OutZ.after (a : CAct) (evs : List Ev) (o : OutZ) : OutZ := { o with done := a :: o.done, evs := evs ++ o.evs }

/-- **The statements `as` without the first `k`, for an event**: `Pkg00Front25.exec` on the whole machine. A guard is not a statement that a
    jump counts; it ends the function if it has an exception. -/
def execZ (F : Bool → Nat → Val) (passive : Bool) : Nat → List CAct → Evt → W → OutZ
  | _, [], q, w => ⟨w, q, [], [], none⟩
  | k + 1, a :: as, q, w => execZ F passive (match a with | .log l _ => if l = guardL then k + 1 else k | _ => k) as q w
  | 0, .skip :: as, q, w => execZ F passive 0 as q w
  | 0, .set s e :: as, q, w =>
    let a := CAct.set s (sub (F q.prevented) e)
    let r := act a w
    match r.1.halt with
    | some _ => (⟨r.1, q, [a], r.2, none⟩ : OutZ).caught
    | none => (execZ F passive 0 as q r.1).after a r.2
  | 0, .log l e :: as, q, w =>
    let a := CAct.log l (sub (F q.prevented) e)
    if l = flushM then
      let r := alone syncH w
      match r.1.halt with
      | some _ => (⟨r.1, q, [a], r.2, none⟩ : OutZ).caught
      | none => (execZ F passive 0 as q r.1).after a r.2
    else
    let r := act a w
    let x := (Pkg00Front22.run (sub (F q.prevented) e) w.S).2.1.v
    if l = guardL then match thrown x with
      | some v => match heldBy r.1 v with
        -- the boundary around the owner of the derived takes the exception, and the handler goes on
        | some b =>
          let c := hold b v r.1
          match c.1.halt with
          | some _ => (⟨c.1, q, [a], r.2 ++ c.2, none⟩ : OutZ).caught
          | none => (execZ F passive 0 as q c.1).after a (r.2 ++ c.2)
        -- the owner has been destroyed: nothing takes it, and the handler goes on too
        | none => if r.1.orphan v then (execZ F passive 0 as q r.1).after a r.2 else ⟨r.1, q, [a], r.2, some (Pkg00Front26.plain v)⟩
      | none => (execZ F passive 0 as q r.1).after a r.2
    else match l % 8 with
      | 0 => (execZ F passive 0 as q r.1).after a r.2
      | 1 => (execZ F passive 0 as { q with stop := true } r.1).after a r.2
      | 2 => (execZ F passive 0 as { q with stop := true, now := true } r.1).after a r.2
      | 3 => (execZ F passive 0 as { q with prevented := q.prevented || !passive } r.1).after a r.2
      | 4 => ⟨r.1, q, [a], r.2, some (.num (l / 8))⟩
      | 5 => (execZ F passive (if x.truthy then 0 else l / 8) as q r.1).after a r.2
      | _ => (execZ F passive (l / 8) as q r.1).after a r.2

/-! ## A dispatch -/

/-- What one call of a function did. -/
structure CalledZ where
  done : List CAct
  evs : List Ev
  err : Option Val
  deleg : Bool

/-- A dispatch on its way. -/
structure AccZ where
  w : W
  q : Evt := {}
  parts : List CalledZ := []

/-- The functions of a station one after the other, until one calls `stopImmediatePropagation` (or the machine is at its bound). -/
def runHsZ (F : Fields) (pas : Bool) (st : Station) : List (List CAct) → AccZ → AccZ
  | [], a => a
  | f :: fs, a => if a.q.now || a.w.halt.isSome then a else
    let o := execZ (F st) pas 0 f a.q a.w
    runHsZ F pas st fs ⟨o.w, o.q, a.parts ++ [⟨o.done, o.evs, o.err, st.deleg⟩]⟩

/-- The listeners that the window, the document or the body has now, each with the special element that it belongs to (`globalAt` of package 00-front-25). -/
def liveFns (ty : String) (st : Station) (w : W) : List (Key × List CAct) :=
  if w.dead then [] else (Pkg00Front25.globals st.name (Pkg00Front25.Nd.rows [] 0 [] w.t)).flatMap fun x => (x.fns ty st.cap false).map (x.key, ·)

/-- The listeners `ls` of the window, the document or the body: those that were there when the event reached it. One that a function before it has removed is not called
    (https://dom.spec.whatwg.org/#concept-event-listener-inner-invoke). -/
def runGsZ (F : Fields) (pas : Bool) (ty : String) (st : Station) : List (Key × List CAct) → AccZ → AccZ
  | [], a => a
  | f :: fs, a => if a.q.now || a.w.halt.isSome then a else if !(liveFns ty st a.w).any (·.1 = f.1) then runGsZ F pas ty st fs a else
    let o := execZ (F st) pas 0 f.2 a.q a.w
    runGsZ F pas ty st fs ⟨o.w, o.q, a.parts ++ [⟨o.done, o.evs, o.err, st.deleg⟩]⟩

/-- The stations one after the other, until a function calls `stopPropagation`. The way of the event is fixed when it is dispatched, and an element has its functions as long as it exists; the
    window, the document and the body have those of the special elements that are there when the event reaches them (svelte-window.event): a function can have added and removed some. -/
def runStsZ (F : Fields) (pas : Bool) (ty : String) : List Station → AccZ → AccZ
  | [], a => a
  | st :: sts, a => if a.q.stop then a else
    runStsZ F pas ty sts (if st.key.isNone then runGsZ F pas ty st (liveFns ty st a.w) a else runHsZ F pas st st.fns a)

/-- The statements that the functions ran. -/
def AccZ.done (a : AccZ) : List CAct := a.parts.flatMap (·.done)

/-- An error that nothing catches, as the window sees it: its number, or 0 with the text of another value. `text` says when: `error` for one
    during the dispatch, `late` for one that a microtask reports. -/
def errZ (text : String) : Val → Ev
  | .num n => .log none n (.str text)
  | v => .log none 0 (.str (text ++ " " ++ v.text))

/-- What the program and the window see of a dispatch, as `Pkg00Front25.seenParts` (event.delegate.errors). -/
def seenZ (ps : List CalledZ) : List Ev :=
  let before := ps.takeWhile (!·.deleg)
  let rest := ps.dropWhile (!·.deleg)
  let del := rest.takeWhile (·.deleg)
  let after := rest.dropWhile (·.deleg)
  let direct := fun (ps : List CalledZ) => ps.flatMap fun p => p.evs ++ (p.err.map (errZ "error")).toList
  let errs := del.filterMap (·.err)
  direct before ++ del.flatMap (·.evs) ++ (errs.take 1).map (errZ "error") ++ direct after ++ (errs.drop 1).map (errZ "late")

/-! ## The state -/

/-- The machine with the document. -/
structure StZ where
  w : W
  ovs : List (Key × Ov) := []
  title : Option String := none
  focus : Option Key := none
  ups : Ups := []
  /-- the number of warnings of calls of `reset()` that do nothing (svelte-boundary.reset) -/
  noops : Nat := 0

/-- The state as one of package 00-front-25: all its views of the document read the tree and what the user gave. -/
def StZ.y (z : StZ) : StY :=
  { st := { S := z.w.S, tree := if z.w.dead then none else some z.w.t }, ovs := z.ovs, title := z.title, focus := z.focus, ups := z.ups }

/-- The override after `flushSync()`, before the microtask in which a binding of `value` compares the text with the bound value: it is there as
    long as no effect has written the property. -/
def holdF (n : Str) (as : List (Str × Str)) (cs : List (DNode Unit)) (o : Ov) : Option Ov :=
  if o.prop = "value" ∧ n ≠ "select".toList ∧ (attrOf as (propName .number "value")).isSome then o.keep n as cs
  else if o.holds n as cs then some o else none

/-- The overrides after `flushSync()`. -/
def resyncF (old s : StY) : List (Key × Ov) := s.ovs.filterMap fun o =>
  match ((Pkg00Front25.inTarget s.rows).findIdx? fun r => r.head?.any (·.key = o.1)).bind fun i => (StY.values.elemsL s.raw)[i]? with
  | some (n, as, cs) => if reran old s o.1 o.2.prop then none else (holdF n as cs o.2).map fun x => (o.1, x)
  | none => none

/-- How an operation changes the overrides: an event and a write change none; after `flushSync()` those stay that no effect replaced;
    after microtasks also the bindings have written again; `unmount` drops all. -/
inductive Sync where
  | keep | flush | micro | drop
deriving DecidableEq, Repr

/-- The label is one of the translation of package 00-front-26, whose side effects the program does not have. -/
def inner26 : Ev → Bool
  | .log _ l _ | .pre _ l | .run _ l _ | .stop _ l => (guardL ≤ l && l ≤ latchL) || l = Pkg00Front26.focusL

/-- **The document after an operation** with the side effects `evs` that led to the machine `w`: the title of the last title effect, the
    overrides, the focus and the calls of `update`. -/
def StZ.next (z : StZ) (how : Sync) (w : W) (evs : List Ev) : StZ × List Ev :=
  let e := seenEvs z.ups (evs.filter (!inner26 ·))
  let z1 : StZ := { z with w := w, title := (titleIn evs).or z.title, ups := e.1, noops := z.noops + (evs.filter fun | .log none l _ => l = Pkg00Front26.noopL | _ => false).length }
  let z2 : StZ := { z1 with ovs := match how with
    | .keep => z.ovs
    | .flush => resyncF z.y z1.y
    | .micro => resync z.y z1.y
    | .drop => [] }
  ({ z2 with focus := if w.dead then none else w.focus.filter (z2.y.keys.contains ·) }, e.2)

/-! ## Operations -/

/-- An operation: those of `Pkg00Front25.OpY` (events, inputs of the user, writes from outside, `flushSync()`, `unmount`), and those of
    `Pkg00Front26.OpE` (a promise is settled, microtasks). -/
inductive OpZ where
  | event (e : Event)
  | user (i : Nat) (prop : String) (val : Option String) (type : String)
  | write (s : Src) (v : Val)
  | flush (k : Nat)
  | settle (n : Nat) (ok : Bool) (v : Val)
  | micro (k : Nat)
  | unmount
deriving Repr

/-- The dispatch of an event: no reset function has been called in it. -/
def fireZ (z : StZ) (e : Event) : AccZ :=
  runStsZ (fieldsOf z.y e) (passiveTypes.contains e.type) e.type (stations e z.y.rows) ⟨{ z.w with used := [] }, {}, []⟩

/-- What an event does to the overrides: if one of the functions called `flushSync()`, that is what a flush does. -/
def AccZ.how (a : AccZ) : Sync := if a.done.any flushes then .flush else .keep

/-- An event on the machine. -/
def eventZ (z : StZ) (e : Event) : StZ × List Ev :=
  let a := fireZ z e
  z.next a.how a.w (seenZ a.parts)

/-- The user gives a property a value (`StY.give`). -/
def StZ.give (z : StZ) (i : Nat) (prop : String) (val : Option String) : StZ := { z with ovs := (z.y.give i prop val).ovs }

/-- The user gives the element `i` a value, and an event of type `t` follows that a binding of `value` of an input or a textarea listens to: the binding compares the value after the
    next tick (step 2.d of sec-bindvalue, bind.value.resync). -/
def StZ.ticks (z : StZ) (i : Nat) (t : String) : Bool := t = "input" && match (StY.values.elemsL z.y.raw)[i]? with
  | some (n, as, _) => n ≠ "select".toList && [Pkg00Front25.Src'.bound, .number].any fun k => (attrOf as (propName k "value")).isSome
  | none => false

/-- An input of the user: the event, and then the tick of the binding. -/
def userZ (z : StZ) (i : Nat) (p : String) (v : Option String) (t : String) : StZ × List Ev :=
  let r := eventZ (z.give i p v) ⟨.el i, t, true⟩
  (if z.ticks i t then { r.1 with w := r.1.w.tick } else r.1, r.2)

theorem userZ_w (z : StZ) (i : Nat) (p : String) (v : Option String) (t : String) : (userZ z i p v t).1.w = (fireZ (z.give i p v) ⟨.el i, t, true⟩).w ∨
    (userZ z i p v t).1.w = (fireZ (z.give i p v) ⟨.el i, t, true⟩).w.tick := by
  unfold userZ
  dsimp only
  split
  · exact .inr rfl
  · exact .inl rfl

/-- The operations that are those of package 00-front-26. -/
def OpZ.old : OpZ → Option (OpE × Sync)
  | .event _ | .user .. => none
  | .write s v => some (.op (.write s v), .keep)
  | .flush k => some (.op (.flush k), .flush)
  | .settle n ok v => some (.settle n ok v, .keep)
  | .micro k => some (.micro k, .micro)
  | .unmount => some (.op .unmount, .drop)

/-- **An operation.** After one that ended with an exception that no boundary handled there are no more (`W.halt`). -/
def opZ (o : OpZ) (z : StZ) : StZ × List Ev := if z.w.halt.isSome then (z, []) else match o with
  | .event e => if z.w.dead then (z, []) else eventZ z e
  | .user i p v t => if z.w.dead then (z, []) else userZ z i p v t
  | .write s v => let r := alone (OpE.op (.write s v)).run z.w; z.next .keep r.1 r.2
  | .flush k => let r := alone (OpE.op (.flush k)).run z.w; z.next .flush r.1 r.2
  | .settle n ok v => let r := alone (OpE.settle n ok v).run z.w; z.next .keep r.1 r.2
  | .micro k => let r := alone (OpE.micro k).run z.w; z.next .micro r.1 r.2
  | .unmount => let r := alone (OpE.op .unmount).run z.w; z.next .drop r.1 r.2

/-- A step as the user sees it: the side effects and the documents (`StY.see`), and how it ended. -/
structure StepZ where
  s : Step'
  halt : Option Halt

/-- What the user sees of a state after the side effects `evs`. -/
def StZ.see (z : StZ) (evs : List Ev) : StepZ := ⟨z.y.see evs, z.w.halt⟩

/-- The operations one after the other. -/
def opsZ : List OpZ → StZ → StZ × List StepZ
  | [], z => (z, [])
  | o :: os, z =>
    let r := opZ o z
    let y := opsZ os r.1
    (y.1, r.1.see r.2 :: y.2)

/-- The state after `mount` or `hydrate` has left the machine `w`. -/
def startZ (w : W) : StZ × List Ev :=
  ({ w := { w with evs := [] } } : StZ).next .keep { w with evs := [] } w.evs

/-- `mount(component, { target, props })` for a program whose variable `h` says that it is hydrated (`hy`). -/
def mountW (hy : Bool) (h : Src) (q : App) : W :=
  let r := Pkg00Front22.inst q.tm [] [] .empty
  Pkg00Front26.begin hy h (r.S.sync r.n) r.n r.evs

/-- The machine after `mount`, or after `hydrate` (`hy`) on the output of the server. -/
def AppZ.mount (hy thr : Bool) (p : AppZ) : W := mountW hy p.toE.hyVar (p.prog hy thr).lower

/-- A component on the client: `mount`, or `hydrate`, then the operations. -/
def runZ (hy thr : Bool) (p : AppZ) (ops : List OpZ) : StZ × List StepZ :=
  let m := startZ (p.mount hy thr)
  let r := opsZ ops m.1
  (r.1, m.1.see m.2 :: r.2)

/-! ## The server and hydration -/

/-- `render(component, { props })` (sec-render): the two strings, or the exception that leaves it (`Pkg00Front26.renderE`). -/
def renderZ (M : Markers) (thr : Bool) (p : AppZ) : Except Val (Str × Str) :=
  let r := Pkg00Front22.inst (p.prog true thr true).lower.tm [] [] .empty
  match Pkg00Front26.serverThrow r.n r.evs with
  | some v => .error v
  | none => .ok (Pkg00Front25.renderY M (p.prog true thr).lower, Pkg00Front25.renderHeadY M (p.prog true thr).lower)

/-- `hydrate(component, { target, props })` on a target with the children `ns`, and the nodes `hs` in `document.head`: the machine, if they are
    the ones that the server renders (`Pkg00Front25.hydrateY`). -/
def hydrateW (M : Markers) (thr : Bool) (p : AppZ) (ns hs : List (DNode Unit)) : Option W :=
  let q := (p.prog true thr).lower
  if ns = Pkg00Front25.bodyY true M q ∧ hs = Pkg00Front25.headY true M q then
    (Pkg00Front22.hydrateApp M q (Pkg00Front22.bodyNodes M q) (Pkg00Front22.headPieces M q)).bind fun h => h.1.tree.map fun n =>
      Pkg00Front26.begin true p.toE.hyVar h.1.S n h.2
  else none

/-- A component that is hydrated: `hydrate` on what the HTML parser makes of the two strings, then the operations. -/
def runHydrateZ (M : Markers) (thr : Bool) (p : AppZ) (body head : Str) (ops : List OpZ) : Option (StZ × List StepZ) :=
  (hydrateW M thr p (parseHtml body) (parseHtml head)).map fun w =>
    let m := startZ w
    let r := opsZ ops m.1
    (r.1, m.1.see m.2 :: r.2)

/-- What the HTML parser has to make of the two strings (`Pkg00Front25.ReadBackY`). -/
def ReadBackZ (M : Markers) (thr : Bool) (p : AppZ) : Prop := Pkg00Front25.ReadBackY M (p.prog true thr).lower

instance (M : Markers) (thr : Bool) (p : AppZ) : Decidable (ReadBackZ M thr p) := inferInstanceAs (Decidable (Pkg00Front25.ReadBackY _ _))

end SvelteSSR.Pkg00Front27
