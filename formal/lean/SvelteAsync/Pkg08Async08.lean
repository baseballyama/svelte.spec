/-
  Annex D.9 (SvelteAsync), work package 08-async-08: instance scripts with top-level `await`
  (sec-async-script), the component context of their steps, and the creation of async deriveds
  (sec-async-derived-runtime), on the client and on the server.

  * `Code`: a program of JavaScript, given by its effects on Svelte. What it does after an operation is an
    arbitrary function of the result, as for the bodies of `RP`: JavaScript itself is not modelled. The same type
    describes an instance script, an async function that it calls, an event handler and a module.
  * `exec`: the synchronous execution of code until it ends, throws, or suspends at an `await`. What it does
    depends on the global variables of the runtime (`Amb`): the current component context, and whether a step of
    a script is running.
  * `step`: what can happen between two synchronous executions: a promise settles, a suspended thread resumes,
    a node of a template is created, an event handler or a module runs, state changes, a component is destroyed.
    The events come in any order; `Reach` contains the states after any of them.
  * The log records what was executed, by whom (`Tag`). The position `Pos` in a tag says from which
    synchronous execution the code runs (sec-async-derived-runtime); nothing in the machine depends on it.
-/
import SvelteAsync.Basic

namespace SvelteAsync.Pkg08Async08

/-- An error: thrown or rejected by user code, or a runtime error of async.derived.orphan
  (`async_derived_orphan`), async.script.set-context (`set_context_after_init`) or sec-context
  (`lifecycle_outside_component`). -/
inductive Er (V : Type) where
  | user (v : V)
  | orphan
  | setCtx
  | outside
  deriving DecidableEq, Repr

/-- A value of a variable: a value, or an async derived (a variable declared by `$derived(await ...)`, or an object
  whose getter reads it), which is read each time (sec-async-derived-runtime). -/
inductive Ref (V : Type) where
  | val (v : V)
  | der (d : Nat)
  deriving DecidableEq, Repr

/-- A call of user code that returns a promise: the number of the operation and the state that it read. -/
abbrev Req (V : Type) := Nat × Option V

/-- Code (sec-async-script-steps):
  * `ret r`: the end, with the value that a function returns; `say`: `console.log`; `fail`: `throw`;
  * `read r`: the current value of a variable;
  * `expose x r`: the declaration or assignment of the variable `x` of the component or module, which its
    template, its exports or its importers can read;
  * `getCtx`, `setCtx`: `getContext` and `setContext`;
  * `await p`: `await load(p)`;
  * `der p dep`: `$derived(await load(p, s))`, where `s` is the state `dep`, if any;
  * `call f`: a call of an async function whose promise is not awaited;
  * `awaitCall f`: `await f()`. -/
inductive Code (V : Type) : Type where
  | ret (r : Ref V)
  | say (v : V) (k : Code V)
  | fail (v : V)
  | read (r : Ref V) (k : V → Code V)
  | expose (x : Nat) (r : Ref V) (k : Code V)
  | getCtx (key : Nat) (k : Option V → Code V)
  | setCtx (key : Nat) (v : V) (k : Code V)
  | await (p : Nat) (k : V → Code V)
  | der (p : Nat) (dep : Option Nat) (k : Ref V → Code V)
  | call (f : Code V) (k : Code V)
  | awaitCall (f : Code V) (k : Ref V → Code V)

/-- Whose code runs: the top level of an instance script, a function, or the top level of a module. -/
inductive Kind where
  | script
  | func
  | mod
  deriving DecidableEq, Repr

/-- The synchronous execution that runs the code (sec-async-derived-runtime): the initialisation of a component
  before the first step of its script, a step of the script of a component, or any other. The functions that
  these call have the same position until their first `await`. -/
inductive Pos where
  | pre (c : Nat)
  | step (c : Nat)
  | lost
  deriving DecidableEq, Repr

/-- The component or module whose code runs, its kind and its position. -/
structure Tag where
  own : Nat
  kind : Kind
  pos : Pos
  deriving DecidableEq, Repr

/-- What code does. `start` is the call `load(q)` of a plain `await`, `derNew` the creation of an async derived
  with its first call; `got` the resumption after an `await` with its value. -/
inductive Act (V : Type) where
  | say (v : V)
  | read (r : Ref V) (v : V)
  | expose (x : Nat) (r : Ref V)
  | getCtx (key : Nat) (r : Option V)
  | setCtx (key : Nat) (v : V)
  | start (q : Req V)
  | derNew (d : Nat) (q : Req V)
  | call
  | callA
  | got (r : Ref V)
  | throw (e : Er V)
  | done (r : Ref V)
  deriving DecidableEq, Repr

/-- The log: an action; a promise settles; a component is created or destroyed; the node `i` of the template of
  `c` is created; an async derived is evaluated again; an error of the script of `c` is passed to its error
  boundary, or rejects the render (sec-runscriptsteps step 4); the promise of a function or module is rejected;
  the content replaces the `pending` snippet. -/
inductive Ent (V : Type) where
  | act (t : Tag) (a : Act V)
  | settle (q : Req V) (r : Except V V)
  | create (c : Nat)
  | destroy (c : Nat)
  | place (c i : Nat)
  | rerun (d : Nat) (q : Req V)
  | report (c : Nat) (e : Er V)
  | reject (own : Nat) (e : Er V)
  | reveal

/-- The global variables: the current component context, and whether a step of a script is running. -/
structure Amb where
  comp : Option Nat := none
  run : Bool := false
  deriving DecidableEq, Repr

/-- A component instance: whether it was created, whether it is destroyed, whether its synchronous initialisation
  has ended, its component context and those of its ancestors, the contexts that it set, its variables, and the
  nodes of its template that were created. -/
structure Comp (V : Type) where
  made : Bool := false
  dead : Bool := false
  inited : Bool := false
  fin : Bool := false
  chain : List Nat := []
  map : Nat → Option V := fun _ => none
  bind : Nat → Option (Ref V) := fun _ => none
  placed : Nat → Bool := fun _ => false

/-- An async derived: the component that owns it, its operation and the state that it reads, its latest call, and
  its value or the reason of its rejection. -/
structure Der (V : Type) where
  own : Nat
  p : Nat
  dep : Option Nat
  req : Req V
  val : Option V := none
  err : Option V := none

/-- What a thread waits for: nothing (the promise that it awaits has settled), a promise, or the first value of an
  async derived. -/
inductive Wait (V : Type) where
  | ready (r : Except (Er V) (Ref V))
  | prom (q : Req V)
  | der (d : Nat)

/-- What remains of a function, given the value of the `await` at which it is suspended. -/
abbrev Frame (V : Type) := Ref V → Code V

/-- A suspended execution: the frames of functions that await each other, from the inside; the last one is the
  script, the module, or the function that nothing awaits. `saved` is the context captured by a script
  (sec-runscriptsteps step 1). -/
structure Thread (V : Type) where
  own : Nat
  kind : Kind
  wait : Wait V
  frames : List (Frame V)
  saved : Amb

/-- The state of the runtime. -/
structure W (V : Type) where
  src : Nat → V
  tbl : Req V → Option (Except V V) := fun _ => none
  comps : Nat → Comp V := fun _ => {}
  ders : List (Der V) := []
  threads : List (Thread V) := []
  amb : Amb := {}
  shown : Bool := false
  log : List (Ent V) := []

/-- How a synchronous execution ends: at the end of the code, at an `await`, with an exception, or not run, since
  the component is destroyed. -/
inductive Out (V : Type) where
  | fin (r : Ref V)
  | susp (wt : Wait V) (fs : List (Frame V))
  | err (e : Er V)
  | stop

/-- A node of a template: a text that shows a variable, or a component element, which depends on the
  variables `needs`. -/
inductive Item where
  | text (x : Nat)
  | child (c : Nat) (needs : List Nat)
  deriving DecidableEq, Repr

/-- The variables on which a node depends (sec-async-script-steps). -/
def Item.needs : Item → List Nat
  | .text x => [x]
  | .child _ l => l

/-- A program: the script, the template and the exports of each component. `0` is the root. `srv`: it runs on the
  server (sec-async-server-runtime). -/
structure Prog (V : Type) where
  srv : Bool
  script : Nat → Code V
  items : Nat → List Item
  exports : Nat → List Nat

section
variable {V : Type} [DecidableEq V] [Inhabited V]

def W.emit (w : W V) (e : Ent V) : W V := { w with log := w.log ++ [e] }

def W.act (w : W V) (t : Tag) (a : Act V) : W V := w.emit (.act t a)

def W.upd (w : W V) (c : Nat) (f : Comp V → Comp V) : W V :=
  { w with comps := fun a => if a = c then f (w.comps a) else w.comps a }

/-- The current value of a variable. -/
def W.value (w : W V) : Ref V → V
  | .val v => v
  | .der d => ((w.ders[d]?).bind Der.val).getD default

/-- The value of a fulfilled promise. -/
def Ref.plain : Ref V → V
  | .val v => v
  | .der _ => default

/-- GetContextMap (sec-context): the value from the closest of the component and its ancestors that set the key. -/
def W.ctx (w : W V) (c key : Nat) : Option V := (w.comps c).chain.findSome? (fun a => (w.comps a).map key)

/-- A step of a script begins at its first statement that contains a suspending await (sec-async-script-steps). -/
def W.enter (w : W V) (kd : Kind) : W V :=
  if kd = .script then { w with amb := { w.amb with run := true } } else w

def Pos.enter (kd : Kind) : Pos → Pos
  | .pre c => if kd = .script then .step c else .pre c
  | p => p

/-- The new async derived. Its call was `load(q)`; if that has settled, it has its value. -/
def mkDer (w : W V) (own p : Nat) (dep : Option Nat) : Der V :=
  let q : Req V := (p, dep.map w.src)
  { own := own, p := p, dep := dep, req := q,
    val := match w.tbl q with | some (.ok v) => some v | _ => none,
    err := match w.tbl q with | some (.error v) => some v | _ => none }

/-- The synchronous execution of code. -/
def exec (srv : Bool) (own : Nat) : Kind → Pos → Code V → W V → W V × Out V
  | kd, pos, .ret r, w => (w.act ⟨own, kd, pos⟩ (.done r), .fin r)
  | kd, pos, .say v k, w => exec srv own kd pos k (w.act ⟨own, kd, pos⟩ (.say v))
  | kd, pos, .fail v, w => (w.act ⟨own, kd, pos⟩ (.throw (.user v)), .err (.user v))
  | kd, pos, .read r k, w => exec srv own kd pos (k (w.value r)) (w.act ⟨own, kd, pos⟩ (.read r (w.value r)))
  | kd, pos, .expose x r k, w =>
    exec srv own kd pos k ((w.act ⟨own, kd, pos⟩ (.expose x r)).upd own
      (fun s => { s with bind := fun y => if y = x then some r else s.bind y }))
  | kd, pos, .getCtx key k, w =>
    match w.amb.comp with
    | none => (w.act ⟨own, kd, pos⟩ (.throw .outside), .err .outside)
    | some c => exec srv own kd pos (k (w.ctx c key)) (w.act ⟨own, kd, pos⟩ (.getCtx key (w.ctx c key)))
  | kd, pos, .setCtx key v k, w =>
    match w.amb.comp with
    | none => (w.act ⟨own, kd, pos⟩ (.throw .outside), .err .outside)
    | some c =>
      if (w.comps c).inited then (w.act ⟨own, kd, pos⟩ (.throw .setCtx), .err .setCtx)
      else exec srv own kd pos k ((w.act ⟨own, kd, pos⟩ (.setCtx key v)).upd c
        (fun s => { s with map := fun y => if y = key then some v else s.map y }))
  | kd, pos, .await p k, w =>
    ((w.enter kd).act ⟨own, kd, pos.enter kd⟩ (.start (p, none)), .susp (.prom (p, none)) [fun r => k r.plain])
  | kd, pos, .der p dep k, w =>
    let w := w.enter kd
    if srv || w.amb.run then
      let d := mkDer w (w.amb.comp.getD own) p dep
      ({ w with ders := w.ders ++ [d] }.act ⟨own, kd, pos.enter kd⟩ (.derNew w.ders.length d.req), .susp (.der w.ders.length) [k])
    else (w.act ⟨own, kd, pos.enter kd⟩ (.throw .orphan), .err .orphan)
  | kd, pos, .call f k, w =>
    let r := exec srv own .func pos f (w.act ⟨own, kd, pos⟩ .call)
    let w1 := match r.2 with
      | .susp wt fs => { r.1 with threads := r.1.threads ++ [⟨own, .func, wt, fs, {}⟩] }
      | .err e => { r.1 with threads := r.1.threads ++ [⟨own, .func, .ready (.error e), [], {}⟩] }
      | _ => r.1
    exec srv own kd pos k w1
  | kd, pos, .awaitCall f k, w =>
    let r := exec srv own .func (pos.enter kd) f ((w.enter kd).act ⟨own, kd, pos.enter kd⟩ .callA)
    (r.1, match r.2 with
      | .fin v => .susp (.ready (.ok v)) [k]
      | .susp wt fs => .susp wt (fs ++ [k])
      | .err e => .susp (.ready (.error e)) [k]
      | .stop => .stop)

/-- The end of a synchronous execution. An exception of a script goes to the nearest error boundary, which destroys
  its content: here the whole tree. That of a function or module rejects its promise. `saved` is the context that a
  script captured at its first `await`, if it has been suspended before. -/
def finish (own : Nat) (kd : Kind) (saved : Option Amb) (r : W V × Out V) : W V :=
  match r.2 with
  | .fin _ => if kd = .script then r.1.upd own (fun s => { s with fin := true }) else r.1
  | .susp wt fs => { r.1 with threads := r.1.threads ++ [⟨own, kd, wt, fs, saved.getD r.1.amb⟩] }
  | .err e =>
    if kd = .script then
      let w := r.1.emit (.report own e)
      { w with comps := fun a => { w.comps a with dead := true } }
    else r.1.emit (.reject own e)
  | .stop => r.1

/-- The settlement of what a thread waits for. The async deriveds of a destroyed component get no value. -/
def W.result (w : W V) : Wait V → Option (Except (Er V) (Ref V))
  | .ready r => some r
  | .prom q => (w.tbl q).map (fun r => match r with | .ok v => .ok (.val v) | .error v => .error (.user v))
  | .der d =>
    match w.ders[d]? with
    | some s =>
      if (w.comps s.own).dead then none
      else match s.err, s.val with
        | some v, _ => some (.error (.user v))
        | none, some _ => some (.ok (.der d))
        | none, none => none
    | none => none

/-- The resumption of a thread with a value (sec-runscriptsteps step 3): the functions run in whatever context there
  is; before the script continues, its context is restored, unless its component is destroyed. -/
def resumeF (srv : Bool) (own : Nat) (kd : Kind) (saved : Amb) : Ref V → List (Frame V) → W V → W V × Out V
  | r, [], w => (w, .fin r)
  | r, [k], w =>
    if kd = .script then
      if (w.comps own).dead then (w, .stop)
      else exec srv own .script (.step own) (k r) ({ w with amb := saved }.act ⟨own, .script, .step own⟩ (.got r))
    else exec srv own kd .lost (k r) (w.act ⟨own, kd, .lost⟩ (.got r))
  | r, k :: k2 :: fs, w =>
    match exec srv own .func .lost (k r) (w.act ⟨own, .func, .lost⟩ (.got r)) with
    | (w1, .fin r') => resumeF srv own kd saved r' (k2 :: fs) w1
    | (w1, .susp wt gs) => (w1, .susp wt (gs ++ k2 :: fs))
    | (w1, .err e) => (w1, if kd = .script ∧ (w1.comps own).dead = true then .stop else .err e)
    | (w1, .stop) => (w1, .stop)

/-- The rest of a thread after its wait ended with `r`: an exception passes through all its frames; that of a script
  whose component is destroyed is dropped. -/
def resume (srv : Bool) (t : Thread V) (r : Except (Er V) (Ref V)) (w : W V) : W V :=
  match r with
  | .ok v => finish t.own t.kind (some t.saved) (resumeF srv t.own t.kind t.saved v t.frames w)
  | .error e => if t.kind = .script ∧ (w.comps t.own).dead = true then w else finish t.own t.kind (some t.saved) (w, .err e)

/-- InstantiateComponent: the component context is set for the time of the initialisation (sec-async-script-runtime);
  its parent is the context that was current. -/
def create (P : Prog V) (c : Nat) (w : W V) : W V :=
  let chain := c :: (match w.amb.comp with | some p => (w.comps p).chain | none => [])
  let w1 := (w.emit (.create c)).upd c (fun s => { s with made := true, chain := chain })
  let w2 := finish c .script none (exec P.srv c .script (.pre c) (P.script c) { w1 with amb := ⟨some c, false⟩ })
  { w2.upd c (fun s => { s with inited := true }) with amb := w.amb }

/-- The async deriveds of components that are not destroyed take the outcome of their latest call. -/
def deliver (w : W V) : W V :=
  { w with ders := w.ders.map (fun s =>
      if (w.comps s.own).dead || s.err.isSome then s
      else match w.tbl s.req with
        | some (.ok v) => { s with val := some v }
        | some (.error v) => { s with err := some v }
        | none => s) }

/-- What can happen. -/
inductive Ev (V : Type) where
  | mount
  | place (c i : Nat)
  | settle (q : Req V) (r : Except V V)
  | resume (n : Nat)
  | handler (c : Nat) (f : Code V)
  | module (m : Nat) (f : Code V)
  | write (i : Nat) (v : V)
  | destroy (c : Nat)
  | reveal

/-- Whether an async derived is evaluated again when the state `i` changes. -/
def Der.hit (w : W V) (i : Nat) (s : Der V) : Bool := s.dep = some i && !(w.comps s.own).dead

/-- There is work that the first display waits for: a suspended script, or an async derived without a value
  (sec-async-pending). -/
def W.busy (w : W V) : Bool :=
  w.threads.any (fun t => t.kind = .script && !(w.comps t.own).dead) ||
    w.ders.any (fun s => !(w.comps s.own).dead && s.val.isNone && s.err.isNone)

/-- Whether the node can be created: its component is initialised and not destroyed, and the variables on which it
  depends are set (sec-async-template-instantiation). -/
def W.placeable (w : W V) (c i : Nat) (it : Item) : Bool :=
  (w.comps c).made && (w.comps c).inited && !(w.comps c).dead && !(w.comps c).placed i &&
    it.needs.all (fun x => ((w.comps c).bind x).isSome)

/-- One event. On the server there are no events of the user, no changes of state and no destruction. -/
def step (P : Prog V) (w : W V) : Ev V → W V
  | .mount => if (w.comps 0).made || (w.comps 0).dead then w else create P 0 w
  | .place c i =>
    match (P.items c)[i]? with
    | none => w
    | some it =>
      if w.placeable c i it then
        let w1 := (w.emit (.place c i)).upd c (fun s => { s with placed := fun j => decide (j = i) || s.placed j })
        match it with
        | .text _ => w1
        | .child a _ =>
          if (w1.comps a).made || (w1.comps a).dead then w1
          else { create P a { w1 with amb := ⟨some c, false⟩ } with amb := w.amb }
      else w
  | .settle q r =>
    if (w.tbl q).isSome then w
    else deliver { w.emit (.settle q r) with tbl := fun p => if p = q then some r else w.tbl p }
  | .resume n =>
    match w.threads[n]? with
    | none => w
    | some t =>
      match w.result t.wait with
      | none => w
      | some r => { resume P.srv t r { w with threads := w.threads.eraseIdx n } with amb := {} }
  | .handler c f =>
    if P.srv then w else finish c .func none (exec P.srv c .func .lost f w)
  | .module m f => finish m .mod none (exec P.srv m .mod .lost f w)
  | .write i v =>
    if P.srv then w
    else if w.src i = v then w
    else
      let hits := w.ders.zipIdx.filter (fun s => s.1.hit w i)
      deliver { w with
        src := fun j => if j = i then v else w.src j,
        log := w.log ++ hits.map (fun s => .rerun s.2 (s.1.p, some v)),
        ders := w.ders.map (fun s => if s.hit w i then { s with req := (s.p, some v) } else s) }
  | .destroy c =>
    if P.srv then w
    else { w.emit (.destroy c) with comps := fun a =>
      if a = c ∨ c ∈ (w.comps a).chain then { w.comps a with dead := true } else w.comps a }
  | .reveal => if w.busy then w else { w.emit .reveal with shown := true }

def run (P : Prog V) (w : W V) (es : List (Ev V)) : W V := es.foldl (step P) w

/-- Before anything has happened. -/
def init (src : Nat → V) : W V := { src := src }

/-- The states after any events, in any order. -/
inductive Reach (P : Prog V) (src : Nat → V) : W V → Prop where
  | init : Reach P src (init src)
  | step {w : W V} (e : Ev V) : Reach P src w → Reach P src (step P w e)

theorem run_reach {P : Prog V} {src : Nat → V} : ∀ (es : List (Ev V)) {w : W V}, Reach P src w → Reach P src (run P w es)
  | [], _, h => h
  | e :: es, _, h => run_reach es (.step e h)

/-! ## What can be observed -/

/-- The component instance (async.script.exports): the exported variables that have been set. -/
def W.instance (P : Prog V) (w : W V) (c x : Nat) : Option (Ref V) :=
  if x ∈ P.exports c then (w.comps c).bind x else none

/-- The texts of a component: the nodes that were created, with their values. -/
def W.texts (P : Prog V) (w : W V) (c : Nat) : List (Nat × V) :=
  if (w.comps c).dead then []
  else (P.items c).zipIdx.filterMap (fun p => match p.1 with
    | .text x => if (w.comps c).placed p.2 then ((w.comps c).bind x).map (fun r => (p.2, w.value r)) else none
    | .child _ _ => none)

/-- The texts of `c` in the document: nothing before the content replaces the `pending` snippet. -/
def W.dom (P : Prog V) (w : W V) (c : Nat) : List (Nat × V) := if w.shown then w.texts P c else []

/-! ## The schedule of the executable -/

/-- The nodes that can be created, in document order. -/
def placeables (P : Prog V) (w : W V) : Nat → Nat → List (Nat × Nat)
  | 0, _ => []
  | n + 1, c => (P.items c).zipIdx.flatMap (fun p =>
      (if w.placeable c p.2 p.1 then [(c, p.2)] else []) ++
      (match p.1 with
        | .child a _ => if (w.comps c).placed p.2 then placeables P w n a else []
        | .text _ => []))

/-- The next event that needs no input: nodes are created as soon as they can be; then the threads resume in the
  order in which they were suspended. -/
def next (P : Prog V) (w : W V) : Option (Ev V) :=
  match placeables P w 32 0 with
  | p :: _ => some (.place p.1 p.2)
  | [] =>
    match w.threads.findIdx? (fun t => (w.result t.wait).isSome) with
    | some n => some (.resume n)
    | none => if w.busy || w.shown || !(w.comps 0).made then none else some .reveal

/-- An input, and everything that follows without another input. -/
def drain (P : Prog V) : Nat → W V → W V
  | 0, w => w
  | n + 1, w => match next P w with | none => w | some e => drain P n (step P w e)

theorem drain_reach {P : Prog V} {src : Nat → V} : ∀ (n : Nat) {w : W V}, Reach P src w → Reach P src (drain P n w)
  | 0, _, h => h
  | n + 1, w, h => by
    unfold drain
    split
    · exact h
    · exact drain_reach n (.step _ h)

end

end SvelteAsync.Pkg08Async08
