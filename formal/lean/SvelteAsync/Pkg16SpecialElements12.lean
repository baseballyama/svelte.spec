/-
  Annex D.9 (SvelteAsync), work package 16-special-elements-12: the boundary tasks of `<svelte:boundary>` on
  the client (sec-boundaryhandleerror, sec-boundaryhandleerrornow, sec-boundaryfail).

  * `T` is a template and `F` an instance of it. Both are forests: every constructor has the nodes that come
    after it as its last argument.
  * `mk` instantiates a template; `walk` performs one phase on an instance: the template effects, blocks and
    `$effect.pre` effects of a flush, its user effects, or an action at one boundary (`Act`). An exception
    unwinds the walk to the innermost boundary that is able to handle errors, which destroys what it shows and
    queues a boundary task (`St.take`).
  * A `Page` is an instance with the state of the program, the queue of boundary tasks, the tasks that wait
    for a thenable of `transformError`, the reset functions, and the forks. `Page.step` performs one step:
    a boundary task, a traversal, a settlement, a write, a call of a reset function, and the operations of forks.
    `flush` runs tasks and traversals until nothing is left.
  * `St.log` records what happened, in order.

  The functions of the program are arbitrary: the functions of effects and expressions, `onerror` (which can
  write state, unmount the component, and throw) and `transformError` (which can write state, throw, and
  return a thenable). Simplifications: spec/93-annex-d-formal/09-async.md.
-/
import SvelteCore

namespace SvelteAsync.Pkg16SpecialElements12

/-! ## Templates -/

section
variable {σ V X : Type}

/-- The function of a template expression or an effect: what it reads of the state, and what it does with
    it. It runs again when what it reads has another value (sec-svelte-boundary-client). -/
structure Fn (σ V X : Type) where
  dep : σ → V
  run : V → Except X V

/-- The value of `failed`: falsy, a truthy value that is no function, or a snippet, by its number. -/
inductive PV where
  | falsy
  | junk
  | snip (k : Nat)
  deriving DecidableEq, Repr

/-- The value of `onerror`: undefined or null; another falsy value; a truthy value that is no function; or
    a function. A call of the function with an exception, in a state, gives the new state, whether it unmounted
    the component, and what it threw. -/
inductive HV (σ X : Type) where
  | nullish
  | falsy
  | junk
  | fn (name : String) (g : X → σ → σ × Bool × Option X)

/-- ToBoolean. -/
def PV.truthy : PV → Bool
  | .falsy => false
  | _ => true

/-- ToBoolean. -/
def HV.truthy : HV σ X → Bool
  | .junk | .fn _ _ => true
  | _ => false

/-- The properties of a boundary, evaluated in the current state each time that they are used
    (sec-svelte-boundary-client). -/
structure Props (σ X : Type) where
  onerror : σ → HV σ X
  failed : σ → PV

/-- Whether a boundary is able to handle errors (sec-svelte-boundary-client). -/
def Props.able (p : Props σ X) (env : σ) : Bool := (p.onerror env).truthy || (p.failed env).truthy

/-- A template. `err` shows the parameters of the enclosing failed snippet; `eff` is a component with only an
    `$effect.pre` (`pre`) or an `$effect`, whose function returns a teardown function; `ife` is an `{#if}`
    block, whose condition can throw; `bnd` a boundary with the snippets that its `failed` property can
    be, and its content. -/
inductive T (σ V X : Type) where
  | nil
  | lit (s : String) (nx : T σ V X)
  | err (nx : T σ V X)
  | text (f : Fn σ V X) (nx : T σ V X)
  | eff (pre : Bool) (f : Fn σ V X) (nx : T σ V X)
  | elem (tag : String) (k nx : T σ V X)
  | ife (c : σ → Except X Bool) (k nx : T σ V X)
  | bnd (p : Props σ X) (sn : Nat → T σ V X) (k nx : T σ V X)

/-! ## Instances -/

/-- The parameters of a failed snippet: the value and the reset function, by its number. -/
abbrev Args (X : Type) := X × Nat

/-- What a boundary shows: its content; nothing, since it took an exception; or its failed snippet with
    these arguments. -/
inductive Mode (X : Type) where
  | content
  | hold
  | failed (a : Args X)

/-- An instance of a template. The nodes of the document, the boundaries and the runs of effects have numbers.
    An effect keeps its last run: what it read, the number of the run, and the value. -/
inductive F (σ V X : Type) where
  | nil
  | lit (id : Nat) (s : String) (nx : F σ V X)
  | err (id : Nat) (a : Args X) (nx : F σ V X)
  | text (id : Nat) (f : Fn σ V X) (d v : V) (nx : F σ V X)
  | eff (pre : Bool) (f : Fn σ V X) (last : Option (V × Nat × V)) (nx : F σ V X)
  | elem (id : Nat) (tag : String) (k nx : F σ V X)
  | ife (c : σ → Except X Bool) (t : T σ V X) (ev : Option (Args X)) (on : Bool) (k nx : F σ V X)
  | bnd (b : Nat) (p : Props σ X) (sn : Nat → T σ V X) (t : T σ V X) (ev : Option (Args X)) (m : Mode X)
      (k nx : F σ V X)

/-- One forest after another. -/
def F.app : F σ V X → F σ V X → F σ V X
  | .nil, y => y
  | .lit i s n, y => .lit i s (n.app y)
  | .err i a n, y => .err i a (n.app y)
  | .text i f d v n, y => .text i f d v (n.app y)
  | .eff q f l n, y => .eff q f l (n.app y)
  | .elem i t k n, y => .elem i t k (n.app y)
  | .ife c t ev on k n, y => .ife c t ev on k (n.app y)
  | .bnd b p sn t ev m k n, y => .bnd b p sn t ev m k (n.app y)

/-- The boundaries of an instance. -/
def F.bids : F σ V X → List Nat
  | .nil => []
  | .lit _ _ n | .err _ _ n | .text _ _ _ _ n | .eff _ _ _ n => n.bids
  | .elem _ _ k n | .ife _ _ _ _ k n => k.bids ++ n.bids
  | .bnd b _ _ _ _ _ k n => b :: k.bids ++ n.bids

/-- The runs of effects whose teardown function has not run, in tree order: their numbers and values. -/
def F.live : F σ V X → List (Nat × V)
  | .nil => []
  | .lit _ _ n | .err _ _ n | .text _ _ _ _ n | .eff _ _ .none n => n.live
  | .eff _ _ (some (_, r, v)) n => (r, v) :: n.live
  | .elem _ _ k n | .ife _ _ _ _ k n | .bnd _ _ _ _ _ _ k n => k.live ++ n.live

/-- A node of the document. -/
inductive DN (V X : Type) where
  | lit (id : Nat) (s : String)
  | val (id : Nat) (v : V)
  | err (id : Nat) (a : Args X)
  | elem (id : Nat) (tag : String) (k : List (DN V X))

/-- The nodes that an instance has in the document. -/
def F.dom : F σ V X → List (DN V X)
  | .nil => []
  | .lit i s n => .lit i s :: n.dom
  | .err i a n => .err i a :: n.dom
  | .text i _ _ v n => .val i v :: n.dom
  | .eff _ _ _ n => n.dom
  | .elem i t k n => .elem i t k.dom :: n.dom
  | .ife _ _ _ _ k n | .bnd _ _ _ _ _ _ k n => k.dom ++ n.dom

/-! ## Tasks and events -/

/-- A boundary task (sec-boundaryhandleerrornow step 3): its number, the boundary, the exception, and the
    value of `failed` when the boundary took it (step 2). -/
structure Task (X : Type) where
  n : Nat
  b : Nat
  x : X
  f : PV

/-- The events of a run. `ran r v S`: run `r` of an effect inside the boundaries `S`, with value `v`; `td r v`:
    its teardown function ran; `took t`: a boundary took an exception and queued `t`. Of task `n`: `drop n`: it
    found its boundary destroyed; `trans n x`: `transformError` was called with `x`; `settled n r`: the thenable that it returned
    settled; `onerror n b h v r d`: the function `h` was called with `v` and the reset function `r` of
    boundary `b`, when the document was `d`; `shown n b a k`: snippet `k` was rendered in boundary `b` with the
    arguments `a`; `empty n`: there is no snippet to render; `raised n y`: a function that the task called threw `y`.
    `escaped y`: `y` left `mount`, a flush, a microtask or the call of a reset function. -/
inductive Ev (V X : Type) where
  | ran (r : Nat) (v : V) (S : List Nat)
  | td (r : Nat) (v : V)
  | took (t : Task X)
  | drop (n : Nat)
  | trans (n : Nat) (x : X)
  | settled (n : Nat) (r : Except X X)
  | onerror (n b : Nat) (h : String) (v : X) (r : Nat) (d : List (DN V X))
  | shown (n b : Nat) (a : Args X) (k : Nat)
  | empty (n : Nat)
  | raised (n : Nat) (y : X)
  | escaped (y : X)

/-- The state next to an instance: the next number, the queue of boundary tasks, and the events. -/
structure St (V X : Type) where
  n : Nat
  queue : List (Task X)
  log : List (Ev V X)

/-- Record an event. -/
def St.emit (s : St V X) (e : Ev V X) : St V X := { s with log := s.log ++ [e] }

/-- Take the next number. -/
def St.next (s : St V X) : St V X := { s with n := s.n + 1 }

/-- Destroy an instance: the teardown functions of its effects run. -/
def St.kill (s : St V X) (i : F σ V X) : St V X :=
  { s with log := s.log ++ i.live.map fun q => .td q.1 q.2 }

/-- Boundary `b` takes `x` (sec-boundaryhandleerrornow steps 2 and 3): `f` is the value of `failed`. -/
def St.take (s : St V X) (b : Nat) (x : X) (f : PV) : St V X :=
  ⟨s.n + 1, s.queue ++ [⟨s.n, b, x, f⟩], s.log ++ [.took ⟨s.n, b, x, f⟩]⟩

/-- A run of an effect. -/
def St.run (s : St V X) (v : V) (S : List Nat) : St V X := (s.emit (.ran s.n v S)).next

/-! ## Creation -/

/-- The result of an operation on an instance: the state, the instance reached, and the exception that ended it. -/
abbrev Res (σ V X : Type) := St V X × F σ V X × Option X

/-- Instantiate a template inside the boundaries `S`, with the parameters `ev` of the failed snippet around it
    (sec-createboundary). When a block or a boundary passes on an exception of its content, that content is destroyed. -/
def mk (env : σ) : T σ V X → List Nat → Option (Args X) → St V X → Res σ V X
  | .nil, _, _, s => (s, .nil, none)
  | .lit t nx, S, ev, s =>
    let r := mk env nx S ev s.next
    (r.1, .lit s.n t r.2.1, r.2.2)
  | .err nx, S, ev, s =>
    match ev with
    | none => mk env nx S none s
    | some a =>
      let r := mk env nx S (some a) s.next
      (r.1, .err s.n a r.2.1, r.2.2)
  | .text f nx, S, ev, s =>
    match f.run (f.dep env) with
    | .error y => (s, .nil, some y)
    | .ok v =>
      let r := mk env nx S ev s.next
      (r.1, .text s.n f (f.dep env) v r.2.1, r.2.2)
  | .eff pre f nx, S, ev, s =>
    match pre with
    | false =>
      let r := mk env nx S ev s
      (r.1, .eff false f none r.2.1, r.2.2)
    | true =>
      match f.run (f.dep env) with
      | .error y => (s, .nil, some y)
      | .ok v =>
        let r := mk env nx S ev (s.run v S)
        (r.1, .eff true f (some (f.dep env, s.n, v)) r.2.1, r.2.2)
  | .elem t k nx, S, ev, s =>
    match mk env k S ev s.next with
    | (s', k', some y) => (s', .elem s.n t k' .nil, some y)
    | (s', k', none) =>
      let r := mk env nx S ev s'
      (r.1, .elem s.n t k' r.2.1, r.2.2)
  | .ife c k nx, S, ev, s =>
    match c env with
    | .error y => (s, .nil, some y)
    | .ok false =>
      let r := mk env nx S ev s
      (r.1, .ife c k ev false .nil r.2.1, r.2.2)
    | .ok true =>
      match mk env k S ev s with
      | (s', k', some y) => (s'.kill k', .nil, some y)
      | (s', k', none) =>
        let r := mk env nx S ev s'
        (r.1, .ife c k ev true k' r.2.1, r.2.2)
  | .bnd p sn k nx, S, ev, s =>
    match mk env k (s.n :: S) ev s.next with
    | (s', k', none) =>
      let r := mk env nx S ev s'
      (r.1, .bnd s.n p sn k ev .content k' r.2.1, r.2.2)
    | (s', k', some y) =>
      if p.able env then
        let r := mk env nx S ev ((s'.kill k').take s.n y (p.failed env))
        (r.1, .bnd s.n p sn k ev .hold .nil r.2.1, r.2.2)
      else (s'.kill k', .nil, some y)

/-! ## Walks -/

/-- What is done at one boundary: `raise y`: an exception reaches the parent of its effect; `take y`: the boundary
    takes an exception (sec-boundaryhandleerrornow); `show n a j`: task `n` renders snippet `j` with
    the arguments `a` (sec-boundaryfail step 6); `reset`: its reset function creates the content anew. -/
inductive Act (X : Type) where
  | raise (y : X)
  | take (y : X)
  | show (n : Nat) (a : Args X) (j : Nat)
  | reset

/-- What a walk does. -/
inductive Phase (X : Type) where
  | render
  | effects
  | at (b : Nat) (a : Act X)

/-- What a boundary is after an operation on it: the state, what it shows, and the exception that goes on. -/
abbrev BRes (σ V X : Type) := St V X × Mode X × F σ V X × Option X

/-- A boundary after an operation on what it shows (sec-boundaryhandleerror): it takes the exception, and what it shows is
    destroyed, or the exception goes on and what it shows stays. -/
def guard (env : σ) (p : Props σ X) (b : Nat) (m : Mode X) (r : Res σ V X) : BRes σ V X :=
  match r with
  | (s, k, none) => (s, m, k, none)
  | (s, k, some y) =>
    if p.able env then ((s.kill k).take b y (p.failed env), .hold, .nil, none) else (s, m, k, some y)

/-- An action at boundary `b`, which is inside the boundaries `S`. -/
def doAct (env : σ) (b : Nat) (p : Props σ X) (sn : Nat → T σ V X) (t : T σ V X) (ev : Option (Args X))
    (S : List Nat) (m : Mode X) (k : F σ V X) (s : St V X) : Act X → BRes σ V X
  | .raise y => (s, m, k, some y)
  | .take y => ((s.kill k).take b y (p.failed env), .hold, .nil, none)
  | .show n a j =>
    match mk env (sn j) (b :: S) (some a) s with
    | (s', k', none) => (s'.emit (.shown n b a j), .failed a, k.app k', none)
    | (s', k', some y) => ((s'.kill k').emit (.raised n y), m, k, some y)
  | .reset =>
    match mk env t (b :: S) ev (s.kill k) with
    | (s', k', none) => (s', .content, k', none)
    | (s', k', some y) =>
      if p.able env then ((s'.kill k').take b y (p.failed env), .hold, .nil, none)
      else ((s'.kill k').emit (.escaped y), .hold, .nil, none)

/-- The action of a walk at boundary `b`. -/
def Phase.act (ph : Phase X) (b : Nat) : Option (Act X) :=
  match ph with
  | .at c a => if c = b then some a else none
  | _ => none

/-- Whether an effect runs in this phase. -/
def Phase.runs (ph : Phase X) (pre : Bool) : Bool :=
  match ph with
  | .render => pre
  | .effects => !pre
  | _ => false

/-- Whether this is the traversal of a flush. -/
def Phase.isRender : Phase X → Bool
  | .render => true
  | _ => false

/-- The state after the teardown function of the last run of an effect. -/
def St.undo (s : St V X) : Option (V × Nat × V) → St V X
  | none => s
  | some (_, r, v) => s.emit (.td r v)

variable [DecidableEq V]

/-- A walk over an instance in tree order. An exception that no boundary takes ends it. -/
def walk (env : σ) (ph : Phase X) : F σ V X → List Nat → St V X → Res σ V X
  | .nil, _, s => (s, .nil, none)
  | .lit i t nx, S, s =>
    let r := walk env ph nx S s
    (r.1, .lit i t r.2.1, r.2.2)
  | .err i a nx, S, s =>
    let r := walk env ph nx S s
    (r.1, .err i a r.2.1, r.2.2)
  | .text i f d v nx, S, s =>
    if ph.isRender = true ∧ f.dep env ≠ d then
      match f.run (f.dep env) with
      | .error y => (s, .text i f d v nx, some y)
      | .ok w =>
        let r := walk env ph nx S s
        (r.1, .text i f (f.dep env) w r.2.1, r.2.2)
    else
      let r := walk env ph nx S s
      (r.1, .text i f d v r.2.1, r.2.2)
  | .eff pre f l nx, S, s =>
    if ph.runs pre = true ∧ l.map (·.1) ≠ some (f.dep env) then
      match f.run (f.dep env) with
      | .error y => (s.undo l, .eff pre f none nx, some y)
      | .ok w =>
        let r := walk env ph nx S ((s.undo l).run w S)
        (r.1, .eff pre f (some (f.dep env, s.n, w)) r.2.1, r.2.2)
    else
      let r := walk env ph nx S s
      (r.1, .eff pre f l r.2.1, r.2.2)
  | .elem i t k nx, S, s =>
    match walk env ph k S s with
    | (s', k', some y) => (s', .elem i t k' nx, some y)
    | (s', k', none) =>
      let r := walk env ph nx S s'
      (r.1, .elem i t k' r.2.1, r.2.2)
  | .ife c t ev on k nx, S, s =>
    let q : St V X × Bool × F σ V X × Option X :=
      match (if ph.isRender then c env else .ok on) with
      | .error y => (s, on, k, some y)
      | .ok true =>
        match on with
        | true => let r := walk env ph k S s; (r.1, true, r.2.1, r.2.2)
        | false =>
          match mk env t S ev (s.kill k) with
          | (s', k', none) => (s', true, k', none)
          | (s', k', some y) => (s'.kill k', false, .nil, some y)
      | .ok false =>
        match on with
        | true => (s.kill k, false, .nil, none)
        | false => let r := walk env ph k S s; (r.1, false, r.2.1, r.2.2)
    match q with
    | (s', on', k', some y) => (s', .ife c t ev on' k' nx, some y)
    | (s', on', k', none) =>
      let r := walk env ph nx S s'
      (r.1, .ife c t ev on' k' r.2.1, r.2.2)
  | .bnd b p sn t ev m k nx, S, s =>
    let q : BRes σ V X :=
      match ph.act b with
      | some a => doAct env b p sn t ev S m k s a
      | none => guard env p b m (walk env ph k (b :: S) s)
    match q with
    | (s', m', k', some y) => (s', .bnd b p sn t ev m' k' nx, some y)
    | (s', m', k', none) =>
      let r := walk env ph nx S s'
      (r.1, .bnd b p sn t ev m' k' r.2.1, r.2.2)

/-! ## Forks -/

/-- What a fork computes in its state `env` (sec-fork, sec-boundaryhandleerror step 2): the conditions of the blocks, and new
    branches, offscreen. The result has the exceptions that boundaries have to handle if the fork is committed, and an
    exception that no boundary takes. Nothing of the page changes. -/
def scan (env : σ) : F σ V X → List (Nat × X) × Option X
  | .nil => ([], none)
  | .lit _ _ nx | .err _ _ nx | .text _ _ _ _ nx | .eff _ _ _ nx => scan env nx
  | .elem _ _ k nx =>
    match scan env k with
    | (d, some y) => (d, some y)
    | (d, none) => let r := scan env nx; (d ++ r.1, r.2)
  | .ife c t ev on k nx =>
    let q : List (Nat × X) × Option X :=
      match c env with
      | .error y => ([], some y)
      | .ok true => if on then scan env k else ([], (mk env t [] ev (⟨0, [], []⟩ : St V X)).2.2)
      | .ok false => if on then ([], none) else scan env k
    match q with
    | (d, some y) => (d, some y)
    | (d, none) => let r := scan env nx; (d ++ r.1, r.2)
  | .bnd b p _ _ _ _ k nx =>
    let q : List (Nat × X) × Option X :=
      match scan env k with
      | (d, some y) => if p.able env then (d ++ [(b, y)], none) else (d, some y)
      | (d, none) => (d, none)
    match q with
    | (d, some y) => (d, some y)
    | (d, none) => let r := scan env nx; (d ++ r.1, r.2)

/-- A fork that is neither committed nor discarded: its writes, and the exceptions that it keeps. -/
structure Fork (σ X : Type) where
  upd : σ → σ
  errs : List (Nat × X)

/-! ## Pages -/

/-- What `transformError` returns or throws: a value that is no thenable, an exception, or a thenable. -/
inductive TR (X : Type) where
  | val (v : X)
  | throw (y : X)
  | wait

/-- The program next to the template: the option `transformError`, which can write state, and the TypeError of a call of a value that
    is no function. -/
structure Cfg (σ X : Type) where
  tf : X → σ → σ × TR X
  te : X

/-- `transformError` if the option is not given (sec-createboundary step 2). -/
def noTransform : X → σ → σ × TR X := fun x env => (env, .val x)

/-- A page: `waiting` are the boundary tasks whose thenable is pending, `resets` the reset functions with their
    boundaries, and `used` those that were called. -/
structure Page (σ V X : Type) where
  root : F σ V X
  env : σ
  st : St V X
  waiting : List (Task X)
  resets : List (Nat × Nat)
  used : List Nat
  forks : List (Option (Fork σ X))

/-- Record an event. -/
def Page.emit (p : Page σ V X) (e : Ev V X) : Page σ V X := { p with st := p.st.emit e }

/-- Put the result of a walk over the page in place; an exception that no boundary takes leaves the operation. -/
def Page.after (p : Page σ V X) (r : Res σ V X) : Page σ V X :=
  { p with root := r.2.1, st := match r.2.2 with | none => r.1 | some y => r.1.emit (.escaped y) }

/-- An action at a boundary. If the boundary has been destroyed, nothing happens (sec-invokeerrorboundary step 1). -/
def Page.at (p : Page σ V X) (b : Nat) (a : Act X) : Page σ V X :=
  p.after (walk p.env (.at b a) p.root [] p.st)

/-- The properties of a boundary of the instance. -/
def F.props (b : Nat) : F σ V X → Option (Props σ X)
  | .nil => none
  | .lit _ _ n | .err _ _ n | .text _ _ _ _ n | .eff _ _ _ n => n.props b
  | .elem _ _ k n | .ife _ _ _ _ k n => (k.props b).or (n.props b)
  | .bnd c p _ _ _ _ k n => if c = b then some p else (k.props b).or (n.props b)

/-- Task `t` passes an exception of a function that it called to the parent of its boundary. -/
def Page.raise (p : Page σ V X) (t : Task X) (y : X) : Page σ V X := (p.emit (.raised t.n y)).at t.b (.raise y)

/-- BoundaryFail steps 5 to 7: the failed snippet. -/
def Page.show (cfg : Cfg σ X) (p : Page σ V X) (t : Task X) (a : Args X) : Page σ V X :=
  match p.root.props t.b with
  | none => p.emit (.drop t.n)
  | some _ =>
    match t.f with
    | .falsy => p.emit (.empty t.n)
    | .junk => p.raise t cfg.te
    | .snip j => p.at t.b (.show t.n a j)

/-- `unmount`: the component is destroyed. -/
def Page.unmount (p : Page σ V X) : Page σ V X := { p with root := .nil, st := p.st.kill p.root }

/-- A page with a new reset function of boundary `b`. -/
def Page.newReset (p : Page σ V X) (b : Nat) : Page σ V X :=
  { p with st := p.st.next, resets := (p.st.n, b) :: p.resets }

/-- The page during and after a call of `onerror` that gives the state `q.1` and unmounts the component if `q.2`. -/
def Page.called (p : Page σ V X) (q : σ × Bool) : Page σ V X :=
  let p := { p with env := q.1 }
  if q.2 then p.unmount else p

/-- BoundaryFail (sec-boundaryfail) for task `t` with the transformed exception `v`. -/
def Page.fail (cfg : Cfg σ X) (p : Page σ V X) (t : Task X) (v : X) : Page σ V X :=
  match p.root.props t.b with
  | none => p.emit (.drop t.n)
  | some pr =>
    let r := p.st.n
    let p := p.newReset t.b
    match pr.onerror p.env with
    | .nullish => p.show cfg t (v, r)
    | .falsy | .junk => p.raise t cfg.te
    | .fn h g =>
      let q := g v p.env
      let p := (p.emit (.onerror t.n t.b h v r p.root.dom)).called (q.1, q.2.1)
      match q.2.2 with
      | some y => p.raise t y
      | none => p.show cfg t (v, r)

/-- The steps of a boundary task up to BoundaryFail (sec-boundaryhandleerrornow steps 3a to 3d). -/
def Page.start (cfg : Cfg σ X) (p : Page σ V X) (t : Task X) : Page σ V X :=
  match p.root.props t.b with
  | none => p.emit (.drop t.n)
  | some _ =>
    let q := cfg.tf t.x p.env
    let p := { p.emit (.trans t.n t.x) with env := q.1 }
    match q.2 with
    | .val v => p.fail cfg t v
    | .throw y => p.raise t y
    | .wait => { p with waiting := p.waiting ++ [t] }

/-- The first boundary task of the queue runs, if there is one. -/
def Page.task (cfg : Cfg σ X) (p : Page σ V X) : Page σ V X :=
  match p.st.queue with
  | [] => p
  | t :: q => Page.start cfg { p with st := { p.st with queue := q } } t

/-- The thenable of task `n` settles: the callback given to its `then` runs. -/
def Page.settle (cfg : Cfg σ X) (p : Page σ V X) (n : Nat) (r : Except X X) : Page σ V X :=
  match p.waiting.find? (·.n == n) with
  | none => p
  | some t =>
    let p := { p.emit (.settled t.n r) with waiting := p.waiting.filter (·.n != n) }
    match r with
    | .ok v => p.fail cfg t v
    | .error y => p.raise t y

/-- The traversal of a flush and its user effects (sec-flush). -/
def Page.pass (p : Page σ V X) : Page σ V X :=
  let r := walk p.env .render p.root [] p.st
  match r.2.2 with
  | some _ => p.after r
  | none => p.after (walk p.env .effects r.2.1 [] r.1)

/-- A call of reset function `r` (sec-svelte-boundary-client). -/
def Page.reset (p : Page σ V X) (r : Nat) : Page σ V X :=
  match p.resets.lookup r with
  | none => p
  | some b => if r ∈ p.used ∨ b ∉ p.root.bids then p else { p with used := r :: p.used }.at b .reset

/-- A boundary takes an exception that a committed fork kept (sec-boundaryhandleerror step 2b). -/
def Page.takeAt (p : Page σ V X) (q : Nat × X) : Page σ V X := p.at q.1 (.take q.2)

/-- `commit()` of a fork: its writes apply, the boundaries handle the exceptions that it kept, and the batch is flushed. -/
def Page.commit (p : Page σ V X) (i : Nat) : Page σ V X :=
  match p.forks[i]? with
  | some (some f) => (f.errs.foldl Page.takeAt { p with env := f.upd p.env, forks := p.forks.set i none }).pass
  | _ => p

/-- One step of a page. `write`: code outside the rendering process, such as an event handler, writes state; `task`: the next
    boundary task runs; `pass`: the traversal of a flush; `settle`: a thenable of `transformError` settles; `reset`: a reset
    function is called; `fork u`: `fork(...)` with the writes `u`; `commit`, `discard`: of the i-th fork; `unmount`. -/
inductive Step (σ X : Type) where
  | write (u : σ → σ)
  | task
  | pass
  | settle (n : Nat) (r : Except X X)
  | reset (r : Nat)
  | fork (u : σ → σ)
  | commit (i : Nat)
  | discard (i : Nat)
  | unmount

/-- One step. -/
def Page.step (cfg : Cfg σ X) (p : Page σ V X) : Step σ X → Page σ V X
  | .write u => { p with env := u p.env }
  | .task => p.task cfg
  | .pass => p.pass
  | .settle n r => p.settle cfg n r
  | .reset r => p.reset r
  | .fork u => { p with forks := p.forks ++ [some ⟨u, (scan (u p.env) p.root).1⟩] }
  | .commit i => p.commit i
  | .discard i => { p with forks := p.forks.set i none }
  | .unmount => p.unmount

/-- Steps in order. -/
def Page.run (cfg : Cfg σ X) (p : Page σ V X) (l : List (Step σ X)) : Page σ V X := l.foldl (Page.step cfg) p

/-- `mount`, without the flush after it. After an exception that no boundary takes the page is empty. -/
def mount (env : σ) (t : T σ V X) : Page σ V X :=
  match mk env t [] none ⟨0, [], []⟩ with
  | (s, k, none) => ⟨k, env, s, [], [], [], []⟩
  | (s, k, some y) => ⟨.nil, env, (s.kill k).emit (.escaped y), [], [], [], []⟩

/-- The pages of a program. -/
def Reach (cfg : Cfg σ X) (p : Page σ V X) : Prop := ∃ env t l, p = (mount env t).run cfg l

/-- Whether an event is an exception that left an operation. -/
def Ev.isEscaped : Ev V X → Bool
  | .escaped _ => true
  | _ => false

/-- Whether an exception left the step from `p` to `q`. -/
def Page.threw (p q : Page σ V X) : Bool := (q.st.log.drop p.st.log.length).any Ev.isEscaped

/-- Flush (sec-flush): boundary tasks in the order queued, then a traversal, until no task is left. `flushSync()` ends when an
    exception leaves a step (`sync`); in microtasks it is reported and the next step runs. The first argument bounds the number of steps. The
    result has whether the flush came to its end. -/
def Page.flush (cfg : Cfg σ X) (sync : Bool) : Nat → Page σ V X → Page σ V X × Bool
  | 0, p => (p, false)
  | n + 1, p =>
    if p.st.queue.isEmpty then
      let q := p.pass
      if sync && p.threw q then (q, false)
      else if q.st.queue.isEmpty then (q, true) else q.flush cfg sync n
    else
      let q := p.task cfg
      if sync && p.threw q then (q, false) else q.flush cfg sync n

end

end SvelteAsync.Pkg16SpecialElements12
