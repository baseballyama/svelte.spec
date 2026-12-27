/-
  Annex D.9 (SvelteAsync), work package 16-special-elements-13: the reset function of a boundary on the client
  (sec-svelte-boundary-client, "The reset function of a boundary, when called, performs").

  The pages, templates, instances, boundary tasks and forks are those of Pkg16SpecialElements12.lean. This file adds who can call a
  reset function, and when:

  * `Prog` is the body of a function of the program: any interaction with the state, any calls of reset functions, whose exceptions it
    can catch, `unmount`, and `throw`. `onerror` and the teardown functions of effects have such a body.
  * `Pg` is a page with the reset functions that are **in their onerror call** (`busy`), the boundaries that are **being
    destroyed** (`dying`), and a record of the calls of reset functions (`calls`). `Pg.reset` is the call of a reset function.
  * A step that destroys effects leaves their teardown functions pending; `Stp.tear` runs the next one. The boundaries that the step
    destroyed are being destroyed until the last one has returned.
    This includes a boundary to which the destruction has not come yet, when the teardown function of an effect before it runs:
    whether that one "is being destroyed" is not clear in the specification, and the reference creates its content for the time
    until the destruction, which has not come to it, does.
  * What a boundary shows (`F.bnd`, `k`) can have two parts: the failed snippet, which a call of a reset function removes, and what was
    there before the snippet was rendered, which stays (`Pg.split`). The second part is empty unless the program used a second reset function of
    the same boundary: while a boundary task was in progress, or when the content was there already (then nothing is removed, and the content is there twice).
    `Pg.keep` records, for each failed snippet, how many items the boundary had before it.
  * `hydrate` starts a page from the output of the server, in which some boundaries show their failed snippet.
-/
import SvelteAsync.Pkg16SpecialElements12Place

namespace SvelteAsync.Pkg16SpecialElements13

open Pkg16SpecialElements12 hiding Task mount Reach

/-- A boundary task. -/
abbrev Task := Pkg16SpecialElements12.Task

section
variable {α σ V X : Type}

/-! ## Functions of the program -/

/-- The body of a function of the program, by what it does first: it returns; it reads the state; it writes it; it calls reset function
    `r`, and goes on with the exception that the call threw, if it did; it unmounts the component; it throws. The
    argument of type `α` is needed for the last two: with `Empty` there are no such steps. -/
inductive Prog (α σ X : Type) where
  | ret
  | get (k : σ → Prog α σ X)
  | set (env : σ) (k : Prog α σ X)
  | reset (r : Nat) (k : Option X → Prog α σ X)
  | unmount (a : α) (k : Prog α σ X)
  | throw (a : α) (y : X)

/-- The program: next to `transformError` and the TypeError of a call of a value that is no function (`Cfg`), the bodies of the functions
    that `onerror` can be, by name, for an exception and a reset function (`HV.fn name _`: the second argument is not used here); the
    teardown functions, by the value of the run; and the exception `svelte_boundary_reset_onerror`. -/
structure Prg (σ V X : Type) extends Cfg σ X where
  body : String → X → Nat → Prog Unit σ X
  tear : V → Prog Empty σ X
  re : X

/-! ## Parts of an instance -/

/-- The number of items of an instance; what is inside an element, a block or a boundary is not counted. -/
def _root_.SvelteAsync.Pkg16SpecialElements12.F.len : F σ V X → Nat
  | .nil => 0
  | .lit _ _ n | .err _ _ n | .text _ _ _ _ n | .eff _ _ _ n | .elem _ _ _ n | .ife _ _ _ _ _ n | .bnd _ _ _ _ _ _ _ n => n.len + 1

/-- The first `n` items of an instance, and the others. -/
def _root_.SvelteAsync.Pkg16SpecialElements12.F.cut : F σ V X → Nat → F σ V X × F σ V X
  | i, 0 => (.nil, i)
  | .nil, _ + 1 => (.nil, .nil)
  | .lit i s nx, n + 1 => (.lit i s (nx.cut n).1, (nx.cut n).2)
  | .err i a nx, n + 1 => (.err i a (nx.cut n).1, (nx.cut n).2)
  | .text i f d v nx, n + 1 => (.text i f d v (nx.cut n).1, (nx.cut n).2)
  | .eff q f l nx, n + 1 => (.eff q f l (nx.cut n).1, (nx.cut n).2)
  | .elem i t k nx, n + 1 => (.elem i t k (nx.cut n).1, (nx.cut n).2)
  | .ife c t ev on k nx, n + 1 => (.ife c t ev on k (nx.cut n).1, (nx.cut n).2)
  | .bnd b p sn t ev m k nx, n + 1 => (.bnd b p sn t ev m k (nx.cut n).1, (nx.cut n).2)

/-! ## Pages -/

/-- What a call of a reset function does: nothing, because its boundary has been destroyed or is being destroyed; only the
    warning `svelte_boundary_reset_noop`; it throws `svelte_boundary_reset_onerror`; or it creates the content anew, and throws the
    exception that no boundary takes, if there is one. -/
inductive Out (X : Type) where
  | ignored
  | warned
  | threw
  | created (y : Option X)

/-- A call of reset function `r`; `pos` is the number of events in the log of the page when it returned, or, if a teardown function
    made it (`td`), the position of this function in the log. -/
structure Call (X : Type) where
  r : Nat
  pos : Nat
  td : Bool
  out : Out X

/-- Whether a boundary exists (sec-svelte-boundary-client, step 1 of the reset function). -/
inductive Life where
  | alive
  | dying
  | dead
  deriving DecidableEq, Repr

/-- A page of Pkg16SpecialElements12.lean with: the reset functions in their onerror call; the boundaries that are being destroyed;
    the number of events of the log whose teardown functions have been called; the position of the teardown function that runs, if one
    does; the boundaries that were hydrated with their failed snippet and whose `onerror` has not been called; the calls of
    reset functions; and, for the reset function that a failed snippet has got, the number of items that its boundary showed before the snippet was rendered. -/
structure Pg (σ V X : Type) where
  pg : Page σ V X
  busy : List Nat
  dying : List Nat
  seen : Nat
  here : Option Nat
  hyds : List (Nat × Args X)
  calls : List (Call X)
  keep : List (Nat × Nat)

/-- See `Life`. -/
def Pg.life (P : Pg σ V X) (b : Nat) : Life :=
  if b ∈ P.dying then .dying else if b ∈ P.pg.root.bids then .alive else .dead

/-- After an operation of the page, the boundaries that it destroyed are being destroyed. -/
def Pg.put (P : Pg σ V X) (q : Page σ V X) : Pg σ V X :=
  { P with pg := q, dying := P.dying ++ P.pg.root.bids.filter fun b => decide (b ∉ q.root.bids) }

/-- Record a call of a reset function. -/
def Pg.note (P : Pg σ V X) (r : Nat) (o : Out X) : Pg σ V X :=
  { P with calls := P.calls ++ [⟨r, P.here.getD P.pg.st.log.length, P.here.isSome, o⟩] }

/-- The two parts of what a boundary shows: what a call of its reset function leaves, and the failed snippet, which it removes
    (sec-svelte-boundary-client, step 5 of the reset function). `m` and `k` are those of the boundary. -/
def Pg.split (P : Pg σ V X) (m : Mode X) (k : F σ V X) : F σ V X × F σ V X :=
  match m with
  | .content => (k, .nil)
  | .hold => (.nil, k)
  | .failed a => k.cut ((P.keep.lookup a.2).getD 0)

/-- Steps 5 and 6 of a reset function of boundary `b`: the failed snippet is removed, and the content is created anew, after what is there. An exception of the
    creation is handled as one of the first creation (sec-createboundary): the boundary destroys all that it shows and takes the exception, or the exception leaves the call. -/
def Pg.renew (P : Pg σ V X) (b : Nat) : Page σ V X :=
  match look b P.pg.root [] with
  | none => P.pg
  | some d =>
    let q := P.split d.m d.k
    match Pkg16SpecialElements12.mk P.pg.env d.t (b :: d.S) d.ev (P.pg.st.kill q.2) with
    | (s, k, none) => { P.pg with root := Pkg16SpecialElements12.put b .content (q.1.app k) P.pg.root, st := s }
    | (s, k, some y) =>
      if d.p.able P.pg.env then { P.pg with root := Pkg16SpecialElements12.put b .hold .nil P.pg.root, st := ((s.kill k).kill q.1).take b y (d.p.failed P.pg.env) }
      else { P.pg with root := Pkg16SpecialElements12.put b (match q.1 with | .nil => .hold | _ => .content) q.1 P.pg.root, st := (s.kill k).emit (.escaped y) }

/-- The value of an event that is an exception that left an operation. -/
def esc : Ev V X → Option X
  | .escaped y => some y
  | _ => none

/-- Mark a reset function as called. -/
def Pg.use (P : Pg σ V X) (r : Nat) : Pg σ V X := { P with pg := { P.pg with used := r :: P.pg.used } }

variable [DecidableEq V]

/-- **A call of reset function `r`** (sec-svelte-boundary-client), and what it throws: 1. nothing if the boundary has been destroyed or is
    being destroyed; 2. the warning if it has been called before; 3. it is marked as called; 4. it throws if it is in its onerror
    call; 5. and 6. the boundary destroys its failed snippet and creates its content (`Pg.renew`). -/
def Pg.reset (cfg : Prg σ V X) (P : Pg σ V X) (r : Nat) : Pg σ V X × Option X :=
  match P.pg.resets.lookup r with
  | none => (P, none)
  | some b =>
    match P.life b with
    | .dead | .dying => (P.note r .ignored, none)
    | .alive =>
      if r ∈ P.pg.used then (P.note r .warned, none)
      else if r ∈ P.busy then ((P.use r).note r .threw, some cfg.re)
      else
        let q := (P.use r).put ((P.use r).renew b)
        let y := (q.pg.st.log.drop P.pg.st.log.length).findSome? esc
        (q.note r (.created y), y)

/-- Run a function of the program: the page after it, and what it threw. -/
def exec (cfg : Prg σ V X) : Prog α σ X → Pg σ V X → Pg σ V X × Option X
  | .ret, P => (P, none)
  | .throw _ y, P => (P, some y)
  | .get k, P => exec cfg (k P.pg.env) P
  | .set env k, P => exec cfg k { P with pg := { P.pg with env := env } }
  | .unmount _ k, P => exec cfg k (P.put P.pg.unmount)
  | .reset r k, P => exec cfg (k (P.reset cfg r).2) (P.reset cfg r).1

/-! ## BoundaryFail -/

/-- The call of `onerror` with the body `c` for the reset function `r`: `r` is in its onerror call during it, and no longer once the call has
    completed, normally or abruptly (sec-boundaryfail step 4a). -/
def Pg.during (cfg : Prg σ V X) (P : Pg σ V X) (r : Nat) (c : Prog Unit σ X) : Pg σ V X × Option X :=
  let q := exec cfg c { P with busy := r :: P.busy }
  ({ q.1 with busy := P.busy }, q.2)

/-- sec-boundaryfail step 4, for task `t` with the value `v` and the reset function `r`. The second component is whether the call, if there is one,
    returned normally. -/
def Pg.notify (cfg : Prg σ V X) (P : Pg σ V X) (t : Task X) (v : X) (r : Nat) : Pg σ V X × Bool :=
  match P.pg.root.props t.b with
  | none => (P, false)
  | some pr =>
    match pr.onerror P.pg.env with
    | .nullish => (P, true)
    | .falsy | .junk => (P.put (P.pg.raise t cfg.te), false)
    | .fn h _ =>
      let q := ({ P with pg := P.pg.emit (.onerror t.n t.b h v r P.pg.root.dom) } : Pg σ V X).during cfg r (cfg.body h v r)
      match q.2 with
      | some y => (q.1.put (q.1.pg.raise t y), false)
      | none => (q.1, true)

/-- BoundaryFail steps 5 to 7: the failed snippet is rendered after what the boundary shows, and gets the arguments `a`. -/
def Pg.display (cfg : Prg σ V X) (P : Pg σ V X) (t : Task X) (a : Args X) : Pg σ V X :=
  { P.put (P.pg.show cfg.toCfg t a) with keep := P.keep ++ [(a.2, ((look t.b P.pg.root []).map (·.k.len)).getD 0)] }

/-- BoundaryFail (sec-boundaryfail) for task `t` with the transformed exception `v`. -/
def Pg.fail (cfg : Prg σ V X) (P : Pg σ V X) (t : Task X) (v : X) : Pg σ V X :=
  match P.pg.root.props t.b with
  | none => P.put (P.pg.emit (.drop t.n))
  | some _ =>
    let r := P.pg.st.n
    let q := ({ P with pg := P.pg.newReset t.b } : Pg σ V X).notify cfg t v r
    if q.2 then q.1.display cfg t (v, r) else q.1

/-- The steps of a boundary task up to BoundaryFail (sec-boundaryhandleerrornow steps 3a to 3d). -/
def Pg.start (cfg : Prg σ V X) (P : Pg σ V X) (t : Task X) : Pg σ V X :=
  match P.pg.root.props t.b with
  | none => P.put (P.pg.emit (.drop t.n))
  | some _ =>
    let q := cfg.tf t.x P.pg.env
    let P : Pg σ V X := { P with pg := { P.pg.emit (.trans t.n t.x) with env := q.1 } }
    match q.2 with
    | .val v => P.fail cfg t v
    | .throw y => P.put (P.pg.raise t y)
    | .wait => { P with pg := { P.pg with waiting := P.pg.waiting ++ [t] } }

/-- The first boundary task of the queue runs, if there is one. -/
def Pg.task (cfg : Prg σ V X) (P : Pg σ V X) : Pg σ V X :=
  match P.pg.st.queue with
  | [] => P
  | t :: q => Pg.start cfg { P with pg := { P.pg with st := { P.pg.st with queue := q } } } t

/-- The thenable of task `n` settles. -/
def Pg.settle (cfg : Prg σ V X) (P : Pg σ V X) (n : Nat) (r : Except X X) : Pg σ V X :=
  match P.pg.waiting.find? (·.n == n) with
  | none => P
  | some t =>
    let P : Pg σ V X := { P with pg := { P.pg.emit (.settled t.n r) with waiting := P.pg.waiting.filter (·.n != n) } }
    match r with
    | .ok v => P.fail cfg t v
    | .error y => P.put (P.pg.raise t y)

/-- The microtask of a boundary that was hydrated with its failed snippet (svelte-boundary.hydrate.failed-onerror): `onerror` is called with
    the value and the reset function of the snippet. -/
def Pg.hyd (cfg : Prg σ V X) (P : Pg σ V X) : Pg σ V X :=
  match P.hyds with
  | [] => P
  | (b, v, r) :: l => (Pg.notify cfg { P with hyds := l } ⟨r, b, v, .falsy⟩ v r).1

/-! ## Teardown functions -/

omit [DecidableEq V] in
/-- The value of the run whose teardown function an event calls. -/
def tdOf : Ev V X → Option V
  | .td _ v => some v
  | _ => none

/-- The position after the first teardown event of a log, and its value. -/
def nextTd : List (Ev V X) → Option (Nat × V)
  | [] => none
  | e :: l =>
    match tdOf e with
    | some v => some (1, v)
    | none => (nextTd l).map fun q => (q.1 + 1, q.2)

/-- The next teardown function that has not run. -/
def Pg.pending (P : Pg σ V X) : Option (Nat × V) := (nextTd (P.pg.st.log.drop P.seen)).map fun q => (P.seen + q.1, q.2)

/-- When no teardown function is pending, the destruction is over. -/
def Pg.settled (P : Pg σ V X) : Pg σ V X :=
  match P.pending with
  | some _ => P
  | none => { P with dying := [], seen := P.pg.st.log.length }

/-- The next teardown function runs. -/
def Pg.tear (cfg : Prg σ V X) (P : Pg σ V X) : Pg σ V X :=
  match P.pending with
  | none => P
  | some (n, v) => { (exec cfg (cfg.tear v) { P with seen := n, here := some n }).1 with here := P.here }

/-! ## Runs -/

/-- The steps of a page that are not calls of functions of the program that can call reset functions. -/
def plain : Step σ X → Bool
  | .task | .settle _ _ | .reset _ => false
  | _ => true

/-- One step. `base s`: a write, a traversal, a step of a fork, or `unmount`; `task`: the next boundary task; `settle`: a thenable
    of `transformError` settles; `call r`: code outside the rendering process, such as an event handler, calls reset
    function `r`; `tear`: the next teardown function runs; `hyd`: the next microtask of a hydrated failed boundary. -/
inductive Stp (σ X : Type) where
  | base (s : Step σ X)
  | task
  | settle (n : Nat) (r : Except X X)
  | call (r : Nat)
  | tear
  | hyd

/-- One step, before the end of the destruction is noted. -/
def Pg.act (cfg : Prg σ V X) (P : Pg σ V X) : Stp σ X → Pg σ V X
  | .base s => if plain s then P.put (P.pg.step cfg.toCfg s) else P
  | .task => P.task cfg
  | .settle n r => P.settle cfg n r
  | .call r => (P.reset cfg r).1
  | .tear => P.tear cfg
  | .hyd => P.hyd cfg

/-- One step. -/
def Pg.step (cfg : Prg σ V X) (P : Pg σ V X) (s : Stp σ X) : Pg σ V X := (P.act cfg s).settled

/-- Steps in order. -/
def Pg.run (cfg : Prg σ V X) (P : Pg σ V X) (l : List (Stp σ X)) : Pg σ V X := l.foldl (Pg.step cfg) P

omit [DecidableEq V] in
/-- `mount`, without the flush after it. -/
def mount (env : σ) (t : T σ V X) : Pg σ V X :=
  ⟨Pkg16SpecialElements12.mount env t, [], [], 0, none, [], [], []⟩

/-! ## Hydration -/

omit [DecidableEq V] in
/-- Hydrate a template: as `mk`, but the boundary with number `b` for which the server rendered the failed snippet with the value `v` (`srv b = some v`)
    takes the nodes of its snippet, which get the arguments `v` and a new reset function; its content is not
    evaluated (svelte-boundary.hydrate.failed). The nodes of an instance in this function are those of the server output. -/
def hy (srv : Nat → Option X) (env : σ) : T σ V X → List Nat → Option (Args X) → St V X → Res σ V X
  | .nil, _, _, s => (s, .nil, none)
  | .lit t nx, S, ev, s =>
    let r := hy srv env nx S ev s.next
    (r.1, .lit s.n t r.2.1, r.2.2)
  | .err nx, S, ev, s =>
    match ev with
    | none => hy srv env nx S none s
    | some a =>
      let r := hy srv env nx S (some a) s.next
      (r.1, .err s.n a r.2.1, r.2.2)
  | .text f nx, S, ev, s =>
    match f.run (f.dep env) with
    | .error y => (s, .nil, some y)
    | .ok v =>
      let r := hy srv env nx S ev s.next
      (r.1, .text s.n f (f.dep env) v r.2.1, r.2.2)
  | .eff pre f nx, S, ev, s =>
    match pre with
    | false =>
      let r := hy srv env nx S ev s
      (r.1, .eff false f none r.2.1, r.2.2)
    | true =>
      match f.run (f.dep env) with
      | .error y => (s, .nil, some y)
      | .ok v =>
        let r := hy srv env nx S ev (s.run v S)
        (r.1, .eff true f (some (f.dep env, s.n, v)) r.2.1, r.2.2)
  | .elem t k nx, S, ev, s =>
    match hy srv env k S ev s.next with
    | (s', k', some y) => (s', .elem s.n t k' .nil, some y)
    | (s', k', none) =>
      let r := hy srv env nx S ev s'
      (r.1, .elem s.n t k' r.2.1, r.2.2)
  | .ife c k nx, S, ev, s =>
    match c env with
    | .error y => (s, .nil, some y)
    | .ok false =>
      let r := hy srv env nx S ev s
      (r.1, .ife c k ev false .nil r.2.1, r.2.2)
    | .ok true =>
      match hy srv env k S ev s with
      | (s', k', some y) => (s'.kill k', .nil, some y)
      | (s', k', none) =>
        let r := hy srv env nx S ev s'
        (r.1, .ife c k ev true k' r.2.1, r.2.2)
  | .bnd p sn k nx, S, ev, s =>
    match srv s.n with
    | some v =>
      let q : Res σ V X :=
        match p.failed env with
        | .snip j => hy srv env (sn j) (s.n :: S) (some (v, s.n + 1)) s.next.next
        | _ => (s.next.next, .nil, none)
      match q with
      | (s', k', some y) => (s'.kill k', .nil, some y)
      | (s', k', none) =>
        let r := hy srv env nx S ev s'
        (r.1, .bnd s.n p sn k ev (.failed (v, s.n + 1)) k' r.2.1, r.2.2)
    | none =>
      match hy srv env k (s.n :: S) ev s.next with
      | (s', k', none) =>
        let r := hy srv env nx S ev s'
        (r.1, .bnd s.n p sn k ev .content k' r.2.1, r.2.2)
      | (s', k', some y) =>
        if p.able env then
          let r := hy srv env nx S ev ((s'.kill k').take s.n y (p.failed env))
          (r.1, .bnd s.n p sn k ev .hold .nil r.2.1, r.2.2)
        else (s'.kill k', .nil, some y)

omit [DecidableEq V] in
/-- The boundaries of an instance that show a failed snippet, with its arguments. -/
def fails : F σ V X → List (Nat × Args X)
  | .nil => []
  | .lit _ _ n | .err _ _ n | .text _ _ _ _ n | .eff _ _ _ n => fails n
  | .elem _ _ k n | .ife _ _ _ _ k n => fails k ++ fails n
  | .bnd b _ _ _ _ m k n => (match m with | .failed a => [(b, a)] | _ => []) ++ (fails k ++ fails n)

omit [DecidableEq V] in
/-- `hydrate`, without the flush after it: each hydrated failed boundary has its reset function, and a microtask that calls `onerror`. -/
def hydrate (srv : Nat → Option X) (env : σ) (t : T σ V X) : Pg σ V X :=
  match hy srv env t [] none ⟨0, [], []⟩ with
  | (s, k, none) => ⟨⟨k, env, s, [], (fails k).map fun q => (q.2.2, q.1), [], []⟩, [], [], 0, none, fails k, [], (fails k).map fun q => (q.2.2, 0)⟩
  | (s, k, some y) => ⟨⟨.nil, env, (s.kill k).emit (.escaped y), [], [], [], []⟩, [], [], 0, none, [], [], []⟩

/-- The pages of a program. -/
def Reach (cfg : Prg σ V X) (P : Pg σ V X) : Prop :=
  ∃ env t l, P = (mount env t).run cfg l ∨ ∃ srv, P = (hydrate srv env t).run cfg l

/-! ## Flush -/

/-- Run the pending teardown functions. The first argument bounds their number. -/
def Pg.drain (cfg : Prg σ V X) : Nat → Pg σ V X → Pg σ V X
  | 0, P => P
  | n + 1, P => if P.pending.isSome then Pg.drain cfg n (P.step cfg .tear) else P

/-- Whether an exception left the operation from `P` to `Q`. -/
def Pg.threw (P Q : Pg σ V X) : Bool := P.pg.threw Q.pg

/-- The next step of a flush: the microtask of a hydrated failed boundary or the boundary task that was queued first; else a traversal. -/
def Pg.next (P : Pg σ V X) : Stp σ X :=
  match P.hyds, P.pg.st.queue with
  | [], [] => .base .pass
  | [], _ => .task
  | _, [] => .hyd
  | (_, _, r) :: _, t :: _ => if r < t.n then .hyd else .task

/-- Flush (sec-flush), as `Page.flush` of Pkg16SpecialElements12.lean, with the teardown functions after each step. -/
def Pg.flush (cfg : Prg σ V X) (sync : Bool) : Nat → Pg σ V X → Pg σ V X × Bool
  | 0, P => (P, false)
  | n + 1, P =>
    let Q := (P.step cfg P.next).drain cfg 1000
    if sync && P.threw Q then (Q, false)
    else if P.pg.st.queue.isEmpty && P.hyds.isEmpty && Q.pg.st.queue.isEmpty then (Q, true)
    else Q.flush cfg sync n

end

end SvelteAsync.Pkg16SpecialElements13
