/-
  Annex D.6 (SvelteRender), package 16-special-elements-05: the bindings of `svelte:window` and
  `svelte:document` on the reactivity machine of Annex D.1 (sec-createwindowbinding,
  sec-createdocumentbinding, sec-instantiatewindowelement, sec-svelte-window-hydration).

  A program (`App`) is any graph of the machine (`App.G`: the `$state` variables, deriveds, effects,
  blocks and teardowns of the user code) in which some effects have a role: the effect of the
  component instance that contains the element (`Role.elem`), the two effects of a scroll binding
  (`Role.scr`, step 7 of sec-createwindowbinding, and `Role.usr`, step 6), and the effect of a text
  node that shows a bound value (`Role.txt`). `App.graph` puts the functions of the specification
  in these places, so they run when the machine runs effects (sec-runeffect), in the order of a
  flush (sec-flush), interleaved with the effects of the program.

  What is not reactive is held by sources that nothing reads with tracking (`Cell`): the properties
  of `window`, `navigator` and `document`, the listeners of each binding, the local variables of a
  scroll binding (its `first` flag, the flag that the window is scrolling and the deadline of its
  timer), the time, the text nodes and the history of what happened to the window (`Act`:
  instrumentation, except that a scroll of the binding is a call of `scrollTo`). So a function of
  the program could write each of them; that the bindings of the specification write no property
  but by `scrollTo` is a theorem, not a restriction of the model.

  The program assigns the variables at even numbers; the cells are the odd ones (`ix`).

  See spec/93-annex-d-formal/06-render.md.
-/
import SvelteReactivity
import SvelteReactivity.Pkg05DerivedEffects06Depth
import SvelteRender.BindEventsExtBindings

namespace SvelteRender.Pkg16SpecialElements05

open SvelteReactivity
open SvelteRender.BindEventsExt (HEv roEvents)

/-! ## Values -/

/-- A JavaScript value that a property of `window` or `document`, or a bound variable, can have. A
    node is an identity. -/
inductive Val where
  | undef
  | null
  | bool (b : Bool)
  | num (n : Int)
  | str (s : String)
  | node (n : Nat)
  deriving DecidableEq, Repr

/-- `v == null` (svelte-window.bind.scroll-write: undefined or null). -/
def Val.nullish : Val → Bool
  | .undef => true
  | .null => true
  | _ => false

/-- The text that a template expression shows for a value (undefined and null: nothing). -/
def Val.text : Val → String
  | .undef => ""
  | .null => ""
  | .bool b => toString b
  | .num n => toString n
  | .str s => s
  | .node n => s!"node {n}"

/-- What happened to the window, with the time: a `scroll` event was dispatched on it; the host (the user) moved
    it to a position; the effect of step 6 of sec-createwindowbinding of the binding `k` read the
    position; the binding `k` called `scrollTo(x, y)` (step 7). -/
inductive Act where
  | ev (t : Nat)
  | moved (x y : Val)
  | read (k t : Nat) (v : Val)
  | call (k t : Nat) (x y : Val)
  deriving DecidableEq, Repr

/-- The values of the sources of the machine: a JavaScript value, a time, or a history. -/
inductive W where
  | val (v : Val)
  | time (t : Nat)
  | hist (l : List Act)
  deriving DecidableEq, Repr

instance : Inhabited W := ⟨.val .undef⟩

/-- The JavaScript value of a source. -/
def W.v : W → Val
  | .val v => v
  | _ => .undef

/-- The time that a source holds. -/
def W.t : W → Nat
  | .time t => t
  | _ => 0

/-- The history that a source holds. -/
def W.h : W → List Act
  | .hist l => l
  | _ => []

/-- A Boolean as the value of a source. -/
abbrev flag (b : Bool) : W := .val (.bool b)

/-! ## Properties and cells -/

/-- The properties that the bindings of `svelte:window` and `svelte:document` read (the tables of
    sec-createwindowbinding and sec-createdocumentbinding). -/
inductive HProp where
  | innerWidth | innerHeight | outerWidth | outerHeight | devicePixelRatio | online
  | activeElement | fullscreenElement | pointerLockElement | visibilityState
  | scrollX | scrollY
  deriving DecidableEq, Repr, Inhabited

/-- The object that an event is dispatched on. -/
inductive Target where
  | window
  | document
  deriving DecidableEq, Repr

/-- The object that the binding listens on (step 4.b and 5 of sec-createwindowbinding,
    sec-createdocumentbinding). -/
def HProp.target : HProp → Target
  | .activeElement | .fullscreenElement | .pointerLockElement | .visibilityState => .document
  | _ => .window

/-- The name of the binding. -/
def HProp.name : HProp → String
  | .innerWidth => "innerWidth"
  | .innerHeight => "innerHeight"
  | .outerWidth => "outerWidth"
  | .outerHeight => "outerHeight"
  | .devicePixelRatio => "devicePixelRatio"
  | .online => "online"
  | .activeElement => "activeElement"
  | .fullscreenElement => "fullscreenElement"
  | .pointerLockElement => "pointerLockElement"
  | .visibilityState => "visibilityState"
  | .scrollX => "scrollX"
  | .scrollY => "scrollY"

/-- Whether the binding is one of the two scroll bindings (step 4 of sec-createwindowbinding). -/
def HProp.isScroll : HProp → Bool
  | .scrollX | .scrollY => true
  | _ => false

/-- Whether the binding of the property reads it after the event `e` dispatched on `t`: the table
    `roEvents` of `BindEventsExtBindings.lean` for the read-only bindings
    (svelte-window.bind.outer-width, svelte-document.bind.active-element), `scroll` for the scroll
    bindings (step 5 of sec-createwindowbinding). -/
def HProp.listens (p : HProp) (t : Target) (e : HEv) : Bool :=
  decide (t = p.target) && if p.isScroll then e.type == "scroll" else roEvents p.name e

/-- The number of a property. -/
def HProp.n : HProp → Nat
  | .innerWidth => 0 | .innerHeight => 1 | .outerWidth => 2 | .outerHeight => 3
  | .devicePixelRatio => 4 | .online => 5 | .activeElement => 6 | .fullscreenElement => 7
  | .pointerLockElement => 8 | .visibilityState => 9 | .scrollX => 10 | .scrollY => 11

/-- What is held in a source that nothing reads with tracking: a property of the host; the history
    and the time; for the binding `k`, whether its listeners are on its target (`lis`), whether
    the effect of step 7 of sec-createwindowbinding has not run yet (`first`), whether the binding considers the window to be
    scrolling (`scr`) and when its timer ends that (`tim`); and the text node `j` (`txt`). -/
inductive Cell where
  | prop (p : HProp)
  | hist
  | now
  | lis (k : Nat)
  | first (k : Nat)
  | scr (k : Nat)
  | tim (k : Nat)
  | txt (j : Nat)
  deriving DecidableEq, Repr

/-- The number of a cell. -/
def Cell.code : Cell → Nat
  | .prop p => p.n
  | .hist => 12
  | .now => 13
  | .lis k => 14 + 5 * k
  | .first k => 15 + 5 * k
  | .scr k => 16 + 5 * k
  | .tim k => 17 + 5 * k
  | .txt j => 18 + 5 * j

/-- The source of a cell: an odd number. -/
def ix (c : Cell) : Nat := 2 * c.code + 1

/-- The source of the variable `i` of the program: an even number. -/
def var (i : Nat) : Nat := 2 * i

/-! ## The functions of the effects -/

/-- A binding of a `svelte:window` or `svelte:document` element: its property, the variable it is
    bound to, the effect of the component instance that contains the element, and, for a scroll
    binding, the effects of steps 7 (`r`) and 6 (`u`) of sec-createwindowbinding. -/
structure Bnd where
  p : HProp
  x : Nat
  inst : Nat
  r : Nat := 0
  u : Nat := 0
  deriving Repr, Inhabited

/-- The role of an effect of the graph: an effect of the program (`prog`), the effect of a
    component instance with such elements (`elem`), the render effect (`scr`) and the user effect
    (`usr`) of the scroll binding `k`, and the effect of the text node `j` that shows the variable
    `i` (`txt`). -/
inductive Role where
  | prog
  | elem
  | scr (k : Nat)
  | usr (k : Nat)
  | txt (j i : Nat)
  deriving DecidableEq, Repr

/-- A program with `nB` bindings: `G` gives the effects with the role `prog`, the tree, the deriveds
    and the equality functions. `busy` is the time during which the implementation considers the
    window to be scrolling (the reference: 100 ms; svelte-window.bind.scroll-write allows at most 500), and
    `land pos target` the position in which the host leaves the window at `pos` when `scrollTo` is
    called with `target` (CSSOM View clamps it to the scrollable range; a smooth scroll has not
    moved it yet). -/
structure App where
  G : Graph W
  nB : Nat
  b : Nat → Bnd
  role : Nat → Role
  busy : Nat
  land : Val × Val → Val × Val → Val × Val

/-- A read of a cell: it is not reactive. -/
abbrev rd (c : Cell) (k : W → Eff W) : Eff W := .readU (.src (ix c)) k

/-- A write of a cell. -/
abbrev wr (c : Cell) (v : W) (next : Eff W) : Eff W := .write (ix c) v next

/-- The arguments of `scrollTo` for the new value `v` of a scroll binding when the window is at
    `(x, y)` (step 7 of sec-createwindowbinding, svelte-window.bind.scroll-write). -/
def scrollArgs (p : HProp) (v x y : Val) : Val × Val := if p = .scrollX then (v, y) else (x, v)

section
variable (A : App)

/-- The bindings of the elements of the component instance `e`. -/
def App.own (e : Nat) : List Nat := (List.range A.nB).filter (fun k => decide ((A.b k).inst = e))

/-- CreateWindowBinding and CreateDocumentBinding for each binding, in order
    (sec-createwindowbinding steps 2 to 5, sec-createdocumentbinding): a read-only binding assigns
    the property to its variable now and adds its listeners; a scroll binding only adds its
    listener. -/
def setupAll : List Nat → Eff W
  | [] => .done
  | k :: ks =>
    if (A.b k).p.isScroll then
      wr (.first k) (flag true) (wr (.scr k) (flag false) (wr (.lis k) (flag true) (setupAll ks)))
    else rd (.prop (A.b k).p) fun v =>
      .write (var (A.b k).x) v (wr (.lis k) (flag true) (setupAll ks))

/-- The teardown of the instance: every listener is removed (step 5 of
    sec-instantiatewindowelement). -/
def removeAll : List Nat → Eff W
  | [] => .done
  | k :: ks => wr (.lis k) (flag false) (removeAll ks)

/-- The render effect of a scroll binding (step 7 of sec-createwindowbinding): it reads the bound
    variable; on its first run it does nothing else; on a later run, if the value is neither
    undefined nor null and the binding does not consider the window to be scrolling, it calls
    `scrollTo` and considers the window to be scrolling until the timer ends. -/
def scrEff (k : Nat) : Eff W :=
  .read (.src (var (A.b k).x)) fun w =>
  rd (.first k) fun f =>
  if f = flag true then wr (.first k) (flag false) .done else
  rd (.scr k) fun s =>
  if s = flag true ∨ w.v.nullish = true then .done else
  rd (.prop .scrollX) fun x => rd (.prop .scrollY) fun y => rd .now fun t => rd .hist fun h =>
  wr (.scr k) (flag true) <| wr (.tim k) (.time (t.t + A.busy)) <|
  wr .hist (.hist (h.h ++ [.call k t.t (scrollArgs (A.b k).p w.v x.v y.v).1
    (scrollArgs (A.b k).p w.v x.v y.v).2])) <|
  wr (.prop .scrollX) (.val (A.land (x.v, y.v) (scrollArgs (A.b k).p w.v x.v y.v)).1) <|
  wr (.prop .scrollY) (.val (A.land (x.v, y.v) (scrollArgs (A.b k).p w.v x.v y.v)).2) .done

/-- The user effect of a scroll binding (step 6 of sec-createwindowbinding): `update()`, once. -/
def usrEff (k : Nat) : Eff W :=
  rd .now fun t => rd (.prop (A.b k).p) fun v => rd .hist fun h =>
  wr (.scr k) (flag true) <| wr (.tim k) (.time (t.t + A.busy)) <|
  wr .hist (.hist (h.h ++ [.read k t.t v.v])) <| .write (var (A.b k).x) v .done

/-- The effect of a text node that shows a variable (sec-instantiatefragment); in hydration, the
    text that the server rendered is replaced (sec-svelte-window-hydration). -/
def txtEff (j i : Nat) : Eff W :=
  .read (.src (var i)) fun w => wr (.txt j) (.val (.str w.v.text)) .done

/-- The graph of the machine: the graph of the program with the functions of the specification in
    the effects that have a role (sec-instantiatewindowelement). -/
def App.graph : Graph W :=
  { A.G with
    eff := fun e => match A.role e with
      | .prog => A.G.eff e
      | .elem => setupAll A (A.own e)
      | .scr k => scrEff A k
      | .usr k => usrEff A k
      | .txt j i => txtEff j i
    teardown := fun e acc => match A.role e with
      | .prog => A.G.teardown e acc
      | .elem => some (removeAll (A.own e))
      | _ => none
    kind := fun e => match A.role e with
      | .prog => A.G.kind e
      | .elem => .branch
      | .usr _ => .user
      | _ => .render }

/-! ## The steps -/

/-- The host, or a listener, sets a cell. -/
def put (c : Cell) (v : W) (st : St W) : St W := SvelteReactivity.set A.graph st (ix c) v

/-- The value of a cell. -/
def cel (st : St W) (c : Cell) : W := st.src.val (ix c)

/-- The value of a variable of the program. -/
def vr (st : St W) (i : Nat) : W := st.src.val (var i)

/-- The listener of the binding `k` (steps 3 and 5 of sec-createwindowbinding, step 2 of
    sec-createdocumentbinding): [[Set]] of the property, read now; a scroll binding also considers
    the window to be scrolling and restarts its timer. -/
def handler (k : Nat) (st : St W) : St W :=
  let st1 := if (A.b k).p.isScroll then
    put A (.tim k) (.time ((cel st .now).t + A.busy)) (put A (.scr k) (flag true) st) else st
  SvelteReactivity.set A.graph st1 (var (A.b k).x) (cel st1 (.prop (A.b k).p))

/-- An event dispatched on `window` or `document`: the listeners of the bindings that are there
    are called in order. -/
def fire (t : Target) (e : HEv) (st : St W) : St W :=
  (List.range A.nB).foldl (fun s k =>
      if cel s (.lis k) = flag true ∧ (A.b k).p.listens t e = true then handler A k s else s)
    (if t = .window ∧ e.type = "scroll" then
      put A .hist (.hist ((cel st .hist).h ++ [.ev (cel st .now).t])) st else st)

/-- Time passes until `t`, and the timers whose time has come end: the binding no longer considers
    the window to be scrolling. -/
def advance (t : Nat) (st : St W) : St W :=
  (List.range A.nB).foldl (fun s k =>
      if (cel s (.tim k)).t ≤ (cel s .now).t then put A (.scr k) (flag false) s else s)
    (put A .now (.time (max t (cel st .now).t)) st)

/-- The machine after a flush, whatever its outcome (sec-flush). -/
def flushed (n : Nat) (st : St W) : St W :=
  match flush A.graph n st with
  | .ok st' => st'
  | .depthExceeded st' => st'
  | .error st' => st'

/-- A step outside the flushes: the program assigns a variable; the host changes a property that is
    not a scroll position, or moves the window (it does not dispatch the event that reports it:
    `fire` does, if and when the host does); an event is dispatched; time passes; a flush; the
    destruction (`unmount`, the end of the outros), creation (`mount`), pausing and resumption of
    effects; and a Get. -/
inductive Step where
  | assign (i : Nat) (v : Val)
  | change (p : HProp) (v : Val)
  | move (x y : Val)
  | fire (t : Target) (e : HEv)
  | advance (t : Nat)
  | flush (n : Nat)
  | destroy (e : Nat)
  | create (e : Nat)
  | pause (e : Nat)
  | resume (e : Nat)
  | get (s : Sig)

/-- One step. -/
def step (st : St W) : Step → St W
  | .assign i v => SvelteReactivity.set A.graph st (var i) (.val v)
  | .change p v => if p.isScroll then st else put A (.prop p) (.val v) st
  | .move x y => put A .hist (.hist ((cel st .hist).h ++ [.moved x y]))
      (put A (.prop .scrollY) (.val y) (put A (.prop .scrollX) (.val x) st))
  | .fire t e => fire A t e st
  | .advance t => advance A t st
  | .flush n => flushed A n st
  | .destroy e => destroyTop A.graph e st
  | .create e => createTop A.graph e st
  | .pause e => pause A.graph e st
  | .resume e => resume A.graph e st
  | .get s => { st with ds := (SvelteReactivity.get A.graph st.src s st.ds).1 }

/-- A run of steps. -/
def run (l : List Step) (st : St W) : St W := l.foldl (step A) st

/-- The values with which a page starts: no listener, no window that is considered to be
    scrolling, an empty history. The variables, the properties, the time and the text nodes are
    arbitrary. -/
structure Start (vals : Nat → W) : Prop where
  hist : vals (ix .hist) = .hist []
  lis : ∀ k, vals (ix (.lis k)) = flag false
  scr : ∀ k, vals (ix (.scr k)) = flag false

/-- The reachable states. -/
inductive Reach : St W → Prop
  | init (vals : Nat → W) : Start vals → Reach (init A.graph vals)
  | step {st : St W} (s : Step) : Reach st → Reach (step A st s)

/-- The state before the effects of a page first run: `props` are the properties of the host,
    `time` the time, `vars` the values that the variables were created with, and `texts` the data
    of the text nodes. -/
def startVals (props : HProp → Val) (time : Nat) (vars : Nat → Val) (texts : Nat → String) (i : Nat) : W :=
  if i % 2 = 0 then .val (vars (i / 2))
  else if i / 2 < 12 then
    .val (props ((([.innerWidth, .innerHeight, .outerWidth, .outerHeight, .devicePixelRatio, .online,
      .activeElement, .fullscreenElement, .pointerLockElement, .visibilityState, .scrollX,
      .scrollY] : List HProp)[i / 2]?).getD .scrollY))
  else if i / 2 = 12 then .hist []
  else if i / 2 = 13 then .time time
  else if (i / 2 - 14) % 5 = 4 then .val (.str (texts ((i / 2 - 14) / 5)))
  else flag false

/-- `mount`: the text nodes are created empty (sec-term-mount). -/
def mountVals (props : HProp → Val) (time : Nat) (vars : Nat → Val) : Nat → W :=
  startVals props time vars (fun _ => "")

/-- `hydrate` (sec-svelte-window-hydration): the text nodes are those that the server rendered,
    each showing what its variable was on the server; the server rendered nothing for the element,
    so nothing of it is claimed, and the bindings are created as by `mount`. -/
def hydrateVals (props : HProp → Val) (time : Nat) (vars : Nat → Val) (texts : Nat → String) : Nat → W :=
  startVals props time vars texts

/-! ## Well-formed programs -/

/-- Every write of a function, on every path, satisfies `R` (the source and the value). -/
def Writes {V : Type} (R : Nat → V → Prop) : Eff V → Prop
  | .done => True
  | .read _ k => ∀ v, Writes R (k v)
  | .readU _ k => ∀ v, Writes R (k v)
  | .write i v next => R i v ∧ Writes R next
  | .throw => True

/-- The effects and teardowns of the program only write as `Q` allows. -/
structure App.Only (Q : Nat → W → Prop) : Prop where
  eff : ∀ e, A.role e = .prog → Writes Q (A.G.eff e)
  td : ∀ e acc p, A.role e = .prog → A.G.teardown e acc = some p → Writes Q p

/-- A write of a variable of the program. -/
def IsVar (i : Nat) (_ : W) : Prop := i % 2 = 0

/-- The well-formed programs. The effects and teardowns of the program are arbitrary functions that
    assign variables of the program (not properties of `window`, nor the internals of the
    bindings); the deriveds are acyclic, as Annex D.1 assumes; [[Equals]] of a source only relates
    identical values (StrictEquals on these values, or SafeEquals, which need not be reflexive).
    Each binding has a variable of its own, and its effects are the children of the effect of its
    instance; the effects of a scroll binding and of a text node have no children. -/
structure App.WF : Prop where
  acyclic : A.G.Acyclic
  std : A.G.Std
  eq : ∀ i v w, A.G.srcEquals i v w = true → v = w
  user : A.Only IsVar
  inst : ∀ k, k < A.nB → A.role (A.b k).inst = .elem ∧ (A.b k).inst < A.G.nEff
  inj : ∀ k k', k < A.nB → k' < A.nB → (A.b k).x = (A.b k').x → k = k'
  scr : ∀ e k, A.role e = .scr k → k < A.nB ∧ (A.b k).p.isScroll = true ∧ e = (A.b k).r
  usr : ∀ e k, A.role e = .usr k → k < A.nB ∧ (A.b k).p.isScroll = true ∧ e = (A.b k).u
  r : ∀ k, k < A.nB → (A.b k).p.isScroll = true → A.role (A.b k).r = .scr k ∧
    A.G.parent (A.b k).r = some (A.b k).inst ∧ (A.b k).inst < (A.b k).r ∧ (A.b k).r < A.G.nEff
  u : ∀ k, k < A.nB → (A.b k).p.isScroll = true → A.role (A.b k).u = .usr k ∧
    A.G.parent (A.b k).u = some (A.b k).inst ∧ (A.b k).inst < (A.b k).u ∧ (A.b k).u < A.G.nEff
  txt : ∀ e e' j i i', A.role e = .txt j i → A.role e' = .txt j i' → e = e'
  leaf : ∀ e p, A.G.parent e = some p → A.role p = .prog ∨ A.role p = .elem
  busy : 0 < A.busy

end

end SvelteRender.Pkg16SpecialElements05
