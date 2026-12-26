/-
  Annex D.10 (SvelteStdlib), work package 20-stdlib-reactivity-07: `MediaQuery` (sec-mediaquery) and the exports of
  `svelte/reactivity/window` (sec-svelte-reactivity-window) in programs with effects and deriveds.

  User code is a tree (`UCode`) that reads and writes state, reads deriveds, constructs `MediaQuery` objects, reads
  `current`, and, standing for the browser, changes a property of `window` or `matches` of a list and dispatches events. `UCode.code`
  gives the steps of the specification for each of them as code of the model of createSubscriber
  (Pkg20StdlibReactivity06.lean), which runs it: `current` calls *subscribe*, and the start function of the record adds the listeners
  to the browser (Pkg20StdlibReactivity07Host.lean). The command `media-query` runs `runP`.
  See spec/93-annex-d-formal/10-stdlib.md (sec-annex-d-stdlib-pkg-media).
-/
import SvelteStdlib.Pkg20StdlibReactivity06
import SvelteStdlib.Pkg20StdlibReactivity07Query

namespace SvelteStdlib
namespace Pkg20StdlibReactivity07

open Pkg20StdlibReactivity06

/-- The exports of `svelte/reactivity/window`, in the order of the table of sec-svelte-reactivity-window-exports. -/
inductive Export where
  | scrollX | scrollY | innerWidth | innerHeight | outerWidth | outerHeight | screenLeft | screenTop | online | devicePixelRatio
deriving DecidableEq, Repr

/-- The row of the table. It is also the number of the state record of the export (sec-createreactivevalue step 1). -/
def Export.row : Export → Nat
  | .scrollX => 0 | .scrollY => 1 | .innerWidth => 2 | .innerHeight => 3 | .outerWidth => 4 | .outerHeight => 5
  | .screenLeft => 6 | .screenTop => 7 | .online => 8 | .devicePixelRatio => 9

/-- The state record of the `MediaQuery` object whose [[List]] is the list `l` (sec-mediaquery-constructor step 6). -/
def mqRecord (l : Nat) : Nat := l + 10

/-- What the start function of a record registers: the listeners of sec-svelte-reactivity-window-events, the animation frame request of
    sec-svelte-reactivity-window-polled, or the `change` listener of sec-mediaquery-constructor step 6.a. -/
def wants (s : Nat) : List (Target × Callback) :=
  if 10 ≤ s then [(.list (s - 10), .update s)]
  else match s with
    | 0 | 1 => [(.window .scroll, .update s)]
    | 2 | 3 | 4 | 5 => [(.window .resize, .update s)]
    | 6 | 7 => [(.frame, .check s)]
    | 8 => [(.window .online, .update s), (.window .offline, .update s)]
    | _ => []

/-- The registrations, one after the other; the result is the function that removes them all. -/
def listenAll : List (Target × Callback) → List Nat → Code
  | [], ids => .ret (.off ids)
  | (t, cb) :: l, ids => .host (.listen t cb) fun h => listenAll l (ids ++ [h.next])

/-- The start function of a record: `screenLeft` and `screenTop` record the value first (sec-svelte-reactivity-window-polled step 2). -/
def startCode (s : Nat) : Code :=
  if s = 6 ∨ s = 7 then .host .look fun h => .host (.setLast s (h.props s)) fun _ => listenAll (wants s) []
  else listenAll (wants s) []

/-- ToString of a ratio. -/
def ratioText : Val → String
  | .num n => toString n
  | .str s => s
  | _ => ""

/-- The media query of sec-watchresolution step 1. -/
def resolutionQuery (v : Val) : List Nat := units ("(resolution: " ++ ratioText v ++ "dppx)")

/-- WatchResolution (sec-watchresolution). -/
def watchCode (k : Code) : Code :=
  .host .look fun h => .host (.watch (h.props 9)) fun _ => .host (.matchMedia (resolutionQuery (h.props 9))) fun h =>
    .host (.listen (.list h.lists.length) .resolution) fun _ => k

/-- A call of a callback that was found when an event was dispatched or a frame begins. An exception of a callback is reported, and the
    next callback is called. The request of the function check is made again for the next frame
    (sec-svelte-reactivity-window-polled step 3.a), so its registration stays. -/
def invoke (r : Reg) (k : Code) : Code :=
  match r.cb with
  | .update s => .call (.update s) fun _ => k
  | .check s => .host .look fun h =>
      if h.props s = h.last s then k else .host (.setLast s (h.props s)) fun _ => .call (.update s) fun _ => k
  | .resolution => .host .look fun h => .write 0 (h.props 9) fun
      | .error _ => k
      | .ok _ => .call (.off [r.id]) fun _ => watchCode k

/-- An event is dispatched: every callback that is registered for it is called, in the order of the registrations. A managed
    listener is called with ActiveReaction null (sec-addmanagedlistener step 1.b.i); for the writes of the callbacks that is
    the same as a call in `untrack`: they never throw `state_unsafe_mutation`, also when a derived dispatches the event. -/
def fireCode (t : Target) (k : Code) : Code :=
  .host (.fire t) fun h => .untrack ((h.regs.filter (·.target = t)).foldr invoke (.ret .undef)) fun _ => k

/-- What a read of `current` reads: an export, or the `MediaQuery` object `i` in the order of the calls of the constructor. -/
inductive Ref where
  | win (e : Export)
  | mq (i : Nat)
deriving DecidableEq, Repr

/-- The getter `current` of a reactive value (sec-createreactivevalue step 2; sec-mediaquery-current): subscribe, then read. -/
def getter (s : Nat) (read : Host Val → Val) (k : Res → Code) : Code :=
  .subscribe s fun
    | .error e => k (.error e)
    | .ok _ => .host .look fun h => k (.ok (read h))

/-- `matches` of a media query list. -/
def matchesOf (l : Nat) (h : Host Val) : Val := .bool ((h.lists[l]?.map (·.isMatch)).getD false)

/-- A read of `current`. The state variable 0 is [[Source]] of devicePixelRatio (sec-devicepixelratio-current). In the server variant a
    `MediaQuery` object has an own data property, and the read function of an export returns undefined. -/
def currentCode (v : Variant) (r : Ref) (k : Res → Code) : Code :=
  let read (e : Export) (h : Host Val) : Val := match v with | .client => h.props e.row | .server => .undef
  match r with
  | .win .devicePixelRatio => .state 0 fun _ => .host .look fun h => k (.ok (read .devicePixelRatio h))
  | .win e => getter e.row (read e) k
  | .mq i => .host .look fun h => match h.objs[i]? with
    | none => k (.error .typeError)
    | some (.own v) => k (.ok v)
    | some (.list l) => getter (mqRecord l) (matchesOf l) k

/-- The property `current` of the server variant (sec-mediaquery-current): the fallback, or false if it is undefined. -/
def ownCurrent (fallback : Val) : Val := if fallback = .undef then .bool false else fallback

/-- `new MediaQuery(query, fallback)` (sec-mediaquery-constructor); the result is the number of the object. -/
def constructCode (v : Variant) (query : List Nat) (fallback : Val) (k : Res → Code) : Code :=
  .host (.construct query fallback) fun _ => match v with
  | .client => .host (.matchMedia (normalize query)) fun h => .host (.object (.list h.lists.length)) fun h => k (.ok (.num h.objs.length))
  | .server => .host (.object (.own (ownCurrent fallback))) fun h => k (.ok (.num h.objs.length))

/-- User code, and the browser: a program of the requirements. `fallback` is undefined if the argument is left out. -/
inductive UCode where
  | ret (v : Val)
  | throw (n : Nat)
  | state (x : Nat) (k : Val → UCode)
  | write (x : Nat) (v : Val) (k : Res → UCode)
  | derived (d : Nat) (k : Res → UCode)
  | ext (x : Nat) (k : Val → UCode)
  | assign (x : Nat) (v : Val) (k : UCode)
  | untrack (b : UCode) (k : Res → UCode)
  | construct (query : List Nat) (fallback : Val) (k : Res → UCode)
  | current (r : Ref) (k : Res → UCode)
  | setProp (e : Export) (v : Val) (k : UCode)
  | setMatches (l : Nat) (b : Bool) (k : UCode)
  | fire (t : Target) (k : UCode)

/-- The steps of user code. -/
def UCode.code (v : Variant) : UCode → Code
  | .ret a => .ret a
  | .throw n => .throw (.thrown n)
  | .state x k => .state (x + 1) fun a => (k a).code v
  | .write x a k => .write (x + 1) a fun r => (k r).code v
  | .derived d k => .derived d fun r => (k r).code v
  | .ext x k => .ext x fun a => (k a).code v
  | .assign x a k => .assign x a (k.code v)
  | .untrack b k => .untrack (b.code v) fun r => (k r).code v
  | .construct q fb k => constructCode v q fb fun r => (k r).code v
  | .current r k => currentCode v r fun a => (k a).code v
  | .setProp e a k => .host (.setProp e.row a) fun _ => k.code v
  | .setMatches l b k => .host (.setMatches l b) fun _ => k.code v
  | .fire t k => fireCode t (k.code v)

/-- A program: the variant, the deriveds (with the runes flag), the depth of the call stack, the rounds of a flush, and the
    browser before the modules are evaluated: the properties of `window` and the media queries that match. -/
structure Prog where
  variant : Variant
  nd : Nat
  der : Nat → Bool × UCode
  depth : Nat
  limit : Nat
  props : Nat → Val
  matching : List (List Nat)

/-- The environment of the program for the model of createSubscriber. -/
def Prog.env (P : Prog) : Env where
  variant := P.variant
  start := fun s _ => startCode s
  nd := P.nd
  der := fun d => ((P.der d).1, (P.der d).2.code P.variant)
  depth := P.depth
  limit := P.limit

/-- The evaluation of the module `svelte/reactivity/window` (sec-svelte-reactivity-window-dpr): in a browser, [[Source]] gets the
    ratio, and the ratio is watched. -/
def bootCode (P : Prog) : Code :=
  .host (.begin P.props P.matching) fun _ => match P.variant with
  | .client => .write 0 (P.props 9) fun _ => watchCode (.ret .undef)
  | .server => .ret .undef

inductive UStmt where
  | act (b : UCode)
  | effect (b : UCode)
  | destroy (e : Nat)
  | flush

def UStmt.stmt (v : Variant) : UStmt → Stmt
  | .act b => .act (b.code v)
  | .effect b => .effect (b.code v)
  | .destroy e => .destroy e
  | .flush => .flush

/-- The statements of a program after the evaluation of the module. -/
def Prog.stmts (P : Prog) (p : List UStmt) : List Stmt := .act (bootCode P) :: p.map (UStmt.stmt P.variant)

/-- The state after a program. -/
def runP (P : Prog) (p : List UStmt) : St := run P.env (P.stmts p)

end Pkg20StdlibReactivity07
end SvelteStdlib
