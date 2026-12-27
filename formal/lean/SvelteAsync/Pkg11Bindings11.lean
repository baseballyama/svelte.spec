/-
  Annex D.9 (SvelteAsync), work package 11-bindings-11: the binding effect of `bind:value` on an input or a `select` over the batches of the extended machine
  (`FullMachine.lean`), and the rule for a focused element (bind.value.focused-deferred, bind.select.focused-deferred).

  The state of the component is the state `St` of the extended machine, and every step of it is made by the functions of that machine (`pre`, `revalAll`, `advance`); this file
  adds the element. A commit of a batch that changes the bound source runs the binding effect, in the state that this commit gives. The writes of a batch
  know the task in which they were made (`W.bid`); `X.tag` records for each task whether its last write to the bound source was made by the binding.

  * `Host`: how an element is read and written: a text input, a number input, a `select` (`textInput`, `numberInput`, `selectOne`);
  * `Act`, `actStep`: what happens in a task: the user changes the element and its event is dispatched, step 4 of BindValue, or other code assigns a source;
  * `effX`: a run of the binding effect; `stabX`: the settlement loop of the machine, with these runs;
  * `In`, `stepX`, `runX`: a page, over tasks, settlements of promises, ticks (step 2.d of BindValue) and changes of the focus.

  See spec/93-annex-d-formal/09-async.md, sec-annex-d-async-pkg-11-11.
-/
import SvelteAsync.Pkg08Async05Values

namespace SvelteAsync.Full.Pkg11Bindings11

open SvelteAsync (W Rid latest srcVal dedup)

/-- How the binding reads and writes an element. `read e`: the value that the listener of the element assigns (step 2.b of BindValue, the option value of the selected option of a
  `select`); `write v e`: the element after steps 5.c to 5.e of BindValue for the value `v` (step 5 of BindSelect); `resync`: whether the listener performs step 2.d. -/
structure Host (E V : Type) where
  read : E → V
  write : V → E → E
  resync : Bool

/-- Writing back what is read changes nothing (for the elements `ok`: the ones a user can produce). -/
def Host.Lawful {E V : Type} (H : Host E V) (ok : E → Prop) : Prop := ∀ e, ok e → H.write (H.read e) e = e

/-- A text input, whose state is its value property; `str v`: the value property after it was set to `v`. -/
def textInput {E V : Type} (val : E → V) (str : V → E) : Host E V := ⟨val, fun v _ => str v, true⟩

/-- A number-like input: the value property is not written when it gives the number already (step 5.c, bind.value.number-same). -/
def numberInput {E V : Type} [DecidableEq V] (num : E → V) (str : V → E) : Host E V :=
  ⟨num, fun v e => if num e = v then e else str v, true⟩

/-- A single `select` with the option values `opts`, whose state is the index of the selected option (`none`: no option): `dflt` is what the listener assigns when no option is
  selected. There is no step like 2.d of BindValue. -/
def selectOne {V : Type} [DecidableEq V] (opts : List V) (dflt : V) : Host (Option Nat) V :=
  ⟨fun e => (e.bind (opts[·]?)).getD dflt, fun v _ => opts.idxOf? v, false⟩

/-- A `select multiple` with the option values `opts`. Its state is the number of the last change by the user and the indexes of the selected options; the value is nullish (`none`), or an array, which is a
  new one after each change (step 2.a of BindSelectValue): it is given with the number of the change, so that arrays of two changes are not the same value. A nullish value leaves the selection. -/
def selectMany {U : Type} [DecidableEq U] (opts : List U) : Host (Nat × List Nat) (Option (Nat × List U)) :=
  ⟨fun e => some (e.1, e.2.filterMap (opts[·]?)),
    fun v e => match v with
      | none => e
      | some a => (e.1, (List.range opts.length).filter (fun i => (opts[i]?).any (fun u => a.2.contains u))), false⟩

/-- An element with a binding: the component, the bound source, how the element is read and written, and what [[Set]] gives the source for an assigned value (the identity for
  an assignment binding, any function for a function binding). -/
structure Cfg (E V : Type) where
  A : App V
  x : Nat
  H : Host E V
  tr : V → V := id

/-- What happens in a task, synchronously: the user gives the element the state `e` and its event is dispatched; step 4 of BindValue assigns the value of the element; other code
  (an event handler, a timer) assigns `v` to source `i`. -/
inductive Act (E V : Type) where
  | user (e : E)
  | own
  | prog (i : Nat) (v : V)

/-- The state of a page: the machine; the element, and whether it is the focused element of its document; for each task, whether its last write to the bound source was made by
  the binding; the assigned values that step 2.d will compare; and the runs of the binding effect since the start, each with the value that it read, and
  whether the focus rule kept the element. -/
structure X (E V : Type) where
  st : St V
  el : E
  foc : Bool := false
  tag : Nat → Bool := fun _ => false
  rs : List V := []
  runs : List (V × Bool) := []

section
variable {E V : Type} [DecidableEq V] [Inhabited V] (C : Cfg E V)

/-- The last value written to source `i` in a task. -/
def lastOf (i : Nat) : List (Nat × V) → Option V
  | [] => none
  | p :: ps => match lastOf i ps with
    | some v => some v
    | none => if p.1 = i then some p.2 else none

/-- A task while it runs: its writes, whether the last one to the bound source was made by the binding, the element, and the values for step 2.d. -/
structure T (E V : Type) where
  ws : List (Nat × V)
  own : Bool
  el : E
  rs : List V

/-- The value of a source during a task: code outside of any batch reads the latest values (`hist`), and its own writes. -/
def cur (hist : List (W V)) (t : T E V) (i : Nat) : V := (lastOf i t.ws).getD (srcVal C.A.init hist i)

/-- An assignment in a task: it writes nothing if the value is the value of the source (sec-internalset). `b`: made by the binding. -/
def put (hist : List (W V)) (b : Bool) (i : Nat) (v : V) (t : T E V) : T E V :=
  if cur C hist t i = v then t else { t with ws := t.ws ++ [(i, v)], own := if i = C.x then b else t.own }

/-- An act of a task. -/
def actStep (hist : List (W V)) (t : T E V) : Act E V → T E V
  | .user e => put C hist true C.x (C.tr (C.H.read e)) { t with el := e, rs := if C.H.resync then t.rs ++ [C.H.read e] else t.rs }
  | .own => put C hist true C.x (C.tr (C.H.read t.el)) t
  | .prog i v => put C hist false i v t

/-- The acts of a task on a page. -/
def task (s : X E V) (acts : List (Act E V)) : T E V := acts.foldl (actStep C s.st.hist) ⟨[], false, s.el, s.rs⟩

/-- What a step of the machine to `st'` does to the element. If the committed write to the bound source is another one, the binding effect runs, in the state `st'`: if the element is
  focused and that write is the last one of its task to the source and was made by the binding, the element is kept; otherwise it is written.
  (bind.value.focused-deferred, bind.select.focused-deferred, bind.value.focused-programmatic) -/
def effX (s : X E V) (st' : St V) : X E V :=
  match latest st'.done C.x with
  | none => { s with st := st' }
  | some w =>
    if latest s.st.done C.x = some w then { s with st := st' }
    else if s.foc && s.tag w.bid then { s with st := st', runs := s.runs ++ [(w.val, true)] }
    else { s with st := st', el := C.H.write w.val s.el, runs := s.runs ++ [(w.val, false)] }

/-- The settlement loop `stab` of the machine, with the runs of the binding effect after each step. -/
def stabX : Nat → X E V → X E V
  | 0, s => s
  | n + 1, s =>
    match advance C.A s.st with
    | none => s
    | some st' => stabX n (effX C s st')

/-- An input of the machine (sec-settlerun), with the runs of the binding effect. -/
def feed (s : X E V) (e : Event V) : X E V :=
  let st := revalAll C.A (pre s.st e)
  stabX C (measure C.A st) { s with st := st }

/-- What may happen on a page: a task; the settlement of the promise of a run; the tick after which step 2.d of BindValue is performed; the element gets or loses the focus. -/
inductive In (E V : Type) where
  | task (acts : List (Act E V))
  | resolve (r : Rid) (v : V)
  | tick
  | focus (b : Bool)

/-- Step 2.d of BindValue (Resync) for the assigned value `a`: the bound value `v` is written if it is another one. -/
def resync (v : V) (el : E) (a : V) : E := if v = a then el else C.H.write v el

def stepX (s : X E V) : In E V → X E V
  | .task acts =>
    let t := task C s acts
    let s1 := { s with el := t.el, rs := t.rs }
    if t.ws = [] then s1
    else feed C { s1 with tag := fun n => if n = s.st.clock then t.own else s.tag n } (.update s.st.clock t.ws)
  | .resolve r v => feed C s (.resolve r v)
  | .tick => { s with el := s.rs.foldl (resync C (srcVal C.A.init s.st.hist C.x)) s.el, rs := [] }
  | .focus b => { s with foc := b }

def runX (s : X E V) (is : List (In E V)) : X E V := is.foldl (stepX C) s

/-- The page after the setup of the binding: the binding effect wrote the initial value. -/
def startX (el : E) : X E V := { st := init C.A, el := C.H.write (C.A.init C.x) el }

end

end SvelteAsync.Full.Pkg11Bindings11
