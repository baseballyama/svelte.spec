/-
  Annex D.10 (SvelteStdlib), work package 21-stdlib-motion-02: `MediaQuery` (sec-mediaquery) and
  `prefersReducedMotion` (sec-prefers-reduced-motion) in programs with reactions.

  A program runs after the evaluation of `svelte/motion` in the client or the server variant. The
  evaluation follows the module graph of Pkg21StdlibMotion02Modules.lean: `prefersReducedMotion` is
  what its declaration constructs, with the class that its import resolves to. The program creates
  further `MediaQuery` objects, state, deriveds and effects, reads `current` in effects and
  deriveds (tracked or in `untrack`) and outside of them, destroys effects, calls `flushSync`, and lets
  the host change the `matches` value of a media query list and dispatch `change` events, in any
  order. The subscription of an object is the state of `createSubscriber` of Subscriber.lean
  (`Subscriber.CS`); a `change` event reaches `update` only through the listeners that its `start`
  added and `stop` has not removed.

  The functions of effects and deriveds are decision trees over the values they read (`Body`), so
  the dependencies of a run depend on the values. Dependencies are recorded with their versions,
  as Get does (sec-get), and an effect or derived runs again when a recorded version is not the
  current one (sec-isdirty). The command `motion-library` runs `run`.
  See spec/93-annex-d-formal/10-stdlib.md (sec-annex-d-stdlib-pkg-reduced).
-/
import SvelteStdlib.Subscriber
import SvelteStdlib.Pkg21StdlibMotion02Modules

namespace SvelteStdlib
namespace Pkg21StdlibMotion02

open Subscriber

/-! ### NormalizeMediaQuery -/

/-- An ECMAScript LineTerminator. -/
def isLT (c : Char) : Bool := c = '\n' || c = '\r' || c = '\u2028' || c = '\u2029'

/-- An ECMAScript WhiteSpace or LineTerminator. -/
def isWS (c : Char) : Bool :=
  isLT c || c = '\t' || c = '\u000b' || c = '\u000c' || c = ' ' || c = '\u00a0' || c = '\u1680' ||
    ('\u2000' ≤ c && c ≤ '\u200a') || c = '\u202f' || c = '\u205f' || c = '\u3000' || c = '\ufeff'

/-- Whether a ")" follows after characters that are no line terminators. -/
def closes : List Char → Bool
  | [] => false
  | c :: cs => c = ')' || (!isLT c && closes cs)

/-- Step 1 of NormalizeMediaQuery: a "(", one or more characters that are no line terminators, a ")". -/
def hasParens : List Char → Bool
  | [] => false
  | '(' :: c :: cs => (!isLT c && closes cs) || hasParens (c :: cs)
  | _ :: cs => hasParens cs

/-- Step 2: the parts between white space and commas (empty ones are never keywords). -/
def splitWords : List Char → List Char → List (List Char)
  | acc, [] => [acc.reverse]
  | acc, c :: cs => if isWS c || c = ',' then acc.reverse :: splitWords [] cs else splitWords (c :: acc) cs

/-- The seven words of step 3. -/
def keywords : List (List Char) := ["all", "print", "screen", "and", "or", "not", "only"].map String.toList

/-- NormalizeMediaQuery (sec-normalizemediaquery). -/
def normalize (q : String) : String :=
  if hasParens q.toList || (splitWords [] q.toList).any (keywords.contains ·) then q else "(" ++ q ++ ")"

/-! ### The state -/

/-- A `MediaQueryList`: the media query it was created for, its `matches` value, and the number of its
    `change` listeners (each of them calls `update` of the object whose [[List]] it is). -/
structure MQL where
  media : String
  matches_ : Bool
  listeners : Nat
deriving DecidableEq, Repr

/-- An object created with `new C(...)`: the class (module and name), [[List]] of the client variant
    of `MediaQuery`, the own data property `current` of the server variant, and the createSubscriber
    state of [[Subscribe]] (sec-mediaquery-constructor, sec-mediaquery-current). -/
structure Inst where
  cls : String × String
  list : Option MQL
  own : Option Bool
  sub : CS
deriving Repr

/-- A signal that a reaction depends on: the [[VersionSource]] of the object `i`, a state variable, or a
    derived (sec-get). -/
inductive Dep where
  | ver (i : Nat)
  | st (x : Nat)
  | der (d : Nat)
deriving DecidableEq, Repr

/-- A read made by a function: `current` of the object `i` (`tracked = false`: in `untrack`), a state
    variable, or a derived. -/
inductive Rd where
  | cur (i : Nat) (tracked : Bool)
  | st (x : Nat)
  | der (d : Nat)
deriving DecidableEq, Repr

/-- The function of an effect or a derived: a decision tree. Each node reads and continues with the first
    subtree when the value is true and with the second one otherwise; `ret` returns. -/
inductive Body where
  | ret (b : Bool)
  | cur (i : Nat) (tracked : Bool) (t f : Body)
  | st (x : Nat) (t f : Body)
  | der (d : Nat) (t f : Body)
deriving Repr

/-- A value that is read; `none` is undefined. -/
abbrev Val := Option Bool

/-- A derived (sec-reactivity-signals): its function, its value (`none`: not evaluated yet) and
    version, the dependencies of its last evaluation with their versions, the objects whose
    *subscribe* that evaluation called, whether the render effects of these calls exist now (`on`),
    whether an effect depends on it (`conn`), and the reads of the last evaluation. -/
structure Der where
  body : Body
  val : Option Bool := none
  ver : Nat := 0
  deps : List (Dep × Nat) := []
  subs : List Nat := []
  on : Bool := false
  conn : Bool := false
  reads : List (Rd × Val) := []
deriving Repr

/-- An effect (sec-createeffect): the same for its last run; it is destroyed when `alive` is false. -/
structure Efx where
  body : Body
  alive : Bool := true
  ran : Bool := false
  deps : List (Dep × Nat) := []
  subs : List Nat := []
  reads : List (Rd × Val) := []
deriving Repr

/-- The log: a run of an effect and an evaluation of a derived, with the reads and the values they
    gave, in order, and the returned value. -/
inductive Entry where
  | run (e : Nat) (reads : List (Rd × Val)) (ret : Bool)
  | eval (d : Nat) (reads : List (Rd × Val)) (ret : Bool)
deriving DecidableEq, Repr

/-- The reads of an entry. -/
def Entry.reads : Entry → List (Rd × Val)
  | .run _ r _ => r
  | .eval _ r _ => r

/-- The state of a program: the variant, the objects, the arguments of the calls of
    `window.matchMedia` in order, the bindings of the module `svelte/motion` that hold objects, the
    state variables (value and version), the deriveds, the effects, and the log.

    The last three fields are the order of the queued tasks. sec-flush runs the internal tasks (here:
    the teardown tasks of createSubscriber) and then the batch. The reference keeps one queue for
    these tasks and the flush of a batch that is created outside a flush (sec-ensurebatch), so a
    task that was queued after the batch was created runs after the effects. With `fifo` the model does
    the same: `sched` says that a batch exists, and `late` lists the objects with a task behind it. The
    theorems hold for both orders. -/
structure World where
  v : Variant
  insts : List Inst := []
  calls : List String := []
  env : List (String × Nat) := []
  sts : List (Bool × Nat) := []
  ders : List Der := []
  effs : List Efx := []
  log : List Entry := []
  fifo : Bool := false
  sched : Bool := false
  late : List Nat := []
deriving Repr

/-! ### MediaQuery -/

/-- The class that a name imported from a specifier denotes (ResolveExport). -/
def importedCls (v : Variant) (spec name : String) : Option (String × String) :=
  match resolve depth (entry v spec) name with
  | .found b => match b.kind with
    | .cls _ => some (b.mod, b.name)
    | _ => none
  | _ => none

/-- `new C(query, fallback)`. The class of the client variant of `MediaQuery` (sec-mediaquery-constructor)
    passes NormalizeMediaQuery(query) to `window.matchMedia` and keeps the list, whose `matches`
    value `m` the host decides; that of the server variant has the own property `current`
    (sec-mediaquery-current) and does not call `matchMedia`. An object of any other class has neither. -/
def construct (w : World) (c : String × String) (query : String) (fallback : Option Bool) (m : String → Bool) : World :=
  if c = ("reactivity/media-query.js", "MediaQuery") then
    let q := normalize query
    { w with insts := w.insts ++ [⟨c, some ⟨q, m q, 0⟩, none, CS.init⟩], calls := w.calls ++ [q] }
  else if c = ("reactivity/index-server.js", "MediaQuery") then
    { w with insts := w.insts ++ [⟨c, none, some (fallback.getD false), CS.init⟩] }
  else { w with insts := w.insts ++ [⟨c, none, none, CS.init⟩] }

/-- The evaluation of a declaration of `svelte/motion`: `export const name = new C(query)`, with C
    imported, creates the object and binds the name to it. -/
def evalDecl (m : String → Bool) (w : World) : Decl → World
  | .new_ n spec c [q] => match importedCls w.v spec c with
    | some cl => { construct w cl q none m with env := w.env ++ [(n, w.insts.length)] }
    | none => w
  | _ => w

/-- The state after the evaluation of the module `svelte/motion` in a variant, on a host whose
    `matchMedia(q)` gives a list with the `matches` value `m q`. -/
def World.init (v : Variant) (m : String → Bool) (fifo : Bool) : World :=
  (declsOf (entry v "svelte/motion")).foldl (evalDecl m) { v, fifo }

/-- The object that `prefersReducedMotion`, imported from `svelte/motion`, denotes. -/
def reducedMotion (w : World) : Option Nat :=
  match resolve depth (entry w.v "svelte/motion") "prefersReducedMotion" with
  | .found b => if b.mod = entry w.v "svelte/motion" then w.env.lookup b.name else none
  | _ => none

/-- The superclass of a class declared in a module. -/
def superOf (c : String × String) : Option (String × String) :=
  match direct c.1 c.2 (declsOf c.1) with
  | some (.inl b) => match b.kind with
    | .cls s => s
    | _ => none
  | _ => none

/-- `C` and its superclasses: the classes whose `prototype` objects are on the prototype chain of an
    instance. The number bounds the length of the chain. -/
def chain : Nat → String × String → List (String × String)
  | 0, _ => []
  | n + 1, c => c :: match superOf c with
    | some s => chain n s
    | none => []

/-- `o instanceof C` for the object `i` and a class (ECMA-262, OrdinaryHasInstance). -/
def instanceOf (w : World) (i : Nat) (c : String × String) : Bool :=
  match w.insts[i]? with
  | some o => (chain 4 o.cls).contains c
  | none => false

/-- The value of `o.current`: step 3 of the getter (sec-mediaquery-current), `matches` of the list as
    it is now, or the own property of the server variant. -/
def Inst.value (o : Inst) : Val :=
  match o.list with
  | some l => some l.matches_
  | none => o.own

def value (w : World) (i : Nat) : Val := (w.insts[i]?).bind Inst.value

/-- The effect of the calls of start and stop on the listeners: start adds a `change` listener
    (AddManagedListener), the function it returned removes it. -/
def listenersAfter (n : Nat) : List SEv → Nat
  | [] => n
  | .start :: es => listenersAfter (n + 1) es
  | .stop :: es => listenersAfter (n - 1) es

/-- One step of the createSubscriber state of an object of the client variant, with the calls of start
    and stop that it makes. -/
def Inst.step (o : Inst) (p : SOp) : Inst :=
  match o.list with
  | none => o
  | some l =>
    let cs := Subscriber.step o.sub p
    { o with sub := cs, list := some { l with listeners := listenersAfter l.listeners (cs.log.drop o.sub.log.length) } }

def subStep (w : World) (p : SOp) (i : Nat) : World := { w with insts := w.insts.modify i (·.step p) }

/-- The render effects of the calls of *subscribe* in a list are destroyed (sec-createsubscriber-function
    step 2.c.iii queues a task for each). -/
def tearAll (w : World) (is : List Nat) : World := is.foldl (subStep · .teardown) w

/-- *subscribe* is called for each object of a list. -/
def subAll (w : World) (is : List Nat) : World := is.foldl (subStep · (.sub true)) w

/-- A `change` event dispatched at the list of the object `i`: each listener calls `update`. -/
def dispatch (w : World) (i : Nat) : World :=
  match (w.insts[i]?).bind (·.list) with
  | some l => (List.replicate l.listeners i).foldl (subStep · .update) w
  | none => w

/-! ### Runs of functions -/

/-- A run in progress: the state, and the dependencies, calls of *subscribe* and reads made so far. -/
structure Acc where
  w : World
  deps : List (Dep × Nat) := []
  subs : List Nat := []
  reads : List (Rd × Val) := []

/-- The getter of `current` in a function (sec-mediaquery-current): in a tracking context *subscribe*
    records the version of [[VersionSource]] and creates the render effect
    (sec-createsubscriber-function steps 2.b and 2.c); then the value is read. -/
def readCur (a : Acc) (i : Nat) (tracked : Bool) : Acc :=
  let b : Acc := match a.w.insts[i]? with
    | some o => if tracked && o.list.isSome then
        { a with w := subStep a.w (.sub true) i, deps := a.deps ++ [(.ver i, o.sub.ver)], subs := a.subs ++ [i] }
      else a
    | none => a
  { b with reads := b.reads ++ [(.cur i tracked, value b.w i)] }

/-- The current version of a signal. -/
def curVer (w : World) : Dep → Option Nat
  | .ver i => (w.insts[i]?).map (·.sub.ver)
  | .st x => (w.sts[x]?).map (·.2)
  | .der d => (w.ders[d]?).map (·.ver)

/-- Append a dependency on a signal with its current version. -/
def Acc.dep (a : Acc) (p : Dep) : List (Dep × Nat) := match curVer a.w p with
  | some v => a.deps ++ [(p, v)]
  | none => a.deps

/-- The run of a function; `rd` reads a derived. -/
def exec (rd : World → Nat → World × Val) : Body → Acc → Acc × Bool
  | .ret b, a => (a, b)
  | .cur i tr t f, a =>
    let a' := readCur a i tr
    if value a'.w i = some true then exec rd t a' else exec rd f a'
  | .st x t f, a =>
    let v := (a.w.sts[x]?).map (·.1)
    let a' := { a with deps := a.dep (.st x), reads := a.reads ++ [(.st x, v)] }
    if v = some true then exec rd t a' else exec rd f a'
  | .der d t f, a =>
    let (w, v) := rd a.w d
    let b := { a with w }
    let a' := { b with deps := b.dep (.der d), reads := b.reads ++ [(.der d, v)] }
    if v = some true then exec rd t a' else exec rd f a'

/-- Whether a derived has to be evaluated (sec-isdirty): it has no value, or a dependency has another
    version than the recorded one. -/
def staleDer (w : World) (D : Der) : Bool := D.val.isNone || D.deps.any fun p => curVer w p.1 ≠ some p.2

def setDer (w : World) (d : Nat) (D : Der) : World := { w with ders := w.ders.set d D }

/-- Bring a derived up to date (sec-updatederived): when it is stale, the render effects of its last
    evaluation are destroyed and it is evaluated; its version changes when its value does. The
    functions of deriveds do not read deriveds in this model (such a read gives undefined). -/
def refresh (w : World) (d : Nat) : World :=
  match w.ders[d]? with
  | none => w
  | some D =>
    if staleDer w D then
      let r := exec (fun w _ => (w, none)) D.body { w := if D.on then tearAll w D.subs else w }
      { setDer r.1.w d { D with val := some r.2, ver := if D.val = some r.2 then D.ver else D.ver + 1, deps := r.1.deps, subs := r.1.subs, on := true, reads := r.1.reads } with
        log := r.1.w.log ++ [.eval d r.1.reads r.2] }
    else w

/-- An effect starts to depend on a derived that no effect depended on (sec-get): the render effects of its
    evaluation run (again). `old` is the derived before it was brought up to date. -/
def connect (w : World) (d : Nat) (old : Der) : World :=
  match w.ders[d]? with
  | none => w
  | some D =>
    if old.conn then w
    else if old.val.isNone then setDer w d { D with conn := true }
    else
      let w1 := if D.on then tearAll w D.subs else w
      setDer (subAll w1 D.subs) d { D with conn := true, on := true }

/-- A read of a derived in an effect. -/
def readDer (w : World) (d : Nat) : World × Val :=
  match w.ders[d]? with
  | none => (w, none)
  | some D =>
    let w' := connect (refresh w d) d D
    (w', (w'.ders[d]?).bind (·.val))

/-- A derived that no live effect depends on any longer is disconnected: the render effects of its evaluation
    are destroyed (sec-commitdependencies). -/
def disconnect (w : World) (d : Nat) : World :=
  match w.ders[d]? with
  | none => w
  | some D =>
    if D.conn && !(w.effs.any fun E => E.alive && E.deps.any (·.1 = .der d)) then
      setDer (if D.on then tearAll w D.subs else w) d { D with conn := false, on := false }
    else w

def disconnectAll (w : World) : World := (List.range w.ders.length).foldl disconnect w

/-- Run an effect (sec-runeffect): its render effects are destroyed, its function runs, and its new
    dependencies replace the old ones. -/
def runEff (w : World) (e : Nat) (E : Efx) : World :=
  let r := exec readDer E.body { w := tearAll w E.subs }
  disconnectAll { r.1.w with
    effs := r.1.w.effs.set e { E with ran := true, deps := r.1.deps, subs := r.1.subs, reads := r.1.reads },
    log := r.1.w.log ++ [.run e r.1.reads r.2] }

/-- Whether an effect that ran is dirty (sec-isdirty): the dependencies are compared in order, each
    derived after it has been brought up to date, up to the first changed one. -/
def checkDeps (w : World) : List (Dep × Nat) → World × Bool
  | [] => (w, false)
  | (p, v) :: ps =>
    let w' := match p with
      | .der d => refresh w d
      | _ => w
    if curVer w' p = some v then checkDeps w' ps else (w', true)

/-- The turn of an effect in a flush (sec-flush). -/
def visit (w : World) (e : Nat) : World :=
  match w.effs[e]? with
  | none => w
  | some E =>
    if E.alive then
      if E.ran then
        let r := checkDeps w E.deps
        if r.2 then runEff r.1 e E else r.1
      else runEff w e E
    else w

/-- The queued tasks of the objects outside a list run (sec-createsubscriber-function step 2.c.iii.1). -/
def runTasks (w : World) (skip : List Nat) : World :=
  (List.range w.insts.length).foldl (fun w i => if skip.contains i then w else subStep w .flush i) w

/-- `flushSync()` (sec-flush): the tasks, the dirty effects, and the tasks that these queued. No function
    of the model writes state, so one pass over the effects is enough. On the server no effect runs
    (sec-effects-runtime-server). -/
def flush (w : World) : World :=
  match w.v with
  | .client =>
    { runTasks ((List.range w.effs.length).foldl visit (runTasks w w.late)) [] with sched := false, late := [] }
  | .server => w

/-- A batch is created (sec-ensurebatch) if none exists. -/
def ensureBatch (w : World) : World := { w with sched := w.fifo }

/-- After an operation outside a flush that destroyed render effects: their tasks are behind the
    batch, if there is one. -/
def markLate (w w' : World) : World :=
  { w' with late := if w.sched then w'.late ++ (List.range w'.insts.length).filter fun i =>
      decide ((w.insts[i]?).elim 0 (·.sub.pend) < (w'.insts[i]?).elim 0 (·.sub.pend)) else w'.late }

/-! ### Programs -/

/-- An operation: `new MediaQuery(query, fallback)` with the class that `svelte/reactivity` exports, where the
    host gives the new list the `matches` value `m`; a read of `current` outside every reaction;
    the host sets the `matches` value of the list of an object, without an event; the host dispatches
    `change` at that list; a new effect (in a root of its own); the destruction of an effect; a new
    derived; a read of a derived outside every reaction; a new state variable; a write to one; `flushSync()`;
    whether an object is an instance of `MediaQuery` of `svelte/reactivity`; the number of `change`
    listeners of the list of an object; the arguments of the calls of `matchMedia` so far; the names
    exported by a module, and `typeof` of an export. -/
inductive Op where
  | new (query : String) (fallback : Option Bool) (m : Bool)
  | cur (i : Nat)
  | host (i : Nat) (b : Bool)
  | change (i : Nat)
  | effect (b : Body)
  | destroy (e : Nat)
  | derived (b : Body)
  | readDer (d : Nat)
  | state (b : Bool)
  | set (x : Nat) (b : Bool)
  | flush
  | isMediaQuery (i : Nat)
  | listeners (i : Nat)
  | calls
  | names (spec : String)
  | typeof (spec name : String)
deriving Repr

/-- What the program sees. -/
inductive Out where
  | none
  | val (v : Val)
  | bool (b : Bool)
  | num (n : Nat)
  | strs (l : List String)
  | str (s : String)
deriving DecidableEq, Repr

/-- The host changes the `matches` value of a list. -/
def Inst.host (b : Bool) (o : Inst) : Inst := { o with list := o.list.map ({ · with matches_ := b }) }

/-- One operation. -/
def step (w : World) : Op → World × Out
  | .new q fb m => (match importedCls w.v "svelte/reactivity" "MediaQuery" with
      | some c => construct w c q fb (fun _ => m)
      | none => w, .none)
  | .cur i => (w, .val (value w i))
  | .host i b => ({ w with insts := w.insts.modify i (·.host b) }, .none)
  | .change i => (let w' := dispatch w i; if curVer w' (.ver i) = curVer w (.ver i) then w' else ensureBatch w', .none)
  | .effect b => (ensureBatch { w with effs := w.effs ++ [{ body := b }] }, .none)
  | .destroy e => (match w.effs[e]? with
      | some E => markLate w <| disconnectAll { tearAll w E.subs with effs := w.effs.set e { E with alive := false, subs := [], deps := [] } }
      | none => w, .none)
  | .derived b => ({ w with ders := w.ders ++ [{ body := b }] }, .none)
  | .readDer d => let w' := markLate w (refresh w d); (w', .val ((w'.ders[d]?).bind (·.val)))
  | .state b => ({ w with sts := w.sts ++ [(b, 0)] }, .none)
  | .set x b => (match w.sts[x]? with
      | some (a, n) => if a = b then w else ensureBatch { w with sts := w.sts.set x (b, n + 1) }
      | none => w, .none)
  | .flush => (flush w, .none)
  | .isMediaQuery i => (w, .bool (match importedCls w.v "svelte/reactivity" "MediaQuery" with
      | some c => instanceOf w i c
      | none => false))
  | .listeners i => (w, .num (((w.insts[i]?).bind (·.list)).elim 0 (·.listeners)))
  | .calls => (w, .strs w.calls)
  | .names s => (w, .strs (exportNames w.v s))
  | .typeof s n => (w, .str (typeofExport w.v s n))

/-- A program, with the result of each operation and the entries that it added to the log. -/
def run (w : World) : List Op → World × List (Out × List Entry)
  | [] => (w, [])
  | o :: os =>
    let r := step w o
    let rest := run r.1 os
    (rest.1, (r.2, r.1.log.drop w.log.length) :: rest.2)

/-- The state after a program. -/
def after (w : World) (ops : List Op) : World := (run w ops).1

/-- The state after a program that starts with the evaluation of `svelte/motion`. -/
def reach (v : Variant) (m : String → Bool) (fifo : Bool) (ops : List Op) : World := after (World.init v m fifo) ops

end Pkg21StdlibMotion02
end SvelteStdlib
