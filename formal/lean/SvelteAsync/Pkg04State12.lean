/-
  Annex D.9 (SvelteAsync), package 04-state-12: the rune `$state.eager` on the client (sec-state-eager,
  sec-evaluateeager), over the batches of `Machine.lean`.

  * `Arg`, `Code`: the argument of a rune call `$state.eager(e)`, and the code of a reaction or of a handler. Both read
    signals (sources and deriveds) and may throw; `Code` may evaluate `$state.eager(e)` anywhere.
  * `evalEager`: EvaluateEager (sec-evaluateeager) with the two views of a reaction: the **current** view, and the
    **latest** view, in which nothing that a pending batch wrote is hidden (`eagerSrc`).
  * `Rx`, `estep`: a template with reactions (template expressions, or effects) next to the machine of batches. An input
    of the machine is followed by the flush that commits (`commitPhase`), which runs the reactions whose dependencies
    changed in the current view, and by the microtask of step 6 (`eagerPhase`), which runs the reactions of the eager effects that the
    input had changed, unless they are gone or have run in the meantime.
  * `Stm`, `runH`: event handlers and scripts, which run outside every reaction.

  Simplifications: the argument of `$state.eager` has no `$state.eager` itself; the content of a block is one
  reaction with the condition of the block (`Rx.shown`), so that the content is created and destroyed with it; an exception of a
  reaction stays in it as its result (`Rec.out`) instead of going to an error boundary; the eager version source is not
  a number but the fact that its increment runs the reaction.
-/
import SvelteAsync.ExtEager

namespace SvelteAsync.Pkg04State12

open SvelteReactivity (Sig)

variable {V : Type}

/-- The argument of `$state.eager(e)` (sec-state-eager): it reads signals, and returns a value or throws one. -/
inductive Arg (V : Type) where
  | ret (v : V)
  | throw (x : V)
  | read (s : Sig) (k : V → Arg V)

/-- The code of a reaction, a handler or a script (sec-state-eager): like `Arg`, with rune calls `$state.eager(e)`. -/
inductive Code (V : Type) where
  | ret (v : V)
  | throw (x : V)
  | read (s : Sig) (k : V → Code V)
  | eager (e : Arg V) (k : V → Code V)

/-- What an evaluation gives (sec-evaluateeager, sec-updatereaction): its value or exception; the signals that it reads
  as dependencies of the running reaction, with the values read; and the dependencies of each eager effect that it
  creates. -/
structure Rec (V : Type) where
  out : Except V V
  deps : List (Sig × V)
  effs : List (List (Sig × V))
  deriving Inhabited

/-- The value or exception of `e` when `o` answers its reads. -/
def Arg.eval (o : Sig → V) : Arg V → Except V V
  | .ret v => .ok v
  | .throw x => .error x
  | .read s k => (k (o s)).eval o

/-- The reads that `e` makes when `o` answers them, with the values. -/
def Arg.reads (o : Sig → V) : Arg V → List (Sig × V)
  | .ret _ => []
  | .throw _ => []
  | .read s k => (s, o s) :: (k (o s)).reads o

/-- EvaluateEager(fn) (sec-evaluateeager). `rx`: whether a reaction is running (step 1); `cur` and `lat` are the current
  view and the latest values. Without a reaction, the result is that of `fn` (step 2). With one, `fn` is evaluated
  with the latest values, and its reads are the dependencies of a new eager effect; if that throws, the exception is
  ignored and `fn` is evaluated in the current view, with its reads tracked by the reaction (step 5). -/
def evalEager (rx : Bool) (cur lat : Sig → V) (e : Arg V) : Rec V :=
  if rx then
    match e.eval lat with
    | .ok v => ⟨.ok v, [], [e.reads lat]⟩
    | .error _ => ⟨e.eval cur, e.reads cur, [e.reads lat]⟩
  else ⟨e.eval cur, [], []⟩

/-- The evaluation of code, in a reaction (`rx`) or outside of one: a plain read gives the value of the current view
  and is a dependency of the reaction (sec-get); `$state.eager` is `evalEager`. -/
def Code.run (rx : Bool) (cur lat : Sig → V) : Code V → Rec V
  | .ret v => ⟨.ok v, [], []⟩
  | .throw x => ⟨.error x, [], []⟩
  | .read s k =>
    let r := (k (cur s)).run rx cur lat
    { r with deps := if rx then (s, cur s) :: r.deps else r.deps }
  | .eager e k =>
    let a := evalEager rx cur lat e
    match a.out with
    | .ok v =>
      let r := (k v).run rx cur lat
      ⟨r.out, a.deps ++ r.deps, a.effs ++ r.effs⟩
    | .error _ => a

/-- `e` as an ordinary expression, followed by `k`. -/
def Arg.bind : Arg V → (V → Code V) → Code V
  | .ret v, k => k v
  | .throw x, _ => .throw x
  | .read s f, k => .read s (fun v => (f v).bind k)

/-- The same code with every `$state.eager(e)` replaced by `e`. -/
def Code.plain : Code V → Code V
  | .ret v => .ret v
  | .throw x => .throw x
  | .read s k => .read s (fun v => (k v).plain)
  | .eager e k => e.bind (fun v => (k v).plain)

/-- Whether the code has no `$state.eager` (on any path). -/
def Code.Plain : Code V → Prop
  | .ret _ => True
  | .throw _ => True
  | .read _ k => ∀ v, (k v).Plain
  | .eager _ _ => False

/-- The ordinary code that a run of a reaction amounts to, `l` being the latest values: each `$state.eager(e)`, at any position, is replaced by the
  value that `e` has for the latest values, or, if `e` throws for them, by `e` as an ordinary expression (sec-evaluateeager step 5). -/
def Code.known (l : Sig → V) : Code V → Code V
  | .ret v => .ret v
  | .throw x => .throw x
  | .read s k => .read s (fun v => (k v).known l)
  | .eager e k => match e.eval l with
    | .ok v => (k v).known l
    | .error _ => e.bind (fun v => (k v).known l)

/-! ## Reactions -/

/-- A reaction of the template (sec-state-eager): it exists while `shown` holds in the current view (the condition of the
  block around it), and its code computes what it shows. -/
structure Rx (V : Type) where
  shown : (Sig → V) → Bool
  code : Code V

/-- A reaction that exists: what its last run recorded, and the number of its runs. -/
structure RSt (V : Type) where
  last : Rec V
  runs : Nat

variable [DecidableEq V] [Inhabited V]

/-- The current view: the values of the committed writes (sec-async-commit). -/
def cur (A : App V) (st : St V) : Sig → V := ov A (sigma A st)

/-- The latest values (sec-evaluateeager step 5): no write of a batch that is not a fork is hidden. -/
def lat (A : App V) (st : St V) : Sig → V := ov A (eagerSrc A st)

/-- A run of a reaction in the state `st`, the run number `n`. -/
def runRx (A : App V) (st : St V) (c : Code V) (n : Nat) : RSt V := ⟨c.run true (cur A st) (lat A st), n⟩

/-- The flush of the batch that an input commits: the root content waits for its async work; the content of a block
  is destroyed or created with its condition; and a reaction runs again if a dependency of it changed in the
  current view (sec-async-commit). -/
def commitPhase (A : App V) (st : St V) (x : Rx V) (old : Option (RSt V)) : Option (RSt V) :=
  if st.dom.isNone || !x.shown (cur A st) then none
  else match old with
    | none => some (runRx A st x.code 1)
    | some r => if cons (cur A st) r.last.deps then some r else some (runRx A st x.code (r.runs + 1))

/-- Whether an input has changed a dependency of an eager effect of the reaction: step 6 of sec-evaluateeager then schedules
  the increment of its version. -/
def queued (A : App V) (st : St V) (r : RSt V) : Bool := !r.last.effs.all (cons (lat A st))

/-- The microtask of step 6 of sec-evaluateeager: `old` is the reaction when its eager effect changed, `now` the reaction after
  the flush. The increment runs the reaction, unless it is destroyed or has run again in the committed batch. -/
def eagerPhase (A : App V) (st : St V) (x : Rx V) (old now : Option (RSt V)) : Option (RSt V) :=
  match old, now with
  | some o, some r => if queued A st o && r.runs == o.runs then some (runRx A st x.code (r.runs + 1)) else some r
  | _, now => now

/-- What an input makes of a reaction, `st` being the state of the batches after the input. -/
def rxStep (A : App V) (st : St V) (x : Rx V) (old : Option (RSt V)) : Option (RSt V) :=
  eagerPhase A st x old (commitPhase A st x old)

/-- The state: the batches, and each reaction of the template (`none`: it does not exist). -/
structure ESt (V : Type) where
  st : St V
  rs : Nat → Option (RSt V)

/-- An input of the machine (`Event`), and then the reactions of the template `T`. -/
def estep (A : App V) (T : Nat → Rx V) (es : ESt V) (e : Event V) : ESt V :=
  let st' := step A es.st e
  ⟨st', fun i => rxStep A st' (T i) (es.rs i)⟩

/-- Mounting (sec-async-initial). -/
def einit (A : App V) (T : Nat → Rx V) : ESt V := ⟨init A, fun i => rxStep A (init A) (T i) none⟩

/-- The states reachable from mounting. -/
inductive EReach (A : App V) (T : Nat → Rx V) : ESt V → Prop where
  | init : EReach A T (einit A T)
  | step {es : ESt V} (e : Event V) : EReach A T es → EReach A T (estep A T es e)

/-! ## Handlers and scripts -/

/-- A statement of a handler or a script: `x_i = e`, or `log(e)`. -/
inductive Stm (V : Type) where
  | set (i : Nat) (c : Code V)
  | log (c : Code V)

def Stm.plain : Stm V → Stm V
  | .set i c => .set i c.plain
  | .log c => .log c.plain

/-- What a handler has done: the values of the sources, its writes, its log, the exception that ended it, and the eager
  effects that it created. -/
structure HRes (V : Type) where
  src : Nat → V
  ws : List (Nat × V)
  log : List V
  exn : Option V
  effs : List (List (Sig × V))

/-- A handler or a script: it runs outside every reaction (sec-reactivity-agent-state), and reads the latest values,
  those that it has written included. -/
def runH (A : App V) : List (Stm V) → HRes V → HRes V
  | [], h => h
  | .set i c :: ss, h =>
    let r := c.run false (ov A h.src) (ov A h.src)
    match r.out with
    | .ok v => runH A ss { h with src := fun j => if j = i then v else h.src j, ws := h.ws ++ [(i, v)], effs := h.effs ++ r.effs }
    | .error x => { h with exn := some x, effs := h.effs ++ r.effs }
  | .log c :: ss, h =>
    let r := c.run false (ov A h.src) (ov A h.src)
    match r.out with
    | .ok v => runH A ss { h with log := h.log ++ [v], effs := h.effs ++ r.effs }
    | .error x => { h with exn := some x, effs := h.effs ++ r.effs }

/-- The start of a handler: the sources have their latest values. -/
def hstart (src : Nat → V) : HRes V := ⟨src, [], [], none, []⟩

/-- An event handler (sec-async-batches): it runs on the latest values, and its writes are one batch, created at time `t`,
  which is then flushed. -/
def hstep (A : App V) (T : Nat → Rx V) (es : ESt V) (t : Nat) (ss : List (Stm V)) : ESt V × HRes V :=
  let h := runH A ss (hstart (eagerSrc A es.st))
  (estep A T es (.update t h.ws), h)

end SvelteAsync.Pkg04State12
