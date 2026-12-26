/-
  Annex D.1, package 06-props-09 (sec-inspect-rune-client, sec-inspect-trace-runtime): the modes and the lifetime
  of `$inspect`, and functions traced by `$inspect.trace`.

  The system of `Pkg06Props08.lean` (`W`: the memory, the sources, the `$inspect` effects, the user effects and
  the trace of events) has no owners, no production mode and no traced functions. This file puts it in a state
  (`S`) with
  * the **effect tree** (`Node`): effect roots, components, user effects and `$inspect` effects, with their
    parents, DestroyEffect (`destroyS`), RunTeardown (`tear`) and a flush that destroys the children of an effect
    before it runs it again (`flushS`);
  * the **mode** (`Mode`): development or production, client or server;
  * ValidateEffectCreation (`validate`), step 1 of EvaluateInspect, on the current effect and the active reaction;
  * **traced functions** (`Pg.traced`) with a label that is a program of its own, so it may have side effects, and
    **microtasks** (`Pg.later`), so that an async function is the code before its first `await`, which returns the
    promise, and the rest.

  Programs (`Pg`) are the instance scripts, event handlers, functions of effects, teardown functions and labels.
  Code that a flush or a destruction calls runs with one resource of the host less (`lowN`); with none left it
  throws a RangeError. The theorems hold for every amount.

  Clause references: sec-evaluateinspect, sec-inspect-rune-client, sec-inspect-rune-server,
  sec-inspect-trace-runtime, sec-validateeffectcreation, sec-createeffect, sec-runeffect, sec-updatereaction,
  sec-runteardown, sec-destroyeffect, sec-destroyeffectchildren, sec-untrack, sec-effect-root.
-/
import SvelteReactivity.Pkg06Props08

namespace SvelteReactivity.Pkg06Props09

open SvelteReactivity SvelteReactivity.StateExt SvelteReactivity.Pkg06Props08

variable {P : Type} [DecidableEq P]

/-- The mode in which the program was compiled (sec-compile-options): the option `dev`, and whether it is
  rendered on the server. -/
structure Mode where
  dev : Bool
  server : Bool
  deriving DecidableEq, Repr

/-- Development mode on the client: the only mode in which `$inspect` creates an effect and in which functions are
  traced (sec-inspect-rune-client, sec-inspect-trace-runtime). -/
def Mode.live (m : Mode) : Bool := m.dev && !m.server

/-- Programs (sec-inspect-rune-client). The rest of a program receives the completion of each step, so it can catch
  an exception:
  * `done r`: the end; `op m k`: an operation on the memory and the sources; `say vs k`: `console.log`;
  * `inspect I k`: `$inspect(...)` or `$inspect(...).with(...)`;
  * `call b k`: a call of a function that is not traced; `traced b l k`: a call of a function with the body `b` and
    `$inspect.trace(l)` as its first statement; `untracked b k`: `untrack(b)`;
  * `scope root b k`: `$effect.root(b)` or `mount`, whose effect is a root (`root`), or a component element, whose
    effect is a child of the current one; `k` receives the effect;
  * `unowned b k`: the evaluation of a derived without owner, whose function is `b`;
  * `effect b k`: `$effect` with the function number `b`;
  * `destroy n k`: the function that `$effect.root` returned, or `unmount`, for the effect `n`; `flush k`:
    `flushSync()`;
  * `later q k`: `q` is a microtask, such as what follows an `await`. -/
inductive Pg (P : Type) : Type 1 where
  | done (r : Except Err (XJ P))
  | op {α : Type} (m : M P α) (k : Except Err α → Pg P)
  | say (vs : List (XJ P)) (k : Pg P)
  | inspect (I : Inspect P) (k : Except Err (XJ P) → Pg P)
  | call (b : Pg P) (k : Except Err (XJ P) → Pg P)
  | traced (b l : Pg P) (k : Except Err (XJ P) → Pg P)
  | untracked (b : Pg P) (k : Except Err (XJ P) → Pg P)
  | scope (root : Bool) (b : Pg P) (k : Except Err Nat → Pg P)
  | unowned (b : Pg P) (k : Except Err (XJ P) → Pg P)
  | effect (b : Nat) (k : Except Err (XJ P) → Pg P)
  | destroy (n : Nat) (k : Except Err (XJ P) → Pg P)
  | flush (k : Except Err (XJ P) → Pg P)
  | later (q k : Pg P)

/-- The kinds of the effects of the tree (sec-reactivity-effect-kinds): a root, the branch of a component, the user
  effect number `e` of the system, the `$inspect` effect number `i` of the system. -/
inductive NK where
  | root
  | comp
  | user (e : Nat)
  | insp (i : Nat)
  deriving DecidableEq, Repr

/-- An effect of the tree (sec-reactivity-effect-records): [[Kind]], [[Parent]], [[Destroyed]] and [[Teardown]] (the
  number of a function). -/
structure Node where
  kind : NK
  parent : Option Nat
  dead : Bool := false
  td : Option Nat := none
  deriving DecidableEq, Repr

/-- Instrumentation of the calls of traced functions (sec-inspect-trace-runtime), which have numbers: `call c`: the
  call `c` starts; `body c ok`: its body ends, normally if `ok`; `label c`: the evaluation of its label starts;
  `out c`: the output of the trace is written to the console. -/
inductive TEv where
  | call (c : Nat)
  | body (c : Nat) (ok : Bool)
  | label (c : Nat)
  | out (c : Nat)
  deriving DecidableEq, Repr

/-- The state (sec-reactivity-agent-state): the system of `Pkg06Props08.lean`, the effect tree, the microtasks in
  the order in which they were queued, the number of the next call of a traced function, and what happened to these
  calls. -/
structure S (P : Type) where
  w : W P
  nodes : List Node
  micro : List (Pg P)
  calls : Nat
  tl : List TEv

/-- The agent state that code sees (sec-reactivity-agent-state): ActiveEffect and InTeardown. ActiveReaction and
  Untracking are fields of the memory. -/
structure Cur where
  ae : Option Nat
  td : Bool
  deriving DecidableEq, Repr

/-- Event handlers, timers, microtasks, and the top level of a module: no current effect
  (sec-reactivity-agent-state). -/
def Cur.top : Cur := ⟨none, false⟩

/-- The program and its environment: the context of `Pkg06Props08.lean`, the mode, the functions of the effects and
  the teardown functions by number (`B`), the number of the teardown function that the function `b` of an effect
  returns, if any (`T`) (sec-runeffect), and the effects that a callback of `$inspect` destroys as its last step
  (`K`), when an update calls the callback with the number `f`: `K f initial h` in the memory `h`
  (sec-evaluateinspect, sec-destroyeffect). -/
structure U (P : Type) where
  C : Ctx P
  mode : Mode
  B : Nat → Pg P
  T : Nat → Option Nat
  K : Nat → Bool → H P → List Nat

/-- What code calls that runs other code of the program (sec-flush, sec-destroyeffect): `flushSync()` and
  DestroyEffect. -/
structure Low (P : Type) where
  flush : S P → Option Err × S P
  destroy : Nat → Cur → S P → Option Err × S P

/-! ### Changes of the state -/

/-- Changes the memory. -/
def S.setH (s : S P) (h : H P) : S P := { s with w := { s.w with h := h } }

/-- An operation ends with the ActiveReaction and the Untracking with which it began (step 9 of
  sec-updatereaction, step 4 of sec-untrack). -/
def keep (h0 h : H P) : H P := { h with rx := h0.rx, run := h0.run, untrack := h0.untrack }

/-- Sets Untracking (sec-untrack). -/
def S.untr (s : S P) (b : Bool) : S P := s.setH { s.w.h with untrack := b }

/-- The state `s` after code that ran in another reaction or in none, with the agent state and the reads of the
  reaction that was running in `s0` (step 9 of sec-updatereaction). -/
def leave (s0 s : S P) : S P := { s with w := { s.w with h := back s0.w.h s.w.h, reads := s0.w.reads } }

/-- ActiveReaction is null (step 3 of sec-updatereaction, for a root or branch effect; step 4 of
  sec-runteardown). -/
def S.free (s : S P) : S P := s.setH { s.w.h with rx := none, untrack := false, owned := [] }

/-- The start of the evaluation of a derived (sec-executederived, sec-updatereaction). -/
def S.enterDer (s : S P) : S P := { s with w := { s.w with h := s.w.enter .derived, runs := s.w.runs + 1 } }

/-- Records an event of a traced function. -/
def S.log (s : S P) (e : TEv) : S P := { s with tl := s.tl ++ [e] }

/-- The start of a call of a traced function: it takes the next number. -/
def S.begin (s : S P) : S P := { s with calls := s.calls + 1, tl := s.tl ++ [.call s.calls] }

/-- Adds an effect to the tree (sec-createeffect). -/
def S.push (s : S P) (nd : Node) : S P := { s with nodes := s.nodes ++ [nd] }

/-- Changes the effect `n` of the tree. -/
def S.upd (s : S P) (n : Nat) (f : Node → Node) : S P :=
  match s.nodes[n]? with
  | some nd => { s with nodes := lset s.nodes n (f nd) }
  | none => s

/-- Step 6 of CreateEffect (sec-createeffect): the effect `n` gets its place in the tree, below `p`, after its first
  run. Until then it has no parent. -/
def S.attach (s : S P) (n : Nat) (p : Option Nat) : S P :=
  s.upd n (fun nd => if nd.parent.isNone then { nd with parent := p } else nd)

/-- Step 2.b of DestroyEffectChildren (sec-destroyeffectchildren): a root becomes independent. -/
def S.detach (s : S P) (n : Nat) : S P := s.upd n (fun nd => { nd with parent := none })

/-- Step 6 of DestroyEffect (sec-destroyeffect). -/
def S.markDead (s : S P) (n : Nat) : S P := s.upd n (fun nd => { nd with dead := true })

/-- [[Teardown]] of the effect `n` is set (step 8 of sec-runeffect, step 3 of sec-runteardown). -/
def S.setTd (s : S P) (n : Nat) (t : Option Nat) : S P := s.upd n (fun nd => { nd with td := t })

/-- A record without dependencies (step 3 of sec-destroyeffect). -/
def noDeps (r : Pkg06Props08.Rec P) : Pkg06Props08.Rec P := ⟨[], r.seen, false⟩

/-- Step 3 of DestroyEffect (sec-destroyeffect): the effect of kind `k` leaves [[Reactions]] of its dependencies. -/
def unlink (k : NK) (w : W P) : W P :=
  match k with
  | .insp i => match w.insps[i]? with
    | some x => { w with insps := lset w.insps i { x with rcd := noDeps x.rcd } }
    | none => w
  | .user e => match w.effs[e]? with
    | some x => { w with effs := lset w.effs e { x with rcd := noDeps x.rcd } }
    | none => w
  | _ => w

/-- Whether the effect `n` is destroyed. -/
def S.isDead (s : S P) (n : Nat) : Bool := ((s.nodes[n]?).map (·.dead)).getD false

/-- Whether the effect `n` is a root. -/
def S.isRoot (s : S P) (n : Nat) : Bool := decide ((s.nodes[n]?).map (·.kind) = some .root)

/-- [[Children]] of the effect `n`, in the order of their creation (sec-reactivity-effect-records). -/
def S.kids (s : S P) (n : Nat) : List Nat :=
  (List.range s.nodes.length).filter (fun a =>
    match s.nodes[a]? with
    | some nd => decide (nd.parent = some n) && !nd.dead
    | none => false)

/-! ### `$inspect` -/

/-- ValidateEffectCreation (sec-validateeffectcreation): the code of the runtime error, if the effect may not be
  created. `rx` is the active reaction. -/
def validate (c : Cur) (rx : Option RK) : Option String :=
  match c.ae, rx with
  | none, none => some "effect_orphan"
  | none, some _ => some "effect_in_unowned_derived"
  | some _, _ => if c.td then some "effect_in_teardown" else none

/-- A step of the evaluation on the server: an operation of the user (sec-inspect-rune-server). -/
def srvStep {α β : Type} (E : Env P) (m : M P α) (h : H P) (σ : Nat → SV P) (evs : List (Ev P))
    (f : α → H P → (Nat → SV P) → Except Err β × List (Ev P) × H P × (Nat → SV P)) :
    Except Err β × List (Ev P) × H P × (Nat → SV P) :=
  let r := (m h).exec (eqs E) σ
  match r.1 with
  | .ok a h' => let q := f a h' r.2.2; (q.1, evs ++ q.2.1, q.2.2)
  | .err e h' => (.error e, evs, h', r.2.2)

/-- `$inspect` during server rendering in development mode (inspect.server.with): the callback expression, the
  inspected expressions, and one call with `"init"` and the values, which are not copied; the plain form writes the
  values. -/
def srvInspect (C : Ctx P) (I : Inspect P) (w : W P) : Except Err (XJ P) × W P :=
  let i := w.insps.length
  let r : Except Err (XJ P) × List (Ev P) × H P × (Nat → SV P) :=
    if I.withType then
      srvStep C.E (C.E.fns I.inspector .undef []) w.h w.σ [.cbExpr i] fun fv h σ =>
        srvStep C.E I.thunk h σ [.thunk i] fun vs h σ =>
          match I.fnOf fv with
          | none => (.error .typeError, [], h, σ)
          | some f => srvStep C.E (C.E.fns f .undef (typeOf I true :: vs)) h σ [.call i f (typeOf I true :: vs) h] fun _ h σ =>
              (.ok .undef, [], h, σ)
    else
      srvStep C.E I.thunk w.h w.σ [.thunk i] fun vs h σ =>
        srvStep C.E (C.E.fns I.inspector .undef vs) h σ [.call i I.inspector vs h] fun _ h σ => (.ok .undef, [], h, σ)
  (r.1, { w with h := r.2.2.1, σ := r.2.2.2, trace := w.trace ++ r.2.1,
                 insps := w.insps ++ [(⟨I, false, ⟨[], w.cur, false⟩⟩ : Insp P)] })

/-- The value of `$inspect(...)` or `$inspect(...).with(...)` in every mode (sec-inspect-rune-client,
  sec-inspect-rune-server): in production nothing is evaluated; during server rendering the values are given to the
  inspector once; otherwise EvaluateInspect (sec-evaluateinspect), whose step 1 is ValidateEffectCreation and whose
  effect is a child of the current effect. If the first run throws, the effect is destroyed and the exception
  propagates (step 5.c of sec-createeffect). -/
def evalI (E : U P) (c : Cur) (I : Inspect P) (s : S P) : Except Err (XJ P) × S P :=
  if E.mode.dev = false then (.ok .undef, s)
  else if E.mode.server then
    let q := srvInspect E.C I s.w
    (q.1, { s with w := { q.2 with h := keep s.w.h q.2.h } })
  else match validate c s.w.h.rx with
    | some e => (.error (.rt e), s)
    | none =>
      let q := evalInspect E.C I s.w
      match q.1 with
      | .ok v => (.ok v, { s with w := q.2 }.push ⟨.insp s.w.insps.length, c.ae, false, none⟩)
      | .error e => (.error e, { s with w := unlink (.insp s.w.insps.length) q.2 })

/-! ### Programs -/

/-- A completion as an exception, if it is one. -/
def errOf {α : Type} : Except Err α → Option Err
  | .ok _ => none
  | .error e => some e

/-- The value undefined, or the exception (sec-reactivity-error-operations). -/
def undefOr : Option Err → Except Err (XJ P)
  | none => .ok .undef
  | some e => .error e

/-- Whether a completion is normal. -/
def isOk {α : Type} : Except Err α → Bool
  | .ok _ => true
  | .error _ => false

/-- The completion of a call whose body completed with `r`, after its label completed with `l`
  (sec-inspect-trace-runtime): the value of the body, or the exception of the label. -/
def labelled (r l : Except Err (XJ P)) : Except Err (XJ P) :=
  match l with
  | .ok _ => r
  | .error e => .error e

/-- Creates a user effect (sec-createusereffect), which has not run. -/
def newEffect (c : Cur) (b : Nat) (s : S P) : S P :=
  { s with w := { s.w with effs := s.w.effs ++ [(⟨b, ⟨[], s.w.cur, true⟩⟩ : Pkg06Props08.Eff P)] } }.push ⟨.user s.w.effs.length, c.ae, false, none⟩

/-- Destroys the effects `as` in order (sec-destroyeffect); an exception of a teardown function ends the caller. -/
def stopAll (d : Nat → Cur → S P → Option Err × S P) : List Nat → Cur → S P → Option Err × S P
  | [], _, s => (none, s)
  | a :: as, c, s => match d a c s with
    | (some e, s') => (some e, leave s s')
    | (none, s') => stopAll d as c (leave s s')

/-- The effects that the run of the `$inspect` number `i` from the system `w` destroys: those of its callback, if the
  callback is called and completes normally; `h` is the memory after it (sec-evaluateinspect). -/
def stops (E : U P) (i : Nat) (x : Insp P) (w : W P) (h : H P) : List Nat :=
  if (inspRun E.C i x.I x.initial (w.enter .eager) w.σ).done then E.K x.I.inspector x.initial h else []

/-- The eager effects `is` that are dirty run in order, as part of a Set (`runDirty`, sec-reactivity-effect-kinds). A
  callback can destroy effects, also its own and those that are still to run (inspect.destroy): the active effect is
  then that of the `$inspect`. -/
def notify (E : U P) (L : Low P) (td : Bool) : List Nat → S P → Option Err × S P
  | [], s => (none, s)
  | i :: is, s =>
    match s.w.insps[i]? with
    | none => notify E L td is s
    | some x =>
      if needs E.C.E s.w x.rcd then
        match (runInsp E.C i x s.w).1 with
        | some e => (some e, { s with w := (runInsp E.C i x s.w).2 })
        | none =>
          let s1 : S P := { s with w := (runInsp E.C i x s.w).2 }
          let d := stopAll L.destroy (stops E i x s.w s1.w.h) ⟨some (s.nodes.findIdx (fun nd => nd.kind = .insp i)), td⟩ s1
          match d.1 with
          | some e => (some e, d.2)
          | none => notify E L td is d.2
      else notify E L td is s

/-- An operation of a program (`opStep`, sec-set): `m`, and, if it changed a source, the eager effects. -/
def opS {α : Type} (E : U P) (L : Low P) (m : M P α) (c : Cur) (s : S P) : Except Err α × S P :=
  let q := Res.out ((m s.w.h).exec (eqs E.C.E) s.w.σ).1
  let s1 : S P := { s with w := after E.C.E m s.w }
  let r : Except Err α × S P :=
    if changes (eqs E.C.E) s.w.σ (m s.w.h) = [] ∨ s.w.deferred = true then (q, s1)
    else
      let d := notify E L c.td (List.range s.w.insps.length) s1
      (match d.1 with | none => q | some e => .error e, d.2)
  (r.1, { r.2 with w := { r.2.w with h := keep s.w.h r.2.w.h } })

/-- Runs a program (sec-inspect-rune-client) with the agent state `c`; `L` is what it calls. A traced function runs
  its body; in development mode on the client, if the body completes normally, the label is evaluated with
  Untracking true and the output is written (sec-inspect-trace-runtime). On the server `$effect`,
  `$effect.root` and `flushSync()` do nothing. -/
def runPg (E : U P) (L : Low P) : Pg P → Cur → S P → Except Err (XJ P) × S P
  | .done r, _, s => (r, s)
  | .op m k, c, s =>
    let q := opS E L m c s
    runPg E L (k q.1) c q.2
  | .say vs k, c, s => runPg E L k c { s with w := { s.w with trace := s.w.trace ++ [.say vs s.w.h] } }
  | .inspect I k, c, s =>
    let q := evalI E c I s
    runPg E L (k q.1) c q.2
  | .call b k, c, s =>
    let q := runPg E L b c s
    runPg E L (k q.1) c q.2
  | .traced b l k, c, s =>
    let q := runPg E L b c s.begin
    let s1 := q.2.log (.body s.calls (isOk q.1))
    if (E.mode.live && isOk q.1) = true then
      let t := runPg E L l c ((s1.log (.label s.calls)).untr true)
      let s2 := t.2.untr s1.w.h.untrack
      runPg E L (k (labelled q.1 t.1)) c (if isOk t.1 = true then s2.log (.out s.calls) else s2)
    else runPg E L (k q.1) c s1
  | .untracked b k, c, s =>
    let q := runPg E L b c (s.untr true)
    runPg E L (k q.1) c (q.2.untr s.w.h.untrack)
  | .scope root b k, c, s =>
    if (E.mode.server && root) = true then runPg E L (k (.ok 0)) c s
    else
      let n := s.nodes.length
      let q := runPg E L b ⟨some n, c.td⟩ (s.push ⟨if root then .root else .comp, none, false, none⟩).free
      match q.1 with
      | .ok _ => runPg E L (k (.ok n)) c ((leave s q.2).attach n c.ae)
      | .error e =>
        let d := L.destroy n c (leave s q.2)
        runPg E L (k (.error (d.1.getD e))) c (leave s d.2)
  | .unowned b k, c, s =>
    let q := runPg E L b ⟨none, c.td⟩ s.enterDer
    runPg E L (k q.1) c (leave s q.2)
  | .effect b k, c, s =>
    if E.mode.server = true then runPg E L (k (.ok .undef)) c s
    else match validate c s.w.h.rx with
      | some e => runPg E L (k (.error (.rt e))) c s
      | none => runPg E L (k (.ok .undef)) c (newEffect c b s)
  | .destroy n k, c, s =>
    if E.mode.server = true then runPg E L (k (.ok .undef)) c s
    else
      let d := L.destroy n c s
      runPg E L (k (undefOr d.1)) c (leave s d.2)
  | .flush k, c, s =>
    if E.mode.server = true then runPg E L (k (.ok .undef)) c s
    else
      let d := L.flush s
      runPg E L (k (undefOr d.1)) c (leave s d.2)
  | .later q k, c, s => runPg E L k c { s with micro := s.micro ++ [q] }

/-! ### Destruction -/

/-- RunTeardown (sec-runteardown) of the effect `n`: the teardown function is called once, with no active reaction
  and InTeardown true. -/
def tear (E : U P) (L : Low P) (n : Nat) (c : Cur) (s : S P) : Option Err × S P :=
  match (s.nodes[n]?).bind (·.td) with
  | none => (none, s)
  | some t =>
    let q := runPg E L (E.B t) ⟨c.ae, true⟩ (s.setTd n none).free
    (errOf q.1, leave s q.2)

/-- Step 2 of DestroyEffectChildren (sec-destroyeffectchildren) for the children `as`; `d` is DestroyEffect. -/
def killAll (d : Nat → Cur → S P → Option Err × S P) : List Nat → Cur → S P → Option Err × S P
  | [], _, s => (none, s)
  | a :: as, c, s =>
    if s.isRoot a then killAll d as c (s.detach a)
    else match d a c s with
      | (some e, s') => (some e, s')
      | (none, s') => killAll d as c s'

/-- DestroyEffect (sec-destroyeffect): the children, the dependencies, the teardown function, then
  [[Destroyed]]. -/
def destroyS (E : U P) (L : Low P) (n : Nat) (c : Cur) (s : S P) : Option Err × S P :=
  match s.nodes[n]? with
  | none => (none, s)
  | some nd =>
    if nd.dead then (none, s)
    else match killAll L.destroy (s.kids n) c s with
      | (some e, s1) => (some e, s1)
      | (none, s1) =>
        match tear E L n c { s1 with w := unlink nd.kind s1.w } with
        | (some e, s2) => (some e, s2)
        | (none, s2) => (none, s2.markDead n)

/-! ### Flushes -/

/-- The start of the run of the user effect number `e` (sec-runeffect, sec-updatereaction). -/
def S.enterEff (s : S P) (e : Nat) (x : Pkg06Props08.Eff P) : S P :=
  { s with w := { s.w with h := s.w.enter .effect, runs := s.w.runs + 1, reads := [], trace := s.w.trace ++ [.effect e]
                           effs := lset s.w.effs e ⟨x.body, ⟨[], s.w.cur, false⟩⟩ } }

/-- CommitDependencies (sec-commitdependencies) for the user effect number `e`, which has run from the state `s0`;
  the reads and the agent state of `s0` are restored. -/
def commitEff (s0 : S P) (e : Nat) (x : Pkg06Props08.Eff P) (dead : Bool) (s : S P) : S P :=
  leave s0 { s with w := { s.w with effs := lset s.w.effs e ⟨x.body, ⟨if dead then [] else s.w.reads, s.w.cur, false⟩⟩ } }

/-- RunEffect (sec-runeffect) of the user effect number `e`, whose effect in the tree is `n`: its children are
  destroyed, its teardown function is called, and then its function. If the effect was destroyed during the run, the
  teardown function of the run is called at once (step 8.b). -/
def runE (E : U P) (L : Low P) (n e : Nat) (x : Pkg06Props08.Eff P) (s : S P) : Option Err × S P :=
  match killAll L.destroy (s.kids n) ⟨some n, false⟩ s with
  | (some er, s1) => (some er, s1)
  | (none, s1) =>
    match tear E L n ⟨some n, false⟩ s1 with
    | (some er, s2) => (some er, s2)
    | (none, s2) =>
      if s2.isDead n then (none, s2)
      else
        let q := runPg E L (E.B x.body) ⟨some n, false⟩ (s2.enterEff e x)
        let s3 := (commitEff s2 e x (q.2.isDead n) q.2).setTd n (if isOk q.1 then E.T x.body else none)
        if (q.2.isDead n && isOk q.1) = true then tear E L n ⟨none, false⟩ s3
        else (errOf q.1, s3)

/-- The user effect of the tree with the number `n`, if it is not destroyed: its number in the system, its record. -/
def S.userAt (s : S P) (n : Nat) : Option (Nat × Pkg06Props08.Eff P) :=
  match s.nodes[n]? with
  | some ⟨.user e, _, false, _⟩ => (s.w.effs[e]?).map (fun x => (e, x))
  | _ => none

/-- Whether the user effect `n` of the tree has to run (sec-isdirty). -/
def S.due (C : Ctx P) (s : S P) (n : Nat) : Bool :=
  match s.userAt n with
  | some (_, x) => needs C.E s.w x.rcd
  | none => false

/-- One pass over the user effects (sec-runusereffects), in the order of their creation. -/
def pass (E : U P) (L : Low P) : List Nat → S P → Option Err × S P
  | [], s => (none, s)
  | n :: ns, s =>
    match s.userAt n with
    | some (e, x) =>
      if needs E.C.E s.w x.rcd then
        match runE E L n e x s with
        | (some er, s') => (some er, s')
        | (none, s') => pass E L ns s'
      else pass E L ns s
    | none => pass E L ns s

/-- Flush() (sec-flush): passes until no user effect is dirty. -/
def flushS (E : U P) (L : Low P) (s : S P) : Option Err × S P :=
  if (List.range s.nodes.length).any (s.due E.C) then
    match pass E L (List.range s.nodes.length) s with
    | (some e, s') => (some e, s')
    | (none, s') => L.flush s'
  else (none, s)

/-- `flushSync()` and DestroyEffect with `n` free resources of the host (sec-flush, sec-destroyeffect). -/
def lowN (E : U P) : Nat → Low P
  | 0 => ⟨fun s => (some .rangeError, s), fun _ _ s => (some .rangeError, s)⟩
  | n + 1 => ⟨flushS E (lowN E n), destroyS E (lowN E n)⟩

/-! ### The host -/

/-- What the host does (sec-reactivity-agent-state): it calls code (`code p`: `mount`, an event handler, a timer),
  runs the first microtask, or performs a flush. -/
inductive Task (P : Type) : Type 1 where
  | code (p : Pg P)
  | micro
  | flush

/-- One task: no effect is active and there is no active reaction (sec-reactivity-agent-state). An exception ends the
  task and nothing else. -/
def task (E : U P) (n : Nat) : Task P → S P → S P
  | .code p, s => (runPg E (lowN E n) p .top s.free).2
  | .micro, s => match s.micro with
    | [] => s
    | q :: qs => (runPg E (lowN E n) q .top { s with micro := qs }.free).2
  | .flush, s => if E.mode.server then s else ((lowN E n).flush s.free).2

/-- A history: the tasks in order. -/
def history (E : U P) (n : Nat) (ts : List (Task P)) (s : S P) : S P := ts.foldl (fun s t => task E n t s) s

/-- The state in which nothing exists, with the memory `h` and the values `σ` of the sources. -/
def S.init (h : H P) (σ : Nat → SV P) : S P := ⟨⟨h, σ, [], [], [], false, 0, [], []⟩, [], [], 0, []⟩

end SvelteReactivity.Pkg06Props09
