/-
  Annex D.9 (SvelteAsync), work package 92-annex-c-diagnostics-06: the async mode of the runtime, which
  gates `fork` and `hydratable` (diag.experimental_async_required.fork,
  diag.experimental_async_required.hydratable; sec-diagnostics-async-required, sec-async-runtime-mode).

  A runtime instance (`St`) has a flag for async mode, which only the loading of code that was compiled
  with `experimental.async` sets. A program (`Code`) of that instance loads modules, reads and
  writes state, runs code in effects and in renders, and calls `fork(fn)` and `hydratable(key, fn)`, where
  `fn` is again a program, which can do all of this too. What the calls do in async mode is taken from the
  models of these functions: `forkW` of `Pkg08Async05.lean` (Fork, sec-fork), and `hydratableSrv` and
  `hydratableCli` of `SvelteSSR/FullHydratable.lean` (sec-hydratable-server, sec-hydratable-client).

  Everything that happens is recorded in a trace: a module is loaded, a call is made, the call raises an
  error, the call calls its function. The theorems (`Pkg92AnnexCDiagnostics06Thm.lean`) are about the
  traces of all programs.
-/
import SvelteAsync.Pkg08Async05
import SvelteSSR.FullHydratable

namespace SvelteAsync.Pkg92AnnexCDiagnostics06

open SvelteAsync.Full.Pkg08Async03 (Comp)
open SvelteAsync.Full.Row08 (ErrO)
open SvelteAsync.Full.Pkg08Async05 (World Fn forkW flushW writeW forkCheck outside push)
open SvelteSSR.Hydratable (Ser Table hydratableSrv hydratableCli)

/-- The two runtimes (sec-diagnostics-async-required). -/
inductive Side where
  | client
  | server
  deriving DecidableEq, Repr

/-- What a call throws: the runtime errors of `fork` and `hydratable` (sec-fork, sec-hydratable), the
  error of the client functions that the server runtime does not provide (async.fork.server), or an
  exception of the program. `asyncRequired` is the error with the code `experimental_async_required`. -/
inductive Err (V : Type) where
  | asyncRequired
  | timing
  | unavailable
  | contextRequired
  | missingRequired
  | unserializable
  | user (v : V)
  deriving DecidableEq, Repr

/-- The code of a runtime error (sec-diagnostics-catalogue); `none` for an exception that has no code. -/
def Err.code {V : Type} : Err V → Option String
  | .asyncRequired => some "experimental_async_required"
  | .timing => some "fork_timing"
  | .unavailable => some "lifecycle_function_unavailable"
  | .contextRequired => some "server_context_required"
  | .missingRequired => some "hydratable_missing_but_required"
  | .unserializable => none
  | .user _ => none

/-- The two functions that async mode gates (sec-async-runtime-mode). -/
inductive Api where
  | fork
  | hydratable (key : String)
  deriving DecidableEq, Repr

/-- An event of a runtime instance. The calls are numbered by `c`.
  * `load async`: a file is loaded; `async` tells whether it was compiled with `experimental.async`. For a
    `.svelte.js` module compiled with the option, and no component, it is implementation-defined whether
    the runtime enters async mode (sec-annex-e-05-derived-effects): `load true` stands for a file that has
    this effect, so that the theorems hold for both choices;
  * `call c api rendering`: a call is made, during a render or not;
  * `raised c e`: the call throws the error `e` of its own;
  * `enter c`: the call calls its function;
  * `passed c e`: after the function was called, the call throws `e`: the exception of the function, or that
    of a result that is not serializable;
  * `returned c`: the call returns;
  * `warn code`: a runtime warning; `mark x`: the program does something that can be observed. -/
inductive Ev (V : Type) where
  | load (async : Bool)
  | call (c : Nat) (api : Api) (rendering : Bool)
  | raised (c : Nat) (e : Err V)
  | enter (c : Nat)
  | passed (c : Nat) (e : Err V)
  | returned (c : Nat)
  | warn (code : String)
  | mark (x : String)
  deriving DecidableEq, Repr

/-- Where code runs: in an effect, in a component that is mounted, in one that hydrates the output of a
  render whose hydratable table was transferred as `tr`, or in a component that is rendered on the server,
  by a render that is awaited or by a synchronous one (sec-rendercomponent). -/
inductive Place where
  | effect
  | mount
  | hydrate (tr : List (String × String))
  | render (awaited : Bool)

/-- The code of a program. The continuation of a call receives its result, or the exception that it
  throws, which it may catch. -/
inductive Code (V : Type) where
  | done (v : V)
  | throw (e : Err V)
  | mark (x : String) (k : Code V)
  | write (i : Nat) (v : V) (k : Code V)
  | read (i : Nat) (k : V → Code V)
  | flush (k : Code V)
  | load (async : Bool) (body : Code V) (k : Except (Err V) Unit → Code V)
  | within (p : Place) (body : Code V) (k : Except (Err V) Unit → Code V)
  | fork (fn : Code V) (k : Except (Err V) Nat → Code V)
  | hydratable (key : String) (fn : Code V) (k : Except (Err V) V → Code V)

variable {V : Type} [DecidableEq V] [Inhabited V] {R : Type}

/-- What does not change while a program runs: the component and the ECMAScript of the model of forks,
  the serialization of hydratable values, the runtime, and development mode. -/
structure Cfg (V R : Type) where
  P : Comp V
  J : ErrO R
  Z : Ser V String
  side : Side
  dev : Bool

/-- The surroundings of a piece of code: whether an effect is active, whether it runs in the function of a
  fork, whether a render is in progress, and whether the component hydrates, with the transferred
  table. -/
structure Env where
  eff : Bool := false
  inFork : Bool := false
  rendering : Bool := false
  hydrating : Bool := false
  tr : List (String × String) := []

/-- A runtime instance: whether it is in async mode (sec-async-runtime-mode), the number of the next call,
  the trace, the world of the state and of the forks, the writes of the function of a fork that runs, and
  the hydratable table of the current render, if there is one (sec-hydratable-server). -/
structure St (V R : Type) where
  asyncMode : Bool := false
  next : Nat := 0
  trace : List (Ev V) := []
  world : World V R
  fws : List (Nat × V) := []
  table : Option (Table V String) := none

/-- Record events. -/
def St.emit (s : St V R) (es : List (Ev V)) : St V R := { s with trace := s.trace ++ es }

/-- A file is loaded (sec-async-runtime-mode): code compiled in async mode puts the runtime in async
  mode, for the rest of the program; other code changes nothing. -/
def St.load (s : St V R) (async : Bool) : St V R :=
  { s.emit [.load async] with asyncMode := s.asyncMode || async }

/-- A call that throws the error `e` of its own. -/
def St.refuse (s : St V R) (api : Api) (env : Env) (e : Err V) : St V R :=
  { s.emit [.call s.next api env.rendering, .raised s.next e] with next := s.next + 1 }

/-- A call that returns without calling its function. -/
def St.answer (s : St V R) (api : Api) (env : Env) : St V R :=
  { s.emit [.call s.next api env.rendering, .returned s.next] with next := s.next + 1 }

/-- A call that emits the warnings `ws` and calls its function. -/
def St.start (s : St V R) (api : Api) (env : Env) (ws : List String) : St V R :=
  { s.emit (.call s.next api env.rendering :: (ws.map .warn ++ [.enter s.next])) with next := s.next + 1 }

/-- What a call of `fork` checks, in this order: the server runtime does not provide it
  (async.fork.server); async mode (sec-fork step 1); an active effect and the function of another fork
  (step 2, `forkCheck`). -/
def forkGate (C : Cfg V R) (env : Env) (s : St V R) : Option (Err V) :=
  if C.side = .server then some .unavailable
  else if s.asyncMode = false then some .asyncRequired
  else (forkCheck (V := V) env.eff env.inFork).map (fun _ => .timing)

/-- Step 3 of Fork: the pending changes are flushed; then its function runs, with no write yet. -/
def forkStart (C : Cfg V R) (env : Env) (s : St V R) : St V R :=
  { s.start .fork env [] with world := flushW C.P C.J s.world, fws := [] }

/-- The function of a fork that makes the writes `ws` and then ends as `r` tells. -/
def replay (r : Except (Err V) V) : List (Nat × V) → Fn V
  | [] => match r with
    | .ok _ => .done
    | .error _ => .throw .discarded
  | w :: ws => .write w.1 w.2 (replay r ws)

/-- Steps 4 to 7 of Fork (`forkW`), for the writes that the function of the call `c` has made and for
  how it ended: a fork object, which its time identifies, or the exception of the function. -/
def forkEnd (C : Cfg V R) (env : Env) (c : Nat) (old : List (Nat × V)) (r : St V R × Except (Err V) V) :
    St V R × Except (Err V) Nat :=
  let w := forkW C.P C.J env.eff r.1.world (replay r.2 r.1.fws)
  let s := { r.1 with world := w.1, fws := old }
  match r.2, w.2 with
  | .error e, _ => (s.emit [.passed c e], .error e)
  | .ok _, .ok n => (s.emit [.returned c], .ok n)
  | .ok _, .error _ => (s.emit [.raised c .timing], .error .timing)

/-- What a call of `hydratable` does first. -/
inductive Start (V : Type) where
  | raise (e : Err V)
  | value (v : V)
  | call (warnings : List String)

/-- The start of a call of `hydratable(key, fn)`: async mode is checked before anything else
  (sec-hydratable). In async mode the models of `hydratable` decide, with a placeholder for the result
  of `fn`, whether `fn` is called: on the client `hydratableCli` says so; on the server `fn` is not called
  without a current render, nor, in production, when the table has the key (sec-hydratable-server
  steps 1 and 3; that it is not called again in production is the choice of the reference, Annex E). -/
def hydStart (C : Cfg V R) (env : Env) (s : St V R) (key : String) : Start V :=
  if s.asyncMode = false then .raise .asyncRequired
  else match C.side with
    | .client =>
      match hydratableCli (E := Empty) C.Z C.dev env.hydrating env.tr key (.ok default) with
      | .ok v false _ => .value v
      | .ok _ true ws => .call ws
      | .missingRequired => .raise .missingRequired
      | .threw e => nomatch e
    | .server =>
      match s.table with
      | none => .raise .contextRequired
      | some t =>
        match t.find key, C.dev with
        | some ent, false => .value ent.value
        | _, _ => .call []

/-- The end of a call of `hydratable` whose function ended as `r` tells: on the client its result is that of
  the function; on the server `hydratableSrv` serializes it and adds the entry (sec-hydratable-server steps
  3 to 7). An entry that a call with the same key in the function has added meanwhile is replaced. -/
def hydEnd (C : Cfg V R) (c : Nat) (key : String) (old : Option (Table V String))
    (r : St V R × Except (Err V) V) : St V R × Except (Err V) V :=
  let out (s : St V R) : Except (Err V) V → St V R × Except (Err V) V
    | .ok v => (s.emit [.returned c], .ok v)
    | .error e => (s.emit [.passed c e], .error e)
  match C.side with
  | .client => out r.1 r.2
  | .server =>
    let had := (old.bind (·.find key)).isSome
    let t := (r.1.table.getD []).filter (fun e => had || decide (e.1 ≠ key))
    match hydratableSrv C.Z C.dev (some t) key r.2 with
    | .ok v t' _ => out { r.1 with table := some t' } (.ok v)
    | .threw e => out r.1 (.error e)
    | .unserializable => out r.1 (.error .unserializable)
    | .contextRequired => out r.1 (.error .contextRequired)

/-- The surroundings of code that runs at a place. A component is instantiated in an active effect; an
  effect is not part of a render. -/
def Env.at (env : Env) : Place → Env
  | .effect => { env with eff := true, rendering := false, hydrating := false, tr := [] }
  | .mount => { env with eff := true, rendering := true, hydrating := false, tr := [] }
  | .hydrate tr => { env with eff := true, rendering := true, hydrating := true, tr := tr }
  | .render _ => { env with rendering := true, hydrating := false, tr := [] }

/-- The state in which a render starts: an awaited one has a table of its own; a synchronous one keeps the
  current render (sec-hydratable-server). -/
def St.at (s : St V R) : Place → St V R
  | .render true => { s with table := some [] }
  | _ => s

/-- Run code. On the server, effects do not run, and `mount` and `hydrate` throw. -/
def Code.run (C : Cfg V R) : Code V → Env → St V R → St V R × Except (Err V) V
  | .done v, _, s => (s, .ok v)
  | .throw e, _, s => (s, .error e)
  | .mark x k, env, s => k.run C env (s.emit [.mark x])
  | .write i v k, env, s =>
    if env.inFork then
      k.run C env { s with fws := push C.P.A s.world.t.s.st.hist s.world.t.s.st.clock s.fws i v }
    else k.run C env { s with world := writeW C.P s.world i v }
  | .read i k, env, s =>
    if env.inFork then (k (outside C.P.A s.world.t.s.st.hist s.world.t.s.st.clock s.fws i)).run C env s
    else (k (s.world.val C.P i)).run C env s
  | .flush k, env, s =>
    if env.inFork then k.run C env s else k.run C env { s with world := flushW C.P C.J s.world }
  | .load async body k, env, s =>
    let r := body.run C {} (s.load async)
    (k (r.2.map fun _ => ())).run C env r.1
  | .within p body k, env, s =>
    match C.side, p with
    | .server, .effect => (k (.ok ())).run C env s
    | .server, .mount | .server, .hydrate _ => (k (.error .unavailable)).run C env s
    | _, _ =>
      let r := body.run C (env.at p) (s.at p)
      (k (r.2.map fun _ => ())).run C env { r.1 with table := match p with
        | .render true => s.table
        | _ => r.1.table }
  | .fork fn k, env, s =>
    match forkGate C env s with
    | some e => (k (.error e)).run C env (s.refuse .fork env e)
    | none =>
      let r := forkEnd C env s.next s.fws (fn.run C { env with inFork := true } (forkStart C env s))
      (k r.2).run C env r.1
  | .hydratable key fn k, env, s =>
    match hydStart C env s key with
    | .raise e => (k (.error e)).run C env (s.refuse (.hydratable key) env e)
    | .value v => (k (.ok v)).run C env (s.answer (.hydratable key) env)
    | .call ws =>
      let r := hydEnd C s.next key s.table (fn.run C env (s.start (.hydratable key) env ws))
      (k r.2).run C env r.1

/-- The trace of a program that a new runtime instance runs: nothing was loaded before
  (sec-diagnostics-async-required). -/
def traceOf (C : Cfg V R) (w : World V R) (p : Code V) : List (Ev V) := (p.run C {} { world := w }).1.trace

end SvelteAsync.Pkg92AnnexCDiagnostics06
