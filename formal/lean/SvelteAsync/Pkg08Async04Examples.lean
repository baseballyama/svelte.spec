/-
  Annex D.9 (SvelteAsync), work package 08-async-04: programs for which the hypotheses of the theorems of
  `Pkg08Async04*.lean` hold, and small runs of the machine (sec-annex-d-lean-checking).
-/
import SvelteAsync.Pkg08Async04Exe

namespace SvelteAsync.Full.Pkg08Async04.Examples

open SvelteReactivity (Sig Graph Prog)
open SvelteAsync (Rid)

/-- `{a + (await p1) + b}`, with `a` and `b` the sources 0 and 1 (async.expr.context-restored). -/
def own : List Stm := [.rd (.sig (.src 0)) .plain, .aw .watched 1, .rd (.sig (.src 1)) .plain]

/-- `{await f()}`, where `f` reads `a`, awaits and reads `b` (async.expr.function-not-restored). -/
def inFn (m : AwK) : List Stm := [.call [.rd (.sig (.src 0)) .plain, .aw m 1, .rd (.sig (.src 1)) .plain] .watched]

/-- `f` with a `for await` statement whose second call of `next` reads `b` (or its first call). -/
def inLoop (m : AwK) (first : Bool) : List Stm :=
  [.call [.loop m (if first then [[.rd (.sig (.src 1)) .plain], []] else [[], [.rd (.sig (.src 1)) .plain]]) []] .watched]

/-- A component that shows the async signal with the code `p` (sec-async). -/
def comp (p : List Stm) : Cmp Int :=
  { g := { fn := fun _ => .pure 0, eff := fun _ => .done, nEff := 0 }, init := fun i => if i = 0 then 1 else 10
    n := 1, prog := fun _ => codeF p, tags := [.read (.asy 0) .pure], dev := true }

/-- Run inputs, the first one first. -/
def run (c : Cmp Int) (l : List (Op Int)) : St Int := l.foldl (step c) (mounted c)

theorem run_reach (c : Cmp Int) (l : List (Op Int)) : Reach c (run c l) := by
  have : ∀ (l : List (Op Int)) (S : St Int), Reach c S → Reach c (l.foldl (step c) S) := by
    intro l
    induction l with
    | nil => exact fun _ h => h
    | cons o l ih => exact fun S h => ih _ (.step o h)
  exact this l _ .mount

/-- The first evaluation of a component. -/
def ev (S : St Int) (e : Nat) : Option (List (Key × Int) × Nat × Option Int) :=
  (S.evs[e]?).map (fun p => (p.2.deps, p.2.warns, match p.2.out with
    | some (.ok v) => some v
    | _ => none))

/-! ## Dependencies -/

-- `a` and `b` are dependencies: a write of `b`, read after the await, evaluates the expression again,
-- and the new value shows when the new evaluation has finished (`derived_rerun`, `context_restored_rerun`)
#guard ev (run (comp own) [.resume 0 0 (.ok 5)]) 0 = some ([(.sig (.src 0), 1), (.sig (.src 1), 10)], 0, some 16)
#guard (run (comp own) [.resume 0 0 (.ok 5), .update [(1, 20)]]).evs.length = 2
#guard (match dom (comp own) (run (comp own) [.resume 0 0 (.ok 5), .update [(1, 20)]]) with | some (.ok l) => l | _ => []) = [16]
#guard (match dom (comp own) (run (comp own) [.resume 0 0 (.ok 5), .update [(1, 20)], .resume 1 0 (.ok 5)]) with
  | some (.ok l) => l | _ => []) = [26]

/-- The hypotheses of `derived_rerun`, for a dependency read after an await. -/
example : let S := run (comp own) [.resume 0 0 (.ok 5)]
    S.shown 0 = some 0 ∧ ∃ x, S.evs[0]? = some (0, x) ∧ (Key.sig (.src 1), 10) ∈ x.deps ∧
      vals (comp own) (ownSrc S.done { ids := [S.clock], ws := stamp S.clock [(1, 20)] }) (.src 1) ≠ 10 :=
  ⟨rfl, _, rfl, by decide, by decide⟩

/-- The hypotheses of `context_restored`: the read of `b` in the code of the expression, after an await. -/
example : ∃ e, Runs true (codeF own) e ∧
    ∃ t2 t1, e.tr = t2 ++ (0, .rd (.sig (.src 1)) .plain 10) :: t1 ∧ OwnAwait t1 := by
  let W : World Int := { view := fun s => if s = .sig (.src 0) then 1 else 10, glob := fun _ => 0, id := ⟨0, 0, 0⟩, dev := true }
  exact ⟨resume W 0 (.ok 5) (start W (codeF own)), .resume W 0 _ rfl (.start W rfl), [], _, rfl, ⟨_, _, List.mem_cons_self⟩⟩

-- in a called function, `a` is a dependency and `b` is not: a write of `b` evaluates nothing
-- (`function_not_restored_update`), and the read of `b` warns once
#guard ev (run (comp (inFn .watched)) [.resume 0 1 (.ok 5), .resume 0 0 (.ok 0)]) 0 = some ([(.sig (.src 0), 1)], 1, some 16)
#guard (run (comp (inFn .watched)) [.resume 0 1 (.ok 5), .resume 0 0 (.ok 0), .update [(1, 20)]]).evs.length = 1
#guard (run (comp (inFn .watched)) [.resume 0 1 (.ok 5), .resume 0 0 (.ok 0), .update [(0, 2)]]).evs.length = 2

/-- The hypotheses of `function_not_restored_update`: the only read of the changed state is in a
  function after its await. -/
example : let S := run (comp (inFn .watched)) [.resume 0 1 (.ok 5), .resume 0 0 (.ok 0)]
    S.bs = [] ∧ S.shown 0 = some 0 ∧ ∃ x, S.evs[0]? = some (0, x) ∧
      ∃ t2 t1, x.tr = t2 ++ (1, .rd (.sig (.src 1)) .plain 10) :: t1 ∧ InFunctionAfter Lab.isAw t1 1 :=
  ⟨rfl, rfl, _, rfl, [_], _, rfl, lost_aw (by decide) List.mem_cons_self⟩

/-- `{(await p1) + b + (await p2)}`: an evaluation that has not read `b` yet when `b` changes again. -/
def late : List Stm := [.aw .watched 1, .rd (.sig (.src 1)) .plain, .aw .watched 2]

-- the second update starts no evaluation while the one of the first update waits at its first await (the
-- second alternative of `update_starts`), and both updates show together with the last value; once it
-- has read `b`, the second update starts one
#guard (run (comp late) [.resume 0 0 (.ok 0), .resume 0 0 (.ok 0), .update [(1, 20)], .update [(1, 30)]]).evs.length = 2
#guard (match dom (comp late) (run (comp late) [.resume 0 0 (.ok 0), .resume 0 0 (.ok 0), .update [(1, 20)], .update [(1, 30)],
  .resume 1 0 (.ok 0), .resume 1 0 (.ok 0)]) with | some (.ok l) => l | _ => []) = [30]
#guard (run (comp late) [.resume 0 0 (.ok 0), .resume 0 0 (.ok 0), .update [(1, 20)], .resume 1 0 (.ok 0), .update [(1, 30)]]).evs.length = 3

/-! ## Async deriveds that read others -/

/-- `let a0 = $derived(b + (await p1)); let a1 = $derived((await p2) + a0)`, shown as `{a0 + a1}`: `a1` reads
  `a0` after its await (async.derived.rerun). -/
def chain : Cmp Int :=
  { comp own with n := 2, prog := fun j => codeF (if j = 0 then [.rd (.sig (.src 1)) .plain, .aw .watched 1] else [.aw .watched 2, .rd (.asy 0) .plain])
                  after := id, tags := [sumTag [.asy 0, .asy 1] 0] }

/-- The values that the content shows. -/
def shows (c : Cmp Int) (S : St Int) : List Int := match dom c S with
  | some (.ok l) => l
  | _ => []

/-- The inputs of the first render of `chain`: the second derived is created when the first has a value. -/
def chain0 : List (Op Int) := [.resume 0 0 (.ok 0), .resume 1 0 (.ok 0)]

#guard (mounted chain).evs.length = 1
#guard shows chain (run chain chain0) = [20]
-- the change of `b` evaluates only `a0`; its new value evaluates `a1`, in the same batch; the content
-- shows both new values together
#guard (run chain (chain0 ++ [.update [(1, 20)]])).evs.map (·.1) = [0, 1, 0]
#guard (run chain (chain0 ++ [.update [(1, 20)], .resume 2 0 (.ok 0)])).evs.map (·.1) = [0, 1, 0, 1]
#guard shows chain (run chain (chain0 ++ [.update [(1, 20)], .resume 2 0 (.ok 0)])) = [20]
#guard shows chain (run chain (chain0 ++ [.update [(1, 20)], .resume 2 0 (.ok 0), .resume 3 0 (.ok 0)])) = [40]

/-- The hypotheses of `async_dependency`. -/
example : let S := run chain (chain0 ++ [.update [(1, 20)], .resume 2 0 (.ok 0)])
    ∃ b x, S.bs = [] ++ b :: [] ∧ S.shown 1 = some 1 ∧ S.evs[1]? = some (1, x) ∧ (Key.asy 0, 10) ∈ x.deps ∧ b.last 0 = some 2 ∧
      okVal (outAt S.evs 2) ≠ 10 :=
  ⟨_, _, rfl, rfl, rfl, by decide, rfl, by decide⟩

/-! ## Warnings -/

-- an ignored await (async.warn.reactivity-loss-ignore), an await of a module that is not compiled
#guard ev (run (comp (inFn .ignored)) [.resume 0 1 (.ok 5), .resume 0 0 (.ok 0)]) 0 = some ([(.sig (.src 0), 1)], 0, some 16)
#guard ev (run (comp (inFn .foreign)) [.resume 0 1 (.ok 5), .resume 0 0 (.ok 0)]) 0 = some ([(.sig (.src 0), 1)], 0, some 16)

/-- Resume the evaluation until it has finished. -/
def fin (p : List Stm) : Option (List (Key × Int) × Nat × Option Int) := ev (run (comp p) ((List.replicate 12 (List.range 12)).flatten.map (.resume 0 · (.ok 0)))) 0

-- `for await` (async.warn.reactivity-loss-for-await, async.warn.reactivity-loss-for-await-ignore): the
-- second call of `next` warns, the first one is tracked, and in a covered statement neither does
#guard fin (inLoop .watched false) = some ([], 1, some 10)
#guard fin (inLoop .watched true) = some ([(.sig (.src 1), 10)], 0, some 10)
#guard fin (inLoop .ignored false) = some ([], 0, some 10)
-- after a marked await of the function the first call of `next` warns, with the comment or without; an
-- await in `next` is not covered by the comment
#guard fin [.call [.aw .watched 1, .loop .ignored [[.rd (.sig (.src 1)) .plain]] []] .watched] = some ([], 1, some 10)
#guard fin [.call [.loop .ignored [[.aw .watched 1, .rd (.sig (.src 1)) .plain]] []] .watched] = some ([], 1, some 10)
#guard fin [.call [.aw .watched 1, .loop .watched [[.rd (.sig (.src 1)) .plain]] []] .watched] = some ([], 1, some 10)
-- a dependency does not warn, two reads warn once, `untrack` does not warn
#guard fin [.rd (.sig (.src 1)) .plain, .call [.aw .watched 1, .rd (.sig (.src 1)) .plain] .watched] = some ([(.sig (.src 1), 10)], 0, some 20)
#guard fin [.call [.aw .watched 1, .rd (.sig (.src 1)) .plain, .rd (.sig (.src 0)) .plain] .watched] = some ([], 1, some 11)
#guard fin [.call [.aw .watched 1, .rd (.sig (.src 1)) .untracked, .rd (.sig (.src 1)) .flushing] .watched] = some ([], 0, some 20)

/-- The hypotheses of `for_await_warns` hold for the second call of `next` of a statement whose body awaits:
  thread `1` is the function, `2` and `3` are the calls of `next`. -/
example : let W : World Int := { view := fun _ => 1, glob := fun _ => 10, id := ⟨0, 0, 0⟩, dev := true }
    let p := codeF [.call [.loop .watched [[], [.rd (.sig (.src 1)) .plain]] [.aw .watched 1]] .watched]
    let e := resume W 1 (.ok 0) (resume W 1 (.ok 0) (start W p))
    Runs true p e ∧ e.warns = 1 ∧ ∃ w b t a, e.tr = w ++ (3, .rd (.sig (.src 1)) .plain 10) ::
      ([] ++ (1, .spawn 3) :: (1, .mark (.iter .watched)) :: (b ++ (1, .aw .watched a) :: t)) :=
  ⟨.resume _ _ _ rfl (.resume _ _ _ rfl (.start _ rfl)), rfl, [], [(1, .aw .watched (.ok 0)), (1, .mark .body)], _, _, rfl⟩

/-! ## Concurrent functions and errors -/

-- `await Promise.all([f(), g()])`: both functions run at the same time, what they read before their
-- first await (`a`) is a dependency and what they read after it (`b`) is not, and one warning is emitted
def both : List Stm := [.all [[.rd (.sig (.src 0)) .plain, .aw .watched 1, .rd (.sig (.src 1)) .plain], [.aw .watched 2, .rd (.sig (.src 1)) .plain]] .watched]
#guard fin both = some ([(.sig (.src 0), 1)], 1, some 21)
#guard (run (comp both) ((List.range 6).flatMap (fun _ => [.resume 0 1 (.ok 0), .resume 0 2 (.ok 0), .resume 0 0 (.ok 0)]) ++
  [.update [(1, 20)]])).evs.length = 1

-- a call whose promise is awaited after other awaits, or never: `b`, which the expression itself reads
-- while the function is running, is a dependency; the read of the function after its await is not, and
-- warns, also when the evaluation has finished
#guard fin [.start [.aw .watched 1, .rd (.sig (.src 0)) .plain], .aw .watched 2, .rd (.sig (.src 1)) .plain, .wait 0 .watched] =
  some ([(.sig (.src 1), 10)], 1, some 11)
#guard fin [.start [.aw .watched 1, .rd (.sig (.src 0)) .plain], .rd (.sig (.src 1)) .plain] = some ([(.sig (.src 1), 10)], 1, some 10)
-- the dependencies are those at the time of the read
#guard fin [.start [.aw .watched 1, .rd (.sig (.src 1)) .plain], .rd (.sig (.src 1)) .plain] = some ([(.sig (.src 1), 10)], 0, some 10)
-- a function that is running while its caller passes a covered await is not covered by it
#guard fin [.call [.start [.aw .watched 1, .rd (.sig (.src 1)) .plain], .aw .ignored 1, .wait 0 .watched] .watched] = some ([], 1, some 10)
#guard fin [.call [.aw .ignored 1, .start [.aw .watched 1, .rd (.sig (.src 1)) .plain], .wait 0 .watched] .watched] = some ([], 0, some 10)

-- after a rejected await, in a `catch` of the function, the context is lost as well
#guard ev (run (comp [.call [.tryc [.aw .watched 1] [.rd (.sig (.src 1)) .plain]] .watched]) [.resume 0 1 (.error "x"), .resume 0 0 (.ok 0)]) 0 =
  some ([], 1, some 10)

/-! ## Errors -/

/-- The error of an evaluation. -/
def err (S : St Int) : Option String := match dom (comp []) S with
  | some (.error e) => some e
  | _ => none

-- `getAbortSignal()` after an await of the expression, after an await of a called function, and before
-- (async.abort.after-await, `abort_after_await`)
#guard err (run (comp [.aw .watched 1, .rd (.sig (.src 0)) .plain, .sig]) [.resume 0 0 (.ok 5)]) = some "get_abort_signal_after_await"
#guard err (run (comp [.call [] .watched, .call [.sig] .watched]) [.resume 0 0 (.ok 0), .resume 0 0 (.ok 0)]) = some "get_abort_signal_after_await"
#guard err (run (comp [.call [.aw .watched 1, .sig] .watched]) [.resume 0 1 (.ok 0), .resume 0 0 (.ok 0)]) = some "get_abort_signal_outside_reaction"
#guard err (run (comp [.sig, .aw .watched 1]) [.resume 0 0 (.ok 0)]) = none
-- caught, also in a called function: the error is that of the call, and the evaluation goes on
#guard fin [.call [.aw .watched 1, .tryc [.sig] [.rd (.sig (.src 0)) .plain]] .watched, .tryc [.sig] [.rd (.sig (.src 1)) .plain]] =
  some ([(.sig (.src 1), 10)], 1, some 11)

/-- The hypotheses of `abort_after_await_fails`: an evaluation at its own await, whose code then reads
  state and calls `getAbortSignal()`. -/
example : ∃ (W : World Int) (e : E Int), Runs true (codeF [.aw .watched 1, .rd (.sig (.src 0)) .plain, .sig]) e ∧
    ∃ m x k, e.code 0 = some (.await m x k) ∧ CallsSignal W.view (k (.ok 5)) :=
  let W : World Int := { view := fun _ => 1, glob := fun _ => 0, id := ⟨0, 0, 0⟩, dev := true }
  ⟨W, _, .start W rfl, _, _, _, rfl, fun _ => rfl⟩

-- an effect after an await of a called function (async.script.function-context-lost,
-- `function_context_lost`), before its first await, and in the script itself after an await
#guard err (run (comp [.call [.use .effect, .aw .watched 1, .use .effect] .watched]) [.resume 0 1 (.ok 0), .resume 0 0 (.ok 0)]) = some "effect_orphan"
#guard err (run (comp [.call [.aw .watched 1, .use .context] .watched]) [.resume 0 1 (.ok 0), .resume 0 0 (.ok 0)]) = some "lifecycle_outside_component"
#guard ((run (comp [.call [.use .effect, .aw .watched 1] .watched, .use .effect]) [.resume 0 1 (.ok 0), .resume 0 0 (.ok 0)]).evs.map
  (·.2.effs)) = [2]

-- caught in the function
#guard fin [.call [.aw .watched 1, .tryc [.use .effect] [.aw .watched 2]] .watched] = some ([], 0, some 0)

/-- The hypotheses of `function_context_lost`. -/
example : let W : World Int := { view := fun _ => 1, glob := fun _ => 0, id := ⟨0, 0, 0⟩, dev := true }
    let p := codeF [.call [.use .effect, .aw .watched 1, .use .effect] .watched]
    let e := resume W 1 (.ok 0) (start W p)
    Runs true p e ∧ e.effs = 1 ∧ ∃ t2 t1 m x, e.tr = t2 ++ (1, .use .effect (.error "effect_orphan")) :: t1 ∧ (1, .aw m x) ∈ t1 :=
  ⟨.resume _ _ _ rfl (.start _ rfl), rfl, [], _, _, _, rfl, List.mem_cons_self⟩

/-! ## Waterfalls -/

/-- Two async deriveds, `a` shown and `b` (async.warn.waterfall). -/
def two (shown : List Key) : Cmp Int :=
  { comp own with n := 2, prog := fun j => codeF [.rd (.sig (.src 0)) .plain, .aw .watched (j : Int)], tags := [sumTag shown 0] }

/-- The warnings `await_waterfall` of a list of inputs, the first one first. -/
def falls (c : Cmp Int) (l : List (WOp Int)) : List Nat := (wrun c (fun _ => true) l.reverse).warned

-- the first derived resolves while the second one is pending: it is not read before the timer task
#guard falls (two [.asy 0, .asy 1]) [.op (.resume 0 0 (.ok 0)), .timer] = [0]
#guard falls (two [.asy 0, .asy 1]) [.op (.resume 0 0 (.ok 0)), .timer, .timer, .op (.resume 1 0 (.ok 0)), .timer] = [0]
-- both resolve before the timer task, and the template reads them
#guard falls (two [.asy 0, .asy 1]) [.op (.resume 0 0 (.ok 0)), .op (.resume 1 0 (.ok 0)), .timer] = []
-- no template expression reads the second one
#guard falls (two [.asy 0]) [.op (.resume 0 0 (.ok 0)), .op (.resume 1 0 (.ok 0)), .timer] = [1]
#guard falls (two [.asy 0]) [.op (.resume 0 0 (.ok 0)), .op (.resume 1 0 (.ok 0)), .peek 1, .timer] = []
-- another async derived reads the first one, in the code before its await
#guard falls { chain with prog := fun j => codeF (if j = 0 then [.aw .watched 1] else [.rd (.asy 0) .plain, .aw .watched 2]) } [.op (.resume 0 0 (.ok 0)), .timer] = []
#guard falls chain [.op (.resume 0 0 (.ok 0)), .timer] = [0]
-- a new value in a fork; and the value that the derived already has
#guard falls (two [.asy 0, .asy 1]) [.op (.resume 0 0 (.ok 0)), .op (.resume 1 0 (.ok 0)), .op (.fork [(0, 7)]), .op (.resume 2 0 (.ok 0)),
  .timer] = [0]
#guard falls (two [.asy 0, .asy 1]) [.op (.resume 0 0 (.ok 0)), .op (.resume 1 0 (.ok 0)), .op (.fork [(0, 7)]), .op (.resume 2 0 (.ok (-6))),
  .timer] = []

end SvelteAsync.Full.Pkg08Async04.Examples
