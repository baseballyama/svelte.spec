/-
  Annex D.1, package 07-reactivity-12: histories that satisfy the hypotheses of the theorems of
  `Pkg07Reactivity12Reqs.lean`.
-/
import SvelteReactivity.Pkg07Reactivity12Command

namespace SvelteReactivity.Pkg07Reactivity12.Ex

open SvelteReactivity
open SvelteReactivity.Pkg07Reactivity12

/-- Values are numbers; 0 stands for `undefined`. -/
def cf : Cfg Nat := ⟨0, fun a b => a == b⟩

/-- A number read from a source, or `k` applied to 0 if the read throws. -/
def rd (u : Bool) (i : Nat) (k : Nat → Prog Nat) : Prog Nat := .read u (.src i) fun r => match r with | .ok v => k v | _ => k 0

/-- `getAbortSignal()`, then `k`. -/
def sg (k : Nat → Prog Nat) : Prog Nat := .signal fun r => match r with | .ok s => k s | _ => .ret 0

/-- `$effect(p)`, then `k`. -/
def eff (p : Prog Nat) (k : Prog Nat) : Prog Nat := .mkEff .user p (fun _ => .ret 0) fun _ => k

/-- A run of the effect: it requests a signal. If source 0 is 0 or source 1 is not, it also reads source 1. Otherwise it creates a
  child with a signal and a teardown function, which logs 8, writes 1 to source 2, calls `flushSync()`, logs whether its
  signal is aborted, writes 1 to source 3, calls `flushSync()`, logs that again, and returns a teardown function, which
  logs 9. -/
def again : Prog Nat := rd false 0 fun a => rd true 1 fun b => sg fun s =>
  if a = 0 ∨ b ≠ 0 then rd false 1 fun _ => .ret 0
  else eff (sg fun _ => .retTd (.say 8 (.ret 0))) (.write false 2 1 fun _ => .flushSync fun _ => .aborted s fun x => .say (if x then 1 else 0)
    (.write false 3 1 fun _ => .flushSync fun _ => .aborted s fun y => .say (if y then 1 else 0) (.retTd (.say 9 (.ret 0)))))

/-- Root effect 0 with root effect 1, which has effect 2 (`again`); effect 3, which writes 10 to source 1 when source 2 is 1; and
  effect 4, which destroys root effect 1 when source 3 is `k`. -/
def setup (k : Nat) : Op Nat := .handler (.mkSrc 0 fun _ => .mkSrc 0 fun _ => .mkSrc 0 fun _ => .mkSrc 0 fun _ => .mkEff .root
  (.mkEff .root (eff again (.ret 0)) (fun _ => .ret 0) fun r =>
    eff (rd false 2 fun v => if v = 0 then .ret 0 else .write false 1 10 fun _ => .ret 0)
    (eff (rd false 3 fun v => if v = k then .stop (match r with | .ok e => e | _ => 9) (fun _ => .ret 0) else .ret 0) (.ret 0)))
  (fun _ => .ret 0) fun _ => .ret 0)

def wr (i v : Nat) : Op Nat := .handler (.write false i v fun _ => .ret v)

/-- Source 0 changes: effect 2 runs again, which leads to a run in its run. -/
def ops1 : List (Op Nat) := [setup 2, .flush, wr 0 1, .flush]
def ops2 : List (Op Nat) := [setup 1, .flush, wr 0 1, .flush]
/-- The effect runs again during its own run, and is not destroyed. -/
def nested : St Nat := hist cf 60 ops1
/-- The effect runs again during its own run, and is destroyed during it. -/
def destroyed : St Nat := hist cf 60 ops2

/-- `same_run`, `current_not_aborted`, `rerun_aborts`, `inner_aborted`, `child_aborted`, `teardown_after_abort`: run 5 of effect 2
  has signal 1; run 8, which is nested in it, has signal 3 and ends first. Signal 0 of run 2 is aborted before run 5, that of
  the child of run 5 before its teardown function (`td 5`) is called, and signal 3 when run 5 ends. Signal 1 is not aborted. -/
example : nested.log.drop 25 = [.rerun 2 .dirty, .abort 0 .rerun, .start 2 5 .dirty, .sig 5 (.eff 2) 1, .wrote 2 1, .rerun 5 .first,
      .start 5 6 .first, .sig 6 (.eff 5) 2, .fin 6, .done 6 (.eff 5), .rerun 3 .dirty, .start 3 7 .dirty, .wrote 1 10, .fin 7, .done 7 (.eff 3),
      .rerun 2 .dirty, .abort 2 (.kid 2 5), .kid 2 5, .destroying 5, .td 5, .say 8, .dead 5, .start 2 8 .dirty, .sig 8 (.eff 2) 3, .fin 8,
      .done 8 (.eff 2), .say 0, .wrote 3 1, .rerun 4 .dirty, .start 4 9 .dirty, .fin 9, .done 9 (.eff 4), .say 0, .fin 5, .abort 3 .over,
      .done 5 (.eff 2), .out none] ∧ nested.log.take 25 = destroyed.log.take 25 := by decide +kernel

/-- The hypothesis `hl` of the theorems, at the start of run 8, at the end of run 5, and where child 5 is destroyed; and
  their other hypotheses. -/
example : nested.log = nested.log.take 27 ++ .start 2 5 .dirty :: nested.log.drop 28 ∧
    nested.log = nested.log.take 60 ++ .done 5 (.eff 2) :: nested.log.drop 61 ∧
    nested.log = nested.log.take 42 ++ .kid 2 5 :: nested.log.drop 43 ∧ nested.log = nested.log.take 44 ++ .td 5 :: nested.log.drop 45 ∧
    .sig 2 (.eff 2) 0 ∈ nested.log.take 27 ∧ .done 2 (.eff 2) ∈ nested.log.take 27 ∧
    .sig 8 (.eff 2) 3 ∈ nested.log.take 60 ∧ .done 8 (.eff 2) ∈ nested.log.take 60 ∧
    .sig 6 (.eff 5) 2 ∈ nested.log.take 42 ∧ .done 6 (.eff 5) ∈ nested.log.take 42 ∧ .kid 2 5 ∈ nested.log.take 44 ∧
    .sig 5 (.eff 2) 1 ∈ nested.log.take 58 ∧ .fin 5 ∉ nested.log.take 58 := by decide +kernel

/-- `run_new`, `signal_in_run`, `nested_done`, `nested_aborted`: run 8 of effect 2 starts during run 5 of it. -/
example : ∃ k, nested.log = nested.log.take k ++ .start 2 8 .dirty :: nested.log.drop (k + 1) ∧ Began (nested.log.take k) 5 (.eff 2) ∧
    .done 5 (.eff 2) ∉ nested.log.take k ∧ nested.log = nested.log.take (k + 1) ++ .sig 8 (.eff 2) 3 :: nested.log.drop (k + 2) ∧
    Began (nested.log.take 60) 8 (.eff 2) :=
  ⟨47, by decide +kernel, ⟨.dirty, by decide +kernel⟩, by decide +kernel, by decide +kernel, ⟨.dirty, by decide +kernel⟩⟩

/-- `own_run_aborted` and `teardown_after_abort`: effect 2 is destroyed during its run 5. The signal of the nested run 8 is
  aborted at once, that of run 5 when the run ends, and then the teardown function that the run has returned is called. -/
example : destroyed.log.drop 53 = [.rerun 4 .dirty, .start 4 9 .dirty, .destroying 1, .abort 3 (.kid 1 2), .kid 1 2, .destroying 2,
      .dead 2, .dead 1, .fin 9, .done 9 (.eff 4), .say 0, .fin 5, .abort 1 .late, .done 5 (.eff 2), .td 2, .say 9, .out none] ∧
    destroyed.log = destroyed.log.take 66 ++ .done 5 (.eff 2) :: destroyed.log.drop 67 ∧ .dead 2 ∈ destroyed.log.take 66 ∧
    .sig 5 (.eff 2) 1 ∈ destroyed.log.take 66 := by decide +kernel

/-- A derived with a signal, which is evaluated twice. -/
def derived : St Nat := hist cf 40 [.handler (.mkSrc 0 fun _ => .mkDer (rd false 0 fun v => sg fun _ => .ret v) fun d =>
  .mkEff .root (eff (.read false (.der d) fun _ => .ret 0) (.ret 0)) (fun _ => .ret 0) fun _ => .ret 0), .flush, wr 0 1, .flush]

/-- `reevaluation_aborts`. -/
example : ∃ k, derived.log = derived.log.take k ++ .eval 0 3 :: derived.log.drop (k + 1) ∧ .sig 2 (.der 0) 0 ∈ derived.log.take k ∧
    .done 2 (.der 0) ∈ derived.log.take k := ⟨21, by decide +kernel⟩

/-- The state before the last flush. -/
def before (k : Nat) : St Nat := hist cf 60 [setup k, .flush, wr 0 1]

/-- `started_effect`, `started_derived`: effect 2 is there, and so is the derived. -/
example : ((before 1).effs 2).dead = false ∧ ((before 1).effs 2).tk = false ∧ 0 < derived.nd := by decide +kernel

/-- `signal_returns`: in the state in which the function of effect 2 is called. -/
example : Inv (view (startE 2 .dirty (before 1))) ∧ (⟨some 2, some (.eff 2), false, false⟩ : Pkg07Reactivity05.Ctx).ar = some (.eff 2) ∧
    shape (startE 2 .dirty (before 1)) = ((before 1).nr, .eff 2, false) :: shape (before 1) :=
  have h := started_effect 2 .dirty (before 1) (hist_inv _ _) (by decide +kernel) (by decide +kernel)
  ⟨h.1, rfl, h.2.1⟩

/-- Whether an operation has completed normally. -/
def ok (r : Res Nat) : Bool := match r.2 with | .ok _ => true | .error _ => false

/-- `child_abort_first`, `children_taken`, `rerun_children`, `destroy_children`: root effect 1 has the child 2, whose
  signal is 0; DestroyEffectChildren, RunEffect and DestroyEffect complete normally. -/
example : ((before 1).effs 1).kids = [2] ∧ ((before 1).effs 2).ctl = some 0 ∧ ((before 1).effs 2).kind = .user ∧
    ((before 1).effs 1).dead = false ∧ ((before 1).effs 1).tk = false ∧ ok (go cf 60 (.destroyL .top 1 [2]) (before 1)) = true ∧
    ok (go cf 60 (.runE .top 1 .dirty) (before 1)) = true ∧ ok (go cf 60 (.destroy .top 1) (before 1)) = true := by decide +kernel

/-- The state in which the function of effect 2 returns, if it is called in the state before the last flush. -/
def returned : Res Nat := go cf 60 (.exec (Pkg07Reactivity05.ctxE .top 2 .user) again) (startE 2 .dirty (before 1))

/-- `destroyed_during_run`: the function returns, the effect is destroyed, and the run has requested signal 1; and
  `endRun_dead` in the state after that. -/
example : ok returned = true ∧ (returned.1.effs 2).dead = true ∧ .sig 5 (.eff 2) 1 ∈ returned.1.log ∧
    (returned.1.runs.map fun F => (F.id, F.rx, F.ctl)) = [(5, .eff 2, some 1)] := by decide +kernel

/-- `aborted_iff`, for the signals of the two histories. -/
example : (List.range 4).map (fun s => (nested.sigs s).aborted) = [true, false, true, true] ∧
    (List.range 4).map (fun s => (destroyed.sigs s).aborted) = [true, true, true, true] := by decide +kernel

end SvelteReactivity.Pkg07Reactivity12.Ex
