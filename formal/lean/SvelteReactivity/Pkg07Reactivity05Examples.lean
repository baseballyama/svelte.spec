/-
  Annex D.1, package 07-reactivity-05: histories that satisfy the hypotheses of the theorems of
  `Pkg07Reactivity05History.lean`, `Pkg07Reactivity05Keep.lean`, `Pkg07Reactivity05Flush.lean` and
  `Pkg07Reactivity05Reqs.lean`.
-/
import SvelteReactivity.Pkg07Reactivity05Reqs

namespace SvelteReactivity.Pkg07Reactivity05.Ex

open SvelteReactivity
open SvelteReactivity.Pkg07Reactivity05

/-- Values are numbers; 0 stands for `undefined`. -/
def cf : Cfg Nat := ⟨0, fun a b => a == b⟩

/-- `getAbortSignal().addEventListener('abort', p)`, and then `k`. -/
def loud (p : Prog Nat) (k : Prog Nat) : Prog Nat := .signal fun r => match r with
  | .ok s => .listen s p k
  | _ => k

/-- Effect 3, which the derived creates: its signal logs 7 when it is aborted; it reads source 1; its teardown function
  logs the value of source 1. -/
def owned : Prog Nat := loud (.say 7 (.ret 0)) (.read false (.src 1) fun _ =>
  .retTd (.read false (.src 1) fun r => match r with | .ok v => .say v (.ret 0) | _ => .ret 0))

/-- Sources 0 (1), 1 (10) and 2 (0). Root effect 0 creates derived 0, which reads source 1 inside `untrack` and source 3, has
  a signal whose listener writes 5 to source 2, and creates effect 3; effect 1, which reads the derived while source
  0 is 1; and effect 2, which reads source 2. -/
def setup : Op Nat := .handler (.mkSrc 1 fun _ => .mkSrc 10 fun _ => .mkSrc 0 fun _ => .mkSrc 0 fun _ => .mkEff .root
  (.mkDer (.read false (.src 3) fun _ => loud (.write false 2 5 fun _ => .ret 0) (.mkEff .user owned (fun _ => .ret 0) fun _ => .ret 5)) fun d =>
    .mkEff .user (.read false (.src 0) fun r => match r with
      | .ok 1 => .read false (.der d) fun _ => .ret 0
      | _ => .ret 0) (fun _ => .ret 0) fun _ =>
    .mkEff .user (.read false (.src 2) fun _ => .ret 0) (fun _ => .ret 0) fun _ => .ret 0) (fun _ => .ret 0) fun _ => .ret 0)

def wr (i v : Nat) : Op Nat := .handler (.write false i v fun _ => .ret v)

/-- The derived is connected. -/
def connected : St Nat := steps cf 40 [setup, .flush] (init cf)

/-- The derived is disconnected, in the flush of a batch that changed source 1 too. -/
def disconnected : St Nat := steps cf 40 [wr 1 20, wr 0 2, .flush] connected

theorem connected_rest : Rest connected := steps_rest 40 _ ⟨init_inv cf, rfl⟩
theorem disconnected_rest : Rest disconnected := steps_rest 40 _ connected_rest

/-- What the flushes log. The disconnection aborts the signal of the derived, whose listener writes source 2 without an
  exception; then the teardown function of effect 3 sees the new value of source 1, its signal is aborted, and effect 2
  runs because of the write of the listener, before the flush ends. -/
example : connected.log = [.rerun 0 .first, .start 0 0 .first, .fin 0, .out none, .rerun 1 .first, .start 1 1 .first, .get 0, .connect 0,
      .renew 0 2, .eval 0 2, .sig 2 (.der 0) 0, .fin 2, .evald 0, .fin 1, .rerun 2 .first, .start 2 3 .first, .fin 3, .rerun 3 .first,
      .start 3 4 .first, .sig 4 (.eff 3) 1, .fin 4, .out none] ∧
    disconnected.log = connected.log ++ [.wrote 1 20, .out none, .wrote 0 2, .out none, .rerun 1 .dirty, .start 1 5 .dirty, .fin 5,
      .abort 0 (.disc 0), .disc 0, .wrote 2 5, .susp 3, .td 3, .say 20, .abort 1 (.susp 0 3), .say 7, .rerun 2 .dirty,
      .start 2 6 .dirty, .fin 6, .out none] := by decide +kernel

/-- The hypotheses of `disconnected_aborted`: the log up to and after the disconnection. -/
example : disconnected.log = disconnected.log.take 30 ++ .disc 0 :: disconnected.log.drop 31 ∧
    .sig 2 (.der 0) 0 ∈ disconnected.log.take 30 := by decide +kernel

/-- The hypotheses of `stale_read`, `stays_stale` and `evalD_calls`: the derived is `dirty` after the disconnection, also after
  a further write and flush, and the next read evaluates it although nothing that it read has changed. -/
example : (disconnected.ders 0).stale = true ∧ (disconnected.ders 0).clean = false ∧ 0 < disconnected.nd ∧ disconnected.evaluating 0 = false ∧
    disconnected.off (disconnected.ders 0).owner = false ∧ ((steps cf 40 [wr 1 30, .flush] disconnected).ders 0).stale = true ∧
    ((step cf 40 (.handler (.read false (.der 0) fun _ => .ret 0)) disconnected).log.drop disconnected.log.length) =
      [.get 0, .renew 0 7, .destroying 3, .dead 3, .eval 0 7, .sig 7 (.der 0) 2, .fin 7, .evald 0, .out none] := by decide +kernel

/-- The hypotheses of `disconnect_state`: the last reaction is removed. -/
example : (connected.ders 0).ctl = some 0 ∧
    (((delReact (.eff 1) 0 connected).ders 0).reacts.isEmpty && !(delReact (.eff 1) 0 connected).reading (.der 0)) = true := by decide +kernel

/-- Source 3 changes, and the derived is evaluated again. -/
def evaluated : St Nat := steps cf 40 [wr 3 1, .flush] connected

/-- `rerun_aborts`: the signal of the derived is aborted before the function is called. `reevaluation_keeps`: effect 3 is
  destroyed by the evaluation, its teardown function is called, and its signal (1) is not aborted. -/
example : (evaluated.log.drop connected.log.length) = [.wrote 3 1, .out none, .check 0, .renew 0 5, .destroying 3, .td 3, .say 10, .dead 3,
      .abort 0 .rerun, .eval 0 5, .wrote 2 5, .sig 5 (.der 0) 2, .fin 5, .evald 0, .rerun 2 .dirty, .start 2 6 .dirty, .fin 6,
      .rerun 4 .first, .start 4 7 .first, .sig 7 (.eff 4) 3, .fin 7, .out none] ∧
    (evaluated.effs 3).dead = true ∧ (evaluated.sigs 1).aborted = false ∧ (evaluated.sigs 0).aborted = true := by decide +kernel

/-- The hypotheses of `reevaluation_keeps` and `aborted_why`, and a case in which the first alternative holds. -/
example : .sig 4 (.eff 3) 1 ∈ connected.log ∧ (connected.sigs 1).aborted = false ∧ 0 < connected.nd ∧
    ((go cf 40 (.destroyOwned .top 0) connected).1.sigs 1).aborted = false ∧ ((go cf 40 (.destroyOwned .top 0) connected).1.effs 3).dead = true := by
  decide +kernel

/-- The hypotheses of `suspend_turn` and `suspend_all`; no function is running (`not_running_nil`). -/
example : (connected.effs 3).dead = false ∧ (connected.effs 3).td.isSome = true ∧ (connected.effs 3).ctl = some 1 ∧
    (connected.ders 0).owned = [3] ∧ connected.runs.length = 0 ∧ (suspB (go cf 40) .top 0 3 connected).2.isOk = true ∧
    (go cf 41 (.suspend .top 0 [3]) connected).2.isOk = true := by decide +kernel

/-- The hypotheses of `suspend_skip`: effect 2 has neither a teardown function nor a signal. -/
example : (connected.effs 2).td.isNone = true ∧ (connected.effs 2).ctl = none := by decide +kernel

/-- The agent state of the function of effect 1. -/
def reader : Ctx := ⟨some 1, some (.eff 1), false, false⟩

/-- Effect 2 is suspended. Derived 0 of this history has no signal, so the next read does not evaluate it. -/
def plain : St Nat := steps cf 40 [.handler (.mkSrc 1 fun _ => .mkEff .root (.mkDer (.mkEff .user owned (fun _ => .ret 0) fun _ => .ret 5) fun d =>
    .mkEff .user (.read false (.src 0) fun r => match r with
      | .ok 1 => .read false (.der d) fun _ => .ret 0
      | _ => .ret 0) (fun _ => .ret 0) fun _ => .ret 0) (fun _ => .ret 0) fun _ => .ret 0), .flush, wr 0 2, .flush] (init cf)

/-- The hypotheses of `read_resumes`, `reconnect_resumes`, `resume_all` and `resume_one`, and what they say: the function of the
  suspended effect 2 is called, that of the derived is not. -/
example : (plain.ders 0).conn = false ∧ plain.connected reader.ar = true ∧ (plain.ders 0).val.isSome = true ∧ 2 ∈ (plain.ders 0).owned ∧
    (plain.effs 2).susp = true ∧ (plain.effs 2).dead = false ∧ (go cf 40 (.get reader false (.der 0)) plain).2.isOk = true ∧
    (go cf 40 (.reconn reader 0) plain).2.isOk = true ∧ (go cf 40 (.resume reader 0 [2]) plain).2.isOk = true ∧
    ((steps cf 40 [wr 0 1, .flush] plain).log.drop plain.log.length) = [.wrote 0 1, .out none, .rerun 1 .dirty, .start 1 5 .dirty, .get 0,
      .connect 0, .connect 0, .rerun 2 (.resume 0), .start 2 6 (.resume 0), .sig 6 (.eff 2) 1, .fin 6, .connect 0, .fin 5,
      .out none] := by decide +kernel

/-- The hypotheses of `write_flushed` for effect 2, which depends on source 2, and of `flush_done`. -/
example : 2 < connected.ne ∧ connected.runs.length = 0 ∧ (connected.effs 2).deps = [⟨.src 2, connected.sver 2⟩] ∧ cf.eqv 5 (connected.sval 2) = false ∧
    (assignSrc cf false 2 5 connected).runs.length = 0 ∧ (go cf 40 .flush (assignSrc cf false 2 5 connected)).2.isOk = true ∧
    (connected.effs 2).kind = .user ∧ ((go cf 40 .flush (assignSrc cf false 2 5 connected)).1.effs 2).susp = false ∧
    ((go cf 40 .flush (assignSrc cf false 2 5 connected)).1.effs 2).dead = false := by decide +kernel

/-- A listener that is called while the function of a derived is running (`fire` between `callD` and `exec`): the write of
  the derived itself throws, that of the listener does not. -/
example : let st := steps cf 40 [.handler (.mkSrc 0 fun _ => .mkSrc 0 fun _ => .mkDer (.read false (.src 0) fun _ =>
      loud (.write false 1 5 fun r => match r with | .ok _ => .say 1 (.ret 0) | .error _ => .say 2 (.ret 0))
        (.write false 1 6 fun r => match r with | .error .unsafeMutation => .say 3 (.ret 0) | _ => .say 4 (.ret 0))) fun d =>
      .read false (.der d) fun _ => .write false 0 1 fun _ => .read false (.der d) fun _ => .ret 0)] (init cf)
    st.log.filter (fun x => match x with | .say _ | .wrote .. | .abort .. => true | _ => false) =
      [.say 3, .wrote 0 1, .abort 0 .rerun, .wrote 1 5, .say 1, .say 3] := by decide +kernel

/-- Effect 1 is running and has called `getAbortSignal()`. -/
def requested : St Nat :=
  let st := pushE 1 .dirty connected
  (go cf 2 (.exec (ctxE .top 1 .user) (.signal fun _ => .ret 0)) st).1

/-- The hypotheses of `current_not_aborted` and `signal_returns`. -/
example : .sig 5 (.eff 1) 2 ∈ requested.log ∧ .fin 5 ∉ requested.log ∧ (requested.sigs 2).aborted = false ∧
    (ctxE .top 1 .user).ar.isSome = true ∧ (pushE 1 .dirty connected).runs.length = 1 := by decide +kernel

theorem requested_inv : Inv requested := by
  have h1 : Mic cf false connected (pushE 1 .dirty connected) := by
    refine .pushE 1 .dirty (.inr (.inr connected_rest.2)) (by decide +kernel) ?_ (by decide +kernel)
    cases h : (connected.effs 1).td with
    | none => rfl
    | some p => have : (connected.effs 1).td.isNone = true := by decide +kernel
                rw [h] at this; cases this
  exact go_inv 2 (mic_inv h1 connected_rest.1) (fun _ => ⟨_, _, rfl, rfl, rfl⟩)

/-- `teardown_untracked` while a reaction is active: effect 1 is running and has read source 0; the destruction of the effects
  of derived 0 calls the teardown function of effect 3, which reads source 1; the reads of effect 1 stay the same. -/
example : let st := track (.src 0) (pushE 1 .dirty connected)
    st.runs.map (fun F => F.acc.map (·.1)) = [[.src 0]] ∧
    (go cf 40 (.destroyOwned .top 0) st).1.runs.map (fun F => F.acc.map (·.1)) = [[.src 0]] ∧
    (go cf 40 (.destroyOwned .top 0) st).1.log.drop st.log.length = [.destroying 3, .td 3, .say 10, .dead 3] := by decide +kernel

/-- The hypotheses of `inert_step`: the root effect is destroyed. -/
example : let st := step cf 40 (.handler (.stop 0 fun _ => .ret 0)) connected
    (st.ders 0).val.isSome = true ∧ st.off (st.ders 0).owner = true ∧ 0 < st.nd := by decide +kernel

/-- The last part of `inert_step`: a disconnection aborted the signal of the derived, and then its owner is destroyed. Every read
  returns the last value and gives the warning, although nothing that the derived read has changed. -/
example : let st := step cf 40 (.handler (.stop 0 fun _ => .ret 0)) disconnected
    let rd : Op Nat := .handler (.read false (.der 0) fun r => match r with | .ok v => .say v (.ret 0) | .error _ => .say 9 (.ret 0))
    (st.ders 0).conn = false ∧ (st.ders 0).deps ≠ [] ∧ (st.ders 0).stale = true ∧ st.off (st.ders 0).owner = true ∧
    (steps cf 40 [rd, rd] st).log.drop st.log.length = [.get 0, .inert 0, .say 5, .out none, .get 0, .inert 0, .say 5, .out none] := by
  decide +kernel

/-- The hypotheses of `self_step`, and what a program sees. -/
example : (pushD 0 connected).evaluating 0 = true ∧ (pushD 0 connected).off ((pushD 0 connected).ders 0).owner = false ∧
    (steps cf 40 [.handler (.mkDer (.read false (.der 0) fun r => match r with | .error .selfRef => .throw .selfRef | _ => .ret 1) fun d =>
      .read false (.der d) fun r => match r with | .error .selfRef => .say 1 (.ret 0) | _ => .say 2 (.ret 0))] (init cf)).log.getLast? = some (.out none) ∧
    (steps cf 40 [.handler (.mkDer (.read false (.der 0) fun r => match r with | .error .selfRef => .throw .selfRef | _ => .ret 1) fun d =>
      .read false (.der d) fun r => match r with | .error .selfRef => .say 1 (.ret 0) | _ => .say 2 (.ret 0))] (init cf)).log.contains (.say 1) = true := by
  decide +kernel

/-- Boundary 0 with a derived that throws 3, which an event handler reads later, and which would catch the exception. -/
def bounded : St Nat := steps cf 40 [.handler (.mkEff .bnd (.mkDer (.throw (.user 3)) fun _ => .ret 0)
  (fun x => match x with | .user v => .say v (.ret 0) | _ => .ret 0) fun _ => .ret 0)] (init cf)

/-- The hypotheses of `boundary_step`, and what it says: the boundary gets the exception, and the reader gets 0. -/
example : (bounded.effs 0).dead = false ∧ (bounded.effs 0).ran = true ∧ bounded.boundary 1 (some 0) = some 0 ∧ (bounded.ders 0).owner = some 0 ∧
    ((steps cf 40 [.handler (.read false (.der 0) fun r => match r with | .ok v => .say v (.ret 0) | .error _ => .say 9 (.ret 0)), .flush] bounded).log.drop
      bounded.log.length) = [.get 0, .renew 0 1, .eval 0 1, .fin 1, .caught 0 (.user 3), .evald 0, .say 0, .out none, .say 3, .out none] := by
  decide +kernel

/-- The hypotheses of `boundary_incomplete`: boundary 0 is still running when effect 1, a completed `$effect.pre`, owns a
  derived that throws 3; the code that reads the derived catches the exception, and the boundary gets nothing. -/
example : let st := steps cf 40 [.handler (.mkEff .bnd (.mkEff .pre (.mkDer (.throw (.user 3)) fun _ => .ret 0) (fun _ => .ret 0) fun _ =>
      .read false (.der 0) fun r => match r with | .error (.user v) => .say v (.ret 0) | _ => .say 9 (.ret 0)) (fun _ => .say 8 (.ret 0)) fun _ => .ret 0), .flush] (init cf)
    st.log = [.rerun 0 .first, .start 0 0 .first, .rerun 1 .first, .start 1 1 .first, .fin 1, .get 0, .renew 0 2, .eval 0 2, .fin 2, .evald 0,
      .say 3, .fin 0, .out none, .out none] := by decide +kernel

/-- Root effect 1 contains effect 2, which reads derived 0. The function of the derived requests a signal and, once source 0
  is 1, destroys the root, so that the derived is disconnected during its own run. -/
def selfCut : St Nat := steps cf 40 [.handler (.mkSrc 0 fun _ => .mkEff .root (.mkEff .root (.mkEff .user (.read false (.der 0) fun _ => .ret 0) (fun _ => .ret 0)
    fun _ => .ret 0) (fun _ => .ret 0) fun r => .mkDer (loud (.say 7 (.ret 0)) (.read false (.src 0) fun v => match v, r with
      | .ok 1, .ok e => .stop e fun _ => .say 1 (.ret 5)
      | _, _ => .ret 4)) fun _ => .ret 0) (fun _ => .ret 0) fun _ => .ret 0), .flush, wr 0 1, .flush] (init cf)

def readD : Op Nat := .handler (.read false (.der 0) fun r => match r with | .ok v => .say v (.ret 0) | .error _ => .ret 0)

/-- `disconnected_dirty` for the reason `cut`, and `stale_read`: the signal of the run is aborted when the run ends, not
  before; the derived has the value 5 and is `dirty`; the next read calls the function, the one after it does not. -/
example : (selfCut.log.filter fun x => match x with | .abort .. | .disc _ | .say _ | .fin _ | .evald _ | .eval .. => true | _ => false) =
      [.fin 1, .fin 0, .eval 0 3, .fin 3, .evald 0, .fin 2, .abort 0 .rerun, .eval 0 4, .say 7, .disc 0, .say 1, .fin 4, .abort 1 (.cut 0), .say 7, .evald 0] ∧
    (selfCut.ders 0).stale = true ∧ (selfCut.ders 0).clean = false ∧ (selfCut.ders 0).val.isSome = true ∧
    ((steps cf 40 [readD, readD] selfCut).log.drop selfCut.log.length).filter (fun x => match x with | .eval .. | .say _ => true | _ => false) =
      [.eval 0 5, .say 1, .say 5, .say 5] := by decide +kernel

/-- Effect 1 runs for the first time, reads source 1 and then derived 0, whose evaluation aborts a signal with a listener
  that writes 5 to source 1. -/
def lateWrite : St Nat := steps cf 40 [.handler (.mkSrc 0 fun _ => .mkSrc 0 fun _ => .mkEff .root (.mkDer (.read false (.src 0) fun _ =>
      loud (.write false 1 5 fun _ => .ret 0) (.ret 0)) fun _ => .ret 0) (fun _ => .ret 0) fun _ => .read false (.der 0) fun _ => .write false 0 1 fun _ =>
    .mkEff .root (.mkEff .user (.read false (.src 1) fun r => match r with
      | .ok v => .say v (.read false (.der 0) fun _ => .ret 0)
      | _ => .ret 0) (fun _ => .ret 0) fun _ => .ret 0) (fun _ => .ret 0) fun _ => .ret 0)] (init cf)

/-- `outdated_flushed` for a source written while the effect was running: the version that the first run read is recorded,
  so the effect is outdated after it, and the flush calls it again. -/
example : let y := (go cf 40 (.runE .top 2 .first) lateWrite).1
    y.runs.length = 0 ∧ (y.effs 2).deps.map (fun p => (p.sig, p.ver)) = [(.src 1, 0), (.der 0, 1)] ∧ y.sver 1 = 3 ∧ (go cf 40 .flush y).2.isOk = true ∧
    ((step cf 40 .flush lateWrite).log.drop lateWrite.log.length).filter (fun x => match x with | .say _ | .wrote .. => true | _ => false) =
      [.say 0, .wrote 1 5, .say 5] := by decide +kernel

end SvelteReactivity.Pkg07Reactivity05.Ex
