/-
  Annex D.1, package 05-derived-effects-04: histories that satisfy the hypotheses of the theorems of
  `Pkg05DerivedEffects04Reqs.lean`, `Pkg05DerivedEffects04Owned.lean`, `Pkg05DerivedEffects04Flush.lean` and
  `Pkg05DerivedEffects04Why.lean`.
-/
import SvelteReactivity.Pkg05DerivedEffects04Why

namespace SvelteReactivity.Pkg05DerivedEffects04.Ex

open SvelteReactivity
open SvelteReactivity.Pkg05DerivedEffects04

/-- Values are numbers; 0 stands for `undefined`. -/
def cf : Cfg Nat := ⟨0, fun a b => a == b⟩

/-- The effect that the derived creates: it reads source 0 and, if `t`, returns a teardown function that logs 9. -/
def owned (t : Bool) : Prog Nat := .read false (.src 0) (fun _ => if t then .retTd (.say 9 (.ret 0)) else .ret 0)

/-- Sources 0 and 1; a root effect (0) that creates derived 0, which creates the owned effect (2), and an effect (1)
  that reads the derived while source 1 is 1. -/
def setup (t : Bool) : Op Nat :=
  .handler (.mkSrc 1 fun _ => .mkSrc 1 fun _ => .mkEff .root
    (.mkDer (.mkEff .user (owned t) fun _ => .ret 5) fun d => .mkEff .user (.read false (.src 1) fun r => match r with
      | .ok 1 => .read false (.der d) fun _ => .ret 0
      | _ => .ret 0) fun _ => .ret 0) fun _ => .ret 0)

def wr (i v : Nat) : Op Nat := .handler (.write false i v fun _ => .ret v)

/-- The derived is connected. -/
def connected (t : Bool) : St Nat := steps cf 40 [setup t, .flush] (init cf)

/-- The derived has been disconnected. -/
def disconnected (t : Bool) : St Nat := steps cf 40 [setup t, .flush, wr 1 2, .flush] (init cf)

theorem connected_rest (t : Bool) : Rest (connected t) := (steps_ok 40 _ _ (init_rest cf)).2
theorem disconnected_rest (t : Bool) : Rest (disconnected t) := (steps_ok 40 _ _ (init_rest cf)).2

/-- What the disconnection and a connection log, with and without a teardown function. -/
example : ((disconnected true).log.drop (connected true).log.length) =
    [.wrote 1 2, .out none, .rerun 1, .start 1 4, .track 4 (.src 1), .disc 0, .td 2, .say 9, .ended 1 4 false, .out none] := by decide +kernel

example : ((steps cf 40 [wr 1 1, .flush] (disconnected true)).log.drop (disconnected true).log.length) =
    [.wrote 1 1, .out none, .rerun 1, .start 1 5, .track 5 (.src 1), .track 5 (.der 0), .connect 0, .connect 0, .rerun 2, .start 2 6,
      .track 6 (.src 0),
      .ended 2 6 true, .ended 1 5 false, .out none] := by decide +kernel

/-- The hypotheses of `disconnect_suspends`, `suspend_off` and `suspend_turn`. -/
example : 0 ∉ (connected true).recs ∧ ((delReact (.eff 1) 0 (connected true)).ders 0).reacts.isEmpty = true ∧
    (connected true).reading (.der 0) = false ∧ 2 ∈ ((connected true).ders 0).owned ∧ ((connected true).effs 2).td.isSome = true ∧
    (go cf 41 (.drop .top (.eff 1) [.der 0]) (connected true)).2.isOk = true ∧
    (go cf 40 (.suspend .top [2]) (connected true)).2.isOk = true := by decide +kernel

/-- The hypotheses of `disconnect_keeps` and `code_keeps`. -/
example : 2 < (connected false).ne ∧ ((connected false).effs 2).dead = false ∧ ((connected false).effs 2).pending = false ∧
    ((connected false).effs 2).susp = false ∧ 2 ∉ running (connected false) ∧ ((connected false).effs 2).td.isNone = true ∧
    ((connected false).effs 2).deps = [⟨.src 0, 0⟩] := by decide +kernel

/-- The hypotheses of `suspended_ops`: a write to the source that the effect read, and a flush. -/
example : 2 < (disconnected true).ne ∧ ((disconnected true).effs 2).susp = true ∧ ((disconnected true).effs 2).deps = [] ∧
    ((disconnected true).effs 2).td.isNone = true ∧ ((disconnected true).effs 2).pending = false ∧ 2 ∉ running (disconnected true) ∧
    ((disconnected true).effs 2).maker = some 0 ∧ ((disconnected true).ders 0).conn = false ∧
    (steps cf 40 [wr 0 7, .flush] (disconnected true)).log = (disconnected true).log ++ [.wrote 0 7, .out none, .out none] := by
  decide +kernel

/-- The hypotheses of `no_teardown_runs`, `change_runs` and `settled_or_runs`. -/
example : ((disconnected false).ders 0).conn = false ∧ 2 ∈ ((disconnected false).ders 0).owned ∧
    ((disconnected false).effs 2).dead = false ∧ ((disconnected false).effs 2).pending = false ∧
    ((disconnected false).effs 2).susp = false ∧ ((disconnected false).effs 2).td.isNone = true ∧
    ⟨.src 0, 0⟩ ∈ ((disconnected false).effs 2).deps ∧ cf.eqv 7 ((disconnected false).sval 0) = false ∧
    (go cf 40 .flush (step cf 40 (wr 0 7) (disconnected false))).2.isOk = true ∧
    ((steps cf 40 [wr 0 7, .flush] (disconnected false)).log.drop (disconnected false).log.length) =
      [.wrote 0 7, .out none, .rerun 2, .start 2 5, .track 5 (.src 0), .ended 2 5 false, .out none] := by decide +kernel

/-- The agent state of the function of effect 1. -/
def reader : Ctx := ⟨some 1, some (.eff 1), false⟩

/-- The hypotheses of `read_reconnects` and `read_reconnects_fresh`. -/
example : ((disconnected true).ders 0).conn = false ∧ (disconnected true).connected reader.ar = true ∧
    ((disconnected true).ders 0).val.isSome = true ∧ ((disconnected true).effs 2).susp = true ∧
    ((disconnected true).effs 2).kind = .user ∧ (go cf 41 (.get reader false (.der 0)) (disconnected true)).2.isOk = true := by
  decide +kernel

theorem fresh : Fresh false (disconnected true) (.der 0) := by
  have h : ((disconnected true).ders 0).deps = [] := by decide +kernel
  exact .der 0 (by decide +kernel) (by decide +kernel) (fun p hp => by rw [h] at hp; cases hp) (fun p hp => by rw [h] at hp; cases hp)

/-- The hypotheses of `resume_runs`, in the state in which Reconnect calls it. -/
example : Pre (.resume reader [2] : Task Nat) (beginRec 0 (disconnected true)) ∧
    (go cf 40 (.resume reader [2]) (beginRec 0 (disconnected true))).2.isOk = true := by
  refine ⟨⟨0, List.mem_cons_self, fun e he => ?_⟩, by decide +kernel⟩
  rw [List.mem_singleton.mp he]; decide +kernel

/-- The hypotheses of `run_tracks` and `tracked_change_runs`: the owned effect runs again, a source that it read is
  written, and a flush follows. -/
example : ((connected true).effs 2).kind = .user ∧ (go cf 41 (.runE .top 2 .dirty) (connected true)).2.isOk = true ∧
    ((go cf 41 (.runE .top 2 .dirty) (connected true)).1.effs 2).deps = [⟨.src 0, 0⟩] ∧
    0 < (setSrc 0 7 (go cf 41 (.runE .top 2 .dirty) (connected true)).1).sver 0 ∧
    (go cf 40 .flush (setSrc 0 7 (go cf 41 (.runE .top 2 .dirty) (connected true)).1)).2.isOk = true := by decide +kernel

/-- The hypotheses of `reconnect_runs`, `change_runs_ops` and `no_teardown_runs_why` that the examples above do not have:
  DestroyEffect was not performed on the effect. -/
example : Ev.destroying 2 ∉ (disconnected true).log ∧ Ev.destroying 2 ∉ (disconnected false).log ∧
    2 ∈ ((disconnected true).ders 0).owned ∧ ((disconnected true).effs 2).dead = false := by decide +kernel

/-- Effect 1 runs in a flush and its read connects derived 0: the state in which ResumeOwnedEffects runs effect 2. -/
def resuming : St Nat := beginRec 0 (beginE 1 (disconnected true))

theorem resuming_inv : Inv resuming := by
  have m1 : Mic cf 1 (disconnected true) (beginE 1 (disconnected true)) :=
    .beginE 1 (.inr (.inr (by decide +kernel))) (by decide +kernel) (by
      cases h : ((disconnected true).effs 1).td with
      | none => rfl
      | some p => have : ((disconnected true).effs 1).td.isNone = true := by decide +kernel
                  rw [h] at this; cases this)
  exact (m1.one.snoc (.beginRec 0)).invAll (steps_ok 40 _ _ (init_rest cf)).2.inv

/-- The state after the run of effect 2. -/
def resumed : St Nat := (go cf 41 (.runE reader 2 .resume) resuming).1

/-- The runs in progress end, and an event handler writes the source that effect 2 read. -/
def written : St Nat := setSrc 0 7 (popRun (endRec resumed))

/-- The hypotheses of `tracked_change_runs` for the run on connection (`resume`), during a run of another effect, and what
  it says: the later flush calls the teardown function that the run on connection returned, and runs the effect again. -/
example : Steps cf 0 resumed written ∧ Pre (.runE reader 2 .resume : Task Nat) resuming ∧ resuming.runs.length = 1 ∧
    2 ∉ running resuming ∧ (resuming.effs 2).kind = .user ∧ (go cf 41 (.runE reader 2 .resume) resuming).2.isOk = true ∧
    (resumed.effs 2).dead = false ∧ (resumed.effs 2).deps = [⟨.src 0, 0⟩] ∧ 0 < written.sver 0 ∧ written.runs.length = 0 ∧
    (go cf 40 .flush written).2.isOk = true ∧ ((go cf 40 .flush written).1.log.drop written.log.length) =
      [.rerun 2, .td 2, .say 9, .start 2 7, .track 7 (.src 0), .ended 2 7 true] := by
  refine ⟨((Steps.refl.snoc .endRec).snoc .popRun).snoc (.setSrc 0 7), ⟨?_, 0, ?_, ?_⟩, ?_⟩ <;> decide +kernel

/-- `Blame`: the reason when the derived is evaluated again is `renew`. -/
example : let st := steps cf 40 [.handler (.mkSrc 1 fun _ => .mkEff .root (.mkDer (.read false (.src 0) fun _ => .mkEff .pre (.ret 0) fun _ => .ret 5)
      fun _ => .read false (.der 0) fun _ => .ret 0) fun _ => .ret 0), .handler (.write false 0 7 fun _ => .read false (.der 0) fun _ => .ret 0)] (init cf)
    (st.log.filter (fun x => match x with | .renew _ | .destroying _ | .dead _ => true | _ => false)) =
      [.renew 0, .renew 0, .destroying 1, .dead 1] := by decide +kernel

/-- A derived that writes another one: outside `untrack` it throws, inside it does not, and the value is read. -/
example : ((steps cf 40 [.handler (.mkDer (.ret 1) fun a => .mkDer (.assign false a 5 fun r => match r with
      | .error .unsafeMutation => .assign true a 7 fun _ => .ret 2
      | _ => .ret 3) fun b => .read false (.der b) fun r => match r with
        | .ok v => .say v (.read false (.der a) fun r => match r with | .ok v => .say v (.ret 0) | _ => .ret 0)
        | _ => .ret 0)] (init cf)).log.filter (fun x => match x with | .say _ => true | _ => false)) = [.say 2, .say 7] := by decide +kernel

/-- A state in which the function of derived 0, which has the owner 0, is running. -/
def running0 : St Nat := beginD 0 (steps cf 40 [setup true] (init cf))

theorem running0_inv : Inv running0 :=
  (Mic.beginD (cf := cf) (lv := 0) 0 (by decide +kernel)).one.invAll (steps_ok 40 _ _ (init_rest cf)).2.inv

/-- The hypotheses of `owned_created` and `created_write`. -/
example : 0 < running0.nd ∧ (ctxD .top (running0.ders 0).owner 0).ae = some 0 ∧
    (go cf 41 (.mk (ctxD .top (some 0) 0) .pre (.ret 1)) running0).2.isOk = true ∧ running0.runs.length = 1 := by decide +kernel

/-- The hypotheses of `unowned_read_throws`. -/
example : let st := steps cf 40 [.handler (.mkDer (.mkEff .user (.ret 0) (fun r => match r with | .ok _ => .ret 5 | .error x => .throw x)) fun _ => .ret 0)] (init cf)
    0 < st.nd ∧ (st.ders 0).owner = none ∧ (st.ders 0).val.isNone = true ∧ (st.ders 0).owned = [] ∧ st.evaluating 0 = false ∧
    (st.ders 0).conn = false ∧ (st.ders 0).fn = .mkEff .user (.ret 0) (fun r => match r with | .ok _ => .ret 5 | .error x => .throw x) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, rfl⟩ <;> decide +kernel

/-- The hypothesis of `teardown_creates_nothing`, and what the program sees: the teardown function of a root effect's
  child creates an effect while the child runs again; the exception is caught, and the function logs 1. -/
example : ((steps cf 40 [.handler (.mkSrc 1 fun _ => .mkEff .root (.mkEff .user (.read false (.src 0) fun _ =>
      .retTd (.mkEff .user (.ret 0) fun r => match r with | .error .inTeardown => .say 1 (.ret 0) | _ => .say 2 (.ret 0))) fun _ => .ret 0) fun _ => .ret 0),
      .flush, wr 0 7, .flush] (init cf)).log.filter (fun x => match x with | .say _ => true | _ => false)) = [.say 1] := by decide +kernel

/-- A root effect that an evaluation creates (`root_independent`) survives the next evaluation of the derived: only
  the owned effects are destroyed. -/
example : let st := steps cf 40 [.handler (.mkSrc 1 fun _ => .mkDer (.read false (.src 0) fun _ => .mkEff .root (.mkEff .user (.ret 0) fun _ => .ret 0) fun _ => .ret 5)
      fun _ => .read false (.der 0) fun _ => .write false 0 7 fun _ => .read false (.der 0) fun _ => .ret 0)] (init cf)
    (st.effs 0).kind = .root ∧ (st.effs 0).dead = false ∧ (st.effs 1).dead = false ∧ st.ne = 4 ∧ (st.effs 2).kind = .root := by decide +kernel

end SvelteReactivity.Pkg05DerivedEffects04.Ex
