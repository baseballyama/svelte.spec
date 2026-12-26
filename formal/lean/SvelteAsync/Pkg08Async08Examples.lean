/-
  Annex D.9 (SvelteAsync), work package 08-async-08: examples. The hypotheses of the theorems hold in reachable states of
  the following programs.

  * `exP`: the script of the root sets a context, exports a constant, awaits, exports the value, and awaits a function that creates
    an async derived; it has a child, which reads the context, awaits, and calls `setContext`.
  * `exQ`: the same, with the statements of the function in the script.
  * `exM`: a module with an async derived, on the server.
-/
import SvelteAsync.Pkg08Async08Sim

namespace SvelteAsync.Pkg08Async08.Examples

deriving instance DecidableEq for Except
deriving instance DecidableEq for Ent

/-- `async function create() { console.log(3); let d = $derived(await load(1, s0)); return { get value() { return d; } }; }` -/
def mk : Code Int := .say 3 (.der 1 (some 0) .ret)

theorem mk_creates : Creates mk := .say (.der (fun _ => .ret))
theorem mk_reaches : ReachesDer mk := .say .here

/-- The end of the script of the root. -/
def last (r : Ref Int) : Code Int := .expose 1 r (.ret (.val 0))

def head (f : Code Int) : Code Int :=
  .setCtx 7 1 (.expose 2 (.val 5) (.await 0 (fun v => .expose 0 (.val v) (.getCtx 7 (fun _ => f)))))

/-- What the script of the child does after its `await`. -/
def late (v : Int) : Code Int := .setCtx 7 v (.ret (.val 0))

def prog (f : Code Int) : Prog Int where
  srv := false
  script := fun c => match c with
    | 0 => head f
    | _ => .getCtx 7 (fun _ => .await 2 late)
  items := fun c => match c with
    | 0 => [.text 0, .child 1 [], .text 1]
    | _ => []
  exports := fun c => match c with
    | 0 => [2, 1]
    | _ => []

def exP : Prog Int := prog (.awaitCall mk last)
def exQ : Prog Int := prog (mk.bind last)

/-- The hypothesis of `created_as_declared` is satisfiable by two different programs. -/
theorem exP_exQ : SameButInl exP exQ where
  srv := rfl
  items := rfl
  exports := rfl
  script := fun c => by
    match c with
    | 0 => exact .setCtx (.expose (.await (fun _ => .expose (.getCtx (fun _ => .inline mk_creates (fun _ => .refl))))))
    | _ + 1 => exact .refl

def src0 : Nat → Int := fun _ => 0

/-- The two components are created, and both scripts are suspended. -/
def e1 : List (Ev Int) := [.mount, .place 0 1]
/-- The await of the root has settled. -/
def e2 : List (Ev Int) := e1 ++ [.settle (0, none) (.ok 10)]
/-- Its script has created the async derived in the function. -/
def e3 : List (Ev Int) := e2 ++ [.resume 0]
/-- The async derived has its value. -/
def e4 : List (Ev Int) := e3 ++ [.settle (1, some 0) (.ok 20)]
/-- The script of the root has ended. -/
def e5 : List (Ev Int) := e4 ++ [.resume 1]
/-- The await of the child has settled. -/
def e6 : List (Ev Int) := e5 ++ [.settle (2, none) (.ok 30)]
/-- The child is destroyed instead, and the content is shown. -/
def e7 : List (Ev Int) := e5 ++ [.place 0 0, .place 0 2, .destroy 1, .reveal]

def at_ (es : List (Ev Int)) : W Int := run exP (init src0) es

/-- All of these are reachable states. -/
theorem at_reach (es : List (Ev Int)) : Reach exP src0 (at_ es) := run_reach es .init

/-- `script_follows`, `suspended_goes_on`: a created component, not destroyed, whose script is suspended at an await of its own that
  has settled. -/
theorem suspended_sat : ((at_ e2).comps 0).made = true ∧ ((at_ e2).comps 0).dead = false ∧ ((at_ e2).comps 0).fin = false ∧
    ∃ t g, (at_ e2).threads[0]? = some t ∧ t.frames = [g] ∧ (at_ e2).result t.wait = some (.ok (.val 10)) :=
  ⟨rfl, rfl, rfl, _, _, rfl, rfl, rfl⟩

/-- `resumes_after` and `await_value`: the script has continued after its first `await`; the kinds of suspension follow
  each other. The whole run of the script, with the function: -/
theorem run_sat : sacts 0 (at_ e5).log =
    [.setCtx 7 1, .expose 2 (.val 5), .start (0, none), .got (.val 10), .expose 0 (.val 10), .getCtx 7 (some 1), .callA, .got (.der 0),
      .expose 1 (.der 0), .done (.val 0)] := by decide

/-- `awaited_goes_on`, `called_value`: the script awaits a function, whose async derived has its value; when the thread resumes, the
  function returns, and then the script goes on. -/
theorem awaited_sat : ∃ t, (at_ e4).threads[1]? = some t ∧ t.kind = .script ∧ t.frames.length = 2 ∧ ((at_ e4).comps t.own).dead = false ∧
    (at_ e4).result t.wait = some (.ok (.der 0)) := ⟨_, rfl, rfl, rfl, rfl, rfl⟩

theorem called_sat : (at_ e5).log = (at_ e4).log ++ [.act ⟨0, .func, .lost⟩ (.got (.der 0)), .act ⟨0, .func, .lost⟩ (.done (.der 0)),
    .act ⟨0, .script, .step 0⟩ (.got (.der 0)), .act ⟨0, .script, .step 0⟩ (.expose 1 (.der 0)), .act ⟨0, .script, .step 0⟩ (.done (.val 0))] := by decide

theorem fin_sat : ((at_ e5).comps 0).fin = true := by decide

/-- The function has created the async derived in the step (`created_by_step`, `create_in_step`), and it has a value
  (`derived_value`). -/
theorem derived_sat : .act ⟨0, .func, .step 0⟩ (.derNew 0 (1, some 0)) ∈ (at_ e3).log ∧ ((at_ e4).ders[0]?).bind Der.val = some 20 := by decide

/-- The hypothesis of `create_in_step` is that of a script that resumes. -/
theorem ambOk_sat : AmbOk 0 ({ at_ e2 with amb := ⟨some 0, true⟩ } : W Int) (.step 0) := ⟨rfl, rfl, rfl⟩

/-- `content_after`, `text_value`, `text_rendered`, `reveal_waits`: nodes are created, and the texts are in the document. -/
theorem content_sat : .place 0 0 ∈ (at_ e7).log ∧ (at_ e7).dom exP 0 = [(0, 10), (2, 20)] ∧ (at_ (e5 ++ [.place 0 0, .place 0 2, .destroy 1])).shown = false := by decide

/-- While a script is suspended, the content is not shown. -/
theorem waits_sat : (at_ (e5 ++ [.place 0 0, .place 0 2, .reveal])).dom exP 0 = [] := by decide

/-- `set_context_before`, `get_context`: the child has the context that its parent set before the first await. -/
theorem context_sat : .act ⟨0, .script, .pre 0⟩ (.setCtx 7 1) ∈ (at_ e1).log ∧ .act ⟨1, .script, .pre 1⟩ (.getCtx 7 (some 1)) ∈ (at_ e1).log ∧
    .act ⟨0, .script, .step 0⟩ (.getCtx 7 (some 1)) ∈ (at_ e3).log := by decide

/-- `context_found`: a handler has no component context. -/
theorem outside_sat : .act ⟨0, .func, .lost⟩ (.throw .outside) ∈ (at_ (e1 ++ [.handler 0 (.getCtx 7 (fun _ => .ret (.val 0)))])).log := by decide

/-- `set_context_reported`: the child calls `setContext` after its await. -/
theorem late_sat : ∃ t, (at_ e6).threads[0]? = some t ∧ t.own = 1 ∧ t.kind = .script ∧ t.frames = [fun r => late r.plain] ∧ ((at_ e6).comps t.own).dead = false ∧
    (at_ e6).result t.wait = some (.ok (.val 30)) ∧ ReachesSet (late 30) :=
  ⟨_, rfl, rfl, rfl, rfl, rfl, rfl, .here⟩

/-- The error is reported for the child. -/
theorem reported_sat : (at_ (e6 ++ [.resume 0])).log.getLast? = some (.report 1 .setCtx) := by decide

/-- `destroyed_silent`: the component is destroyed while its script is suspended; the child is a descendant of the root. After that, the
  promise settles and the thread resumes. -/
theorem destroyed_sat : 0 ∈ ((at_ e6).comps 1).chain ∧ ((at_ e6).comps 1).fin = false ∧
    (at_ (e6 ++ [.destroy 0, .resume 0])).log = (at_ e6).log ++ [.destroy 0] := by decide

/-- `instance_eq`, `export_available`, `export_early`: the constant is available at once, the async derived after its step. -/
theorem exports_sat : Early 2 (exP.script 0) ∧ (at_ [.mount]).instance exP 0 2 = some (.val 5) ∧ (at_ e4).instance exP 0 1 = none ∧
    (at_ e5).instance exP 0 1 = some (.der 0) ∧ .expose 1 (.der 0) ∈ sacts 0 (at_ e5).log :=
  ⟨.setCtx .here, by decide, by decide, by decide, by decide⟩

/-- `derived_follows`: the async derived is evaluated again when its state changes, and not after the destruction. -/
theorem rerun_sat : .rerun 0 (1, some 4) ∈ (at_ (e5 ++ [.write 0 4])).log ∧
    .rerun 0 (1, some 4) ∉ (at_ (e5 ++ [.destroy 0, .write 0 4])).log := by decide

/-- `orphan_handler`, `orphan_module`: also while a script is suspended. -/
theorem orphan_sat : .reject 0 .orphan ∈ (at_ (e1 ++ [.handler 0 mk])).log ∧ .reject 9 .orphan ∈ (at_ (e1 ++ [.module 9 mk])).log := by decide

/-- `orphan_after_await`: a handler awaits, then calls the declaration. -/
theorem orphan_later_sat : ∃ t, (at_ (e2 ++ [.handler 0 (.await 0 (fun _ => mk))])).threads[2]? = some t ∧ t.kind ≠ .script ∧ t.frames = [fun _ => mk] ∧
    (at_ (e2 ++ [.handler 0 (.await 0 (fun _ => mk))])).result t.wait = some (.ok (.val 10)) :=
  ⟨_, rfl, by simp, rfl, rfl⟩

/-- `orphan_script`: a script that calls the function without `await` and has no step. -/
theorem early_sat : CallsEarly mk (.say 0 (.call mk (.ret (.val 0)))) ∧ NoStep (.say 0 (.call mk (.ret (.val 0)))) := ⟨.say .here, .say (.call .ret)⟩

/-- `created_as_declared`: the two programs create the same async derived, by a function and by the script. -/
theorem declared_sat : (run exQ (init src0) e5).ders.length = 1 ∧ (at_ e5).ders.length = 1 ∧ (run exQ (init src0) e5).log ≠ (at_ e5).log := by decide

/-- `server_as_client`: a server render of `exP` until its end, in which nothing is refused. -/
theorem server_sat : (∀ e ∈ e5 ++ [.place 0 0, .place 0 2], e.onServer = true) ∧
    (∀ t, .act t (.throw .orphan) ∉ (run exP.client (init src0) (e5 ++ [.place 0 0, .place 0 2])).log) := by
  refine ⟨by simp [e5, e4, e3, e2, e1, Ev.onServer], fun t => ?_⟩
  have h : (run exP.client (init src0) (e5 ++ [.place 0 0, .place 0 2])).log.all (fun e => match e with | .act _ (.throw .orphan) => false | _ => true) = true := by decide
  intro ht
  have := List.all_eq_true.1 h _ ht
  simp at this

/-- `server_module`, `module_goes_on`: `let d = $derived(await load(1, s0)); export { d }` on the server. -/
def exM : W Int := run exP.server (init src0) [.module 9 (.der 1 (some 0) last), .settle (1, some 0) (.ok 20)]

theorem module_sat : Reach exP.server src0 exM ∧ (∃ t, exM.threads[0]? = some t ∧ t.kind = .mod ∧ t.wait = .der 0 ∧ t.frames = [last]) ∧
    (∃ s, exM.ders[0]? = some s ∧ s.err = none ∧ (exM.comps s.own).dead = false ∧ .settle s.req (.ok 20) ∈ exM.log) ∧
    ((step exP.server exM (.resume 0)).comps 9).bind 1 = some (.der 0) :=
  ⟨run_reach _ .init, ⟨_, rfl, rfl, rfl, rfl⟩, ⟨_, rfl, rfl, rfl, by decide⟩, by decide⟩

end SvelteAsync.Pkg08Async08.Examples
