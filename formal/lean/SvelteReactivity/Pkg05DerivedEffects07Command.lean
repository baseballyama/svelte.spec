/-
  Annex D.1, package 05-derived-effects-07: the command `svelte-model pkg-05-derived-effects-07`
  (sec-annex-d-core-executable), which runs `step` and `drain` of `Pkg05DerivedEffects07Machine.lean`.

  Input: { "ops": [O, ...] }
    O: { "run": P } (the host calls a function) | { "fire": i } (it calls the callback that the i-th "on" registered)
       | { "drain": true } (it performs the microtasks until there are none) | { "stop": i } (it calls the function that
       the i-th `$effect.root` returned) | { "settle": w } (the promise of the w-th "start" settles)
    P: a list of statements over an accumulator `a`, which starts at 0 and is the result:
       { "read": i } | { "readD": d }       a += the value of source i, of derived d
       { "write": i, "v": k, "add": true? } an assignment of k, or of a + k
       { "src": k } | { "der": F }          `$state(k)` | `$derived.by(F)`
       { "eff": kind, "fn": F, "try": true? }   kind: user, pre, root, and render, branch, boundary (a component); with
                                            "try", an exception is logged and caught
       { "stopLast": true }                 calls the function that the last `$effect.root` of this function returned
       { "track": text } | { "pending": text }   logs the text with the result of `$effect.tracking()`, of
                                            `$effect.pending()`; an exception is logged and caught
       { "untrack": F } | { "call": F }     a += the result of the call
       { "await": true }                    the rest is the code after an `await`
       { "micro": F } | { "on": F }         `queueMicrotask(F)` | registers F for later calls
       { "start": true }                    an async expression starts to wait
       { "flushSync": true }                logs and catches an exception
       { "say": text, "a": true? }          logs the text (and a)
       { "who": text }                      logs the text with `this` and the number of arguments
       { "ret": F }                         returns F
       { "throw": text }
    F: a list of statements (a function) or { "prim": "undefined" | "null" | "promise" | number | { "str": text } }
  Output: { "log": [[entry, ...], ...], "jobs": [n, ...] } (one entry per operation: what was logged, then the exception,
    if any; the number of microtasks in the queue after it), "bad": St.bad at the end.
-/
import SvelteCore.Command
import SvelteReactivity.Pkg05DerivedEffects07Machine

namespace SvelteReactivity.Pkg05DerivedEffects07.Cmd

open Lean SvelteReactivity.Pkg05DerivedEffects07

def show_ : Prim → String
  | .undef => "undefined"
  | .null => "null"
  | .num i => toString i
  | .str s => s
  | .promise _ => "promise"

/-- The code of an exception. -/
def code : Err → String
  | .typeError => "TypeError"
  | .orphan => "effect_orphan"
  | .unowned => "effect_in_unowned_derived"
  | .inTeardown => "effect_in_teardown"
  | .unsafeMutation => "state_unsafe_mutation"
  | .selfRef => "derived_references_self"
  | .pendingOutside => "effect_pending_outside_reaction"
  | .missing => "missing"
  | .overflow => "overflow"
  | .unmodelled => "unmodelled"
  | .user p => show_ p

def arr (j : Json) : List Json := (j.getArr?.toOption.getD #[]).toList
def nat (j : Json) : Nat := j.getNat?.toOption.getD 0
def int (j : Json) : Int := j.getInt?.toOption.getD 0
def str (j : Json) : String := j.getStr?.toOption.getD ""
def field (j : Json) (k : String) : Option Json := (j.getObjVal? k).toOption
def flag (j : Json) (k : String) : Bool := (field j k).isSome

def prim (j : Json) : Prim :=
  match j with
  | .str "null" => .null
  | .str "promise" => .promise 0
  | .str _ => .undef
  | .num _ => .num (int j)
  | _ => match field j "str" with
    | some s => .str (str s)
    | none => .undef

def kindOf : String → EKind
  | "user" => .user
  | "pre" => .pre
  | "render" => .render
  | "root" => .root
  | "branch" => .branch
  | _ => .boundary

/-- The number that a value adds to the accumulator. -/
def add : Prim → Int
  | .num i => i
  | _ => 0

/-- The program of a list of statements, called with `cl`, read to a depth of `n`; `a` is the accumulator, `o` the last root. -/
def build : Nat → List Json → Call → Nat → Int → Prog
  | 0, _, _, _, _ => .throw .overflow
  | _ + 1, [], _, _, a => .ret (.prim (.num a))
  | n + 1, j :: rest, cl, o, a =>
    let fnOf (f : Json) : Val := match field f "prim" with
      | some p => .prim (prim p)
      | none => .fn (fun cl => build n (arr f) cl 1000000 0)
    let val (r : Except Err Prim) : Prog := match r with
      | .ok v => build n rest cl o (a + add v)
      | .error x => .throw x
    if let some i := field j "read" then .read (.src (nat i)) val
    else if let some d := field j "readD" then .read (.der (nat d)) val
    else if let some i := field j "write" then
      .write (nat i) (.num (int (j.getObjValD "v") + if flag j "add" then a else 0)) (fun r => match r with
        | .ok _ => build n rest cl o a
        | .error x => .throw x)
    else if let some k := field j "src" then .mkSrc (.num (int k)) (fun _ => build n rest cl o a)
    else if let some f := field j "der" then .mkDer (fnOf f) (fun _ => build n rest cl o a)
    else if let some k := field j "eff" then
      .mkEff (kindOf (str k)) (fnOf (j.getObjValD "fn")) (fun r => match r with
        | .ok e => build n rest cl (if str k = "root" then e else o) a
        | .error x => if flag j "try" then .say (.str ("throws " ++ code x)) (build n rest cl o a) else .throw x)
    else if flag j "stopLast" then .stop o (fun r => match r with
        | .ok _ => build n rest cl o a
        | .error x => .throw x)
    else if let some s := field j "track" then
      .tracking (fun b => .say (.str (str s ++ " " ++ toString b)) (build n rest cl o a))
    else if let some s := field j "pending" then
      .pending (fun r => .say (.str (str s ++ " " ++ match r with
        | .ok m => toString m
        | .error x => "throws " ++ code x)) (build n rest cl o a))
    else if let some f := field j "untrack" then .call true (fnOf f) .plain val
    else if let some f := field j "call" then .call false (fnOf f) .plain val
    else if flag j "await" then .await (build n rest cl o a)
    else if let some f := field j "micro" then .micro (fnOf f) (build n rest cl o a)
    else if let some f := field j "on" then .on (fnOf f) (fun _ => build n rest cl o a)
    else if flag j "start" then .start (fun _ => build n rest cl o a)
    else if flag j "flushSync" then
      .flushSync (fun r => match r with
        | .ok _ => build n rest cl o a
        | .error x => .say (.str ("throws " ++ code x)) (build n rest cl o a))
    else if let some s := field j "say" then
      .say (.str (str s ++ if flag j "a" then " " ++ toString a else "")) (build n rest cl o a)
    else if let some s := field j "who" then
      .say (.str (str s ++ " " ++ show_ cl.this ++ " " ++ toString cl.args.length)) (build n rest cl o a)
    else if let some f := field j "ret" then .ret (fnOf f)
    else if let some s := field j "throw" then .throw (.user (.str (str s)))
    else .throw .missing

def prog (j : Json) : Prog := build 200 (arr j) .plain 1000000 0

/-- The free resources of the host. -/
def fuel : Nat := 100000

/-- One operation of the input. "drain" is a repetition of `Op.job`. -/
def perform (j : Json) (st : St) : Except String St :=
  if let some p := field j "run" then .ok (step fuel (.run (prog p)) st)
  else if let some i := field j "fire" then .ok (step fuel (.fire (nat i)) st)
  else if flag j "drain" then .ok (drain fuel 1000 st)
  else if let some w := field j "settle" then .ok (step fuel (.settle (nat w)) st)
  else if let some i := field j "stop" then
    let roots := (List.range st.ne).filter (fun e => decide ((st.effs e).kind = .root))
    .ok (step fuel (.run (.stop (roots.getD (nat i) 1000000) (fun _ => .ret (.prim .undef)))) st)
  else .error s!"unknown operation {j.compress}"

/-- What a test observes of an event. -/
def evJson : Ev → Option Json
  | .say p => some (.str (show_ p))
  | .out (some x) => some (.str ("throws " ++ code x))
  | _ => none

def runOps : List Json → St → Except String (List (Json × Json) × St)
  | [], st => .ok ([], st)
  | j :: rest, st => do
    let st' ← perform j st
    let r ← runOps rest st'
    return ((.arr ((st'.log.drop st.log.length).filterMap evJson).toArray, .num (st'.jobs.length : Nat)) :: r.1, r.2)

theorem one (o : Op) (st : St) : ∃ os, step fuel o st = steps fuel os st := ⟨[o], rfl⟩

theorem drain_steps (n : Nat) : ∀ (m : Nat) (st : St), ∃ os, drain n m st = steps n os st
  | 0, _ => ⟨[], rfl⟩
  | m + 1, st => by
    simp only [drain]
    split
    · exact ⟨[], rfl⟩
    · obtain ⟨os, h⟩ := drain_steps n m (step n .job st)
      exact ⟨.job :: os, h⟩

theorem perform_steps {j : Json} {st st' : St} (h : perform j st = .ok st') : ∃ os, st' = steps fuel os st := by
  unfold perform at h
  split at h
  · cases h; exact one _ _
  · split at h
    · cases h; exact one _ _
    · split at h
      · cases h; exact drain_steps _ _ _
      · split at h
        · cases h; exact one _ _
        · split at h
          · cases h; exact one _ _
          · cases h

/-- The command computes states that `steps` reaches: the theorems about `Reach` hold for them. -/
theorem runOps_steps : ∀ (js : List Json) (st : St) (r : List (Json × Json) × St), runOps js st = .ok r →
    ∃ os, r.2 = steps fuel os st := by
  intro js
  induction js with
  | nil => intro st r h; cases h; exact ⟨[], rfl⟩
  | cons j rest ih =>
    intro st r h
    unfold runOps at h
    cases ho : perform j st with
    | error x => rw [ho] at h; cases h
    | ok st1 =>
      rw [ho] at h
      cases hr : runOps rest st1 with
      | error x => simp only [bind, Except.bind, hr] at h; cases h
      | ok q =>
        simp only [bind, Except.bind, hr, pure, Except.pure] at h
        cases h
        obtain ⟨o1, h1⟩ := perform_steps ho
        obtain ⟨o2, h2⟩ := ih _ q hr
        exact ⟨o1 ++ o2, by rw [h2, h1]; simp [steps, List.foldl_append]⟩

def run (j : Json) : Except String Json := do
  let (log, st) ← runOps (arr (j.getObjValD "ops")) init
  return Json.mkObj [("log", .arr (log.map (·.1)).toArray), ("jobs", .arr (log.map (·.2)).toArray), ("bad", .bool st.bad)]

/-- The commands of the package. -/
def commands : List SvelteCore.Command :=
  [{ name := "pkg-05-derived-effects-07"
     summary := "effect functions as JavaScript values, tracking contexts, later callbacks, the microtask flush, pending work (Annex D.1)"
     run := run }]

end SvelteReactivity.Pkg05DerivedEffects07.Cmd
