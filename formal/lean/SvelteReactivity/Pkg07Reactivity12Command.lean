/-
  Annex D.1, package 07-reactivity-12: the command `svelte-model pkg-07-reactivity-12`
  (sec-annex-d-core-executable), which runs `step` of `Pkg07Reactivity12Machine.lean`.

  The input is that of `Pkg07Reactivity05Command.lean`, with one more statement:
    { "flushSync": true, "try": true? }   `flushSync()`, where the statement is; with "try", an exception is logged and caught
  The accumulator of a listener and of a teardown function starts at the value that `a` has where the function is created.
  Output: { "log": [L, ...] }, one list for each operation: the logged values, and "throws " and the code of the exception
  that ended it.
-/
import SvelteReactivity.Pkg07Reactivity05Command
import SvelteReactivity.Pkg07Reactivity12Reqs

namespace SvelteReactivity.Pkg07Reactivity12.Cmd

open Lean (Json)
open SvelteReactivity
open SvelteReactivity.Pkg07Reactivity05.Cmd (JV cfg code arr nat int str field flag Scope gnum sig)

/-- The program of a list of statements, read to a depth of `n`; `a` is the accumulator. -/
def build : Nat → List Json → Scope → Int → Prog JV
  | 0, _, _, _ => .throw .overflow
  | _ + 1, [], _, a => .ret (.num a)
  | n + 1, j :: rest, sc, a =>
    let thrown (x : Err JV) : Prog JV :=
      if flag j "try" then .say (.str ("throws " ++ code x)) (build n rest sc a) else .throw x
    if let some s := field j "read" then
      .read (flag j "u") (sig sc s) (fun r => match r with
        | .ok v => build n rest sc (a + v.toInt)
        | .error x => .throw x)
    else if let some s := field j "show" then
      .read false (sig sc s) (fun r => .say (match r with
        | .ok v => v
        | .error x => .str ("throws " ++ code x)) (build n rest sc a))
    else if let some s := field j "attempt" then
      .read false (sig sc s) (fun r => .say (.str (match r with
        | .ok _ => "returns"
        | .error x => "throws " ++ code x)) (build n rest sc a))
    else if let some s := field j "write" then
      match sig sc s with
      | .src i => .write (flag j "u") i (.num (int (j.getObjValD "v") + if flag j "add" then a else 0)) (fun r => match r with
          | .ok _ => build n rest sc a
          | .error x => thrown x)
      | .der _ => .throw .missing
    else if let some k := field j "src" then
      .mkSrc (.num (int k)) (fun i => build n rest { sc with ls := sc.ls ++ [i] } a)
    else if let some p := field j "der" then
      .mkDer (build n (arr p) sc 0) (fun d => build n rest { sc with ld := sc.ld ++ [d] } a)
    else if let some k := field j "eff" then
      let kind : EKind := match str k with
        | "user" => .user
        | "pre" => .pre
        | "branch" => .branch
        | "bnd" => .bnd
        | _ => .root
      .mkEff kind (build n (arr (j.getObjValD "fn")) sc 0)
        (fun x => .say (.str (str (j.getObjValD "onerror") ++ " " ++ code x)) (.ret .undef)) (fun r => match r with
        | .ok e => build n rest (if kind = .root then { sc with lr := sc.lr ++ [e] } else sc) a
        | .error x => thrown x)
    else if flag j "signal" then
      .signal (fun r => match r with
        | .ok g => build n rest { sc with lg := sc.lg ++ [g] } a
        | .error x => thrown x)
    else if let some g := field j "listen" then
      .listen (gnum sc g) (build n (arr (j.getObjValD "fn")) sc a) (build n rest sc a)
    else if let some g := field j "aborted" then
      .aborted (gnum sc g) (fun b => .say (.str (if b then "aborted" else "not aborted")) (build n rest sc a))
    else if let some p := field j "same" then
      let g := (arr p).map (gnum sc)
      .say (.str (if g.getD 0 0 = g.getD 1 1 then "same" else "different")) (build n rest sc a)
    else if flag j "flushSync" then
      .flushSync (fun r => match r with
        | .ok _ => build n rest sc a
        | .error x => thrown x)
    else if let some k := field j "stopLocal" then
      .stop (sc.lr.getD (nat k) 1000000) (fun r => match r with
        | .ok _ => build n rest sc a
        | .error x => thrown x)
    else if let some s := field j "say" then
      .say (.str (str s ++ if flag j "a" then toString a else "")) (build n rest sc a)
    else if let some p := field j "td" then .retTd (build n (arr p) sc a)
    else if let some k := field j "throwIf" then
      if int k ≤ a then .throw (.user (.str ("x" ++ toString a))) else build n rest sc a
    else if let some k := field j "set" then build n rest sc (int k)
    else if let some k := field j "ifGe" then
      build n (arr (j.getObjValD (if int k ≤ a then "then" else "else")) ++ rest) sc a
    else .throw .missing

def prog (j : Json) : Prog JV := build 200 (arr j) {} 0

/-- The operation, in the state before it. -/
def parseOp (j : Json) (st : St JV) : Except String (Op JV) :=
  if let some p := field j "run" then .ok (.handler (prog p))
  else if flag j "flush" then .ok .flush
  else if let some e := field j "pause" then .ok (.pause (nat e) true)
  else if let some e := field j "resume" then .ok (.pause (nat e) false)
  else if let some i := field j "stop" then
    let roots := (List.range st.ne).filter (fun e => (st.effs e).kind = .root)
    .ok (.handler (.stop (roots.getD (nat i) 1000000) (fun r => match r with | .ok _ => .ret .undef | .error x => .throw x)))
  else .error s!"unknown operation {j.compress}"

/-- What a test observes of an event. -/
def evJson : Ev JV → Option Json
  | .say v => some v.json
  | .inert _ => some (.str "warning derived_inert")
  | .out (some x) => some (.str ("throws " ++ code x))
  | _ => none

/-- The free resources of the host. -/
def fuel : Nat := 100000

def runOps : List Json → St JV → Except String (List Json × St JV)
  | [], st => .ok ([], st)
  | j :: rest, st => do
    let o ← parseOp j st
    let st' := step cfg fuel o st
    let r ← runOps rest st'
    return (.arr ((st'.log.drop st.log.length).filterMap evJson).toArray :: r.1, r.2)

/-- The states that the command computes are those of `steps`. -/
theorem runOps_steps : ∀ (js : List Json) (st : St JV) (r : List Json × St JV), runOps js st = .ok r →
    ∃ ops, r.2 = steps cfg fuel ops st := by
  intro js
  induction js with
  | nil => intro st r h; cases h; exact ⟨[], rfl⟩
  | cons j rest ih =>
    intro st r h
    unfold runOps at h
    cases ho : parseOp j st with
    | error x => rw [ho] at h; cases h
    | ok o =>
      rw [ho] at h
      cases hr : runOps rest (step cfg fuel o st) with
      | error x => simp only [bind, Except.bind, hr] at h; cases h
      | ok q =>
        simp only [bind, Except.bind, hr, pure, Except.pure] at h
        cases h
        obtain ⟨ops, he⟩ := ih _ q hr
        exact ⟨o :: ops, he⟩

def run (j : Json) : Except String Json := do
  let (log, _) ← runOps (arr (j.getObjValD "ops")) (init cfg)
  return Json.mkObj [("log", .arr log.toArray)]

/-- The commands of the package. -/
def commands : List SvelteCore.Command :=
  [{ name := "pkg-07-reactivity-12"
     summary := "abort signals of runs that call flushSync() or are destroyed during the run (Annex D.1)"
     run := run }]

end SvelteReactivity.Pkg07Reactivity12.Cmd
