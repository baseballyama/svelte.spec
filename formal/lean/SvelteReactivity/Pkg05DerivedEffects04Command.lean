/-
  Annex D.1, package 05-derived-effects-04: the command `svelte-model pkg-05-derived-effects-04`
  (sec-annex-d-core-executable), which runs `step` of `Pkg05DerivedEffects04Machine.lean`.

  Input: { "ops": [O, ...] }
    O: { "run": P } (an event handler) | { "flush": true } | { "stop": i } (a handler that calls the function
       that the i-th `$effect.root` returned)
    P: a list of statements over an accumulator `a`, which starts at 0 and is the result:
       { "read": sig, "u": true? }          a += the value (undefined counts as 100)
       { "show": sig }                      logs the value, or "throws " and the code of the exception
       { "write": sig, "v": k, "u": true?, "try": true? }   an assignment of k, or of a + k with "add": true;
                                            with "try", an exception is logged and caught; the target may be a derived
       { "src": k }                         `let x = $state(k)`
       { "der": P }                         `const d = $derived.by(P)`
       { "eff": "user" | "pre" | "root", "fn": P, "try": true? }
       { "stopLocal": k }                   calls the function that the k-th root of this scope returned
       { "say": text, "a": true? }          logs the text (and a)
       { "td": P }                          returns the teardown function P
       { "throwIf": k }                     if (a >= k) throw "x" + a
       { "ifGe": k, "then": P, "else": P }  | { "set": k }
    sig: { "s": i } | { "d": i } (source or derived number i) | { "ls": k } | { "ld": k } (the k-th source or
       derived that is in the scope of the function: created by it before, or by a function around it)
  Output: { "log": [[entry, ...], ...] } (one list per operation: what was logged, then the exception, if any).
-/
import SvelteCore.Command
import SvelteReactivity.Pkg05DerivedEffects04Machine

namespace SvelteReactivity.Pkg05DerivedEffects04.Cmd

open Lean SvelteReactivity SvelteReactivity.Pkg05DerivedEffects04

/-- The JavaScript values of the programs. -/
inductive JV where
  | undef
  | num (i : Int)
  | str (s : String)
  deriving DecidableEq, Repr, Inhabited

def JV.toInt : JV → Int
  | .num i => i
  | _ => 100

def JV.json : JV → Json
  | .undef => .str "undefined"
  | .num i => .num i
  | .str s => .str s

/-- The configuration: IsStrictlyEqual on these values is equality. -/
def cfg : Cfg JV := { undef := .undef, eqv := fun a b => decide (a = b) }

/-- The code of an exception. -/
def code : Err JV → String
  | .orphan => "effect_orphan"
  | .unowned => "effect_in_unowned_derived"
  | .inTeardown => "effect_in_teardown"
  | .unsafeMutation => "state_unsafe_mutation"
  | .selfRef => "derived_references_self"
  | .missing => "missing"
  | .overflow => "overflow"
  | .user (.str s) => s
  | .user _ => "value"

def arr (j : Json) : List Json := (j.getArr?.toOption.getD #[]).toList
def nat (j : Json) : Nat := j.getNat?.toOption.getD 0
def int (j : Json) : Int := j.getInt?.toOption.getD 0
def str (j : Json) : String := j.getStr?.toOption.getD ""
def field (j : Json) (k : String) : Option Json := (j.getObjVal? k).toOption
def flag (j : Json) (k : String) : Bool := (field j k).isSome

/-- What is in the scope of a function: sources, deriveds and roots. -/
structure Scope where
  ls : List Nat := []
  ld : List Nat := []
  lr : List Nat := []

def sig (sc : Scope) (j : Json) : Sig :=
  match field j "s", field j "d", field j "ls", field j "ld" with
  | some i, _, _, _ => .src (nat i)
  | _, some d, _, _ => .der (nat d)
  | _, _, some k, _ => .src (sc.ls.getD (nat k) 1000000)
  | _, _, _, some k => .der (sc.ld.getD (nat k) 1000000)
  | _, _, _, _ => .der 1000000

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
    else if let some s := field j "write" then
      match sig sc s with
      | .src i => .write (flag j "u") i (.num (int (j.getObjValD "v") + if flag j "add" then a else 0)) (fun r => match r with
          | .ok _ => build n rest sc a
          | .error x => thrown x)
      | .der d => .assign (flag j "u") d (.num (int (j.getObjValD "v") + if flag j "add" then a else 0)) (fun r => match r with
          | .ok _ => build n rest sc a
          | .error x => thrown x)
    else if let some k := field j "src" then
      .mkSrc (.num (int k)) (fun i => build n rest { sc with ls := sc.ls ++ [i] } a)
    else if let some p := field j "der" then
      .mkDer (build n (arr p) sc 0) (fun d => build n rest { sc with ld := sc.ld ++ [d] } a)
    else if let some k := field j "eff" then
      let kind := match str k with
        | "user" => EKind.user
        | "pre" => .pre
        | _ => .root
      .mkEff kind (build n (arr (j.getObjValD "fn")) sc 0) (fun r => match r with
        | .ok e => build n rest (if kind = .root then { sc with lr := sc.lr ++ [e] } else sc) a
        | .error x => thrown x)
    else if let some k := field j "stopLocal" then
      .stop (sc.lr.getD (nat k) 1000000) (fun r => match r with
        | .ok _ => build n rest sc a
        | .error x => thrown x)
    else if let some s := field j "say" then
      .say (.str (str s ++ if flag j "a" then toString a else "")) (build n rest sc a)
    else if let some p := field j "td" then .retTd (build n (arr p) sc 0)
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
  else if let some i := field j "stop" then
    let roots := st.all.filter (fun e => (st.effs e).kind = .root)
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
  [{ name := "pkg-05-derived-effects-04"
     summary := "effects created by deriveds: ownership, disconnection, creation errors, unsafe mutation (Annex D.1)"
     run := run }]

end SvelteReactivity.Pkg05DerivedEffects04.Cmd
