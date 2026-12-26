/-
  Annex D.1, package 07-reactivity-09: the command `svelte-model pkg-07-reactivity-09` (sec-annex-d-core-executable),
  which runs `step` of `Pkg07Reactivity09Machine.lean`.

  Input: { "ops": [O, ...] }
    O: { "run": P } (code outside every reaction: a script with its template, or an event handler) | { "flush": true }
    P: a list of statements over an accumulator `a`, which starts at 0 and is the result:
       { "read": sig, "u": true? }          a += the value
       { "show": sig }                      logs the value, or "throws " and the code of the exception
       { "write": sig, "v": k, "add": true?, "u": true?, "try": true? }   an assignment of k, or of a + k; with "try",
                                            an exception is logged and caught
       { "src": k }                         `let x = $state(k)`
       { "der": P }                         `const d = $derived.by(P)`
       { "eff": "user" | "pre", "fn": P, "try": true? }
       { "inspect": [sig, ...], "fn": P }   `$inspect(...).with(P)`: P runs untracked
       { "site": name, "es": [P, ...], "memo": true? }   a construct of the template with its expressions
       { "say": text, "a": true? }          logs the text (and a)
       { "ifGe": k, "then": P, "else": P } | { "set": k }
    sig: { "s": i } | { "d": i } (source or derived number i) | { "ls": k } | { "ld": k } (the k-th source or
       derived in the scope of the function: created by it before, or by a function around it)
  Output: { "log": [[entry, ...], ...] } (one list per operation: what was logged, then the exception, if any).
-/
import SvelteCore.Command
import SvelteReactivity.Pkg07Reactivity09Machine

namespace SvelteReactivity.Pkg07Reactivity09.Cmd

open Lean SvelteReactivity SvelteReactivity.Pkg07Reactivity09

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

/-- The configuration: IsStrictlyEqual on these values is equality; the numbers other than 0 are truthy. -/
def cfg : Cfg JV := { undef := .undef, eqv := fun a b => decide (a = b), truthy := fun v => decide (v ≠ .undef ∧ v ≠ .num 0) }

/-- The code of an exception. -/
def code : Err JV → String
  | .unsafeMutation => "state_unsafe_mutation"
  | .selfRef => "derived_references_self"
  | .noEffectHere => "no-effect-here"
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

/-- What is in the scope of a function: sources and deriveds. -/
structure Scope where
  ls : List Nat := []
  ld : List Nat := []

def sig (sc : Scope) (j : Json) : Sig :=
  match field j "s", field j "d", field j "ls", field j "ld" with
  | some i, _, _, _ => .src (nat i)
  | _, some d, _, _ => .der (nat d)
  | _, _, some k, _ => .src (sc.ls.getD (nat k) 1000000)
  | _, _, _, some k => .der (sc.ld.getD (nat k) 1000000)
  | _, _, _, _ => .der 1000000

/-- The construct of the template with the given name. -/
def site (name : String) (es : List (Prog JV)) : Site JV :=
  let e := es.headD (.ret .undef)
  match name with
  | "if" => .ifs es
  | "each" => .each e
  | "await" => .await e
  | "key" => .key e
  | "render" => .render e
  | "element" => .element e
  | "component" => .component e
  | _ => .tag e

/-- The program of a list of statements, read to a depth of `n`; `a` is the accumulator, and `u` tells whether the code runs
  inside `untrack`. -/
def build : Nat → List Json → Scope → Bool → Int → Prog JV
  | 0, _, _, _, _ => .throw .overflow
  | _ + 1, [], _, _, a => .ret (.num a)
  | n + 1, j :: rest, sc, u, a =>
    let thrown (x : Err JV) : Prog JV :=
      if flag j "try" then .say (.str ("throws " ++ code x)) (build n rest sc u a) else .throw x
    let un := u || flag j "u"
    if let some s := field j "read" then
      .read un (sig sc s) (fun r => match r with
        | .ok v => build n rest sc u (a + v.toInt)
        | .error x => .throw x)
    else if let some s := field j "show" then
      .read un (sig sc s) (fun r => .say (match r with
        | .ok v => v
        | .error x => .str ("throws " ++ code x)) (build n rest sc u a))
    else if let some s := field j "write" then
      match sig sc s with
      | .src i => .write un i (.num (int (j.getObjValD "v") + if flag j "add" then a else 0)) (fun r => match r with
          | .ok _ => build n rest sc u a
          | .error x => thrown x)
      | .der _ => .throw .missing
    else if let some k := field j "src" then
      .mkSrc (.num (int k)) (fun i => build n rest { sc with ls := sc.ls ++ [i] } u a)
    else if let some p := field j "der" then
      .mkDer (build n (arr p) sc false 0) (fun d => build n rest { sc with ld := sc.ld ++ [d] } u a)
    else if let some k := field j "eff" then
      .mkEff (if str k = "pre" then .pre else .user) (build n (arr (j.getObjValD "fn")) sc false 0) (fun r => match r with
        | .ok _ => build n rest sc u a
        | .error x => thrown x)
    else if let some k := field j "inspect" then
      .mkEff .eager (build n ((arr k).map (fun s => Json.mkObj [("read", s)]) ++ [Json.mkObj [("untracked", j.getObjValD "fn")]])
          sc false 0) (fun r => match r with
        | .ok _ => build n rest sc u a
        | .error x => thrown x)
    else if let some p := field j "untracked" then build n (arr p ++ rest) sc true a
    else if let some k := field j "site" then
      ((site (str k) ((arr (j.getObjValD "es")).map (fun p => build n (arr p) sc false 0))).mount cfg (flag j "memo")).bind
        (fun _ => build n rest sc u a)
    else if let some s := field j "say" then
      .say (.str (str s ++ if flag j "a" then toString a else "")) (build n rest sc u a)
    else if let some k := field j "set" then build n rest sc u (int k)
    else if let some k := field j "ifGe" then
      build n (arr (j.getObjValD (if int k ≤ a then "then" else "else")) ++ rest) sc u a
    else .throw .missing

def prog (j : Json) : Prog JV := build 100 (arr j) {} false 0

/-- The operation that an element of the input describes. -/
def parseOp (j : Json) : Except String (Op JV) :=
  if let some p := field j "run" then .ok (.handler (prog p))
  else if flag j "flush" then .ok .flush
  else .error s!"unknown operation {j.compress}"

/-- What a test observes of an event. -/
def evJson : Ev JV → Option Json
  | .say v => some v.json
  | .out (some x) => some (.str ("throws " ++ code x))
  | _ => none

/-- The free resources of the host. -/
def fuel : Nat := 100000

def runOps : List Json → St JV → Except String (List Json × St JV)
  | [], st => .ok ([], st)
  | j :: rest, st => do
    let o ← parseOp j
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
    cases ho : parseOp j with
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
  [{ name := "pkg-07-reactivity-09"
     summary := "owned sources, CheckMutation in every kind of reaction, writes of effects (Annex D.1)"
     run := run }]

end SvelteReactivity.Pkg07Reactivity09.Cmd
