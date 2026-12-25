/-
  Annex D.1, package 05-derived-effects-03: the command `svelte-model pkg-05-derived-effects-03`
  (sec-annex-d-core-executable), which runs `step` of `Pkg05DerivedEffects03Machine.lean`.

  Input:
    { "src": [int, ...], "async": bool, "dev": bool, "ops": [O, ...] }
    O: { "eff": { "parent": e?, "kind": "user" | "boundary" | "plain", "handles": bool, "fn": P, "td": P? } }
     | { "scope": P, "in": e? } | { "finish": e } | { "write": [i, v] } | { "flush": true }
     | { "destroy": e } | { "pause": e }
    P: a list of statements over an accumulator `a`, which starts at 0 and is the result:
       { "read": sig, "u": true? }          a += the value (undefined counts as 100)
       { "try": sig }                       the same, but an exception that the read throws adds 1000
       { "show": sig }                      logs the value, or "throws " and the exception
       { "create": P }                      `const l = $derived.by(P)`
       { "throwIf": k }                     if (a >= k) throw "x" + a
       { "ifGe": k, "then": P, "else": P }
       { "set": k }                         a = k
    sig: { "s": i } (source) | { "d": i } (derived number i) | { "l": k } (the k-th derived that this
       call has created)
  With "server": true, the operations are those of the server (`stepS` of `Pkg05DerivedEffects03Server.lean`):
     { "scope": P, "render": bool } | { "write": [i, v] }
  Output: { "log": [[entry, ...], ...] (one list per operation), "effects": [...], "deps": [...] }.
-/
import SvelteCore.Command
import SvelteReactivity.Pkg05DerivedEffects03Reqs
import SvelteReactivity.Pkg05DerivedEffects03Server

namespace SvelteReactivity.Pkg05DerivedEffects03.Cmd

open Lean SvelteReactivity SvelteReactivity.Pkg05DerivedEffects03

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
def cfg (async dev : Bool) : Cfg JV String :=
  { undef := .undef, eqv := fun a b => decide (a = b), async := async, dev := dev,
    referencesSelf := "derived_references_self", hostError := "host", overflow := "overflow",
    noSignal := "no signal", conn := connected }

def arr (j : Json) : List Json := (j.getArr?.toOption.getD #[]).toList
def nat (j : Json) : Nat := j.getNat?.toOption.getD 0
def int (j : Json) : Int := j.getInt?.toOption.getD 0
def field (j : Json) (k : String) : Option Json := (j.getObjVal? k).toOption

def sig (loc : List Nat) (j : Json) : Sig :=
  match field j "s", field j "d", field j "l" with
  | some i, _, _ => .src (nat i)
  | _, some d, _ => .der (nat d)
  | _, _, some k => .der (loc.getD (nat k) 1000000)
  | _, _, _ => .der 1000000

/-- The program of a list of statements, read to a depth of `n`; `a` is the accumulator and `loc` the
  deriveds that the call has created. -/
def build : Nat → List Json → List Nat → Int → Prog JV String
  | 0, _, _, _ => .throw "program too long"
  | _ + 1, [], _, a => .ret (.num a)
  | n + 1, j :: rest, loc, a =>
    let add (r : Except String JV) : Prog JV String :=
      match r with
      | .ok v => build n rest loc (a + v.toInt)
      | .error x => .throw x
    if let some s := field j "read" then
      if (field j "u").isSome then .readU (sig loc s) add else .read (sig loc s) add
    else if let some s := field j "try" then
      .read (sig loc s) (fun r => match r with
        | .ok v => build n rest loc (a + v.toInt)
        | .error _ => build n rest loc (a + 1000))
    else if let some s := field j "show" then
      .read (sig loc s) (fun r => .say (match r with
        | .ok v => v
        | .error x => .str ("throws " ++ x)) (build n rest loc a))
    else if let some p := field j "create" then
      .create (build n (arr p) [] 0) (fun d => build n rest (loc ++ [d]) a)
    else if let some k := field j "throwIf" then
      if int k ≤ a then .throw ("x" ++ toString a) else build n rest loc a
    else if let some k := field j "set" then build n rest loc (int k)
    else if let some k := field j "ifGe" then
      build n (arr (j.getObjValD (if int k ≤ a then "then" else "else")) ++ rest) loc a
    else .throw "unknown statement"

def prog (j : Json) : Prog JV String := build 200 (arr j) [] 0

def parseOp (j : Json) : Option (Op JV String) :=
  if let some e := field j "eff" then
    let kind := match (field e "kind").bind (·.getStr?.toOption) with
      | some "user" => EK.user
      | some "boundary" => .boundary (((field e "handles").bind (·.getBool?.toOption)).getD false)
      | _ => .plain
    some (.eff ((field e "parent").map nat) kind (prog (e.getObjValD "fn")) ((field e "td").map prog))
  else if let some p := field j "scope" then some (.scope ((field j "in").map nat) (prog p))
  else if let some e := field j "finish" then some (.finish (nat e))
  else if let some a := field j "write" then
    some (.write (nat ((arr a).getD 0 .null)) (.num (int ((arr a).getD 1 .null))))
  else if (field j "flush").isSome then some .flush
  else if let some e := field j "destroy" then some (.destroy (nat e))
  else if let some e := field j "pause" then some (.pause (nat e))
  else none

/-- The events that a test observes: evaluations, runs, teardowns, logs, warnings, and what escapes. -/
def evJson : Ev JV String → Option Json
  | .eval d => some (.arr #["eval", .num d])
  | .warn d => some (.arr #["warn", .num d])
  | .run e => some (.arr #["run", .num e])
  | .td e => some (.arr #["td", .num e])
  | .say v => some (.arr #["log", v.json])
  | .out (.error x) => some (.arr #["escapes", .str x])
  | _ => none

/-- The free call depth: more than any test needs. -/
def depth : Nat := 60

def runOps (c : Cfg JV String) : List (Op JV String) → St JV String → List Json × St JV String
  | [], st => ([], st)
  | o :: rest, st =>
    let st' := step c depth o st
    let r := runOps c rest st'
    (.arr ((st'.log.drop st.log.length).filterMap evJson).toArray :: r.1, r.2)

/-- The states that the command computes are those of `steps`, which the theorems are about. -/
theorem runOps_steps (c : Cfg JV String) : ∀ (ops : List (Op JV String)) (st : St JV String),
    (runOps c ops st).2 = steps c depth ops st := by
  intro ops
  induction ops with
  | nil => intro st; rfl
  | cons o rest ih => intro st; exact ih _

def parseSOp (j : Json) : Option (SOp JV String) :=
  if let some p := field j "scope" then
    some (.run (((field j "render").bind (·.getBool?.toOption)).getD false) (prog p))
  else if let some a := field j "write" then
    some (.write (nat ((arr a).getD 0 .null)) (.num (int ((arr a).getD 1 .null))))
  else none

def runSOps (c : Cfg JV String) : List (SOp JV String) → St JV String → List Json × St JV String
  | [], st => ([], st)
  | o :: rest, st =>
    let st' := stepS c depth o st
    let r := runSOps c rest st'
    (.arr ((st'.log.drop st.log.length).filterMap evJson).toArray :: r.1, r.2)

/-- The states that the command computes for the server are those of `stepsS`. -/
theorem runSOps_steps (c : Cfg JV String) : ∀ (ops : List (SOp JV String)) (st : St JV String),
    (runSOps c ops st).2 = stepsS c depth ops st := by
  intro ops
  induction ops with
  | nil => intro st; rfl
  | cons o rest ih => intro st; exact ih _

def runServer (c : Cfg JV String) (st : St JV String) (j : Json) : Except String Json := do
  let ops ← (arr (j.getObjValD "ops")).mapM (fun o => match parseSOp o with
    | some o => .ok o
    | none => .error s!"unknown operation {o.compress}")
  return Json.mkObj [("log", .arr (runSOps c ops st).1.toArray)]

def run (j : Json) : Except String Json := do
  let src := ((arr (j.getObjValD "src")).map int).toArray
  let b (k : String) := ((field j k).bind (·.getBool?.toOption)).getD false
  let c := cfg (b "async") (b "dev")
  if b "server" then return ← runServer c (init c (fun i => .num (src.getD i 0))) j
  let ops ← (arr (j.getObjValD "ops")).mapM (fun o => match parseOp o with
    | some o => .ok o
    | none => .error s!"unknown operation {o.compress}")
  let (log, st) := runOps c ops (init c (fun i => .num (src.getD i 0)))
  let effects := (List.range st.ne).map (fun e =>
    let r := st.effs e
    Json.mkObj [("dead", r.dead), ("inert", r.inert), ("ran", r.ran),
      ("failed", match r.failed with | some x => .str x | none => .null)])
  let deps := (List.range st.nd).map (fun d => Json.arr
    ((st.ders d).deps.map (fun p => match p.sig with
      | .src i => Json.str s!"s{i}"
      | .der d => Json.str s!"d{d}")).toArray)
  return Json.mkObj [("log", .arr log.toArray), ("effects", .arr effects.toArray), ("deps", .arr deps.toArray)]

/-- The commands of the package. -/
def commands : List SvelteCore.Command :=
  [{ name := "pkg-05-derived-effects-03"
     summary := "deriveds with owners: inert reads, error boundaries, self reference, creation in a reaction (Annex D.1)"
     run := run }]

end SvelteReactivity.Pkg05DerivedEffects03.Cmd
