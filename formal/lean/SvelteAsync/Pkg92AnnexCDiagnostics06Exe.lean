/-
  Annex D.9 (SvelteAsync), work package 92-annex-c-diagnostics-06: the command
  `pkg-92-annex-c-diagnostics-06` of `svelte-model` (sec-diagnostics-async-required).

  Input: { "side": "client" | "server", "dev": bool, "place"?: place, "ops": [op, ...] }, or a list of such
  objects. `place` is where the program runs; without it, the program is a module.

    op = { "mark": text } | { "throw": n } | { "write": [i, n] } | { "read": i } | { "flush": true }
       | { "load": async, "ops": [op, ...] }
       | { "within": place, "ops": [op, ...] }
       | { "fork": [op, ...] }
       | { "hydratable": key, "value": n, "fn": [op, ...] }
    place = "effect" | "mount" | "hydrate" | "render" | "await"

  Every call is in a `try` statement, whose result the program logs: "fork: ok", "key: value", or, for an
  exception, "fork: !code" (`!n` for the exception `n` of the program). A read logs "s0=value". The
  component `hydrate` has no transferred table.

  Output: { "logs": [text, ...], "warnings": [code, ...], "asyncMode": bool }, from
  `traceOf`, the function of the theorems.
-/
import Lean.Data.Json
import SvelteCore.Command
import SvelteAsync.Pkg92AnnexCDiagnostics06Thm

namespace SvelteAsync.Pkg92AnnexCDiagnostics06

open Lean (Json)
open SvelteCore (Command)

/-- An exception as a text. -/
def Err.text : Err Int → String
  | .user v => s!"!{v}"
  | e => "!" ++ e.code.getD "unserializable"

def placeOf : String → Except String Place
  | "effect" => .ok .effect
  | "mount" => .ok .mount
  | "hydrate" => .ok (.hydrate [])
  | "render" => .ok (.render false)
  | "await" => .ok (.render true)
  | p => .error s!"unknown place {p}"

/-- The code of a list of operations, which returns `last`. -/
def codeOf (last : Int) : Nat → List Json → Except String (Code Int)
  | 0, _ => .error "program too deep"
  | _ + 1, [] => .ok (.done last)
  | n + 1, j :: rest => do
    let more ← codeOf last n rest
    let opsOf (k : String) (last : Int) : Except String (Code Int) := do
      codeOf last n (← (← j.getObjVal? k).getArr?).toList
    /- the module or component of `body` throws only if the program does, and then its caller logs it -/
    let caught (what : String) : Except (Err Int) Unit → Code Int
      | .ok _ => more
      | .error e => .mark s!"{what}: {e.text}" more
    match j with
    | .obj kvs =>
      if let some x := kvs.get? "mark" then return .mark (← x.getStr?) more
      if let some x := kvs.get? "throw" then return .throw (.user (← x.getInt?))
      if let some x := kvs.get? "write" then
        match x with
        | .arr #[i, v] => return .write (← i.getNat?) (← v.getInt?) more
        | _ => throw "invalid write"
      if let some x := kvs.get? "read" then
        let i ← x.getNat?
        return .read i (fun v => .mark s!"s{i}={v}" more)
      if (kvs.get? "flush").isSome then return .flush more
      if let some x := kvs.get? "load" then return .load (← x.getBool?) (← opsOf "ops" 0) (caught "load")
      if let some x := kvs.get? "within" then
        let p ← x.getStr?
        return .within (← placeOf p) (← opsOf "ops" 0) (caught p)
      if (kvs.get? "fork").isSome then
        return .fork (← opsOf "fork" 0) (fun r => .mark (match r with
          | .ok _ => "fork: ok"
          | .error e => s!"fork: {e.text}") more)
      if let some x := kvs.get? "hydratable" then
        let key ← x.getStr?
        return .hydratable key (← opsOf "fn" (← (← j.getObjVal? "value").getInt?)) (fun r => .mark (match r with
          | .ok v => s!"{key}: {v}"
          | .error e => s!"{key}: {e.text}") more)
      throw s!"unknown operation {j.compress}"
    | _ => throw s!"invalid operation {j.compress}"

/-- A component with sources only, whose initial values are 0. -/
def comp0 : SvelteAsync.Full.Pkg08Async03.Comp Int :=
  { A := { g := { fn := fun _ => .pure 0, eff := fun _ => .done, nEff := 0 }, init := fun _ => 0, nA := 0, req := fun _ => .pure 0 }
    ep := fun _ => .pure 0 }

/-- An ECMAScript for the executable: an `Error` is its message. -/
def js0 : SvelteAsync.Full.Row08.ErrO String := { newError := id, isError := fun _ => True }

/-- Values are integers, and their serialization is the decimal numeral. -/
def ser0 : SvelteSSR.Hydratable.Ser Int String :=
  { ser := fun v => some (toString v), deser := fun s => s.toInt?.getD 0, enc := fun _ => [], run := fun _ => [], promises := fun _ => [] }

def cfg0 (side : Side) (dev : Bool) : Cfg Int String := { P := comp0, J := js0, Z := ser0, side := side, dev := dev }

def world0 : SvelteAsync.Full.Pkg08Async05.World Int String := SvelteAsync.Full.Pkg08Async05.initW comp0 js0

/-- Run one program. -/
def runOne (j : Json) : Except String Json := do
  let side ← match ← (← j.getObjVal? "side").getStr? with
    | "client" => pure Side.client
    | "server" => pure Side.server
    | s => throw s!"unknown side {s}"
  let dev ← (← j.getObjVal? "dev").getBool?
  let body ← codeOf 0 1000 (← (← j.getObjVal? "ops").getArr?).toList
  let p ← match j.getObjVal? "place" with
    | .ok x => do pure (Code.within (← placeOf (← x.getStr?)) body (fun
        | .ok _ => .done 0
        | .error e => .throw e))
    | .error _ => pure body
  let r := p.run (cfg0 side dev) {} { world := world0 }
  let trace := traceOf (cfg0 side dev) world0 p
  let base := [
    ("logs", Json.arr (trace.filterMap (fun | .mark x => some (Json.str x) | _ => none)).toArray),
    ("warnings", Json.arr (trace.filterMap (fun | .warn x => some (Json.str x) | _ => none)).toArray),
    ("asyncMode", Json.bool r.1.asyncMode)]
  return Json.mkObj (base ++ match r.2 with
    | .ok _ => []
    | .error e => [("error", Json.str e.text)])

/-- `runOne` on an object or on each object of a list. -/
def runMany (j : Json) : Except String Json :=
  match j with
  | .arr xs => do return .arr (← xs.mapM runOne)
  | _ => runOne j

/-- The command of the package. -/
def pkg92AnnexCDiagnostics06Commands : List Command :=
  [{ name := "pkg-92-annex-c-diagnostics-06",
     summary := "async mode of a runtime instance and the calls of fork and hydratable that it gates (sec-diagnostics-async-required)",
     run := runMany }]

end SvelteAsync.Pkg92AnnexCDiagnostics06
