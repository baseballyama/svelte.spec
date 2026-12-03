/-
  Annex D (SvelteStdlib): the subcommands `store` and `map` of `svelte-model`
  (sec-annex-d-core-executable, sec-annex-d-stdlib-executable).

  `store` input (JSON):
    { "stores": [ {"writable": {"init": 0, "start": [1, 2], "stop": true}}
                | {"derived": {"deps": [0, 1], "init": 0, "fn": {"op": "sum", "k": 0}}}, ... ],
      "callbacks": [ [ {"when": 1, "act": <act>}, {"when": null, "act": <act>}, ... ], ... ],
      "program": [ <act>, ... ],
      "steps": 100000 }
    <act> ::= {"set": [store, int]} | {"subscribe": [store, callback]} | {"unsubscribe": h}
            | {"get": store}
    The values are integers, and objects produced by the callback `{"op": "obj"}` of a derived
    store. The callbacks of derived stores: `sum` (the sum of the arguments plus `k`), `mod`
    (that sum modulo `m`, from 0 to m - 1), `obj` (a new object holding that sum).
  `store` output: { "log": [ {"call": [h, cb, v]} | {"start": st} | {"stop": st}
                           | {"fn": [st, [v, ...]]} | {"got": [st, v]} ], "done": bool,
                    "safeNeqMatters": bool }
    with an object value written {"obj": n}; `done` is false if the program did not finish
    within `steps` steps; `safeNeqMatters` is true when the log of the same program with a
    SafeNotEqual that is always true differs (or either run did not finish): only then does the
    program depend on a store write being ignored because the value is SafeEquals to the current
    one (lib.store.safe-not-equal).

  `map` input: { "init": [[k, v], ...], "reads": [ {"get": k} | {"has": k} | "keys" | "values"
                 | "size", ... ], "writes": [ {"set": [k, v]} | {"delete": k} | "clear", ... ] }
    with integer keys and values. One reaction per read is run when the map is created; after
    each write, every reaction whose dependencies are no longer current runs its read again
    (in order).
  `map` output: { "runs": [[write index or -1, reaction, result], ...], "agree": bool } where the
    runs are those of the model with `bump` false, and `agree` says whether the model with
    `bump` true (the other choice that the specification leaves to the implementation) gives
    the same runs.
-/
import SvelteCore.Command
import SvelteStdlib.Store
import SvelteStdlib.Map

set_option linter.unusedSectionVars false

namespace SvelteStdlib.Cmd

open Lean

/-! ## Stores -/

/-- The values of the executable: integers and objects (holding an integer). -/
inductive JV where
  | int (n : Int)
  | obj (n : Int)
  deriving DecidableEq, Repr, Inhabited

/-- SafeNotEqual (sec-safenotequal) on these values: an object is never equal. -/
def JV.safeNeq : JV → JV → Bool
  | .int a, .int b => a != b
  | _, _ => true

def JV.num : JV → Int
  | .int n => n
  | .obj n => n

def JV.toJson : JV → Json
  | .int n => Json.num n
  | .obj n => Json.mkObj [("obj", Json.num n)]

def getInt (j : Json) : Except String Int := do
  match j.getInt? with
  | .ok n => pure n
  | .error _ => throw s!"expected an integer, got {j.compress}"

def getNat' (j : Json) : Except String Nat := do
  match j.getNat? with
  | .ok n => pure n
  | .error _ => throw s!"expected a natural number, got {j.compress}"

def parseAct (j : Json) : Except String (Store.Act JV) := do
  if let .ok a := j.getObjVal? "set" then
    let st ← getNat' (← a.getArrVal? 0); let v ← getInt (← a.getArrVal? 1)
    return .set st (.int v)
  if let .ok a := j.getObjVal? "subscribe" then
    return .subscribe (← getNat' (← a.getArrVal? 0)) (← getNat' (← a.getArrVal? 1))
  if let .ok a := j.getObjVal? "unsubscribe" then return .unsubscribe (← getNat' a)
  if let .ok a := j.getObjVal? "get" then return .get (← getNat' a)
  throw s!"unknown action {j.compress}"

def parseFn (j : Json) : Except String (List JV → JV) := do
  let op ← j.getObjValAs? String "op"
  let sum := fun (l : List JV) => l.foldl (fun a v => a + v.num) 0
  match op with
  | "sum" => let k ← getInt (← j.getObjVal? "k"); return fun l => .int (sum l + k)
  | "mod" => let m ← getInt (← j.getObjVal? "m"); return fun l => .int ((sum l) % m)
  | "obj" => return fun l => .obj (sum l)
  | _ => throw s!"unknown callback {op}"

def parseKind (j : Json) : Except String (Store.Kind JV) := do
  if let .ok w := j.getObjVal? "writable" then
    let init ← getInt (← w.getObjVal? "init")
    let start ← (← w.getObjValAs? (Array Json) "start").toList.mapM getInt
    let stop ← w.getObjValAs? Bool "stop"
    return .writable (.int init) (start.map .int) stop
  if let .ok d := j.getObjVal? "derived" then
    let deps ← (← d.getObjValAs? (Array Json) "deps").toList.mapM getNat'
    let init ← getInt (← d.getObjVal? "init")
    let fn ← parseFn (← d.getObjVal? "fn")
    return .derived deps (.int init) fn
  throw s!"unknown store {j.compress}"

def parseCb (j : Json) : Except String (JV → List (Store.Act JV)) := do
  let items ← (← j.getArr?).toList.mapM fun it => do
    let w ← it.getObjVal? "when"
    let cond ← if w.isNull then pure none else some <$> getInt w
    let a ← parseAct (← it.getObjVal? "act")
    pure (cond, a)
  return fun v => items.filterMap fun (cond, a) =>
    match cond with
    | none => some a
    | some n => if v == .int n then some a else none

def evJson : Store.Ev JV → Json
  | .call h cb v => Json.mkObj [("call", Json.arr #[Json.num h, Json.num cb, v.toJson])]
  | .start st => Json.mkObj [("start", Json.num st)]
  | .stop st => Json.mkObj [("stop", Json.num st)]
  | .fn st a => Json.mkObj [("fn", Json.arr #[Json.num st, Json.arr (a.map JV.toJson).toArray])]
  | .got st v => Json.mkObj [("got", Json.arr #[Json.num st, v.toJson])]

/-- The subcommand `store` (sec-annex-d-stdlib-executable). -/
def storeCmd (j : Json) : Except String Json := do
  let kinds ← (← j.getObjValAs? (Array Json) "stores").toList.mapM parseKind
  let cbs ← (← j.getObjValAs? (Array Json) "callbacks").toList.mapM parseCb
  let prog ← (← j.getObjValAs? (Array Json) "program").toList.mapM parseAct
  let steps := (j.getObjValAs? Nat "steps").toOption.getD 100000
  let c : Store.Cfg JV :=
    { n := kinds.length, kind := fun st => kinds.getD st (.writable (.int 0) [] false),
      cb := fun i v => (cbs.getD i (fun _ => [])) v, safeNeq := JV.safeNeq }
  let (σ, k) := Store.run c steps (Store.init c) (prog.map .act)
  -- the same program with a SafeNotEqual that is always true: the logs differ only if some
  -- StoreSet returned at step 1 (sec-storeset) where it would otherwise have notified, so a
  -- program for which they differ exercises SafeNotEqual (lib.store.safe-not-equal)
  let (σ', k') := Store.run { c with safeNeq := fun _ _ => true } steps (Store.init c) (prog.map .act)
  let matters := !(k.isEmpty && k'.isEmpty && decide (σ.log = σ'.log))
  return Json.mkObj [("log", Json.arr (σ.log.map evJson).toArray), ("done", Json.bool k.isEmpty),
    ("safeNeqMatters", Json.bool matters)]

/-! ## SvelteMap -/

def resJson : SMap.Res Int Int → Json
  | .opt none => Json.null
  | .opt (some v) => Json.num v
  | .bool b => Json.bool b
  | .keys l => Json.arr (l.map (fun (k : Int) => Json.num k)).toArray
  | .entries l => Json.arr (l.map (fun (p : Int × Int) => Json.arr #[Json.num p.1, Json.num p.2])).toArray
  | .num n => Json.num n

def parseRead (j : Json) : Except String (SMap.Read Int) := do
  if let .ok k := j.getObjVal? "get" then return .get (← getInt k)
  if let .ok k := j.getObjVal? "has" then return .has (← getInt k)
  match j.getStr? with
  | .ok "keys" => return .keys
  | .ok "values" => return .values
  | .ok "size" => return .size
  | _ => throw s!"unknown read {j.compress}"

def parseWrite (b : Bool) (j : Json) : Except String (SMap.Write Int Int) := do
  if let .ok a := j.getObjVal? "set" then
    return .set (← getInt (← a.getArrVal? 0)) (← getInt (← a.getArrVal? 1)) b
  if let .ok k := j.getObjVal? "delete" then return .delete (← getInt k)
  match j.getStr? with
  | .ok "clear" => return .clear
  | _ => throw s!"unknown write {j.compress}"

/-- Runs reactions over a `SvelteMap`: each reaction runs once, then again after each write that
    leaves a dependency of its last run with a new version. -/
def mapSim (init : List (Int × Int)) (reads : List (SMap.Read Int)) (writes : List (SMap.Write Int Int)) :
    List (Int × Nat × SMap.Res Int Int) := Id.run do
  let seq : Int → Int → Bool := fun a b => a == b
  let mut m : SMap.St Int Int := SMap.create init
  let mut deps : Array (List Dep) := #[]
  let mut out : Array (Int × Nat × SMap.Res Int Int) := #[]
  for (r, i) in reads.zip (List.range reads.length) do
    let (x, D, m') := SMap.read m r
    m := m'; deps := deps.push D; out := out.push (-1, i, x)
  for (w, wi) in writes.zip (List.range writes.length) do
    m := SMap.write seq m w
    for (r, i) in reads.zip (List.range reads.length) do
      let D := deps.getD i []
      if !(D.all fun d => m.heap.ver d.src == d.ver) then
        let (x, D', m') := SMap.read m r
        m := m'; deps := deps.set! i D'; out := out.push ((wi : Int), i, x)
  return out.toList

def runsJson (l : List (Int × Nat × SMap.Res Int Int)) : Json :=
  Json.arr (l.map fun (w, i, x) => Json.arr #[Json.num w, Json.num i, resJson x]).toArray

/-- The subcommand `map` (sec-annex-d-stdlib-executable). -/
def mapCmd (j : Json) : Except String Json := do
  let init ← (← j.getObjValAs? (Array Json) "init").toList.mapM fun p => do
    pure (← getInt (← p.getArrVal? 0), ← getInt (← p.getArrVal? 1))
  let reads ← (← j.getObjValAs? (Array Json) "reads").toList.mapM parseRead
  let ws := (← j.getObjValAs? (Array Json) "writes").toList
  let w0 ← ws.mapM (parseWrite false)
  let w1 ← ws.mapM (parseWrite true)
  let r0 := runsJson (mapSim init reads w0)
  let r1 := runsJson (mapSim init reads w1)
  return Json.mkObj [("runs", r0), ("agree", Json.bool (r0 == r1))]

end SvelteStdlib.Cmd
