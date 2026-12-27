/-
  Annex D.9 (SvelteAsync), work package 06-props-12 (inspect.fork): the command `pkg-06-props-12` of
  `svelte-model`. It runs `istep` of `Pkg06Props12.lean`, the definition of the theorems, on programs in the
  form of the command `async` (sec-annex-d-async-executable).
-/
import SvelteAsync.Pkg06Props12
import SvelteAsync.Exe

namespace SvelteAsync.Pkg06Props12

open SvelteCore
open Lean (Json)

/-- An input of a program: one of the command `async`, or `{"inspect": [e1, ..., en]}`, which evaluates
  `$inspect(e1, ..., en).with(callback)`. -/
inductive In where
  | base (i : Input)
  | inspect (es : List Expr)

/-- A list of expressions from JSON. -/
def exprsOfJson (j : Json) : Except String (List Expr) := do
  (← j.getArr?).toList.mapM (Expr.ofJson 64)

/-- An input from its JSON form; `n` is its position, which gives the time of a batch. -/
def inOfJson (n : Nat) (j : Json) : Except String In :=
  match j.getObjVal? "inspect" with
  | .ok es => do return .inspect (← exprsOfJson es)
  | _ => do return .base (← inputOfJson n j)

/-- The events that an input stands for: `resolve` settles every pending run of a request. -/
def events (st : St Int) : In → List (IEvent Int)
  | .base (.ev e) => [.ev e]
  | .base (.resolveAll j req v) => (pendingRuns st j req).map (fun r => .ev (.resolve r v))
  | .base (.pick _) => []
  | .inspect es => [.inspect (es.map (·.prog .pure))]

/-- An integer as JSON. -/
def int (v : Int) : Json := .num (Lean.JsonNumber.fromInt v)

/-- A call `[number, "init" or "update", value, ...]`. -/
def callJson (c : Call Int) : Json :=
  .arr ([int c.id, .str (if c.init then "init" else "update")] ++ c.vals.map int).toArray

/-- What is observed after an input: the calls that it caused, the DOM (`null` before the root content is
  inserted), and the evaluations that are pending, as `[expression, request]`. -/
def obs (before : Nat) (s : ISt Int) : Json :=
  Json.mkObj [
    ("calls", .arr ((s.calls.drop before).map callJson).toArray),
    ("dom", match s.base.dom with
      | none => .null
      | some xs => .arr (xs.map (fun | some v => int v | none => .null)).toArray),
    ("pending", .arr ((pendingKeys s.base).map (fun p => Json.arr #[int p.1, int p.2])).toArray)]

/-- Run one program: `sources`, `deriveds`, `asyncs`, `nodes` and `inputs` as for the command `async`, and
  `inspects`, the lists of expressions of the `$inspect`s of the instance script. -/
def runOne (j : Json) : Except String Json := do
  let init ← (← (← j.getObjVal? "sources").getArr?).toList.mapM (·.getInt?)
  let arrOf (k : String) : Except String (List Json) :=
    match j.getObjValD k with
    | .null => return []
    | v => return (← v.getArr?).toList
  let ders ← (← arrOf "deriveds").mapM (Expr.ofJson 64)
  let asyncs ← (← arrOf "asyncs").mapM (Expr.ofJson 64)
  let nodes ← (← arrOf "nodes").mapM nodeOfJson
  let inspects ← (← arrOf "inspects").mapM exprsOfJson
  let inputs ← ((← arrOf "inputs").zipIdx).mapM (fun p => inOfJson p.2 p.1)
  let prog (l : List Expr) (k : Nat) : SvelteReactivity.Prog Int := match l[k]? with
    | some e => e.prog .pure
    | none => .pure 0
  let A : App Int :=
    { g := { fn := prog ders, eff := fun _ => .done, nEff := 0 }, init := fun i => init.getD i 0,
      nA := asyncs.length, areq := prog asyncs, nodes := nodes }
  let s0 := iexec A (iinit A) (inspects.map (fun es => .inspect (es.map (·.prog .pure))))
  let (_, steps) := inputs.foldl (fun (acc : ISt Int × List Json) i =>
    let s := iexec A acc.1 (events acc.1.base i)
    (s, acc.2 ++ [obs acc.1.calls.length s])) (s0, [])
  return Json.mkObj [("mount", obs 0 s0), ("steps", .arr steps.toArray)]

/-- `runOne` on an object or on each object of a list. -/
def runMany (j : Json) : Except String Json :=
  match j with
  | .arr xs => do return .arr (← xs.mapM runOne)
  | _ => runOne j

/-- The command of the package. -/
def pkg06Props12Commands : List Command :=
  [{ name := "pkg-06-props-12",
     summary := "$inspect and forks: the calls of the callbacks for writes, forks, commits and discards (inspect.fork)",
     run := runMany }]

end SvelteAsync.Pkg06Props12
