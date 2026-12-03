/-
  Annex D.9 (SvelteAsync): the command `async` of `svelte-model` (sec-annex-d-async-executable).

  The executable cannot evaluate JavaScript. Values are integers, and deriveds and the requests of
  async expressions are terms of a small expression language (`Expr`) that the generator of the
  tests also prints as JavaScript. The theorems never use this instance; they hold for every
  value type, every derived and every request.
-/
import SvelteAsync.Machine
import Lean.Data.Json

namespace SvelteAsync

open SvelteCore
open SvelteReactivity (Sig Graph)
open Lean (Json)

/-- The expressions of the executable (sec-annex-d-async-executable): a source, a derived, an
  integer, a sum, and a conditional (`c ? a : b`, with `0` false). -/
inductive Expr where
  | src (i : Nat)
  | der (k : Nat)
  | lit (n : Int)
  | add (a b : Expr)
  | ite (c a b : Expr)

/-- The program of an expression (sec-annex-d-async-executable): it reads the signals in the
  order in which JavaScript evaluates the expression, and only those of the branch taken. -/
def Expr.prog : Expr → (Int → SvelteReactivity.Prog Int) → SvelteReactivity.Prog Int
  | .src i, k => .read (.src i) k
  | .der d, k => .read (.der d) k
  | .lit n, k => k n
  | .add a b, k => a.prog (fun x => b.prog (fun y => k (x + y)))
  | .ite c a b, k => c.prog (fun x => if x ≠ 0 then a.prog k else b.prog k)

/-- An expression from JSON: `{"src": i}`, `{"der": k}`, `{"lit": n}`, `{"add": [a, b]}`,
  `{"ite": [c, a, b]}` (sec-annex-d-async-executable). -/
def Expr.ofJson : Nat → Json → Except String Expr
  | 0, _ => .error "expression too deep"
  | n + 1, j =>
    match j.getObjVal? "src", j.getObjVal? "der", j.getObjVal? "lit", j.getObjVal? "add",
        j.getObjVal? "ite" with
    | .ok v, _, _, _, _ => do return .src (← v.getNat?)
    | _, .ok v, _, _, _ => do return .der (← v.getNat?)
    | _, _, .ok v, _, _ => do return .lit (← v.getInt?)
    | _, _, _, .ok (.arr #[a, b]), _ => do return .add (← Expr.ofJson n a) (← Expr.ofJson n b)
    | _, _, _, _, .ok (.arr #[c, a, b]) =>
      do return .ite (← Expr.ofJson n c) (← Expr.ofJson n a) (← Expr.ofJson n b)
    | _, _, _, _, _ => .error s!"invalid expression {j.compress}"

/-- A node from JSON: `{"src": i}`, `{"der": k}` or `{"async": j}` (sec-annex-d-async-executable). -/
def nodeOfJson (j : Json) : Except String Node :=
  match j.getObjVal? "src", j.getObjVal? "der", j.getObjVal? "async" with
  | .ok v, _, _ => do return .sig (.src (← v.getNat?))
  | _, .ok v, _ => do return .sig (.der (← v.getNat?))
  | _, _, .ok v => do return .aexp (← v.getNat?)
  | _, _, _ => .error s!"invalid node {j.compress}"

/-- A list of writes `[[source, value], ...]` (sec-annex-d-async-executable). -/
def writesOfJson (j : Json) : Except String (List (Nat × Int)) := do
  let xs ← j.getArr?
  xs.toList.mapM (fun p => do
    match p with
    | .arr #[i, v] => return (← i.getNat?, ← v.getInt?)
    | _ => throw s!"invalid write {p.compress}")

/-- An input from JSON (sec-annex-d-async-executable). The input at position `n` (from 0) that
  creates a batch creates it at time `n + 1`. `{"resolve": [j, req, v]}` resolves, one after the
  other, every pending run of expression `j` with request `req`, in the order of their ids. -/
inductive Input where
  | ev (e : Event Int)
  | resolveAll (j : Nat) (req v : Int)
  | pick (k : Nat)

/-- An input from its JSON form; `n` is its position (sec-annex-d-async-executable). -/
def inputOfJson (n : Nat) (j : Json) : Except String Input :=
  match j.getObjVal? "pick" with
  | .ok k => do return .pick (← k.getNat?)
  | _ =>
  match j.getObjVal? "update", j.getObjVal? "fork", j.getObjVal? "commit", j.getObjVal? "discard",
      j.getObjVal? "resolve" with
  | .ok w, _, _, _, _ => do return .ev (.update (n + 1) (← writesOfJson w))
  | _, .ok w, _, _, _ => do return .ev (.fork (n + 1) (← writesOfJson w))
  | _, _, .ok t, _, _ => do return .ev (.commitFork (← t.getNat?))
  | _, _, _, .ok t, _ => do return .ev (.discard (← t.getNat?))
  | _, _, _, _, .ok (.arr #[a, r, v]) => do return .resolveAll (← a.getNat?) (← r.getInt?) (← v.getInt?)
  | _, _, _, _, _ => .error s!"invalid input {j.compress}"

/-- The pending runs of expression `j` with request `req`, in the order of their ids
  (sec-annex-d-async-executable, input `resolve`). -/
def pendingRuns (st : St Int) (j : Nat) (req : Int) : List Rid :=
  let rs := (st.bs.map (fun b => b.runs.filter (fun r => r.out.isNone && r.rid.expr == j && r.req == req))).flatten
  (rs.map (·.rid)).mergeSort (fun a b => a.bid < b.bid || (a.bid == b.bid && a.seq ≤ b.seq))

/-- The outcome that `pick` gives to the runs of expression `j` with request `req`
  (sec-annex-d-async-executable). -/
def answer (j : Nat) (req : Int) : Int := 1000 * (j + 1 : Nat) + req

/-- The pending runs as (expression, request), batch by batch (sec-annex-d-async-executable). -/
def pendingKeys (st : St Int) : List (Nat × Int) :=
  (st.bs.map (fun b => (b.runs.filter (fun r => r.out.isNone)).map (fun r => (r.rid.expr, r.req)))).flatten

/-- Apply one input; the result also gives the key that a `pick` resolved, with its value
  (sec-annex-d-async-executable). -/
def applyInput (A : App Int) (st : St Int) : Input → St Int × Option (Nat × Int × Int)
  | .ev e => (step A st e, none)
  | .resolveAll j req v => ((pendingRuns st j req).foldl (fun s r => step A s (.resolve r v)) st, none)
  | .pick k =>
    let keys := pendingKeys st
    match keys[k % (max keys.length 1)]? with
    | some (j, req) =>
      let v := answer j req
      ((pendingRuns st j req).foldl (fun s r => step A s (.resolve r v)) st, some (j, req, v))
    | none => (st, none)

/-- The JSON form of an observation: the DOM (`null` before the root content is inserted, and
  `null` for an async node without a value), `$effect.pending()`, the pending runs as
  `[expression, request]`, and the ids of the committed batches (sec-annex-d-async-executable). -/
def obsJson (st : St Int) : Json :=
  let dom : Json := match st.dom with
    | none => .null
    | some xs => .arr (xs.map (fun x => match x with
        | some v => Json.num (Lean.JsonNumber.fromInt v)
        | none => Json.null)).toArray
  let pend := (st.bs.map (fun b => (b.runs.filter (fun r => r.out.isNone)).map
    (fun r => Json.arr #[Json.num (Lean.JsonNumber.fromNat r.rid.expr), Json.num (Lean.JsonNumber.fromInt r.req)]))).flatten
  let commits := st.log.filterMap (fun e => match e with
    | .commit ids => some (Json.arr (ids.map (fun i => Json.num (Lean.JsonNumber.fromNat i))).toArray)
    | .abort _ => none)
  Json.mkObj [("dom", dom), ("pending", Json.num (Lean.JsonNumber.fromNat (pendingCount st))),
    ("runs", .arr pend.toArray), ("commits", .arr commits.toArray)]

/-- `svelte-model async` (sec-annex-d-async-executable): reads `sources` (the initial values),
  `deriveds` and `asyncs` (expressions), `nodes`, `inputs` and optionally `variant`
  (`"model"` or `"literal"`), and writes the observation after mounting and after each input. -/
def runAsync (j : Json) : Except String Json := do
  let init : List Int ← (do
    let xs ← (j.getObjValD "sources").getArr?
    xs.toList.mapM (fun x => x.getInt?))
  let arrOf (k : String) : Except String (List Json) := do
    match j.getObjValD k with
    | .null => return []
    | v => return (← v.getArr?).toList
  let ders ← (← arrOf "deriveds").mapM (Expr.ofJson 64)
  let asyncs ← (← arrOf "asyncs").mapM (Expr.ofJson 64)
  let nodes ← (← arrOf "nodes").mapM nodeOfJson
  let inputsJ := (← arrOf "inputs").toArray
  let inputs ← (List.range inputsJ.size).mapM (fun n => inputOfJson n inputsJ[n]!)
  let variant : Variant := match j.getObjVal? "variant" with
    | .ok (.str "literal") => .literal
    | _ => .model
  let g : Graph Int :=
    { fn := fun k => match ders[k]? with
        | some e => e.prog .pure
        | none => .pure 0,
      eff := fun _ => .done, nEff := 0 }
  let A : App Int :=
    { g := g, init := fun i => init.getD i 0, nA := asyncs.length,
      areq := fun k => match asyncs[k]? with
        | some e => e.prog .pure
        | none => .pure 0,
      nodes := nodes, variant := variant }
  let st0 := SvelteAsync.init A
  let (_, obs) := inputs.foldl (fun (acc : St Int × List Json) i =>
      let (s, picked) := applyInput A acc.1 i
      let o := match obsJson s, picked with
        | .obj kvs, some (j, req, v) =>
          Json.obj (kvs.insert "resolved" (Json.arr #[Json.num (Lean.JsonNumber.fromNat j),
            Json.num (Lean.JsonNumber.fromInt req), Json.num (Lean.JsonNumber.fromInt v)]))
        | o, _ => o
      (s, acc.2 ++ [o])) (st0, [])
  return Json.mkObj [("mount", obsJson st0), ("steps", .arr obs.toArray)]

/-- `runAsync` on one program, or on each program of an array (sec-annex-d-async-executable). -/
def runAsyncMany (j : Json) : Except String Json :=
  match j with
  | .arr xs => do return .arr (← xs.mapM runAsync)
  | _ => runAsync j

/-- The commands of this library (sec-annex-d-core-executable). -/
def asyncCommands : List Command :=
  [{ name := "async",
     summary := "batches, async expressions and forks on integer programs (sec-annex-d-async-executable)",
     run := runAsyncMany }]

end SvelteAsync
