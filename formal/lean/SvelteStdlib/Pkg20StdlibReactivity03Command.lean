/-
  Annex D.10 (SvelteStdlib), work package 20-stdlib-reactivity-03: the command `reactive-collections`, which
  runs the function `run` of Pkg20StdlibReactivity03.lean on a program.

    { "bump": boolean, "program": [STMT] }
    STMT  { "new": INIT } | { "react": [CALL] } | { "act": [CALL] }
    INIT  { "map": [[VAL, VAL]] } | { "set": [VAL] } | { "plain": [[string, VAL]] } | { "state": [[string, VAL]] }
          | { "alike": { "size": integer | "nan" | "inf", "has": [VAL], "keys": [VAL] } }
    CALL  { "on": TARGET, "m": string, "args": [VAL] }: a method, or "prop" (args: the name) or "setProp" (the name
          and the value); the second argument of getOrInsertComputed is what the callback returns
    TARGET  number of an object | { "res": n }, the result of the call n of the same list
    VAL   null | boolean | integer | string | { "undef": true } | { "nan": true } | { "ref": number of an object }

  The output has one member of `logs` for each statement: the results of its calls (`outs`) and the
  reactions that the flush after it runs, with their results (`runs`). `stable` tells whether every
  statement left no reaction to run.
-/
import SvelteStdlib.Pkg20StdlibReactivity03
import SvelteCore.Command

namespace SvelteStdlib
namespace Pkg20StdlibReactivity03
namespace Cmd

open Lean (Json)

def valOf (j : Json) : Except String Val :=
  match j with
  | .null => pure .null
  | .bool b => pure (.bool b)
  | .str s => pure (.str s)
  | .num n => if n.exponent = 0 then pure (.num n.mantissa) else throw "not an integer"
  | j =>
    if (j.getObjVal? "undef").isOk then pure .undef
    else if (j.getObjVal? "nan").isOk then pure .nan
    else if let .ok n := j.getObjValAs? Nat "ref" then pure (.ref n)
    else throw s!"bad value {j.compress}"

def valJson : Val → Json
  | .undef => Json.mkObj [("undef", true)]
  | .null => .null
  | .bool b => .bool b
  | .num n => .num n
  | .nan => Json.mkObj [("nan", true)]
  | .str s => .str s
  | .ref n => Json.mkObj [("ref", n)]

def listOf {α : Type} (f : Json → Except String α) (j : Json) : Except String (List α) := do
  (← j.getArr?).toList.mapM f

def pairOf {α β : Type} (f : Json → Except String α) (g : Json → Except String β) (j : Json) : Except String (α × β) := do
  return (← f (← j.getArrVal? 0), ← g (← j.getArrVal? 1))

def initOf (j : Json) : Except String Init := do
  let prop := pairOf (fun s => s.getStr?) valOf
  if let .ok l := j.getObjVal? "map" then return .map (← listOf (pairOf valOf valOf) l)
  if let .ok l := j.getObjVal? "set" then return .set (← listOf valOf l)
  if let .ok l := j.getObjVal? "plain" then return .plain (← listOf prop l)
  if let .ok l := j.getObjVal? "state" then return .state (← listOf prop l)
  let r ← j.getObjVal? "alike"
  let size ← match ← r.getObjVal? "size" with
    | .str "nan" => pure Sz.nan
    | .str "inf" => pure Sz.inf
    | n => Sz.fin <$> n.getInt?
  let has ← listOf valOf (← r.getObjVal? "has")
  return .alike ⟨size, fun k => decide (k ∈ has), ← listOf valOf (← r.getObjVal? "keys")⟩

def setOpOf : String → Option SetOp
  | "isDisjointFrom" => some .isDisjointFrom
  | "isSubsetOf" => some .isSubsetOf
  | "isSupersetOf" => some .isSupersetOf
  | "difference" => some .difference
  | "intersection" => some .intersection
  | "symmetricDifference" => some .symmetricDifference
  | "union" => some .union
  | _ => none

def callOf (bump : Bool) (j : Json) : Except String BCall := do
  let t ← match j.getObjValAs? Nat "on" with
    | .ok i => pure (Target.obj i)
    | .error _ => Target.res <$> (← j.getObjVal? "on").getObjValAs? Nat "res"
  let m ← j.getObjValAs? String "m"
  let args ← listOf valOf (← j.getObjVal? "args")
  let c ← match m, args with
    | "get", [k] => pure (Call.read (.get k))
    | "has", [k] => pure (.read (.has k))
    | "keys", [] => pure (.read .keys)
    | "values", [] => pure (.read .values)
    | "size", [] => pure (.read .size)
    | "set", [k, v] => pure (.set k v bump)
    | "add", [k] => pure (.add k)
    | "delete", [k] => pure (.delete k)
    | "clear", [] => pure .clear
    | "getOrInsert", [k, v] => pure (.getOrInsert k v bump)
    | "getOrInsertComputed", [k, v] => pure (.getOrInsertComputed k (fun _ => v) bump)
    | "prop", [.str n] => pure (.getProp n)
    | "setProp", [.str n, v] => pure (.setProp n v)
    | m, [a] => match setOpOf m with
      | some op => pure (.setOp op a)
      | none => throw s!"bad call {j.compress}"
    | _, _ => throw s!"bad call {j.compress}"
  return ⟨t, c⟩

def stmtOf (bump : Bool) (j : Json) : Except String Stmt := do
  if let .ok i := j.getObjVal? "new" then return .new (← initOf i)
  if let .ok b := j.getObjVal? "react" then return .react (← listOf (callOf bump) b)
  return .act (← listOf (callOf bump) (← j.getObjVal? "act"))

def outJson : Out → Json
  | .val v => Json.mkObj [("val", valJson v)]
  | .keys l => Json.mkObj [("keys", .arr (l.map valJson).toArray)]
  | .entries l => Json.mkObj [("entries", .arr (l.map fun p => Json.arr #[valJson p.1, valJson p.2]).toArray)]
  | .throws .typeError => Json.mkObj [("throws", "TypeError")]
  | .throws .rangeError => Json.mkObj [("throws", "RangeError")]

def outsJson (l : List Out) : Json := .arr (l.map outJson).toArray

/-- The subcommand `reactive-collections` (sec-annex-d-stdlib-executable). -/
def collectionsCmd (j : Json) : Except String Json := do
  let bump ← j.getObjValAs? Bool "bump"
  let cs ← listOf (stmtOf bump) (← j.getObjVal? "program")
  let logs := (run ⟨[], []⟩ cs).2
  let stable := (List.range (cs.length + 1)).all fun n => (after (cs.take n)).stable
  return Json.mkObj [("stable", .bool stable), ("logs", .arr (logs.map fun l => Json.mkObj
    [("outs", outsJson l.outs), ("runs", .arr (l.runs.map fun r => Json.arr #[(r.1 : Json), outsJson r.2]).toArray)]).toArray)]

end Cmd

/-- The subcommands of this work package. -/
def commands : List SvelteCore.Command :=
  [{ name := "reactive-collections",
     summary := "run a program over SvelteMap, SvelteSet, set-like objects, ordinary objects and $state proxies, with the reactions that each statement runs",
     run := Cmd.collectionsCmd }]

end Pkg20StdlibReactivity03
end SvelteStdlib
