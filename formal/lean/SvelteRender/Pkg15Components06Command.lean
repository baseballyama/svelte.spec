/-
  Annex D.6 (SvelteRender), package 15-components-06: the command `contexts`, which runs a program of
  context functions, component instances and `mount` calls (`run`, `flatL`) and prints the result of every
  statement, the kinds of the objects, and what an effect of each component context reads at the end
  (`Ctx.later`; sec-annex-d-core-executable).
-/
import SvelteCore.Command
import SvelteRender.Pkg15Components06

namespace SvelteRender.Pkg15Components06.Cmd

open Lean (Json FromJson ToJson fromJson? toJson)
open SvelteRender.Pkg09ControlFlow05 (JNum units textOfUnits)

/-- A literal (sec-annex-d-render-executable): `"undefined"`, `"null"`, `"true"`, `"false"`, `"NaN"`, `"-0"`,
    `"Infinity"`, `"-Infinity"`, `{"num": [n, d]}` for n/d, `{"big": n}`, `{"str": s}` or `{"sym": n}`. -/
instance : FromJson Lit where
  fromJson? j := match j with
    | .str "undefined" => .ok .undef
    | .str "null" => .ok .null
    | .str "true" => .ok (.bool true)
    | .str "false" => .ok (.bool false)
    | .str "NaN" => .ok (.num .nan)
    | .str "-0" => .ok (.num .negZero)
    | .str "Infinity" => .ok (.num (.inf false))
    | .str "-Infinity" => .ok (.num (.inf true))
    | _ => do
      if let .ok v := j.getObjVal? "num" then
        let (n, d) ← (fromJson? v : Except String (Int × Nat))
        return .num (.fin (mkRat n d))
      if let .ok v := j.getObjVal? "big" then return .big (← fromJson? v)
      if let .ok v := j.getObjVal? "str" then return .str (units (← (fromJson? v : Except String String)).toList)
      if let .ok v := j.getObjVal? "sym" then return .sym (← fromJson? v)
      throw "not a literal"

deriving instance FromJson for Arg
deriving instance FromJson for Op
deriving instance FromJson for Node

/-- A value in the form of the literals, and `{"obj": a}` for the object at address `a`. -/
def valJson : Val → Json
  | .undef => "undefined"
  | .null => "null"
  | .bool b => if b then "true" else "false"
  | .num .nan => "NaN"
  | .num .negZero => "-0"
  | .num (.inf false) => "Infinity"
  | .num (.inf true) => "-Infinity"
  | .num (.fin q) => Json.mkObj [("num", toJson (q.num, q.den))]
  | .big n => Json.mkObj [("big", toJson n)]
  | .str u => Json.mkObj [("str", Json.str (textOfUnits u))]
  | .sym i => Json.mkObj [("sym", toJson i)]
  | .obj a => Json.mkObj [("obj", toJson a)]

/-- The result of a statement (sec-context-functions). -/
def outJson : Out → Json
  | .val v => Json.mkObj [("val", valJson v)]
  | .map es => Json.mkObj [("map", Json.arr (es.map fun e => Json.arr #[valJson e.1, valJson e.2]).toArray)]
  | .err c => Json.mkObj [("err", Json.str c)]

/-- The kind of an object: an Array with its length, a function or an ordinary object. -/
def cellJson : Cell → Json
  | .plain => "object"
  | .arr xs => Json.str s!"array of {xs.length}"
  | .fn _ _ => "function"

/-- The command on one program. -/
def runProgram (j : Json) : Except String Json := do
  let p ← (fromJson? j : Except String (List Node))
  let s := run (flatL p)
  return Json.mkObj [("log", Json.arr (s.log.map outJson).toArray), ("heap", Json.arr (s.heap.map cellJson).toArray),
    ("later", Json.arr (s.ctx.later.map outJson).toArray)]

/-- `svelte-model contexts` (sec-annex-d-core-executable): an array of programs, each a list of nodes. -/
def contextsCommand : SvelteCore.Command where
  name := "contexts"
  summary := "the results of the context functions and of createContext in a program of component instances and mounts (run; Annex D.6); input an array of programs"
  run j := do
    let ps ← (fromJson? j : Except String (List Json))
    return Json.arr (← ps.mapM runProgram).toArray

end SvelteRender.Pkg15Components06.Cmd
